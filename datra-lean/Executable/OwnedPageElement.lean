import Executable.PageElementOwnership

namespace Datra.Executable

universe u v

/-- The raw storage projection changes only the model's nominal scope index.
The retained domain, rather than that index, determines actual ownership. -/
private def scopeElement {SourceScope : Type v} {sourceOwner : SourceScope}
    {Scope : Type u} (owner : Scope) (source : PageElement sourceOwner) : PageElement owner :=
  ⟨source.page, source.position, source.trace, source.cell⟩

-- ALIGN: PE-ACTION-DOMAIN-ORIGIN.
def PageElementDomain.originElement {Scope : Type u} {owner : Scope}
    (domain : PageElementDomain owner) : PageElement owner :=
  scopeElement owner (FolioData.ValidElement.originElement domain.folio.data).val

/-- The abstraction invariant of the constructor-controlled Haskell package.
Its runtime storage is the actual domain and original raw occurrence. -/
structure OwnedPageElement {Scope : Type u} (owner : Scope) where
  domain : PageElementDomain owner
  source : PageElement owner
  owns : ∃ occurrence : domain.folio.data.ValidElement,
    scopeElement owner occurrence.val = source

namespace OwnedPageElement

variable {Scope : Type u} {owner : Scope} {origin final : Page}

theorem contains (element : OwnedPageElement owner) :
    element.domain.contains element.source = true := by
  obtain ⟨occurrence, same⟩ := element.owns
  rw [← same]
  exact occurrence.traceValid element.domain.folio.valid

/-- Matching the complete retained domain allows entry into that folio's
owning carrier, keeping the original raw record rather than looking it up. -/
def inFolio (pages : Folio origin final) (element : OwnedPageElement pages.data)
    (belongs : element.domain = PageElementDomain.ofFolio pages.data pages) :
    pages.data.ValidElement :=
  ⟨element.source, by
    have owns := element.owns
    rw [belongs] at owns
    obtain ⟨occurrence, same⟩ := owns
    have raw : occurrence.val = element.source := same
    obtain ⟨value, reconstructed⟩ := occurrence.property
    exact ⟨value, reconstructed.trans raw⟩⟩

@[simp] theorem inFolio_source (pages : Folio origin final) (element : OwnedPageElement pages.data)
    (belongs : element.domain = PageElementDomain.ofFolio pages.data pages) :
    (inFolio pages element belongs).val = element.source := rfl

/-- The native index theorem discharges the owning-payload premise before
the selected prefix's carrier is hidden by the public callback. -/
def ofIndex (owner : Scope) (pages : Folio origin final) (page : Nat) (position : Ordinal)
    (selected : Σ current, PageElementIndexData origin current)
    (found : pages.data.indexInFolio pages.valid page position = some selected) :
    OwnedPageElement owner where
  domain := .ofFolio owner pages
  source := scopeElement owner (selected.2.toRaw pages.data)
  owns := ⟨⟨selected.2.toRaw pages.data,
    pages.data.indexInFolio_owning pages.valid page position selected found⟩, rfl⟩

theorem ofIndex_retains (owner : Scope) (pages : Folio origin final) (page : Nat)
    (position : Ordinal) (selected : Σ current, PageElementIndexData origin current)
    (found : pages.data.indexInFolio pages.valid page position = some selected) :
    (ofIndex owner pages page position selected found).domain = .ofFolio owner pages ∧
      (ofIndex owner pages page position selected found).source =
        scopeElement owner (selected.2.toRaw pages.data) := ⟨rfl, rfl⟩

-- ALIGN: PE-OWNED-NATIVE-LOOKUP.
def withIndexed {Result : Type v} (owner : Scope) (pages : Folio origin final)
    (page : Nat) (position : Ordinal)
    (useElement : (Σ current, PageElementIndexData origin current) → OwnedPageElement owner → Result) :
    Option Result :=
  (pages.data.indexInFolio pages.valid page position).pmap
    (fun selected found => useElement selected (ofIndex owner pages page position selected found))
    (fun _ found => found)

theorem withIndexed_present {Result : Type v} (owner : Scope) (pages : Folio origin final)
    (page : Nat) (position : Ordinal)
    (useElement : (Σ current, PageElementIndexData origin current) → OwnedPageElement owner → Result) :
    (withIndexed owner pages page position useElement).isSome =
      (pages.data.traceLookup page position).isSome := by
  rw [← pages.data.indexInFolio_trace pages.valid page position]
  simp [withIndexed]

def ofOrigin (owner : Scope) (pages : Folio origin final) : OwnedPageElement owner where
  domain := .ofFolio owner pages
  source := scopeElement owner (FolioData.ValidElement.originElement pages.data).val
  owns := ⟨FolioData.ValidElement.originElement pages.data, rfl⟩

-- ALIGN: PE-OWNED-ORIGIN.
def withOrigin {Result : Type v} (owner : Scope) (pages : Folio origin final)
    (useElement : OwnedPageElement owner → Result) : Result :=
  useElement (ofOrigin owner pages)

theorem ofOrigin_retains (owner : Scope) (pages : Folio origin final) :
    (ofOrigin owner pages).domain = .ofFolio owner pages ∧
      (ofOrigin owner pages).source =
        scopeElement owner (FolioData.ValidElement.originElement pages.data).val := ⟨rfl, rfl⟩

-- ALIGN: PE-OWNED-NORMALIZATION.
def normalize (element : OwnedPageElement owner) : OwnedPageElement owner where
  domain := element.domain
  source := element.source.normalize element.domain.finalPage element.domain.traceLimit
  owns := by
    obtain ⟨occurrence, same⟩ := element.owns
    refine ⟨occurrence.normalize, ?_⟩
    rw [← same]
    rfl

theorem normalize_retains (element : OwnedPageElement owner) :
    element.normalize.domain = element.domain ∧
      element.normalize.source =
        element.source.normalize element.domain.finalPage element.domain.traceLimit := ⟨rfl, rfl⟩

theorem normalize_cell (element : OwnedPageElement owner) :
    element.normalize.source.cell = element.source.cell := rfl

-- ALIGN: PE-OWNED-SINGLETON-NORMALIZATION.
theorem normalize_singleton (element : OwnedPageElement owner)
    (onePage : element.domain.finalPage = 0) :
    element.normalize.source = element.domain.originElement := by
  obtain ⟨occurrence, same⟩ := element.owns
  have depth : element.domain.folio.data.depth = 1 := by
    have positive := element.domain.folio.data.depth_positive
    dsimp only [PageElementDomain.finalPage] at onePage
    omega
  have unique := congrArg
    (fun result : element.domain.folio.data.ValidElement => scopeElement owner result.val)
    (FolioData.ValidElement.normalize_eq_origin_of_depth_one
      element.domain.folio.data depth occurrence)
  change element.source.normalize element.domain.finalPage element.domain.traceLimit = _
  rw [← same]
  exact unique

end OwnedPageElement
end Datra.Executable
