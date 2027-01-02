import Executable.Atlas.Derived
import Executable.Atlas.CellDominion
import Executable.Atlas.OwnedElement
import Executable.Atlas.Order
import Executable.Folio.Lookup
import Executable.PageElements.OwnedLookup
import Executable.Atlas.Presentation

namespace Datra.Executable

namespace AtlasMembershipAction

universe u

variable {Scope : Type u} {owner : Scope} {cellData : PageElementCell → Type}

/-- Unrestricted membership leaves the ambient data type unchanged. -/
def allCarrier (cellData : PageElementCell → Type) (x : PageElement owner) :
    cellData x.cell ≃ (AtlasMembership.all (owner := owner) (cellData := cellData)).Carrier x where
  toFun v := ⟨v, rfl⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl

variable (domain : PageElementDomain owner)
  (dataAt : (x : PageElement owner) → domain.contains x = true → Dominion (cellData x.cell))
  (mapData : {x y : PageElement owner} → domain.contains x = true → domain.contains y = true →
    x.Arrow y → DomanialInsertion (cellData x.cell) (cellData y.cell))

def packageAll : AtlasMembershipAction owner cellData :=
  package domain .all
    (fun x valid => (dataAt x valid).reindex (allCarrier cellData x))
    (fun {x y} vx vy h =>
      (mapData vx vy h).reindex (allCarrier cellData x) (allCarrier cellData y))

/-- Forgetting the trivial certificate recovers both complete callbacks,
including the decoder on unused ranks and the inverse off the image. -/
-- ALIGN: ATLAS-ALL-DATA-ACTION.
theorem packageAll_retains :
    let action := packageAll domain dataAt mapData
    action.domain = domain ∧ action.membership = .all ∧
    (∀ x (valid : domain.contains x = true),
      (action.dataAt x valid).reindex (allCarrier cellData x).symm = dataAt x valid) ∧
    (∀ {x y : PageElement owner} (vx : domain.contains x = true) (vy : domain.contains y = true)
      (h : x.Arrow y), (action.mapData vx vy h).reindex
        (allCarrier cellData x).symm (allCarrier cellData y).symm = mapData vx vy h) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x valid
    simp [packageAll, package, Dominion.reindex, Function.comp_def]
  · intro x y vx vy h
    simp [packageAll, package, DomanialInsertion.reindex, Function.comp_def]

variable {origin final : Page} {pages : FolioData origin final}
  (a : AtlasMembershipAction pages cellData) [a.FolioOwner]

/-- The runtime callback accepts any endpoints in the stored domain.
A successful trace check alone gives no ownership of either payload. -/
def traceMap {x y : PageElement pages}
    (vx : a.domain.contains x = true) (vy : a.domain.contains y = true) (h : x.Arrow y) :
    DomanialInsertion
      (a.membership.Carrier (x.normalize (pages.depth - 1) pages.depth))
      (a.membership.Carrier (y.normalize (pages.depth - 1) pages.depth)) :=
  a.mapData (a.normalize_valid x vx) (a.normalize_valid y vy)
    (PageElement.normalizeArrow _ _ h)

/-- Pointwise obligations before restricting the law callbacks to owned
occurrences. Sharing endpoints in the arrow types supplies the equalities
that the composition, coherence and disjointness callbacks require. -/
structure TraceLaws : Prop where
  identity : ∀ {x} (vx : a.domain.contains x = true) d,
    ((a.traceMap vx vx x.identityArrow).map d).val = d.val
  composition : ∀ {x y z} (vx : a.domain.contains x = true)
    (vy : a.domain.contains y = true) (vz : a.domain.contains z = true)
    (f : x.Arrow y) (g : y.Arrow z) d,
    ((a.traceMap vx vz (PageElement.composeArrows f g)).map d).val =
      ((a.traceMap vy vz g).map ((a.traceMap vx vy f).map d)).val
  coherence : ∀ {x} (vx : a.domain.contains x = true)
    (h : x.Arrow (x.normalize (pages.depth - 1) pages.depth)) d,
    ((a.traceMap vx (a.normalize_valid x vx) h).map d).val = d.val
  disjoint : ∀ {x y z} (vx : a.domain.contains x = true)
    (vy : a.domain.contains y = true) (vz : a.domain.contains z = true),
    y.page = x.page → y.position ≠ x.position → x.page ≤ pages.depth - 1 → z.page = 0 →
    ∀ (f : x.Arrow z) (g : y.Arrow z) d e,
    ((a.traceMap vx vz f).map d).val ≠ ((a.traceMap vy vz g).map e).val

/-- The stored owner supplies the trace certificates for every owned input.
No converse from a matching trace to a particular dependent cell is used. -/
-- ALIGN: ATLAS-TRACE-LAWS.
theorem TraceLaws.owned {a : AtlasMembershipAction pages cellData} [a.FolioOwner]
    (checked : a.TraceLaws) : a.Laws where
  identity x := checked.identity (a.validElement x)
  composition {x y z} f g :=
    checked.composition (a.validElement x) (a.validElement y) (a.validElement z) f g
  coherence x := checked.coherence (a.validElement x) x.toNormalized
  disjoint {x y z} same distinct genuine root :=
    checked.disjoint (a.validElement x) (a.validElement y) (a.validElement z)
      same.symm distinct.symm genuine root

end AtlasMembershipAction

namespace AtlasAllocation
open CategoryTheory
variable {Scope : Type} (a : AtlasAllocation Scope)

/-- The allocation and the cell lookup carry the same membership action,
including the original choice of partial decoder. -/
def rawOwner : RawAtlasOwner :=
  ⟨a.atlasDescription.pagination, a.atlasDescription.cellData, a.atlasDescription.action,
    a.atlasDescription.ownership, a.atlasDescription.laws⟩

def dataAt (x : a.atlasDescription.pagination.Element) : Dominion (a.AcceptedDatum x.val) :=
  (a.rawOwner.cellDominion x).carrier

theorem dataAt_description (x : a.atlasDescription.pagination.Element) :
    letI := a.atlasDescription.ownership
    a.dataAt x = a.atlasDescription.action.dataAtValid x.normalize := rfl

/-- Changing the membership certificate recovers the complete indexed
Dominion at the input occurrence, including unranking off the image. -/
theorem dataAt_indexed (x : a.toAtlas.Element) :
    (⟨x, (a.dataAt x).reindex (a.acceptedCarrierEquiv x).symm⟩ : a.toAtlas.CellDominion) =
      a.toAtlas.cellDominion x :=
  a.rawOwner.cell_toIndexed x

/-- Both endpoints are owned. Changing just their acceptance proofs
recovers the entire indexed insertion, including every inverse result. -/
-- ALIGN: ATLAS-INDEXED-INSERTION.
theorem mapData_indexed {x y : a.toAtlas.Element} (h : x ⟶ y) :
    (a.mapData h).reindex (a.acceptedCarrierEquiv x).symm (a.acceptedCarrierEquiv y).symm =
      a.toAtlas.data.action.normalizedMap h := by
  letI := a.atlasDescription.ownership
  apply DomanialInsertion.ext
  · funext d
    apply Subtype.ext
    exact (a.atlasDescription.action.canonical_map a.atlasDescription.pagination
      a.atlasDescription.laws h d).symm
  · funext d
    apply Option.map_injective Subtype.val_injective
    simp only [DomanialInsertion.reindex, Option.map_map, Function.comp_def,
      Equiv.symm_symm]
    exact (a.atlasDescription.action.canonical_preimage a.atlasDescription.pagination
      a.atlasDescription.laws h d).symm

/-- Normalization uses the identity on data accepted at the canonical cell.
This operation requires no trace lookup. -/
-- ALIGN: ATLAS-NORMALIZE-DATUM.
theorem normalizeDatum_eq (x : PageElement a.atlasDescription.pagination.pages)
    (d : a.AcceptedDatum x) :
    let p := a.atlasDescription
    let coherence := p.action.coherenceInsertion (p.pagination.pages.depth - 1)
      p.pagination.pages.depth x
    coherence.map d = d ∧ coherence.preimage d = some d := ⟨rfl, rfl⟩

/-- At an owned occurrence, the normalization arrow stored in the action
has the same inverse as the identity. The target has its own acceptance
proof, because its occurrence has already been normalized once. -/
-- ALIGN: ATLAS-COHERENCE-PREIMAGE.
theorem coherence_preimage (x : a.atlasDescription.pagination.Element)
    (d : a.AcceptedDatum x.val) :
    let transport := a.mapData x.toNormalized
    (transport.map d).val = d.val ∧
      ∀ t : a.AcceptedDatum x.normalize.val, t.val = d.val → transport.preimage t = some d := by
  letI := a.atlasDescription.ownership
  have forward : ((a.mapData x.toNormalized).map d).val = d.val :=
    a.atlasDescription.laws.coherence x d
  refine ⟨forward, fun t h => ?_⟩
  have same : t = (a.mapData x.toNormalized).map d := Subtype.ext (h.trans forward.symm)
  rw [same]
  exact (a.mapData x.toNormalized).leftInverse d

end AtlasAllocation

namespace AtlasPresentation

/-- The continuation can inspect the stored presentation before any
change of carrier. Its result type is independent of the allocated scope. -/
def withStored {R : Sort*} (p : AtlasPresentation)
    (use : ∀ {Scope : Type}, AtlasAllocation Scope → R) : R :=
  use (p.allocateStored (Owner := Unit))

theorem withStored_description (p : AtlasPresentation) :
    p.withStored (fun a => a.atlasDescription) = p := rfl

theorem withStored_interpret {R : Type} (p : AtlasPresentation) (use : Atlas → R) :
    p.withStored (fun a => use a.toAtlas) = p.withAllocated use := rfl

theorem withStored_ofAction {R : Type} (pagination : Pagination)
    {cellData : PageElementCell → Type}
    (action : AtlasMembershipAction pagination.pages cellData) [action.FolioOwner]
    (laws : action.Laws) (use : Atlas → R) :
    (ofAction pagination action laws).withStored (fun a => use a.toAtlas) =
      use (action.toCanonicalAtlas pagination laws) := rfl

/-- An observation of the freshly scoped Atlas receives the input
pagination, dependent family and action with their original indices. -/
-- ALIGN: ATLAS-ALLOCATED-ACTION.
theorem withStored_action {R : Sort*} (pagination : Pagination)
    {cellData : PageElementCell → Type}
    (action : AtlasMembershipAction pagination.pages cellData) [action.FolioOwner]
    (laws : action.TraceLaws)
    (use : ∀ (p : Pagination) (d : PageElementCell → Type), AtlasMembershipAction p.pages d → R) :
    (ofAction pagination action laws.owned).withStored (fun a =>
      use a.atlasDescription.pagination a.atlasDescription.cellData a.atlasDescription.action) =
      use pagination cellData action := rfl

end AtlasPresentation
namespace Atlas

/-- The selected prefix has its own carrier. Reopening it recovers the
original page, position, trace and native chain value. -/
def pageCell (owner : Atlas) (index : Σ current, PageElementIndexData owner.pagination.origin current) :
    PageElement owner.pages :=
  index.2.toRaw owner.pages

def originCell (owner : Atlas) : PageElement owner.pages :=
  (FolioData.ValidElement.originElement owner.pages).val

variable (owner : Atlas)

/-- Reopen the selected page before projecting its order type. -/
-- ALIGN: ATLAS-PAGE-CHAIN.
theorem withPageChain_eq {R : Sort*} (n : Nat) (use : Page → R) :
    owner.pages.withPageAt owner.pagination.folio.valid n use = use (owner.pages.pageAt n) ∧
      (owner.pages.pageAt n).chain.orderType = owner.pages.folioPageOrderType n :=
  ⟨owner.pages.withPageAt_eq owner.pagination.folio.valid n use,
    (owner.pages.folioPageOrderType_eq owner.pagination.folio.valid n).symm⟩

def elementLT (x y : PageElement owner.pages) : Bool :=
  PageElement.elementLT (owner.normalizeElement x) (owner.normalizeElement y)

-- ALIGN: ATLAS-ORDER-NORMALIZATION.
theorem elementLT_valid (x y : owner.Element) :
    owner.elementLT x.val y.val = true ↔ Datra.Semantics.elementLT owner.toSemantics
      (owner.transposalElement x).toSemantics (owner.transposalElement y).toSemantics :=
  TransposalElement.lt_interpretation (owner.transposalElement x) (owner.transposalElement y)

/-- Include failed lookups. On success the index projection is the complete
dependent record selected by the retained Atlas. -/
-- ALIGN: ATLAS-PAGE-CELL-LOOKUP.
theorem pageCell_lookup (page : Nat) (position : Ordinal) :
    (owner.pages.indexInFolio owner.pagination.folio.valid page position).map owner.pageCell =
      (owner.pages.elementAt page position).map Subtype.val :=
  owner.pages.indexInFolio_elementAt owner.pagination.folio.valid page position

-- ALIGN: ATLAS-CELL-AT-PAYLOAD.
theorem withCellAt_lookup (page : Nat) (position : Ordinal) :
    owner.withCellAt page position (fun x _ => x) =
      (owner.pages.indexInFolio owner.pagination.folio.valid page position).map owner.pageCell :=
  (owner.pageCell_lookup page position).symm

-- ALIGN: ATLAS-CELL-TRACE-PAYLOAD.
theorem withCellTrace_lookup (page : Nat) (trace : owner.pages.TraceCarrier page) :
    owner.withCellTrace page trace (fun x _ _ _ => x.val) =
      (owner.pages.indexInFolio owner.pagination.folio.valid page (FolioData.traceHead trace.val)).map
        owner.pageCell := by
  rw [owner.pageCell_lookup]
  exact owner.withCellTrace_forget page trace Subtype.val

-- ALIGN: ATLAS-PAGE-CELL-PAYLOAD.
theorem pageCell_payload (page : Nat) (position : Ordinal)
    (index : Σ current, PageElementIndexData owner.pagination.origin current)
    (found : owner.pages.indexInFolio owner.pagination.folio.valid page position = some index) :
    owner.pages.cellAt page position = some (owner.pageCell index).cell := by
  rw [← owner.pages.indexInFolio_cell owner.pagination.folio.valid, found]
  rfl

/-- The callback and immediate projection keep exactly the same occurrence. -/
-- ALIGN: ATLAS-PAGE-CELL-OWNED.
theorem pageCell_owned (page : Nat) (position : Ordinal)
    (index : Σ current, PageElementIndexData owner.pagination.origin current)
    (found : owner.pages.indexInFolio owner.pagination.folio.valid page position = some index) :
    owner.pageCell index = owner.ownedElement
      (OwnedPageElement.ofIndex owner.pages owner.pagination.folio page position index found) rfl := rfl

variable (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio)

/-- Re-indexing the exact occurrence opened at this Atlas recovers its
dependent payload, even when the requested page is padded. -/
theorem ownedElement_lookup :
    (X.pages.indexInFolio X.pagination.folio.valid source.source.page source.source.position).map
      X.pageCell = some (X.ownedElement source belongs) :=
  OwnedPageElement.lookup_roundtrip X.pagination.folio source belongs

/-- A candidate's page and position let us use it as a lookup key. They
identify the returned value with the candidate exactly when the complete
occurrences agree. This also applies to a candidate with the same trace. -/
theorem ownedElement_lookup_iff (candidate : PageElement X.pages)
    (page : candidate.page = source.source.page) (position : candidate.position = source.source.position) :
    (X.pages.indexInFolio X.pagination.folio.valid candidate.page candidate.position).map
      X.pageCell = some candidate ↔
      candidate = X.ownedElement source belongs := by
  rw [page, position, X.ownedElement_lookup source belongs, Option.some.injEq, eq_comm]

include belongs in
theorem normalizeOwnedElement_lookup :
    let result := X.normalizeElement source.source
    (X.pages.indexInFolio X.pagination.folio.valid result.page result.position).map
      X.pageCell = some result := by
  obtain ⟨sameDomain, sameResult⟩ := X.normalizeOwnedElement_retains source belongs
  dsimp only
  rw [← sameResult]
  exact OwnedPageElement.lookup_roundtrip X.pagination.folio _
    (sameDomain.trans belongs)

theorem ownedOrigin_lookup :
    let origin := X.originCell
    (X.pages.indexInFolio X.pagination.folio.valid origin.page origin.position).map
      X.pageCell = some origin :=
  OwnedPageElement.lookup_roundtrip X.pagination.folio
    (.ofOrigin X.pages X.pagination.folio) rfl

-- ALIGN: ATLAS-ORIGIN-CELL-PAYLOAD.
theorem originCell_payload :
    owner.pages.cellAt owner.originCell.page owner.originCell.position = some owner.originCell.cell := by
  have selected := owner.ownedOrigin_lookup
  change (owner.pages.indexInFolio owner.pagination.folio.valid
    owner.originCell.page owner.originCell.position).map owner.pageCell = some owner.originCell at selected
  rw [← owner.pages.indexInFolio_cell owner.pagination.folio.valid]
  simpa only [Option.map_map, Option.map_some, Function.comp_def, pageCell] using
    congrArg (Option.map (fun source : PageElement owner.pages => source.cell)) selected

end Atlas

end Datra.Executable
