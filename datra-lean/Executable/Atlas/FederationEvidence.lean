import Executable.Atlas.Federation
import Executable.Atlas.Presentation
import Executable.Atlas.ConfederationResult
import Executable.Folio.Lookup
import Executable.Chain.OrderType

namespace Datra.Executable.AtlasConfederation

open CategoryTheory Datra.Semantics

/-- Check the actual padded pages of the selected owners. A cell certificate
has to recover both occurrences at one ordinal. The carriers are the
accepted cell data, so emptiness excludes a singleton insertion. -/
def Separation.Checked (X Y : Atlas) : Separation → Prop
  | .differentPageOrderTypes page =>
    X.pages.folioPageOrderType page ≠ Y.pages.folioPageOrderType page
  | .separatedCorrespondingPageElements page position =>
    X.pages.folioPageOrderType page = Y.pages.folioPageOrderType page ∧
      ∃ (x : X.Element) (y : Y.Element),
        X.pages.elementAt page position = some x ∧
        Y.pages.elementAt page position = some y ∧
        (IsEmpty (X.cellData x.val.cell) ∨ IsEmpty (Y.cellData y.val.cell))

theorem page_order (X : Atlas) (page : Nat) :
    pageOrdinal X.toSemantics page = (X.pages.folioPageOrderType page).toSemantics := by
  rw [X.pages.folioPageOrderType_eq X.pagination.folio.valid]
  exact (X.pages.pageAt page).chain.orderType_exact

private theorem same_order (X Y : Atlas) (page : Nat) :
    X.pages.folioPageOrderType page = Y.pages.folioPageOrderType page ↔
      pageOrdinal X.toSemantics page = pageOrdinal Y.toSemantics page := by
  rw [page_order, page_order, Ordinal.toSemantics_injective.eq_iff]

def selectedCell (X : Atlas) (page : Nat) (i : AtlasPageIndex X.toSemantics page) : X.Element :=
  FolioData.ValidElement.ofOccurrence ⟨page, i⟩

/-- The semantic ordinal is the exact position passed to the native lookup. -/
theorem lookup_iff (X : Atlas) (page : Nat) (p : Ordinal) (i : AtlasPageIndex X.toSemantics page) :
    X.pages.elementAt page p = some (selectedCell X page i) ↔
      p.toSemantics = _root_.Ordinal.typein (fun i j : AtlasPageIndex X.toSemantics page => i < j) i := by
  have atIndex : (selectedCell X page i).val.position.toSemantics =
      _root_.Ordinal.typein (fun i j : AtlasPageIndex X.toSemantics page => i < j) i :=
    (X.pages.pageAt page).chain.position_exact i
  rw [← atIndex, Ordinal.toSemantics_injective.eq_iff]
  constructor
  · exact fun found => (X.pages.elementAt_page_position _ _ _ found).2.symm
  · intro same
    rw [same]
    exact X.pages.elementAt_roundtrip (selectedCell X page i)

private theorem lookup_cell (X : Atlas) (page : Nat) (p : Ordinal) (x : X.Element)
    (found : X.pages.elementAt page p = some x) :
    ∃ i, x = selectedCell X page i := by
  obtain ⟨index, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨index.object, rfl⟩

/-- The tall semantic cell uses the same normalized lookup. This equality
of dominions also retains the ranking of every inhabitant. -/
theorem selected_data (X : Atlas) (page : Nat) (i : AtlasPageIndex X.toSemantics page) :
    pageElementData X.toSemantics page i =
      (⟨(X.dataAt (selectedCell X page i)).toSemantics⟩ : DomIns) := by
  let x := selectedCell X page i
  let equiv := FolioData.ValidElement.elementsEquivalence X.pages
  have atIndex : equiv.functor.obj x = indexedPageElement X.toSemantics page i := by
    change (FolioData.Occurrence.toSemantics X.pages).obj
      (FolioData.ValidElement.ofOccurrence ⟨page, i⟩).occurrence = _
    rw [FolioData.ValidElement.occurrence_ofOccurrence]
    rfl
  change X.data.toFunctor.obj (equiv.inverse.obj (X.pages.toSemantics.includeElements.obj
    (X.pages.toSemantics.collapseElements.obj (indexedPageElement X.toSemantics page i)))) = _
  rw [← atIndex, ← FolioData.ValidElement.normalize_toSemantics, FolioData.ValidElement.inverse_functor_obj]
  change (⟨(X.data.action.dataAt x.normalize.normalize).toSemantics⟩ : DomIns) = _
  rw [FolioData.ValidElement.normalize_idempotent]
  rfl

private theorem separation_at (X Y : Atlas) (page : Nat)
    (i : AtlasPageIndex X.toSemantics page) (j : AtlasPageIndex Y.toSemantics page) :
    NoCommonElement (pageElementData X.toSemantics page i) (pageElementData Y.toSemantics page j) ↔
      IsEmpty (X.cellData (selectedCell X page i).val.cell) ∨
      IsEmpty (Y.cellData (selectedCell Y page j).val.cell) := by
  rw [noCommonElement_iff, selected_data, selected_data]
  rfl

/-- The Haskell exclusion callback may quantify over raw data accepted by
the original allocations. Neither carrier has to be enumerated. -/
theorem exclude_accepted_iff {S T : Type} (X : AtlasAllocation S) (Y : AtlasAllocation T)
    (x : X.toAtlas.Element) (y : Y.toAtlas.Element) :
    (IsEmpty (X.toAtlas.cellData x.val.cell) ∨ IsEmpty (Y.toAtlas.cellData y.val.cell)) ↔
      ∀ u v, X.acceptsDatum x.val u = true → Y.acceptsDatum y.val v = true → False := by
  constructor
  · intro empty u v acceptedU acceptedV
    cases empty with
    | inl absent => exact absent.false ((X.acceptedCarrierEquiv x).symm ⟨u, acceptedU⟩)
    | inr absent => exact absent.false ((Y.acceptedCarrierEquiv y).symm ⟨v, acceptedV⟩)
  · intro exclude
    by_cases inhabited : Nonempty (X.toAtlas.cellData x.val.cell)
    · obtain ⟨u⟩ := inhabited
      have left := X.acceptedCarrierEquiv x u
      exact Or.inr ⟨fun v => exclude left.val (Y.acceptedCarrierEquiv y v).val
        left.property (Y.acceptedCarrierEquiv y v).property⟩
    · exact Or.inl (not_nonempty_iff.mp inhabited)

/-- An equal-order claim requires both hits at the claimed position, even
if a different cell on this page would also separate the two owners. -/
-- ALIGN: ATLAS-FEDERATION-CORRESPONDENCE.
theorem Separation.checked_iff (X Y : Atlas) (result : Separation) :
    result.Checked X Y ↔ result.Valid X.toSemantics Y.toSemantics := by
  cases result with
  | differentPageOrderTypes page => exact not_congr (same_order X Y page)
  | separatedCorrespondingPageElements page position =>
    constructor
    · rintro ⟨agreement, x, y, left, right, empty⟩
      obtain ⟨i, rfl⟩ := lookup_cell X page position x left
      obtain ⟨j, rfl⟩ := lookup_cell Y page position y right
      have order := (same_order X Y page).mp agreement
      unfold pageOrdinal at order
      obtain ⟨iso⟩ := _root_.Ordinal.type_eq.mp order
      let e := OrderIso.ofRelIsoLT iso
      have first := (lookup_iff X page position i).mp left
      have second := (lookup_iff Y page position j).mp right
      have hit : e i = j := _root_.Ordinal.typein_injective (· < ·)
        ((_root_.Ordinal.typein_apply iso.toInitialSeg i).trans (first.symm.trans second))
      exact ⟨e, i, first, by rw [hit]; exact (separation_at X Y page i j).mpr empty⟩
    · rintro ⟨e, i, first, empty⟩
      exact ⟨(same_order X Y page).mpr e.toRelIsoLT.ordinal_type_eq,
        selectedCell X page i, selectedCell Y page (e i),
        (lookup_iff X page position i).mpr first,
        (lookup_iff Y page position (e i)).mpr
          (first.trans (_root_.Ordinal.typein_apply e.toRelIsoLT.toInitialSeg i).symm),
        (separation_at X Y page i (e i)).mp empty⟩

/-- Two distinct tags may select the same Atlas. Such a pair is separable
exactly when a genuine occurrence carries no accepted data. -/
theorem self_separation_iff (X : Atlas) :
    (∃ result : Separation, result.Checked X X) ↔
      ∃ x : X.Element, IsEmpty (X.cellData x.val.cell) := by
  constructor
  · rintro ⟨result, checked⟩
    cases result with
    | differentPageOrderTypes page => exact False.elim (checked rfl)
    | separatedCorrespondingPageElements page position =>
      obtain ⟨_, x, y, left, right, empty⟩ := checked
      have same := Option.some.inj (left.symm.trans right)
      subst y
      exact ⟨x, empty.elim id id⟩
  · rintro ⟨x, empty⟩
    exact ⟨.separatedCorrespondingPageElements x.val.page x.val.position, rfl, x, x,
      X.pages.elementAt_roundtrip x, X.pages.elementAt_roundtrip x, Or.inl empty⟩

variable {I : Type}

/-- The certificate is indexed by the stored family and the two arguments
of the caller's callback. An equal-rank request never needs the callback. -/
structure Federation (f : Family I) where
  hint : I → I → Separation
  checked : ∀ i j, f.indices.rank i ≠ f.indices.rank j →
    (hint i j).Checked (f.component i).owner (f.component j).owner

namespace Federation
variable {f : Family I}

-- ALIGN: ATLAS-FEDERATION-OBSERVED.
theorem observed (a : Federation f) (i j : I) (result : Separation) :
    separationAt f a.hint i j = some result ↔
      f.indices.rank i ≠ f.indices.rank j ∧ result = a.hint i j ∧
      result.Checked (f.component i).owner (f.component j).owner := by
  constructor
  · unfold separationAt
    split
    · simp
    · rename_i distinct
      intro found
      cases Option.some.inj found
      exact ⟨distinct, rfl, a.checked i j distinct⟩
  · rintro ⟨distinct, rfl, _⟩
    exact if_neg distinct

-- ALIGN: ATLAS-FEDERATION-CONSTRUCTION.
theorem certifies (a : Federation f) : Certifies f a.hint :=
  fun i j result found =>
    (Separation.checked_iff _ _ _).mp (((a.observed i j result).mp found).2.2)

-- ALIGN: ATLAS-FEDERATION-INTERPRETATION.
noncomputable def interpret (a : Federation f) : Datra.Semantics.AtlasFederation :=
  ⟨f.interpret, Certifies.interpret f a.hint a.certifies⟩

def underlying (_ : Federation f) : Family I := f

-- ALIGN: ATLAS-FEDERATION-UNDERLYING.
theorem forget (a : Federation f) : a.underlying.interpret = a.interpret.val := rfl

/-- Both Haskell continuations open the result of the original presentation. -/
def withResult (a : Federation f) {B : Type*} (use : Atlas → B) : B :=
  a.underlying.forgetTags use

-- ALIGN: ATLAS-FEDERATION-RESULT.
theorem withResult_owner (a : Federation f) {B : Type*} (use : Atlas → B) :
    a.withResult use = use f.tree.result := f.tree.withResult_eq use

-- ALIGN: ATLAS-FEDERATION-FORGET.
noncomputable def forgetTagsIso (a : Federation f) :
    a.withResult Atlas.toSemantics ≅ a.interpret.val.forgetTags := f.forgetTagsIso

end Federation
end Datra.Executable.AtlasConfederation
