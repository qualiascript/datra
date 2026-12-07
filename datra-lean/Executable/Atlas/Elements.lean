import Executable.Atlas.Witness
import Executable.PageElementLookup

namespace Datra.Executable.Atlas
open CategoryTheory

-- ALIGN: ATLAS-RAW-OBJECT-NORMALIZATION.
def normalizeElement (owner : Atlas) (source : PageElement owner.pages) : PageElement owner.pages :=
  source.normalize (owner.pages.depth - 1) owner.pages.depth

-- ALIGN: ATLAS-RAW-OBJECT-NORMALIZATION-RETAINS.
theorem normalizeElement_retains (owner : Atlas) (source : PageElement owner.pages) :
    normalizeElement owner source = source.normalize (owner.pages.depth - 1) owner.pages.depth := rfl

/-- The hidden transposal-element constructor retains only genuine cells.
Its normalization invariant is established by the public constructor. -/
def TransposalElement (X : Atlas) := {x : X.Element // x.normalize = x}

def transposalElement (X : Atlas) (x : X.Element) : X.TransposalElement :=
  ⟨x.normalize, x.normalize_idempotent⟩

def withTransposalElement {X : Atlas} {Result : Sort*} (x : X.TransposalElement)
    (useElement : X.Element → Result) : Result := useElement x.val

/-- The executable existential stores a raw occurrence. Its scalar owner test
is explicit; identifying its payload with an owning cell is separate evidence. -/
structure TransposalElementData (X : Atlas) where
  source : PageElement X.pages

namespace TransposalElementData

-- ALIGN: ATLAS-TRANSPOSAL-ELEMENT-EXTENSIONALITY.
theorem source_injective {X : Atlas} (first second : TransposalElementData X)
    (same : first.source = second.source) : first = second := by
  cases first
  cases second
  cases same
  rfl


def valid (X : Atlas) (element : TransposalElementData X) : Prop :=
  X.pages.traceValid element.source = true ∧
    element.source.normalize (X.pages.depth - 1) X.pages.depth = element.source

/-- Genuine carrier-index equality changes neither the stored occurrence nor
the domain tested against its owning witness. -/
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-ELEMENT.
def indexed {X : Atlas} (source : TransposalElementData X) : TransposalElementData X := source

theorem indexed_retains {X : Atlas} (source : TransposalElementData X) :
    indexed source = source ∧ (valid X (indexed source) ↔ valid X source) := ⟨rfl, Iff.rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-UNINDEXED-ELEMENT.
def unindexed {X : Atlas} (source : TransposalElementData X) : TransposalElementData X := source

theorem unindexed_retains {X : Atlas} (source : TransposalElementData X) :
    unindexed source = source ∧ unindexed (indexed source) = source ∧
      indexed (unindexed source) = source := ⟨rfl, rfl, rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-UNINDEXED-OWNING-ELEMENT.
theorem unindexed_valid {X : Atlas} (source : TransposalElementData X) :
    unindexed source = source ∧ (valid X (unindexed source) ↔ valid X source) :=
  ⟨rfl, Iff.rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-WITNESS.
def indexedElementWitness (witness : AtlasWitness) : AtlasWitness := witness

theorem indexedElementWitness_retains (witness : AtlasWitness) :
    indexedElementWitness witness = witness ∧
      atlasWitnessOwner (indexedElementWitness witness) = atlasWitnessOwner witness := ⟨rfl, rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-NORMALIZED-SOURCE.
theorem normalized_source {X : Atlas} (source : TransposalElementData X) (accepted : valid X source) :
    normalizeElement X source.source = source.source := accepted.2

-- ALIGN: ATLAS-TRANSPOSAL-WITNESSED-SOURCE.
theorem witnessedSource_agrees (witness : AtlasWitness) (owner : Atlas)
    (ownerMatches : atlasOwner owner = atlasWitnessOwner witness)
    (element : TransposalElementData witness.owner) :
    let sameOwner : witness.owner = owner := (congrArg AtlasOwner.value ownerMatches).symm
    valid witness.owner element ↔ valid owner (sameOwner ▸ element) := by
  dsimp only
  generalize_proofs sameOwner
  cases sameOwner
  rfl

-- ALIGN: ATLAS-TRANSPOSAL-WITNESS-DOMAIN.
theorem witnessedDomain_agrees (witness : AtlasWitness) (owner : Atlas)
    (ownerMatches : atlasOwner owner = atlasWitnessOwner witness) :
    let sameOwner : witness.owner = owner := (congrArg AtlasOwner.value ownerMatches).symm
    valid witness.owner = fun element => valid owner (sameOwner ▸ element) := by
  dsimp only
  funext element
  exact propext (witnessedSource_agrees witness owner ownerMatches element)

-- ALIGN: ATLAS-TRANSPOSAL-OWNER-DOMAIN-AGREEMENT.
theorem owners_agree (first second : Atlas)
    (owners : atlasOwner first = atlasOwner second)
    (element : TransposalElementData first) :
    let sameOwner : first = second := congrArg AtlasOwner.value owners
    valid first element ↔ valid second (sameOwner ▸ element) := by
  dsimp only
  generalize_proofs sameOwner
  cases sameOwner
  rfl

def ofSource (X : Atlas) (source : PageElement X.pages) : TransposalElementData X :=
  ⟨normalizeElement X source⟩

def fromWitness (witness : AtlasWitness) (source : PageElement witness.owner.pages) :
    TransposalElementData witness.owner := ofSource witness.owner source

-- ALIGN: ATLAS-TRANSPOSAL-WITNESSED-ELEMENT.
theorem fromWitness_retains (witness : AtlasWitness) (source : PageElement witness.owner.pages) :
    (fromWitness witness source).source = witness.normalizeElement source ∧
      (witness.elementValid source = true → valid witness.owner (fromWitness witness source)) :=
  ⟨rfl, fun accepted => witness.normalizeElement_valid source accepted⟩

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-ELEMENT.
theorem at_valid (X : Atlas) (source : PageElement X.pages)
    (accepted : X.pages.traceValid source = true) :
    valid X (ofSource X source) ∧
      (ofSource X source).source = source.normalize (X.pages.depth - 1) X.pages.depth :=
  ⟨⟨X.pages.traceValid_normalize X.pagination.folio.valid source accepted,
      PageElement.normalize_idempotent _ _ source⟩, rfl⟩

/-- Relabel the raw occurrence and normalize it against the destination owner.
No test filters inputs outside the owning trace domain. -/
-- ALIGN: ATLAS-TRANSPOSAL-RELABEL.
def relabel {X Y : Atlas} (pagination : X.pagination = Y.pagination)
    (source : TransposalElementData X) : TransposalElementData Y :=
  ofSource Y (cast (congrArg (fun p : Pagination => PageElement p.pages) pagination) source.source)

theorem relabel_source {X Y : Atlas} (pagination : X.pagination = Y.pagination)
    (source : TransposalElementData X) :
    (relabel pagination source).source = normalizeElement Y (cast (congrArg (fun p : Pagination => PageElement p.pages) pagination) source.source) := rfl

theorem relabel_valid {X Y : Atlas} (pagination : X.pagination = Y.pagination)
    (source : TransposalElementData X) (accepted : valid X source) :
    valid Y (relabel pagination source) ∧
      (relabel pagination source).source = cast (congrArg (fun p : Pagination => PageElement p.pages) pagination) source.source := by
  rcases X with ⟨pages, sourceData, sourceAction⟩
  rcases Y with ⟨_, targetData, targetAction⟩
  cases pagination
  exact ⟨(at_valid _ source.source accepted.1).1, accepted.2⟩

-- ALIGN: ATLAS-TRANSPOSAL-RELABEL-ROUNDTRIP.
theorem relabel_roundTrip {X Y : Atlas} (pagination : X.pagination = Y.pagination)
    (source : TransposalElementData X) (accepted : valid X source) :
    relabel pagination.symm (relabel pagination source) = source := by
  rcases X with ⟨pages, sourceData, sourceAction⟩
  rcases Y with ⟨_, targetData, targetAction⟩
  cases pagination
  apply source_injective
  change (source.source.normalize (pages.pages.depth - 1) pages.pages.depth).normalize
    (pages.pages.depth - 1) pages.pages.depth = source.source
  rw [accepted.2, accepted.2]

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-ELIMINATION.
def withOwned {X : Atlas} {Result : Sort*} (element : TransposalElementData X)
    (accepted : valid X element)
    (useSource : (source : PageElement X.pages) →
      X.pages.traceValid source = true →
      source.normalize (X.pages.depth - 1) X.pages.depth = source →
      source = element.source → Result) : Result :=
  useSource element.source accepted.1 accepted.2 rfl

def ofElement {X : Atlas} (element : X.TransposalElement) : TransposalElementData X :=
  ⟨element.val.val⟩

theorem ofElement_valid {X : Atlas} (element : X.TransposalElement) :
    valid X (ofElement element) :=
  ⟨element.val.traceValid X.pagination.folio.valid, congrArg Subtype.val element.property⟩

theorem at_ofElement (X : Atlas) (source : X.Element) :
    ofSource X source.val = ofElement (transposalElement X source) := rfl

theorem fromWitness_ofElement (X : Atlas) (source : X.Element) :
    fromWitness (atlasWitness X) source.val = ofElement (transposalElement X source) :=
  at_ofElement X source

end TransposalElementData

namespace TransposalElement

def equal {X : Atlas} (x y : X.TransposalElement) : Bool :=
  x.val.val.page == y.val.val.page && x.val.val.position == y.val.val.position

theorem equal_iff {X : Atlas} (x y : X.TransposalElement) : equal x y = true ↔ x = y := by
  constructor
  · intro h
    simp only [equal, Bool.and_eq_true, beq_iff_eq] at h
    exact Subtype.ext (FolioData.ValidElement.eq_of_page_position h.1 h.2)
  · rintro rfl
    simp [equal]

noncomputable def toSemantics {X : Atlas} (x : X.TransposalElement) : X.toSemantics.El :=
  X.pages.toSemantics.collapseElements.obj
    ((FolioData.ValidElement.elementsEquivalence X.pages).functor.obj x.val)

theorem fromFinite_toSemantics {X : Atlas} (x : X.TransposalElement) :
    (FolioData.ValidElement.fromFinite X.pages).obj x.toSemantics = x.val :=
  (FolioData.ValidElement.fromFinite_collapse x.val).trans x.property

noncomputable def fromSemantics (X : Atlas) (x : X.toSemantics.El) : X.TransposalElement :=
  ⟨(FolioData.ValidElement.fromFinite X.pages).obj x,
    FolioData.ValidElement.normalize_fromFinite X.pages x⟩

-- ALIGN: ATLAS-TRANSPOSE-ELEMENT-EQUIVALENCE.
noncomputable def semanticsEquiv (X : Atlas) : X.TransposalElement ≃ X.toSemantics.El where
  toFun := toSemantics
  invFun := fromSemantics X
  left_inv x := Subtype.ext x.fromFinite_toSemantics
  right_inv x := by
    apply FolioData.ValidElement.fromFinite_injective X.pages
    exact (fromSemantics X x).fromFinite_toSemantics

@[simp] theorem toSemantics_fromSemantics (X : Atlas) (x : X.toSemantics.El) :
    (fromSemantics X x).toSemantics = x := (semanticsEquiv X).right_inv x

/-- Move the dependent datum along the checked equality of genuine cells. -/
noncomputable def dataToSemantics {X : Atlas} (x : X.TransposalElement)
    (datum : X.cellData x.val.val.cell) : X.toSemantics.Da.obj x.toSemantics := by
  change X.cellData ((FolioData.ValidElement.fromFinite X.pages).obj x.toSemantics).val.cell
  exact cast (congrArg (fun y : X.Element => X.cellData y.val.cell)
    x.fromFinite_toSemantics.symm) datum

end TransposalElement
end Datra.Executable.Atlas
