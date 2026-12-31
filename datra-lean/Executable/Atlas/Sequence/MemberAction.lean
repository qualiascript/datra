import Executable.Atlas.Sequence.Morphism
import Executable.Atlas.Sequence.Action

namespace Datra.Executable.AtlasSequence
open CategoryTheory

variable {count : Nat}

-- ALIGN: SEQUENCE-OWNER-ACCEPTS.
theorem sequenceAtlasAccepts (positive : 0 < count) (members : Fin count → Atlas) (owner : Type)
    (value : PageElement (pagination positive members).pages) (datum : Datum value.cell) :
    ((rawPresentation positive members).allocateStored (Owner := owner)).acceptsDatum value datum =
      rawContains members (value.normalize ((pagination positive members).pages.depth - 1)
        (pagination positive members).pages.depth) datum := rfl

-- ALIGN: SEQUENCE-OWNER-MAP.
theorem sequenceAtlasMap (positive : 0 < count) (members : Fin count → Atlas) (owner : Type)
    {x y : (pagination positive members).Element} (arrow : x ⟶ y)
    (datum : (rawAction positive members).membership.Carrier x.normalize.val) :
    ((((rawPresentation positive members).allocateStored (Owner := owner)).mapData arrow).map datum).val =
      retag (target := y.val.cell) datum.val := rfl

-- ALIGN: SEQUENCE-MEMBER-ACCEPTED-IMAGE.
theorem memberAccepted (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (owner : Type) (x : (members i).Element) (datum : (members i).cellData x.val.cell) :
    let y := memberElement positive members i x
    ((rawPresentation positive members).allocateStored (Owner := owner)).acceptsDatum y.val
      ((rawMemberComponent i.val (members i) x y.val.cell).map datum) = true := by
  intro y
  exact (cellContains_valid positive members y.normalize _).mpr
    ((memberIndexedComponent positive members i x).map datum).property

-- ALIGN: SEQUENCE-MEMBER-NORMALIZED-SQUARE.
/-- The square also commutes when the two target cells have different
dependent tokens from the source cells selected by the member lookup. -/
theorem memberSquare (positive : 0 < count) (members : Fin count → Atlas) (i : Nat) (owner : Type)
    (X : Atlas) {x y : X.Element} (arrow : x ⟶ y)
    {a b : (pagination positive members).Element} (lifted : a ⟶ b)
    (datum : X.cellData x.val.cell) (image : (rawAction positive members).membership.Carrier a.normalize.val)
    (same : image.val = (rawMemberComponent i X x.normalize a.val.cell).map datum) :
    (rawMemberComponent i X y.normalize b.val.cell).map ((X.data.action.normalizedMap arrow).map datum) =
      ((((rawPresentation positive members).allocateStored (Owner := owner)).mapData lifted).map image).val := by
  rw [sequenceAtlasMap, same]
  change Datum.mk i (X.originImageRank y.normalize ((X.data.action.normalizedMap arrow).map datum)) =
    Datum.mk i (X.originImageRank x.normalize datum)
  rw [Atlas.originImageRank_normalize, Atlas.originImageRank_normalize]
  exact (rawMemberComponent_naturality i X arrow a.val.cell b.val.cell datum).symm

-- ALIGN: SEQUENCE-MEMBER-OWNER-INSERTION.
def memberAtOwner (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (owner : Type) (x : (members i).Element) :
    DomanialInsertion ((members i).cellData x.val.cell)
      (((rawPresentation positive members).allocateStored (Owner := owner)).AcceptedDatum
        (memberElement positive members i x).val) where
  map datum := ⟨(rawMemberComponent i.val (members i) x _).map datum, memberAccepted positive members i owner x datum⟩
  preimage image := (rawMemberComponent i.val (members i) x _).preimage image.val
  leftInverse := (rawMemberComponent i.val (members i) x _).leftInverse

-- ALIGN: SEQUENCE-MEMBER-OWNER-APPLY.
theorem memberAtOwner_apply (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (owner : Type) (x : (members i).Element) :
    let actual := memberAtOwner positive members i owner x
    let raw := rawMemberComponent i.val (members i) x (memberElement positive members i x).val.cell
    (∀ datum, (actual.map datum).val = raw.map datum) ∧
      (∀ image, actual.preimage image = raw.preimage image.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Expose the accepted component on the allocated Atlas. Both
directions of the insertion use the original indexed member. -/
def allocatedComponent (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (x : (members i).Element) :
    DomanialInsertion ((members i).cellData x.val.cell)
      ((rawAtlas positive members).cellData (memberElement positive members i x).val.cell) :=
  (memberIndexedComponent positive members i x).reindex (Equiv.refl _)
    (rawIndexedEquiv positive members _).symm

theorem allocatedComponent_retains (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (x : (members i).Element) :
    let actual := allocatedComponent positive members i x
    let raw := rawMemberComponent i.val (members i) x (memberElement positive members i x).val.cell
    (∀ datum, (actual.map datum).val = raw.map datum) ∧
      (∀ image, actual.preimage image = raw.preimage image.val) := by
  intro actual raw
  refine ⟨fun _ => rfl, ?_⟩
  intro image
  change (raw.preimage image.val).map id = raw.preimage image.val
  simp only [Option.map_id, id_eq]

-- ALIGN: SEQUENCE-MEMBER-ACTION-NATURALITY.
theorem allocatedNaturality (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    {x y : (members i).Element} (arrow : x ⟶ y) (datum : (members i).cellData x.val.cell) :
    (allocatedComponent positive members i y.normalize).map
        (((members i).data.action.normalizedMap arrow).map datum) =
      ((rawAtlas positive members).data.action.normalizedMap (memberArrow positive members i arrow)).map
        ((allocatedComponent positive members i x.normalize).map datum) := by
  apply (rawIndexedEquiv positive members _).injective
  refine Eq.trans ?_ (rawIndexed_map positive members
    (source := normalizedObject (memberElement positive members i) x)
    (target := normalizedObject (memberElement positive members i) y)
    (memberArrow positive members i arrow) ((allocatedComponent positive members i x.normalize).map datum)).symm
  exact (memberMorphism positive members i).naturality arrow datum

-- ALIGN: SEQUENCE-MEMBER-ALLOCATED-ACTION.
def allocatedMemberAction (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count) :
    PrimitiveAtlasMorphism (members i) (rawAtlas positive members) where
  object := memberElement positive members i
  component := allocatedComponent positive members i
  arrow := memberArrow positive members i
  naturality := allocatedNaturality positive members i

end Datra.Executable.AtlasSequence
