import Executable.Atlas.Merge.Naturality

namespace Datra.Executable.AtlasMerge
open CategoryTheory

variable (X Y : Atlas) {A : Atlas} (f : PrimitiveAtlasMorphism A (atlasMerge X Y))

/-- Reindex only the accepted output of the actual indexed component.
Both callbacks use the original dependent insertion. -/
-- ALIGN: MERGE-ALLOCATED-COMPONENT.
def allocatedComponent (x : A.Element) :
    DomanialInsertion (A.cellData x.val.cell) ((rawAtlas X Y).cellData (f.object x).val.cell) :=
  (f.component x).reindex (Equiv.refl _) (rawIndexedEquiv X Y _).symm

theorem allocatedComponent_retains (x : A.Element) :
    let actual := allocatedComponent X Y f x
    (∀ datum, rawIndexedEquiv X Y _ (actual.map datum) = (f.component x).map datum) ∧
      (∀ image, actual.preimage image = (f.component x).preimage (rawIndexedEquiv X Y _ image)) := by
  intro actual
  refine ⟨fun _ => rfl, ?_⟩
  intro image
  change ((f.component x).preimage (rawIndexedEquiv X Y _ image)).map id = _
  simp only [Option.map_id, id_eq]

-- ALIGN: MERGE-ALLOCATED-NATURALITY.
theorem allocatedNaturality {x y : A.Element} (arrow : x ⟶ y) (datum : A.cellData x.val.cell) :
    (allocatedComponent X Y f y.normalize).map ((A.data.action.normalizedMap arrow).map datum) =
      ((rawAtlas X Y).data.action.normalizedMap (f.arrow arrow)).map
        ((allocatedComponent X Y f x.normalize).map datum) := by
  apply (rawIndexedEquiv X Y _).injective
  refine Eq.trans ?_ (rawIndexed_map X Y
    (source := normalizedObject f.object x) (target := normalizedObject f.object y)
    (f.arrow arrow) ((allocatedComponent X Y f x.normalize).map datum)).symm
  exact f.naturality arrow datum

-- ALIGN: MERGE-ALLOCATED-INCLUSION.
def allocatedInclusion : PrimitiveAtlasMorphism A (rawAtlas X Y) where
  object := f.object
  component := allocatedComponent X Y f
  arrow := f.arrow
  naturality := allocatedNaturality X Y f

-- ALIGN: MERGE-LEFT-ALLOCATED-ACTION.
def leftMergeAction : PrimitiveAtlasMorphism X (rawAtlas X Y) :=
  allocatedInclusion X Y (leftMorphism X Y)

-- ALIGN: MERGE-RIGHT-ALLOCATED-ACTION.
def rightMergeAction : PrimitiveAtlasMorphism Y (rawAtlas X Y) :=
  allocatedInclusion X Y (rightMorphism X Y)

end Datra.Executable.AtlasMerge
