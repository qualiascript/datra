import Executable.Atlas.Map
import Executable.Atlas.PublicMorphism
import Executable.PageElements.Structure
import Executable.Atlas.IncludedPagination

namespace Datra.Executable.AtlasMap
open CategoryTheory
variable {X Y : Atlas}

/-- Every arrow lifts, and lifting a projected arrow recovers its full
syntax. The endpoints' coverage proofs impose no extra arrow condition. -/
def homEquiv : Hom X Y ≃ Atlas.Hom X Y where
  toFun := inclusionFunctor.hom
  invFun := Hom.mk
  left_inv _ := rfl
  right_inv _ := rfl

namespace Hom

-- ALIGN: ATLAS-MAP-HOM-MATERIALIZATION.
theorem materialize_included (owner : AtlasMap X) (f : Hom X Y) :
    let witness := atlasWitness (inclusionFunctor.object owner).val
    let included := inclusionFunctor.hom f
    f.materialize = included.materialize ∧
      Atlas.Hom.SymbolicOwned witness included ∧
      f.materialize.sourceOwner = Atlas.Hom.sourceOwner witness included ∧
      f.materialize.targetOwner = Atlas.Hom.targetOwner witness included :=
  ⟨rfl, Atlas.Hom.indexed_owned f.hom,
    Atlas.Hom.materialize_owners f.hom (atlasWitness X) rfl⟩

open Atlas.RawObject

/-- Retain the actual raw callbacks. Agreement on owning cells does
not determine how they act on the rest of the page spine. -/
structure Presentation (f : Hom X Y) where
  raw : Atlas.RawObject.Arrow X Y
  stored : Atlas.RawObject.hom raw = inclusionFunctor.hom f
  law : PreservesArrows raw.materialize

variable {f : Hom X Y}

/-- The restricted raw pagination and the included Hom induce the
same functor on the owning carrier. -/
-- ALIGN: ATLAS-MAP-HOM-PAGINATION.
theorem pagination_included (p : Presentation f) :
    (pagination p.raw.materialize p.law).toFunctor = f.materialize.action.pageFunctor := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
  change (erase p.raw.materialize).mapObject x = _
  rw [erase_materialize, p.stored]
  exact (f.materialize.action_object x).symm

-- ALIGN: ATLAS-MAP-HOM-ELEMENT.
theorem raw_object (p : Presentation f) :
    let pages := spine p.raw.materialize p.law
    pages.obj = symbolic p.raw ∧ ∀ x : X.Element, pages.obj x.val = (f.mapObject x).val := by
  refine ⟨materialize_symbolic p.raw, ?_⟩
  intro x
  change object p.raw.materialize x.val = _
  rw [object_owning, erase_materialize, p.stored]
  rfl

/-- The hidden endpoints are the original occurrences' images, including
padding and cell payloads. -/
-- ALIGN: ATLAS-MAP-HOM-PAGE-ARROW.
theorem raw_arrow (p : Presentation f) {x y : PageElement X.pages} (edge : PageElement.Arrow x y) :
    let result := PageElement.packArrow ((spine p.raw.materialize p.law).map edge)
    result.left = symbolic p.raw x ∧ result.right = symbolic p.raw y ∧
      result.hom = mapArrow p.raw.materialize p.law edge :=
  ⟨congrFun (raw_object p).1 x, congrFun (raw_object p).1 y, rfl⟩

def Presentation.comp {Z : Atlas} {g : Hom Y Z} (second : Presentation g) (first : Presentation f) :
    Presentation (Hom.comp g f) where
  raw := AtlasHom.composeAtlasHoms second.raw first.raw
  stored := by
    rw [hom_compose, second.stored, first.stored]
    rfl
  law := preserves_compose second.raw first.raw second.law first.law

theorem pagination_comp {Z : Atlas} {g : Hom Y Z} (second : Presentation g) (first : Presentation f) :
    let p := second.comp first
    spine p.raw.materialize p.law =
      spine first.raw.materialize first.law ⋙ spine second.raw.materialize second.law :=
  spine_compose second.raw first.raw second.law first.law

/-- The image is the same dependent record, including the chosen inverse. -/
-- ALIGN: ATLAS-MAP-HOM-IMAGE-PROJECTION.
theorem acceptedImage_included {S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}
    (f : Hom X.toAtlas Y.toAtlas) (x : X.toAtlas.Element) :
    f.acceptedImage x = (inclusionFunctor.hom f).acceptedImage x := rfl

end Hom
end Datra.Executable.AtlasMap
