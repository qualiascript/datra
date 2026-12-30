import Executable.Atlas.TransposalObjectIndex

namespace Datra.Executable.Atlas.RawObject
open CategoryTheory

variable {X M Y : Atlas}

/-- The stored primitive law applies to all padded arrows. A trace
preservation test alone would not imply this property. -/
def PreservesArrows {X Y : Atlas} : Operation X Y → Prop
  | .primitive p => ∀ {x y : PageElement X.pages}, x.Arrow y →
      let f := object (.primitive p)
      PageElement.precedes (f x) (f y) ∧ PageElement.transported (f x) (f y)
  | .identity => True
  | .composite second first => PreservesArrows first ∧ PreservesArrows second

def mapArrow {X Y : Atlas} (op : Operation X Y) (law : PreservesArrows op)
    {x y : PageElement X.pages} (edge : x.Arrow y) :
    (object op x).Arrow (object op y) :=
  match op, law with
  | .primitive _, proof => ⟨(proof edge).1, (proof edge).2⟩
  | .identity, _ => PageElement.normalizeArrow _ _ edge
  | .composite second first, proof => mapArrow second proof.2 (mapArrow first proof.1 edge)

/-- This is the pagination before restricting the domain to genuine cells. -/
def spine (op : Operation X Y) (law : PreservesArrows op) :
    PageElement X.pages ⥤ PageElement Y.pages where
  obj := object op
  map := mapArrow op law

theorem spine_identity (X : Atlas) :
    spine (.identity : Operation X X) trivial =
      PageElement.normalization (X.pages.depth - 1) X.pages.depth :=
  CategoryTheory.Functor.ext (fun _ => rfl)

theorem spine_composite (second : Operation M Y) (first : Operation X M)
    (right : PreservesArrows second) (left : PreservesArrows first) :
    spine (.composite second first) ⟨left, right⟩ = spine first left ⋙ spine second right :=
  CategoryTheory.Functor.ext (fun _ => rfl)

theorem preserves_compose (second : Arrow M Y) (first : Arrow X M)
    (right : PreservesArrows second.materialize) (left : PreservesArrows first.materialize) :
    PreservesArrows (AtlasHom.composeAtlasHoms second first).materialize := by
  induction first generalizing Y with
  | identity => rw [AtlasHom.composeAtlasHoms_right_identity]; exact right
  | primitive =>
    cases second with
    | identity => exact left
    | primitive | composite => exact ⟨left, right⟩
  | composite middle initial ih _ =>
    cases second with
    | identity => exact left
    | primitive p => exact ⟨left.1, ih (.primitive p) right left.2⟩
    | composite last next => exact ⟨left.1, ih (.composite last next) right left.2⟩

theorem spine_compose (second : Arrow M Y) (first : Arrow X M)
    (right : PreservesArrows second.materialize) (left : PreservesArrows first.materialize) :
    spine (AtlasHom.composeAtlasHoms second first).materialize (preserves_compose second first right left) =
      spine first.materialize left ⋙ spine second.materialize right :=
  CategoryTheory.Functor.ext (compose_object second first)

/-- Restrict the same action at owning occurrences, transporting both ends
of its original arrow along the object equations. -/
def pagination (op : Operation X Y) (law : PreservesArrows op) :
    PaginationMorphism X.pagination Y.pagination where
  mapObject := (erase op).mapObject
  mapArrow {x y} edge := by
    change PageElement.Arrow ((erase op).mapObject x).val ((erase op).mapObject y).val
    rw [← object_owning, ← object_owning]
    exact mapArrow op law edge

theorem pagination_element (op : Operation X Y) (law : PreservesArrows op) (x : X.Element) :
    (spine op law).obj x.val = ((pagination op law).mapObject x).val :=
  object_owning op x

theorem pagination_arrow (op : Operation X Y) (law : PreservesArrows op)
    {x y : X.Element} (edge : x ⟶ y) :
    HEq ((spine op law).map (show x.val ⟶ y.val from edge))
      ((pagination op law).mapArrow edge) := by
  have agree {a b c d : PageElement Y.pages} (ha : a = c) (hb : b = d)
      (first : a.Arrow b) (second : c.Arrow d) : HEq first second := by
    cases ha
    cases hb
    exact heq_of_eq (Subsingleton.elim _ _)
  exact agree (pagination_element op law x) (pagination_element op law y) _ _

/-- All three wrappers project the materialized Hom's pagination. The
semantic comparison is an equality of functors on the owning domain. -/
theorem pagination_interpretation (arrow : Arrow X Y) (law : PreservesArrows arrow.materialize) :
    (pagination arrow.materialize law).toFunctor ⋙
        (FolioData.ValidElement.elementsEquivalence Y.pages).functor =
      (FolioData.ValidElement.elementsEquivalence X.pages).functor ⋙
        (hom arrow).materialize.toSemantics.f.Pa := by
  rw [← erase_materialize]
  exact CategoryTheory.Functor.ext ((erase arrow.materialize).mapObject_interpretation)

/-- The page functor lands at the target of the included Hom's actual
dependent insertion. The ordered and transversal projections use that same
insertion at the same allocation. -/
theorem transposal_target {A B : Type} {P : AtlasAllocation A} {Q : AtlasAllocation B}
    (arrow : Arrow P.toAtlas Q.toAtlas) (law : PreservesArrows arrow.materialize)
    (path : Transposal P.toAtlas Q.toAtlas)
    (retains : hom arrow = path.hom) (input : P.toAtlas.Element) :
    (spine arrow.materialize law).obj input.val =
      (path.acceptedImage (X := P) (Y := Q) input).target.val := by
  rw [pagination_element]
  change ((erase arrow.materialize).mapObject input).val = _
  rw [erase_materialize, retains]
  rfl

end Datra.Executable.Atlas.RawObject

namespace Datra.Executable.Atlas.NativeTransposal

variable {X Y : Atlas} (tree : Syntax X Y)
  (law : RawObject.PreservesArrows (included tree).materialize)

/-- The object action and pagination agree on the normalized scalar domain.
This includes scalar-valid inputs with no owning payload certificate. -/
theorem pagination_map (x : TransposalElementData X) (valid : TransposalElementData.valid X x) :
    (RawObject.spine (included tree).materialize law).obj x.source =
      (OwnedTransposalSyntax.mapObject (actions tree) x).source :=
  (RawObject.map_source (included tree) x).1.symm.trans
    (congrArg TransposalElementData.source (map_agrees tree x valid).symm)

/-- A successful round trip needs the original owning occurrence. -/
theorem pagination_preimage (x : OwnedTransposalElement X) :
    OwnedTransposalSyntax.preimage (actions tree)
      ⟨(RawObject.spine (included tree).materialize law).obj x.raw.source⟩ = some x.raw := by
  rw [pagination_map tree law x.raw x.raw_valid]
  exact OwnedTransposalSyntax.leftInverse (actions tree) x

/-- The stored order proof applies to the very occurrences returned by
the page functor, including for a composite native action. -/
theorem pagination_order (ordered : Ordered tree) (x y : TransposalElementData X)
    (hx : TransposalElementData.valid X x) (hy : TransposalElementData.valid X y)
    (lt : PageElement.elementLT x.source y.source = true) :
    PageElement.elementLT ((RawObject.spine (included tree).materialize law).obj x.source)
      ((RawObject.spine (included tree).materialize law).obj y.source) = true := by
  rw [pagination_map tree law x hx, pagination_map tree law y hy]
  exact ordered x y hx hy lt

end Datra.Executable.Atlas.NativeTransposal
