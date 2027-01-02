import Executable.Atlas.Morphism

/-! Realize a semantic arrow between two executable Atlases. The source and
target are fixed, including their chosen occurrences and cell types. This
provides existence of a representative. It does not assert uniqueness of
stored paths or of partial inverses away from their images. -/

namespace Datra.Executable.Atlas
open CategoryTheory
open FolioData.ValidElement

noncomputable section

namespace Realization

variable {X Y : Atlas}

/-- Read the genuine page of a stored occurrence, including a padded one. -/
def finite (X : Atlas) : X.Element ⥤ X.toSemantics.El :=
  (elementsEquivalence X.pages).functor ⋙ X.pages.toSemantics.collapseElements

theorem finite_round (X : Atlas) (x : X.toSemantics.El) :
    (finite X).obj ((fromFinite X.pages).obj x) = x :=
  TransposalElement.toSemantics_fromSemantics X x

theorem transport {X : Atlas} (x : X.Element) :
    x.normalize = (fromFinite X.pages).obj ((finite X).obj x) :=
  (fromFinite_collapse x).symm

/-- Reindex the semantic component at the normalized source cell. -/
def cell (h : X.toSemantics ⟶ Y.toSemantics) (x : X.Element) :
    X.data.toFunctor.obj x.normalize ⟶
      Y.data.toFunctor.obj ((fromFinite Y.pages).obj (h.Pa.obj ((finite X).obj x))) :=
  X.data.toFunctor.map (eqToHom (transport x)) ≫ h.Da.app ((finite X).obj x)

theorem square (h : X.toSemantics ⟶ Y.toSemantics) {x y : X.Element} (q : x ⟶ y) :
    X.data.toFunctor.map (normalizeArrow q) ≫ cell h y =
      cell h x ≫ Y.data.toFunctor.map ((fromFinite Y.pages).map (h.Pa.map ((finite X).map q))) := by
  unfold cell
  rw [← Category.assoc, ← X.data.toFunctor.map_comp]
  have eq : normalizeArrow q ≫ eqToHom (transport y) =
      eqToHom (transport x) ≫ (fromFinite X.pages).map ((finite X).map q) :=
    Subsingleton.elim _ _
  rw [eq, X.data.toFunctor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun k => X.data.toFunctor.map (eqToHom (transport x)) ≫ k)
    (h.Da.naturality ((finite X).map q))

/-- Only a fresh representative is being constructed. A partial inverse
is chosen on the image, with no change to any stored insertion. -/
def insertion {A B : Type} (e : A ↪ B) : DomanialInsertion A B :=
  ⟨e, Function.partialInv e, Function.partialInv_left e.injective⟩

def primitive (h : X.toSemantics ⟶ Y.toSemantics) : PrimitiveAtlasMorphism X Y where
  object x := (fromFinite Y.pages).obj (h.Pa.obj ((finite X).obj x))
  component x := insertion (cell h x)
  arrow q := normalizeArrow ((fromFinite Y.pages).map (h.Pa.map ((finite X).map (normalizeArrow q))))
  naturality := by
    intro x y q d
    change cell h y.normalize ((X.data.action.normalizedMap q).map d) =
      (Y.data.action.normalizedMap (normalizeArrow
        ((fromFinite Y.pages).map (h.Pa.map ((finite X).map (normalizeArrow q)))))).map
        (cell h x.normalize d)
    rw [AtlasAction.normalizedMap_normalizeArrow]
    have hs := congrArg (fun e => e.toFun d) (square h (normalizeArrow q))
    change cell h y.normalize ((X.data.action.normalizedMap (normalizeArrow (normalizeArrow q))).map d) =
      (Y.data.action.normalizedMap ((fromFinite Y.pages).map
        (h.Pa.map ((finite X).map (normalizeArrow q))))).map (cell h x.normalize d) at hs
    rw [AtlasAction.normalizedMap_normalizeArrow, AtlasAction.normalizedMap_normalizeArrow] at hs
    exact hs

theorem onPages (h : X.toSemantics ⟶ Y.toSemantics) (x : X.toSemantics.El) :
    (primitive h).toSemantics.Pa.obj x = h.Pa.obj x := by
  change (finite Y).obj (((fromFinite Y.pages).obj
    (h.Pa.obj ((finite X).obj ((fromFinite X.pages).obj x).normalize))).normalize) = _
  rw [normalize_fromFinite, normalize_fromFinite, finite_round, finite_round]

theorem onCell (h : X.toSemantics ⟶ Y.toSemantics) (x : X.Element) :
    HEq (cell h x) (h.Da.app ((finite X).obj x)) := by
  have remove (a b : X.Element) (eq : a = b) {T : Datra.Semantics.DomIns}
      (g : X.data.toFunctor.obj b ⟶ T) : HEq (X.data.toFunctor.map (eqToHom eq) ≫ g) g := by
    cases eq
    simp
  exact remove _ _ (transport x) _

theorem realizes (h : X.toSemantics ⟶ Y.toSemantics) : (primitive h).toSemantics = h := by
  have pa : (primitive h).toSemantics.Pa = h.Pa := CategoryTheory.Functor.ext (onPages h)
  apply Datra.Semantics.AtlHom.ext _ _ pa
  apply Datra.Semantics.NatTrans.hext_right _ _ (congrArg (fun P => P ⋙ Y.toSemantics.Da) pa)
  intro x
  refine ((primitive h).data_interpretation x).trans ?_
  refine (onCell h ((fromFinite X.pages).obj x).normalize).trans ?_
  rw [normalize_fromFinite, finite_round]

end Realization

/-- Every arrow between executable Atlases is represented by a single
primitive with a natural component at every stored occurrence. -/
-- ALIGN: ATLAS-MAP-FEDERATION-ARROW-REPRESENTATIVE.
theorem Hom.finiteSemantics_surjective (X Y : Atlas) :
    Function.Surjective (Hom.finiteSemantics (X := X) (Y := Y)) := by
  intro h
  refine ⟨.primitive (.primitive (Realization.primitive h)), ?_⟩
  rw [Hom.finiteSemantics_materialize]
  exact Realization.realizes h

end
end Datra.Executable.Atlas
