import DatraTopology.Realization

/-!
# Changing the layout of a finite merge

At the confederation level we can compare two merge trees using the
original occurrences. Forgetting tags is only an object operation.
-/

namespace Datra.Topology.FolioSum

open CategoryTheory Datra.Semantics

noncomputable section

variable {ι : Type} (F : ι → AtlConf)
variable (L M N : FolioSum ι) {X Y Z : Finset ι}

def realized (X : Finset ι) := (L.shape X).realize F

/-- Carry the original occurrence and component into the new tree. -/
def move (h : X ≤ Y) (x : (realized F L X).Index) : (realized F M Y).Index :=
  (M.tags Y F).symm ⟨(L.tags X F x).val, h (L.tags X F x).property⟩

theorem move_origin (h : X ≤ Y) (x : (realized F L X).Index) :
    (M.tags Y F (move F L M h x)).val = (L.tags X F x).val := by
  rw [move, Equiv.apply_symm_apply]

theorem move_component (h : X ≤ Y) (x : (realized F L X).Index) :
    (realized F L X).component x = (realized F M Y).component (move F L M h x) := by
  let component (p : Σ i, (F i).Index) := (F p.1).component p.2
  exact ((L.shape X).origin_component F x).trans
    ((congrArg component (move_origin F L M h x).symm).trans
      ((M.shape Y).origin_component F _).symm)

def transport (h : X ≤ Y) : realized F L X ⟶ realized F M Y where
  index := move F L M h
  component x := eqToHom (move_component F L M h x)

@[simp] theorem transport_id (X : Finset ι) :
    transport F L L (le_refl X) = 𝟙 (realized F L X) := by
  apply StableAtlasFamilyHom.ext
  · funext x
    apply (L.tags X F).injective
    exact Subtype.ext (move_origin F L L (le_refl X) x)
  · intro x
    exact eqToHom_heq_id_dom _ _ (move_component F L L (le_refl X) x)

theorem transport_comp (h : X ≤ Y) (k : Y ≤ Z) :
    transport F L M h ≫ transport F M N k = transport F L N (h.trans k) := by
  apply StableAtlasFamilyHom.ext
  · funext x
    apply (N.tags Z F).injective
    exact Subtype.ext (((move_origin F M N k (move F L M h x)).trans
      (move_origin F L M h x)).trans (move_origin F L N (h.trans k) x).symm)
  · intro x
    exact ((comp_eqToHom_heq (eqToHom (move_component F L M h x))
      (move_component F M N k (move F L M h x))).trans
      (eqToHom_heq_id_dom _ _ _)).trans
      (eqToHom_heq_id_dom _ _ (move_component F L N (h.trans k) x)).symm

/-- Every finite subset of occurrences gives an actual confederation. -/
def diagram : Finset ι ⥤ AtlConf where
  obj := realized F L
  map f := transport F L L (leOfHom f)
  map_id X := transport_id F L X
  map_comp f g := (transport_comp F L L L (leOfHom f) (leOfHom g)).symm

/-- Changing cuts or the rank order preserves the diagram up to a
tag-preserving natural isomorphism. -/
def changeLayout : diagram F L ≅ diagram F M :=
  NatIso.ofComponents (fun X =>
    { hom := transport F L M (le_refl X)
      inv := transport F M L (le_refl X)
      hom_inv_id := (transport_comp F L M L _ _).trans (transport_id F L X)
      inv_hom_id := (transport_comp F M L M _ _).trans (transport_id F M X) })
    (fun {X Y} f => (transport_comp F L L M (leOfHom f) (le_refl Y)).trans
      (transport_comp F L M M (le_refl X) (leOfHom f)).symm)

end
end Datra.Topology.FolioSum
