import DatraTopology.Arguments

/-!
# Reading assignments as atlas arrows

A probe has one copy of the one-point atlas for each visible slot.
A map out of it still gets to choose a target tag for every point.
Taking the fiber over the prescribed tag map recovers the assignment
presheaf, naturally for deletion of slots.
-/

namespace Datra.Topology.Probes

open CategoryTheory Datra.Semantics Signature Opposite

noncomputable section

def point := DomInc.obj oneDominion

/-- Evaluation at the unique point identifies a stable probe with a
covered entry, by the domanial adjunction. -/
def readPoint (A : StaAtlTrav) : (point ⟶ A) ≃ (Coa.obj A).toDom.Carrier :=
  (domIncCoaHomEquiv oneDominion A).trans
    { toFun := fun f => f ()
      invFun := fun x => { toFun := fun _ => x, inj' := fun a b _ => by cases a; cases b; rfl }
      left_inv := fun f => DomIns.hom_ext _ _ (fun x => by cases x; rfl)
      right_inv := fun _ => rfl }

private def tree : ℕ → AtlasMergePresentation
  | 0 => .empty
  | 1 => .atom point.obj.obj
  | n + 2 => .merge (tree (n+1)) (.atom point.obj.obj)

private theorem size (n : ℕ) : Nat.card (tree n).Leaf = n := by
  induction n using tree.induct with
  | case1 => simp [tree, AtlasMergePresentation.Leaf]
  | case2 => simp [tree, AtlasMergePresentation.Leaf]
  | case3 n ih =>
    change Nat.card ((tree (n+1)).Leaf ⊕ Unit) = _
    rw [Nat.card_sum, ih]
    simp

private theorem leaf (n : ℕ) (j : (tree n).Leaf) :
    point.obj.obj = (tree n).leafAtlas j := by
  induction n using tree.induct with
  | case1 => exact Empty.elim j
  | case2 => rfl
  | case3 n ih =>
    change (tree (n+1)).Leaf ⊕ Unit at j
    cases j with
    | inl k => exact ih k
    | inr => rfl

/-- The auxiliary bracketing witnesses admissibility. The indices
themselves are the visible slots, independent of this choice. -/
def probe {I : Type} [Finite I] (X : Set I) : AtlConf where
  Index := X
  component _ := point
  presentation := tree (Nat.card X)
  presentationIndex := (Finite.equivFin X).trans (Finite.equivFinOfCardEq (size _)).symm
  presentationComponent _ := leaf _ _

variable {I : Type} [Finite I]

def includeSlots {X Y : Set I} (f : X ⟶ Y) : probe X ⟶ probe Y where
  index := (slots I).map f
  component _ := 𝟙 point

def probes (I : Type) [Finite I] : Set I ⥤ AtlConf where
  obj := probe
  map := includeSlots
  map_id _ := rfl
  map_comp f g := by
    apply StableAtlasFamilyHom.ext _ _ rfl
    intro i
    exact heq_of_eq (Category.id_comp _).symm

variable (A : AtlConf)

def values (i : A.Index) := (Coa.obj (A.component i)).toDom.Carrier

/-- The fiber of the tag map at an arbitrary routing, allowing repeated targets. -/
def fiber {X : Set I} (r : X → A.Index) :
    {f : probe X ⟶ A // f.index = r} ≃ (∀ x : X, values A (r x)) where
  toFun f x := by
    rw [← f.property]
    exact readPoint _ (f.val.component x)
  invFun v := ⟨⟨r, fun x => (readPoint _).symm (v x)⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨s, c⟩, eq⟩
    change s = r at eq
    subst s
    apply Subtype.ext
    apply StableAtlasFamilyHom.ext
    · rfl
    intro i
    exact heq_of_eq ((readPoint _).symm_apply_apply (c i))
  right_inv := by
    intro v
    funext i
    exact (readPoint _).apply_symm_apply (v i)

/-- Restrict an actual confederation arrow by precomposition. -/
def fixed : (Set A.Index)ᵒᵖ ⥤ Type where
  obj X := {f : probe X.unop ⟶ A // f.index = (Subtype.val : X.unop → A.Index)}
  map f p := ⟨(probes A.Index).map f.unop ≫ p.val, by
    change p.val.index ∘ _ = _
    rw [p.property]
    rfl⟩
  map_id X := by
    funext p
    apply Subtype.ext
    exact Category.id_comp _
  map_comp f g := by
    funext p
    apply Subtype.ext
    simp

/-- The tag fiber is the assignment presheaf, including its restriction maps. -/
def assignmentIso : assignments (values A) ≅ fixed A :=
  NatIso.ofComponents (fun X => (fiber A (X := X.unop) Subtype.val).symm.toIso) (by
    intro X Y f
    funext v
    apply Subtype.ext
    apply StableAtlasFamilyHom.ext _ _ rfl
    intro i
    exact heq_of_eq (Category.id_comp _).symm)

theorem descent_iff (J : GrothendieckTopology (Set A.Index)) :
    Presieve.IsSheaf J (fixed A) ↔ J ≤ assignmentTopology (values A) := by
  rw [← assignments_isSheaf_iff_le]
  exact ⟨Presieve.isSheaf_iso J (assignmentIso A).symm,
    Presieve.isSheaf_iso J (assignmentIso A)⟩

end
end Datra.Topology.Probes
