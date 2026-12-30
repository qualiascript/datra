import Executable.Atlas.StableTransversal
import Executable.DominionTags

namespace Datra.Executable.AtlasConfederation

open CategoryTheory

/-- Leaves retain actual witnesses, even if two witnesses denote equal
Atlases. The path into the tree supplies the occurrence identity. -/
inductive Presentation where
  | empty
  | atom (witness : AtlasWitness)
  | merge (left right : Presentation)

namespace Presentation

def fold {B : Type*} (emptyCase : B) (atomCase : AtlasWitness → B) (join : B → B → B) :
    Presentation → B
  | .empty => emptyCase
  | .atom a => atomCase a
  | .merge l r => join (fold emptyCase atomCase join l) (fold emptyCase atomCase join r)

/-- A node-by-node compatibility proof suffices for every stored tree. -/
-- ALIGN: ATLAS-CONFEDERATION-FOLD.
theorem fold_fusion {B C : Type*} {e : B} {a : AtlasWitness → B} {m : B → B → B}
    {e' : C} {a' : AtlasWitness → C} {m' : C → C → C}
    (observe : B → C) (emptyCase : observe e = e')
    (atomCase : ∀ w, observe (a w) = a' w)
    (join : ∀ x y, observe (m x y) = m' (observe x) (observe y)) (t : Presentation) :
    observe (fold e a m t) = fold e' a' m' t := by
  induction t with
  | empty => exact emptyCase
  | atom w => exact atomCase w
  | merge l r hl hr => rw [fold, fold, join, hl, hr]

def Leaf : Presentation → Type
  | .empty => Empty
  | .atom _ => Unit
  | .merge l r => l.Leaf ⊕ r.Leaf

def selected : (t : Presentation) → t.Leaf → AtlasWitness
  | .empty, i => nomatch i
  | .atom a, _ => a
  | .merge l _, .inl i => l.selected i
  | .merge _ r, .inr i => r.selected i

def size : Presentation → Nat := fold 0 (fun _ => 1) (· + ·)

def tags : (t : Presentation) → Dominion t.Leaf
  | .empty => Dominion.empty
  | .atom _ => Dominion.unit
  | .merge l r => l.tags.sumDominions r.tags

noncomputable def interpret : Presentation → Datra.Semantics.AtlasMergePresentation :=
  fold .empty (fun a => .atom a.owner.toSemantics) .merge

def occurrences : (t : Presentation) → t.Leaf ≃ t.interpret.Leaf
  | .empty => Equiv.refl Empty
  | .atom _ => Equiv.refl Unit
  | .merge l r => Equiv.sumCongr l.occurrences r.occurrences

theorem selected_interpret (t : Presentation) (i : t.Leaf) :
    (t.selected i).owner.toSemantics = t.interpret.leafAtlas (t.occurrences i) := by
  induction t with
  | empty => exact Empty.elim i
  | atom => rfl
  | merge l r ih₁ ih₂ =>
      cases i with
      | inl a => exact ih₁ a
      | inr b => exact ih₂ b

instance finiteLeaf (t : Presentation) : Finite t.Leaf :=
  Finite.of_equiv t.interpret.Leaf t.occurrences.symm

-- ALIGN: ATLAS-CONFEDERATION-SIZE.
theorem size_eq_card (t : Presentation) : t.size = Nat.card t.Leaf := by
  induction t with
  | empty => simp [size, fold, Leaf]
  | atom => simp [size, fold, Leaf]
  | merge l r ih₁ ih₂ =>
      change l.size + r.size = Nat.card (l.Leaf ⊕ r.Leaf)
      rw [ih₁, ih₂, Nat.card_sum]

end Presentation

/-- These are the obligations of the general constructor. A Dominion
alone can be infinite and its raw decoder may have extra aliases. -/
structure Family (I : Type) where
  indices : Dominion I
  component : I → AtlasWitness
  tree : Presentation
  index : I ≃ tree.Leaf
  agrees : ∀ i, component i = tree.selected (index i)

variable {I J K : Type}

def ofTree (t : Presentation) : Family t.Leaf :=
  ⟨t.tags, t.selected, t, Equiv.refl _, fun _ => rfl⟩

def merge (f : Family I) (g : Family J) : Family (I ⊕ J) where
  indices := f.indices.sumDominions g.indices
  component := Sum.elim f.component g.component
  tree := .merge f.tree g.tree
  index := Equiv.sumCongr f.index g.index
  agrees
    | .inl i => f.agrees i
    | .inr j => g.agrees j

noncomputable def stable (a : AtlasWitness) : Datra.Semantics.StaAtlTrav :=
  WideSubcategory.mk (WideSubcategory.mk a.owner.toSemantics)

noncomputable def Family.interpret (f : Family I) : Datra.Semantics.StableAtlasFamily where
  Index := I
  component i := stable (f.component i)
  presentation := f.tree.interpret
  presentationIndex := f.index.trans f.tree.occurrences
  presentationComponent i := by
    change (f.component i).owner.toSemantics = _
    rw [f.agrees]
    exact f.tree.selected_interpret _

theorem Family.size (f : Family I) : f.tree.size = Nat.card I :=
  f.tree.size_eq_card.trans (Nat.card_congr f.index.symm)

theorem Family.finite (f : Family I) : Finite I :=
  Finite.of_equiv f.tree.Leaf f.index.symm

theorem Family.nonempty_tree (f : Family I) (i : I) : f.tree ≠ .empty := by
  intro empty
  exact f.interpret.empty_presentation (congrArg Presentation.interpret empty) i

theorem Family.two_tags (f : Family I) (i j : I) (distinct : i ≠ j) (a : AtlasWitness) :
    f.tree ≠ .atom a := by
  intro atom
  have single : Subsingleton f.tree.Leaf := by rw [atom]; exact inferInstanceAs (Subsingleton Unit)
  exact distinct (f.index.injective (Subsingleton.elim _ _))

theorem Family.checked_occurrence (f : Family I) (i : I) :
    ((f.indices.lookupRank (f.indices.rank i)).map f.component) =
      some (f.tree.selected (f.index i)) := by
  rw [Dominion.lookupRank_roundTrip, Option.map_some, f.agrees]

theorem duplicate_leaves (a : AtlasWitness) :
    let f := merge (ofTree (.atom a)) (ofTree (.atom a))
    f.component (.inl ()) = f.component (.inr ()) ∧
      f.indices.rank (.inl ()) ≠ f.indices.rank (.inr ()) :=
  ⟨rfl, Nat.zero_ne_one⟩

theorem interpret_atom (a : AtlasWitness) :
    (ofTree (.atom a)).interpret = Datra.Semantics.stableAtlasAtom (stable a) := rfl

theorem interpret_merge (f : Family I) (g : Family J) :
    (merge f g).interpret = Datra.Semantics.stableAtlasMerge f.interpret g.interpret := by
  unfold Family.interpret Datra.Semantics.stableAtlasMerge
  congr 1
  · funext i
    cases i <;> rfl
  · ext i
    cases i <;> rfl

abbrev Component := AtlasHom Atlas.StableTransversal

/-- Identities are removed only after the common owner has been selected. -/
def composeComponent {X M Y : Atlas} : Component M Y → Component X M → Component X Y
  | .identity, f => f
  | g, .identity => g
  | g, f => .composite g f

theorem compose_identity {X Y : Atlas} (a : Component X Y) :
    composeComponent a .identity = composeComponent .identity a := by
  cases a <;> rfl

noncomputable def evaluate {X Y : Atlas} : Component X Y →
    (stable (atlasWitness X) ⟶ stable (atlasWitness Y))
  | .primitive action => action.toSemantics
  | .identity => 𝟙 _
  | .composite second first => evaluate first ≫ evaluate second

theorem evaluate_compose {X M Y : Atlas} (g : Component M Y) (f : Component X M) :
    evaluate (composeComponent g f) = evaluate f ≫ evaluate g := by
  cases g <;> cases f <;> simp [composeComponent, evaluate]

structure Hom (f : Family I) (g : Family J) where
  index : I → J
  component : ∀ i, Component (f.component i).owner (g.component (index i)).owner

namespace Hom
variable {f : Family I} {g : Family J} {h : Family K}

def identity (f : Family I) : Hom f f := ⟨id, fun _ => .identity⟩

def comp (second : Hom g h) (first : Hom f g) : Hom f h where
  index := second.index ∘ first.index
  component i := composeComponent (second.component (first.index i)) (first.component i)

noncomputable def interpret (arrow : Hom f g) : f.interpret ⟶ g.interpret where
  index := arrow.index
  component i := evaluate (arrow.component i)

theorem interpret_identity (f : Family I) : (identity f).interpret = 𝟙 f.interpret := rfl

theorem interpret_comp (second : Hom g h) (first : Hom f g) :
    (comp second first).interpret = first.interpret ≫ second.interpret := by
  apply Datra.Semantics.StableAtlasFamilyHom.ext (comp second first).interpret
    (first.interpret ≫ second.interpret) rfl
  intro i
  exact heq_of_eq (evaluate_compose (second.component (first.index i)) (first.component i))

def left (f : Family I) (g : Family J) : Hom f (merge f g) :=
  ⟨Sum.inl, fun _ => .identity⟩

def right (f : Family I) (g : Family J) : Hom g (merge f g) :=
  ⟨Sum.inr, fun _ => .identity⟩

def pair {L : Type} {k : Family L} (a : Hom f g) (b : Hom h k) :
    Hom (merge f h) (merge g k) where
  index := Sum.map a.index b.index
  component
    | .inl i => a.component i
    | .inr j => b.component j

theorem pair_left {L : Type} {k : Family L} (a : Hom f g) (b : Hom h k) :
    comp (pair a b) (left f h) = comp (left g k) a := by
  unfold comp
  congr 1
  funext i
  exact compose_identity (a.component i)

theorem pair_right {L : Type} {k : Family L} (a : Hom f g) (b : Hom h k) :
    comp (pair a b) (right f h) = comp (right g k) b := by
  unfold comp
  congr 1
  funext j
  exact compose_identity (b.component j)

end Hom

/-- Family syntax uses the same reassociating composition as AtlasHom.
Individual component paths above only drop identities. -/
structure Object where
  Index : Type
  family : Family Index

abbrev Syntax := AtlasHom (fun f g : Object => Hom f.family g.family)

def run {f g : Object} : Syntax f g → Hom f.family g.family
  | .identity => Hom.identity _
  | .primitive a => a
  | .composite second first => Hom.comp (run second) (run first)

theorem run_compose {f g h : Object} (second : Syntax g h) (first : Syntax f g) :
    (run (AtlasHom.composeAtlasHoms second first)).interpret =
      (run first).interpret ≫ (run second).interpret := by
  induction first with
  | identity => simp [run, Hom.interpret_identity]
  | primitive => cases second <;>
      simp [AtlasHom.composeAtlasHoms, run, Hom.interpret_comp, Hom.interpret_identity]
  | composite middle start ih _ =>
      by_cases id : second.identityNode = true
      · cases second <;> simp_all [AtlasHom.identityNode, run, Hom.interpret_identity]
      · rw [AtlasHom.composeAtlasHoms_reassociate _ _ _ (Bool.eq_false_iff.mpr id)]
        simp only [run, Hom.interpret_comp, ih, Category.assoc]

instance : Category Object where
  Hom := Syntax
  id _ := .identity
  comp first second := AtlasHom.composeAtlasHoms second first
  id_comp := AtlasHom.composeAtlasHoms_right_identity
  comp_id := AtlasHom.composeAtlasHoms_left_identity
  assoc first second third := AtlasHom.composeAtlasHoms_assoc third second first

noncomputable def interpretation : Object ⥤ Datra.Semantics.StableAtlasFamily where
  obj x := x.family.interpret
  map a := (run a).interpret
  map_id _ := rfl
  map_comp first second := run_compose second first

end Datra.Executable.AtlasConfederation
