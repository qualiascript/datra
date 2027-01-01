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

/-- A tag names an occurrence. Retagging changes only its address. -/
inductive Tagged : Type → Type 1 where
  | empty : Tagged Empty
  | atom (witness : AtlasWitness) : Tagged Unit
  | node {I J K : Type} (tags : I ≃ J ⊕ K) (left : Tagged J) (right : Tagged K) : Tagged I
  | reindex {I J : Type} (tags : I ≃ J) (tree : Tagged J) : Tagged I

namespace Tagged

def merge (l : Tagged I) (r : Tagged J) : Tagged (I ⊕ J) :=
  .node (Equiv.refl _) l r

def presentation {I : Type} : Tagged I → Presentation
  | .empty => .empty
  | .atom a => .atom a
  | .node _ l r => .merge l.presentation r.presentation
  | .reindex _ t => t.presentation

def fold {I : Type} {B : Type*} (e : B) (a : AtlasWitness → B) (join : B → B → B) :
    Tagged I → B
  | .empty => e
  | .atom w => a w
  | .node _ l r => join (l.fold e a join) (r.fold e a join)
  | .reindex _ t => t.fold e a join

-- ALIGN: ATLAS-CONFEDERATION-TAGGED-FOLD.
theorem fold_eq {B : Type*} (e : B) (a : AtlasWitness → B) (join : B → B → B)
    (t : Tagged I) : t.fold e a join = t.presentation.fold e a join := by
  induction t with
  | empty | atom => rfl
  | node _ l r hl hr => exact congrArg₂ join hl hr
  | reindex _ _ ih => exact ih

-- ALIGN: ATLAS-CONFEDERATION-TAGGED-FUSION.
theorem fold_fusion {B C : Type*} {e : B} {a : AtlasWitness → B} {m : B → B → B}
    {e' : C} {a' : AtlasWitness → C} {m' : C → C → C}
    (observe : B → C) (emptyCase : observe e = e')
    (atomCase : ∀ w, observe (a w) = a' w)
    (join : ∀ x y, observe (m x y) = m' (observe x) (observe y)) (t : Tagged I) :
    observe (t.fold e a m) = t.fold e' a' m' := by
  rw [fold_eq, fold_eq]
  exact Presentation.fold_fusion observe emptyCase atomCase join t.presentation

def component {I : Type} : Tagged I → I → AtlasWitness
  | .empty => Empty.elim
  | .atom a => fun _ => a
  | .node e l r => fun i => Sum.elim l.component r.component (e i)
  | .reindex e t => fun i => t.component (e i)

def occurrence {I : Type} : (t : Tagged I) → I ≃ t.presentation.Leaf
  | .empty => Equiv.refl Empty
  | .atom _ => Equiv.refl Unit
  | .node e l r => e.trans (Equiv.sumCongr l.occurrence r.occurrence)
  | .reindex e t => e.trans t.occurrence

-- ALIGN: ATLAS-CONFEDERATION-TAGGED-SIZE.
theorem size_eq_card (t : Tagged I) :
    t.fold (0 : Nat) (fun _ => 1) (· + ·) = Nat.card I := by
  rw [fold_eq]
  exact t.presentation.size_eq_card.trans (Nat.card_congr t.occurrence.symm)

-- ALIGN: ATLAS-CONFEDERATION-SELECTED.
theorem selected (t : Tagged I) (i : I) :
    t.component i = t.presentation.selected (t.occurrence i) := by
  induction t with
  | empty => exact Empty.elim i
  | atom => rfl
  | node e l r left right =>
    change Sum.elim l.component r.component (e i) =
      (Presentation.merge l.presentation r.presentation).selected
        (Equiv.sumCongr l.occurrence r.occurrence (e i))
    cases e i with
    | inl j => exact left j
    | inr j => exact right j
  | reindex e _ ih => exact ih (e i)

-- ALIGN: ATLAS-CONFEDERATION-REINDEX.
theorem reindex_observations (e : I ≃ J) (t : Tagged J) (i : I) :
    (reindex e t).presentation = t.presentation ∧
      (reindex e t).component i = t.component (e i) ∧
      (reindex e t).occurrence.symm ((reindex e t).occurrence i) = i ∧
      ∀ p, (reindex e t).occurrence ((reindex e t).occurrence.symm p) = p :=
  ⟨rfl, rfl, Equiv.symm_apply_apply _ _, Equiv.apply_symm_apply _⟩

-- ALIGN: ATLAS-CONFEDERATION-TAGGED-FAMILY.
def family (t : Tagged I) (indices : Dominion I) : Family I :=
  ⟨indices, t.component, t.presentation, t.occurrence, t.selected⟩

/-- Preserve the supplied raw decoder, including aliases for the same tag. -/
theorem family_unrank (t : Tagged I) (d : Dominion I) (n : Nat) :
    ((t.family d).indices.unrank n).map (t.family d).component =
      (d.unrank n).map (fun i => t.presentation.selected (t.occurrence i)) := by
  change (d.unrank n).map t.component = _
  rw [show t.component = _ from funext t.selected]

theorem family_empty : empty.family Dominion.empty = ofTree .empty := rfl

theorem family_singleton (a : AtlasWitness) :
    (atom a).family Dominion.unit = ofTree (.atom a) := rfl

-- ALIGN: ATLAS-CONFEDERATION-TAGGED-MERGE.
theorem family_merge (l : Tagged I) (r : Tagged J) (d : Dominion I) (e : Dominion J) :
    (l.merge r).family (d.sumDominions e) =
      AtlasConfederation.merge (l.family d) (r.family e) := rfl

end Tagged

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

/-- The public fold presents the complete witness at each identity and both
witnesses along with the stored arrow at a primitive. -/
-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-FOLD.
def foldComponent {P : Atlas → Atlas → Type*} {B : Type*}
    (onIdentity : AtlasWitness → B)
    (onPrimitive : ∀ s t : AtlasWitness, P s.owner t.owner → B)
    (join : B → B → B) {X Y : Atlas} : AtlasHom P X Y → B
  | .identity => onIdentity (atlasWitness X)
  | .primitive a => onPrimitive (atlasWitness X) (atlasWitness Y) a
  | .composite g f => join (foldComponent onIdentity onPrimitive join g)
      (foldComponent onIdentity onPrimitive join f)

def primitiveCount {P : Atlas → Atlas → Type*} {X Y : Atlas} (p : AtlasHom P X Y) : Nat :=
  foldComponent (fun _ => 0) (fun _ _ _ => 1) (· + ·) p

/-- Identities are removed only after the common owner has been selected. -/
def composeComponent {P : Atlas → Atlas → Type*} {X M Y : Atlas} :
    AtlasHom P M Y → AtlasHom P X M → AtlasHom P X Y
  | .identity, f => f
  | g, .identity => g
  | g, f => .composite g f

theorem compose_identity {X Y : Atlas} (a : Component X Y) :
    composeComponent a .identity = composeComponent .identity a := by
  cases a <;> rfl

theorem primitiveCount_compose {P : Atlas → Atlas → Type*} {X M Y : Atlas}
    (g : AtlasHom P M Y) (f : AtlasHom P X M) :
    primitiveCount (composeComponent g f) = primitiveCount g + primitiveCount f := by
  cases g <;> cases f <;> simp [composeComponent, primitiveCount, foldComponent]

noncomputable def evaluate {X Y : Atlas} : Component X Y →
    (stable (atlasWitness X) ⟶ stable (atlasWitness Y))
  | .primitive action => action.toSemantics
  | .identity => 𝟙 _
  | .composite second first => evaluate first ≫ evaluate second

theorem evaluate_compose {X M Y : Atlas} (g : Component M Y) (f : Component X M) :
    evaluate (composeComponent g f) = evaluate f ≫ evaluate g := by
  cases g <;> cases f <;> simp [composeComponent, evaluate]

/-- A component stores the native stable syntax, including the original
partial inverses. Erasure to the semantic category happens after selection. -/
structure ComponentPath where
  source : AtlasWitness
  target : AtlasWitness
  path : AtlasHom Atlas.StableCoalitionSyntax.Syntax source.owner target.owner

/-- Typed primitive endpoints determine both owners. This also covers
identity-only subpaths at a join inside a larger composition. -/
private theorem indexedOwners {A B : Type*} {P : A → A → Type*} (owner : A → B)
    {X Y : A} (a : AtlasHom P X Y) :
    TransposalPath.OwnersCompatible (fun {x _} _ => owner x) (fun {_ y} _ => owner y) a ∧
    ((TransposalPath.sourceOwner (fun {x _} _ => owner x) a = none ∧
      TransposalPath.targetOwner (fun {_ y} _ => owner y) a = none ∧ owner X = owner Y)
      ∨ (TransposalPath.sourceOwner (fun {x _} _ => owner x) a = some (owner X) ∧
         TransposalPath.targetOwner (fun {_ y} _ => owner y) a = some (owner Y))) := by
  induction a with
  | primitive => exact ⟨trivial, Or.inr ⟨rfl, rfl⟩⟩
  | identity => exact ⟨trivial, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | composite g f hg hf =>
    obtain ⟨cg, hg⟩ := hg
    obtain ⟨cf, hf⟩ := hf
    rcases hf with ⟨sf, tf, eqf⟩ | ⟨sf, tf⟩ <;>
      rcases hg with ⟨sg, tg, eqg⟩ | ⟨sg, tg⟩ <;>
      simp only [TransposalPath.sourceOwner, TransposalPath.targetOwner,
        TransposalPath.OwnersCompatible] at * <;> simp_all

namespace ComponentPath

open Atlas.StableCoalitionSyntax

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-IDENTITY.
def identity (a : AtlasWitness) : ComponentPath := ⟨a, a, .identity⟩

def primitive (s t : AtlasWitness) (a : Syntax s.owner t.owner) : ComponentPath :=
  ⟨s, t, .primitive a⟩

/-- An identity-only native tree records neither endpoint. In this case the
selected witnesses agree, including their full owners. -/
-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-PRIMITIVE.
theorem primitive_owners (s t : AtlasWitness) (a : Syntax s.owner t.owner) :
    (primitive s t a).source = s ∧ (primitive s t a).target = t ∧
    primitiveCount (primitive s t a).path = 1 ∧ OwnersCompatible a ∧
      ((sourceOwner a = none ∧ targetOwner a = none ∧ atlasWitnessOwner s = atlasWitnessOwner t)
        ∨ (sourceOwner a = some (atlasWitnessOwner s) ∧ targetOwner a = some (atlasWitnessOwner t))) :=
  ⟨rfl, rfl, rfl, indexedOwners atlasOwner a⟩

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-COMPOSE.
def compose (g f : ComponentPath) (middle : f.target = g.source) : ComponentPath :=
  ⟨f.source, g.target, composeComponent g.path (middle ▸ f.path)⟩

def interpreted (p : ComponentPath) : Component p.source.owner p.target.owner :=
  p.path.expandPrimitives (fun a => .primitive (toStable a))

private theorem expand_compose {X M Y : Atlas} (g : AtlasHom Syntax M Y) (f : AtlasHom Syntax X M) :
    (composeComponent g f).expandPrimitives (fun a => .primitive (toStable a)) =
      composeComponent (P := Atlas.StableTransversal)
        (g.expandPrimitives (fun a => .primitive (toStable a)))
        (f.expandPrimitives (fun a => .primitive (toStable a))) := by
  cases g <;> cases f <;> rfl

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-INTERPRET.
theorem compose_retains (g f : ComponentPath) (middle : f.target = g.source) :
    (compose g f middle).source = f.source ∧ (compose g f middle).target = g.target ∧
    primitiveCount (compose g f middle).path = primitiveCount g.path + primitiveCount f.path ∧
    (compose g f middle).interpreted = composeComponent g.interpreted (middle ▸ f.interpreted) := by
  obtain ⟨s, t, f⟩ := f
  obtain ⟨m, u, g⟩ := g
  change t = m at middle
  subst m
  exact ⟨rfl, rfl, primitiveCount_compose g f, expand_compose g f⟩

-- ALIGN: ATLAS-CONFEDERATION-COMPONENT-STABLE.
theorem stable (p : ComponentPath) :
    foldComponent (P := Syntax) (fun _ => true)
      (fun _ _ a => Atlas.stableOriginPreserved (toStable a).underlying) (· && ·) p.path = true := by
  suffices check : ∀ {X Y : Atlas} (path : AtlasHom Syntax X Y),
      foldComponent (P := Syntax) (fun _ => true)
        (fun _ _ a => Atlas.stableOriginPreserved (toStable a).underlying) (· && ·) path = true from
    check p.path
  intro X Y path
  induction path with
  | identity => rfl
  | primitive a => exact (toStable a).preservesExtent
  | composite g f hg hf => simp [foldComponent, hg, hf]

def between (p : ComponentPath) {s t : AtlasWitness} (hs : p.source = s) (ht : p.target = t) :
    Component s.owner t.owner :=
  hs ▸ ht ▸ p.interpreted

theorem between_compose (g f : ComponentPath) {s m t : AtlasWitness}
    (fs : f.source = s) (fm : f.target = m) (gm : g.source = m) (gt : g.target = t) :
    (compose g f (fm.trans gm.symm)).between fs gt =
      composeComponent (g.between gm gt) (f.between fs fm) := by
  obtain ⟨a, b, first⟩ := f
  obtain ⟨c, d, second⟩ := g
  change a = s at fs
  change b = m at fm
  change c = m at gm
  change d = t at gt
  subst a b c d
  exact (compose_retains ⟨m, t, second⟩ ⟨s, m, first⟩ rfl).2.2.2

end ComponentPath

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

/-- A callback produces a path for each source tag. Both endpoints must
refer to the actual families, with the target selected by the same tag map. -/
structure NativeHom (f : Family I) (g : Family J) where
  index : I → J
  component : I → ComponentPath
  source : ∀ i, (component i).source = f.component i
  target : ∀ i, (component i).target = g.component (index i)

namespace NativeHom
variable {f : Family I} {g : Family J} {h : Family K}

-- ALIGN: ATLAS-CONFEDERATION-SELECTED-PATHS.
def toHom (a : NativeHom f g) : Hom f g where
  index := a.index
  component i := (a.component i).between (a.source i) (a.target i)

def identity (f : Family I) : NativeHom f f :=
  ⟨id, fun i => .identity (f.component i), fun _ => rfl, fun _ => rfl⟩

-- ALIGN: ATLAS-CONFEDERATION-HOM-IDENTITY.
theorem toHom_identity (f : Family I) : (identity f).toHom = Hom.identity f := rfl

def comp (b : NativeHom g h) (a : NativeHom f g) : NativeHom f h where
  index := b.index ∘ a.index
  component i := ComponentPath.compose (b.component (a.index i)) (a.component i)
    ((a.target i).trans (b.source (a.index i)).symm)
  source := a.source
  target i := b.target (a.index i)

-- ALIGN: ATLAS-CONFEDERATION-SELECTED-COMPOSITION.
theorem toHom_comp (b : NativeHom g h) (a : NativeHom f g) :
    (comp b a).toHom = Hom.comp b.toHom a.toHom := by
  unfold toHom Hom.comp
  congr 1
  funext i
  exact ComponentPath.between_compose _ _ (a.source i) (a.target i)
    (b.source (a.index i)) (b.target (a.index i))

theorem interpret_comp (b : NativeHom g h) (a : NativeHom f g) :
    (comp b a).toHom.interpret = a.toHom.interpret ≫ b.toHom.interpret := by
  rw [toHom_comp, Hom.interpret_comp]

end NativeHom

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

namespace NativeHom

abbrev Path := AtlasHom (fun f g : Object => NativeHom f.family g.family)
variable {X Y Z : Object}

def runPath {X Y : Object} : Path X Y → NativeHom X.family Y.family
  | .primitive a => a
  | .identity => identity _
  | .composite second first => comp (runPath second) (runPath first)

def project (a : Path X Y) : Syntax X Y :=
  a.expandPrimitives (fun p => .primitive p.toHom)

-- ALIGN: ATLAS-CONFEDERATION-SELECTED-INTERPRETATION.
theorem runPath_project (a : Path X Y) : (runPath a).toHom = run (project a) := by
  induction a with
  | primitive => rfl
  | identity => rfl
  | composite g f hg hf =>
    rw [runPath, toHom_comp, hf, hg]
    rfl

theorem project_compose (g : Path Y Z) (f : Path X Y) :
    project (AtlasHom.composeAtlasHoms g f) =
      AtlasHom.composeAtlasHoms (project g) (project f) := by
  induction f with
  | primitive | identity => cases g <;> rfl
  | composite middle first ih _ =>
    cases g <;> simp_all [project, AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives]

theorem interpret_path_compose (g : Path Y Z) (f : Path X Y) :
    (runPath (AtlasHom.composeAtlasHoms g f)).toHom.interpret =
      (runPath f).toHom.interpret ≫ (runPath g).toHom.interpret := by
  rw [runPath_project, project_compose, run_compose, runPath_project, runPath_project]

def pathSource (a : Path X Y) : Option Object :=
  TransposalPath.sourceOwner (fun {x _} _ => x) a

def pathTarget (a : Path X Y) : Option Object :=
  TransposalPath.targetOwner (fun {_ y} _ => y) a

def compatible (a : Path X Y) : Prop :=
  TransposalPath.OwnersCompatible (fun {x _} _ => x) (fun {_ y} _ => y) a

theorem endpoints_empty (a : Path X Y) : pathSource a = none ↔ pathTarget a = none :=
  TransposalPath.owners_empty (fun {x _} _ => x) (fun {_ y} _ => y) a

theorem path_endpoints (a : Path X Y) :
    compatible a ∧ ((pathSource a = none ∧ pathTarget a = none ∧ X = Y)
      ∨ (pathSource a = some X ∧ pathTarget a = some Y)) :=
  indexedOwners id a

-- ALIGN: ATLAS-CONFEDERATION-HOM-COMPOSITION.
theorem normalized_owners (g : Path Y Z) (f : Path X Y) :
    pathSource (AtlasHom.composeAtlasHoms g f) = pathSource (.composite g f) ∧
    pathTarget (AtlasHom.composeAtlasHoms g f) = pathTarget (.composite g f) ∧
    (compatible (AtlasHom.composeAtlasHoms g f) ↔ compatible (.composite g f)) := by
  have expanded {A B : Object} (a : Path A B) :
      a.expandPrimitives (fun p => .primitive p) = a := by
    induction a <;> simp_all [AtlasHom.expandPrimitives]
  have retained := TransposalPath.normalized_expansion_owners
    (Native := fun x y : Object => NativeHom x.family y.family)
    (fun p => .primitive p) (fun {x _} _ => x) (fun {_ y} _ => y) f g
  simpa only [expanded] using retained

end NativeHom

instance : Category Object where
  Hom := Syntax
  id _ := .identity
  comp first second := AtlasHom.composeAtlasHoms second first
  -- ALIGN: ATLAS-CONFEDERATION-HOM-RIGHT-UNIT.
  id_comp := AtlasHom.composeAtlasHoms_right_identity
  -- ALIGN: ATLAS-CONFEDERATION-HOM-LEFT-UNIT.
  comp_id := AtlasHom.composeAtlasHoms_left_identity
  -- ALIGN: ATLAS-CONFEDERATION-HOM-ASSOC.
  assoc first second third := AtlasHom.composeAtlasHoms_assoc third second first

noncomputable def interpretation : Object ⥤ Datra.Semantics.StableAtlasFamily where
  obj x := x.family.interpret
  map a := (run a).interpret
  map_id _ := rfl
  map_comp first second := run_compose second first

end Datra.Executable.AtlasConfederation
