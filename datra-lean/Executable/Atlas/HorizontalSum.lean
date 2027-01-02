import Executable.Atlas.ConfederationArrows

/-! The horizontal sum keeps the chosen component path at each tag. Its
structural arrows only change tags, so the coherence diagrams can be
checked before interpreting a stable path or forgetting its inverse. -/

namespace Datra.Executable.AtlasHorizontalSum

open AtlasConfederation AtlasConfederation.NativeHom

variable {I J K L M N : Type}
variable {f : Family I} {g : Family J} {h : Family K} {k : Family L}
variable {m : Family M} {n : Family N}

private theorem ext {a b : NativeHom f g} (sameIndex : ∀ i, a.index i = b.index i)
    (samePath : ∀ i, a.component i = b.component i) : a = b := by
  cases a
  cases b
  congr 1
  · exact funext sameIndex
  · exact funext samePath

/-- The target equation is about the witness at the returned tag.
Duplicate witnesses at different tags do not identify those tags. -/
structure Retag (f : Family I) (g : Family J) where
  tags : I ≃ J
  keeps : ∀ i, f.component i = g.component (tags i)

namespace Retag

def hom (e : Retag f g) : NativeHom f g :=
  ⟨e.tags, fun i => .identity (f.component i), fun _ => rfl, e.keeps⟩

def symm (e : Retag f g) : Retag g f where
  tags := e.tags.symm
  keeps j := by rw [e.keeps, Equiv.apply_symm_apply]

def inv (e : Retag f g) := e.symm.hom

-- ALIGN: ATLAS-HORIZONTAL-SUM-SELECTION.
theorem selected (e : Retag f g) (i : I) :
    e.hom.index i = e.tags i ∧
    e.hom.component i = ComponentPath.identity (f.component i) ∧
    e.hom.component i = ComponentPath.identity (g.component (e.hom.index i)) :=
  ⟨rfl, rfl, congrArg ComponentPath.identity (e.keeps i)⟩

private theorem id_first (p : ComponentPath) (s : AtlasWitness) (hs : s = p.source) :
    ComponentPath.compose p (.identity s) hs = p := by
  subst s
  obtain ⟨⟨x⟩, ⟨y⟩, path⟩ := p
  change AtlasHom Atlas.StableCoalitionSyntax.Syntax x y at path
  cases path <;> rfl

private theorem id_last (p : ComponentPath) (t : AtlasWitness) (ht : p.target = t) :
    ComponentPath.compose (.identity t) p ht = p := by
  subst t
  obtain ⟨⟨x⟩, ⟨y⟩, path⟩ := p
  change AtlasHom Atlas.StableCoalitionSyntax.Syntax x y at path
  cases path <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-FORWARD-INVERSE.
theorem hom_inv (e : Retag f g) : comp e.inv e.hom = identity f := by
  apply ext
  · exact e.tags.symm_apply_apply
  · intro i
    exact id_last (e.hom.component i) _ (e.keeps i)

-- ALIGN: ATLAS-HORIZONTAL-SUM-INVERSE-FORWARD.
theorem inv_hom (e : Retag f g) : comp e.hom e.inv = identity g :=
  e.symm.hom_inv

/-- A naturality square for a change of tags preserves the whole raw path,
including the distinction between an identity and a primitive identity. -/
-- ALIGN: ATLAS-HORIZONTAL-SUM-REINDEXING.
theorem naturality (s : Retag f g) (t : Retag h k) (a : NativeHom f h) (b : NativeHom g k)
    (tags : ∀ i, t.tags (a.index i) = b.index (s.tags i))
    (paths : ∀ i, a.component i = b.component (s.tags i)) :
    comp t.hom a = comp b s.hom := by
  apply ext tags
  intro i
  exact (id_last _ _ (a.target i)).trans ((paths i).trans
    (id_first _ _ ((s.keeps i).trans (b.source _).symm)).symm)

end Retag

def unit : Family Empty := ofTree .empty

def braider (f : Family I) (g : Family J) : Retag (merge f g) (merge g f) :=
  ⟨Equiv.sumComm I J, by rintro (i | j) <;> rfl⟩

def associator (f : Family I) (g : Family J) (h : Family K) :
    Retag (merge (merge f g) h) (merge f (merge g h)) :=
  ⟨Equiv.sumAssoc I J K, by rintro ((i | j) | k) <;> rfl⟩

def leftUnitor (f : Family I) : Retag (merge unit f) f :=
  ⟨Equiv.emptySum Empty I, by rintro (e | i); exact e.elim; rfl⟩

def rightUnitor (f : Family I) : Retag (merge f unit) f :=
  ⟨Equiv.sumEmpty I Empty, by rintro (i | e); rfl; exact e.elim⟩

-- ALIGN: ATLAS-HORIZONTAL-SUM-SYMMETRY.
theorem symmetry (f : Family I) (g : Family J) :
    comp (braider g f).hom (braider f g).hom = identity (merge f g) :=
  (braider f g).hom_inv

-- ALIGN: ATLAS-HORIZONTAL-SUM-IDENTITY.
theorem pair_identity (f : Family I) (g : Family J) :
    pair (identity f) (identity g) = identity (merge f g) := by
  apply ext <;> rintro (i | j) <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-COMPOSITION.
theorem pair_comp (a : NativeHom f g) (b : NativeHom h k)
    (c : NativeHom g m) (d : NativeHom k n) :
    comp (pair c d) (pair a b) = pair (comp c a) (comp d b) := by
  apply ext <;> rintro (i | j) <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-BRAIDER-NATURALITY.
theorem braider_naturality (a : NativeHom f g) (b : NativeHom h k) :
    comp (braider g k).hom (pair a b) = comp (pair b a) (braider f h).hom := by
  apply Retag.naturality <;> rintro (i | j) <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-ASSOCIATOR-NATURALITY.
theorem associator_naturality (a : NativeHom f g) (b : NativeHom h k) (c : NativeHom m n) :
    comp (associator g k n).hom (pair (pair a b) c) =
      comp (pair a (pair b c)) (associator f h m).hom := by
  apply Retag.naturality <;> rintro ((i | j) | t) <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-LEFT-NATURALITY.
theorem leftUnitor_naturality (a : NativeHom f g) :
    comp (leftUnitor g).hom (pair (identity unit) a) = comp a (leftUnitor f).hom := by
  apply Retag.naturality <;> rintro (e | i) <;> first | exact e.elim | rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-RIGHT-NATURALITY.
theorem rightUnitor_naturality (a : NativeHom f g) :
    comp (rightUnitor g).hom (pair a (identity unit)) = comp a (rightUnitor f).hom := by
  apply Retag.naturality <;> rintro (i | e) <;> first | exact e.elim | rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-PENTAGON.
theorem pentagon (f : Family I) (g : Family J) (h : Family K) (k : Family L) :
    comp (pair (identity f) (associator g h k).hom)
      (comp (associator f (merge g h) k).hom (pair (associator f g h).hom (identity k))) =
    comp (associator f g (merge h k)).hom (associator (merge f g) h k).hom := by
  apply ext <;> rintro (((i | j) | t) | l) <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-TRIANGLE.
theorem triangle (f : Family I) (g : Family J) :
    comp (pair (identity f) (leftUnitor g).hom) (associator f unit g).hom =
      pair (rightUnitor f).hom (identity g) := by
  apply ext <;> rintro ((i | e) | j) <;> first | exact e.elim | rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-FORWARD-HEXAGON.
theorem hexagon_forward (f : Family I) (g : Family J) (h : Family K) :
    comp (associator g h f).hom (comp (braider f (merge g h)).hom (associator f g h).hom) =
      comp (pair (identity g) (braider f h).hom)
        (comp (associator g f h).hom (pair (braider f g).hom (identity h))) := by
  apply ext <;> rintro ((i | j) | t) <;> rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-REVERSE-HEXAGON.
theorem hexagon_reverse (f : Family I) (g : Family J) (h : Family K) :
    comp (associator h f g).inv (comp (braider (merge f g) h).hom (associator f g h).inv) =
      comp (pair (braider f h).hom (identity g))
        (comp (associator f h g).inv (pair (identity f) (braider g h).hom)) := by
  apply ext <;> rintro (i | (j | t)) <;> rfl

open CategoryTheory Datra.Semantics

/-- The interpreted merge and the merge of the interpretations agree
by a theorem. Compare the arrows across that equality at every tag. -/
private theorem matchesArrow {X Y X' Y' : StableAtlasFamily}
    (a : X ⟶ Y) (b : X' ⟶ Y') (source : X = X') (target : Y = Y')
    (selected : ∀ i j, HEq i j → HEq (a.index i) (b.index j) ∧
      HEq (a.component i) (b.component j)) : HEq a b := by
  subst X' Y'
  apply heq_of_eq
  apply StableAtlasFamilyHom.ext
  · exact funext fun i => eq_of_heq (selected i i HEq.rfl).1
  · exact fun i => (selected i i HEq.rfl).2

-- ALIGN: ATLAS-HORIZONTAL-SUM-OBJECT.
theorem merge_retains (f : Family I) (g : Family J) :
    (merge f g).tree = .merge f.tree g.tree ∧
    (merge f g).indices = f.indices.sumDominions g.indices ∧
    (merge f g).component = Sum.elim f.component g.component ∧
    (merge f g).interpret = stableAtlasMerge f.interpret g.interpret :=
  ⟨rfl, rfl, rfl, interpret_merge f g⟩

theorem interpret_unit : unit.interpret = stableAtlasUnit := by
  unfold unit Family.interpret stableAtlasUnit
  congr 1
  · funext e
    exact Empty.elim e

-- ALIGN: ATLAS-HORIZONTAL-SUM-INTERPRETATION.
theorem interpret_pair (a : NativeHom f g) (b : NativeHom h k) :
    HEq (pair a b).toHom.interpret (stableAtlasMergeHom a.toHom.interpret b.toHom.interpret) := by
  apply matchesArrow _ _ (interpret_merge f h) (interpret_merge g k)
  intro i j same
  cases eq_of_heq same
  cases i <;> exact ⟨HEq.rfl, HEq.rfl⟩

/-- The public arrow API normalizes the family syntax when composing.
Compare its interpretation, since normalization can regroup primitives. -/
-- ALIGN: ATLAS-HORIZONTAL-SUM-NORMALIZED-COMPOSITION.
theorem interpret_pair_compose {F G H P Q R : Object}
    (a : Path F G) (b : Path P Q) (c : Path G H) (d : Path Q R) :
    HEq (pair (runPath (AtlasHom.composeAtlasHoms c a))
          (runPath (AtlasHom.composeAtlasHoms d b))).toHom.interpret
      (stableAtlasMergeHom (runPath a).toHom.interpret (runPath b).toHom.interpret ≫
       stableAtlasMergeHom (runPath c).toHom.interpret (runPath d).toHom.interpret) := by
  have action := interpret_pair (runPath (AtlasHom.composeAtlasHoms c a))
    (runPath (AtlasHom.composeAtlasHoms d b))
  rw [interpret_path_compose, interpret_path_compose] at action
  refine action.trans (heq_of_eq ?_)
  apply StableAtlasFamilyHom.ext
  · funext i
    cases i <;> rfl
  · rintro (i | j) <;> exact HEq.rfl

-- ALIGN: ATLAS-HORIZONTAL-SUM-BRAIDER.
theorem interpret_braider (f : Family I) (g : Family J) :
    HEq (braider f g).hom.toHom.interpret (stableAtlasBraidingHom f.interpret g.interpret) := by
  apply matchesArrow _ _ (interpret_merge f g) (interpret_merge g f)
  intro i j same
  cases eq_of_heq same
  cases i <;> exact ⟨HEq.rfl, HEq.rfl⟩

-- ALIGN: ATLAS-HORIZONTAL-SUM-ASSOCIATOR.
theorem interpret_associator (f : Family I) (g : Family J) (h : Family K) :
    HEq (associator f g h).hom.toHom.interpret
        (stableAtlasAssociatorHom f.interpret g.interpret h.interpret) ∧
    HEq (associator f g h).inv.toHom.interpret
        (stableAtlasAssociatorInv f.interpret g.interpret h.interpret) := by
  constructor <;> apply matchesArrow _ _ (by simp only [interpret_merge]) (by simp only [interpret_merge])
  · intro i j same
    cases eq_of_heq same
    rcases i with (i | j) | t <;> exact ⟨HEq.rfl, HEq.rfl⟩
  · intro i j same
    cases eq_of_heq same
    rcases i with i | (j | t) <;> exact ⟨HEq.rfl, HEq.rfl⟩

-- ALIGN: ATLAS-HORIZONTAL-SUM-LEFT-UNIT.
theorem interpret_leftUnitor (f : Family I) :
    HEq (leftUnitor f).hom.toHom.interpret (stableAtlasLeftUnitorHom f.interpret) ∧
    HEq (leftUnitor f).inv.toHom.interpret (stableAtlasLeftUnitorInv f.interpret) := by
  have source : (merge unit f).interpret = stableAtlasMerge stableAtlasUnit f.interpret := by
    rw [interpret_merge, interpret_unit]
  constructor
  · apply matchesArrow _ _ source rfl
    intro i j same
    cases eq_of_heq same
    rcases i with e | i
    · exact e.elim
    · exact ⟨HEq.rfl, HEq.rfl⟩
  · apply matchesArrow _ _ rfl source
    intro i j same
    cases eq_of_heq same
    exact ⟨HEq.rfl, HEq.rfl⟩

-- ALIGN: ATLAS-HORIZONTAL-SUM-RIGHT-UNIT.
theorem interpret_rightUnitor (f : Family I) :
    HEq (rightUnitor f).hom.toHom.interpret (stableAtlasRightUnitorHom f.interpret) ∧
    HEq (rightUnitor f).inv.toHom.interpret (stableAtlasRightUnitorInv f.interpret) := by
  have source : (merge f unit).interpret = stableAtlasMerge f.interpret stableAtlasUnit := by
    rw [interpret_merge, interpret_unit]
  constructor
  · apply matchesArrow _ _ source rfl
    intro i j same
    cases eq_of_heq same
    rcases i with i | e
    · exact ⟨HEq.rfl, HEq.rfl⟩
    · exact e.elim
  · apply matchesArrow _ _ rfl source
    intro i j same
    cases eq_of_heq same
    exact ⟨HEq.rfl, HEq.rfl⟩

end Datra.Executable.AtlasHorizontalSum
