import Executable.Atlas.Confederation

/-! Canonical family arrows retain the native path at the selected tag.
The target equations use the same tag map that the caller observes. -/

namespace Datra.Executable.AtlasConfederation.NativeHom

variable {I J K : Type}
variable {f : Family I} {g : Family J} {h : Family K}

def singleton (x y : Atlas) (a : Atlas.StableCoalitionSyntax.Syntax x y) :
    NativeHom (ofTree (.atom (atlasWitness x))) (ofTree (.atom (atlasWitness y))) :=
  ⟨id, fun _ => ComponentPath.primitive (atlasWitness x) (atlasWitness y) a,
    fun _ => rfl, fun _ => rfl⟩

-- ALIGN: ATLAS-CONFEDERATION-SINGLETON-ARROW.
theorem singleton_component (x y : Atlas) (a : Atlas.StableCoalitionSyntax.Syntax x y) :
    (singleton x y a).index () = () ∧
    (singleton x y a).component () = ComponentPath.primitive (atlasWitness x) (atlasWitness y) a ∧
    (singleton x y a).toHom.component () = .primitive (Atlas.StableCoalitionSyntax.toStable a) :=
  ⟨rfl, rfl, rfl⟩

def left (f : Family I) (g : Family J) : NativeHom f (merge f g) :=
  ⟨Sum.inl, fun i => ComponentPath.identity (f.component i), fun _ => rfl, fun _ => rfl⟩

def right (f : Family I) (g : Family J) : NativeHom g (merge f g) :=
  ⟨Sum.inr, fun j => ComponentPath.identity (g.component j), fun _ => rfl, fun _ => rfl⟩

-- ALIGN: ATLAS-CONFEDERATION-LEFT-ARROW.
theorem left_component (f : Family I) (g : Family J) (i : I) :
    (left f g).index i = Sum.inl i ∧
    (left f g).component i = ComponentPath.identity (f.component i) ∧
    (left f g).toHom = Hom.left f g := ⟨rfl, rfl, rfl⟩

-- ALIGN: ATLAS-CONFEDERATION-RIGHT-ARROW.
theorem right_component (f : Family I) (g : Family J) (j : J) :
    (right f g).index j = Sum.inr j ∧
    (right f g).component j = ComponentPath.identity (g.component j) ∧
    (right f g).toHom = Hom.right f g := ⟨rfl, rfl, rfl⟩

variable {L : Type} {k : Family L}

def pair (a : NativeHom f g) (b : NativeHom h k) : NativeHom (merge f h) (merge g k) where
  index := Sum.map a.index b.index
  component := Sum.elim a.component b.component
  source
    | .inl i => a.source i
    | .inr j => b.source j
  target
    | .inl i => a.target i
    | .inr j => b.target j

-- ALIGN: ATLAS-CONFEDERATION-PAIRED-ARROWS.
theorem pair_components (a : NativeHom f g) (b : NativeHom h k) :
    (∀ i, (pair a b).index (.inl i) = .inl (a.index i) ∧ (pair a b).component (.inl i) = a.component i) ∧
    (∀ j, (pair a b).index (.inr j) = .inr (b.index j) ∧ (pair a b).component (.inr j) = b.component j) ∧
    (pair a b).toHom = Hom.pair a.toHom b.toHom := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
  unfold toHom Hom.pair
  congr 1
  funext i
  cases i <;> rfl

/-- A separately supplied target has to agree on each tag actually reached
by its branch. Testing the family sizes would miss a changed witness. -/
-- ALIGN: ATLAS-CONFEDERATION-PAIRED-TARGETS.
theorem pair_targets (a : NativeHom f g) (b : NativeHom h k)
    (first : Family J) (second : Family L) :
    (∀ i, ((pair a b).component i).target = (merge first second).component ((pair a b).index i)) ↔
      (∀ i, g.component (a.index i) = first.component (a.index i)) ∧
      (∀ j, k.component (b.index j) = second.component (b.index j)) := by
  constructor
  · intro agree
    exact ⟨fun i => (a.target i).symm.trans (agree (.inl i)),
      fun j => (b.target j).symm.trans (agree (.inr j))⟩
  · rintro ⟨l, r⟩ (i | j)
    · exact (a.target i).trans (l i)
    · exact (b.target j).trans (r j)

end Datra.Executable.AtlasConfederation.NativeHom
