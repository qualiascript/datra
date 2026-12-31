import DatraTopology.Arguments

/-!
# Assignment descent with prerequisites

Positions are partially ordered by dependency. A view is a lower set.
A slot has an ambient carrier and a predicate on values that can inspect
the entire strict prefix. Only valid prefixes enter the descent criterion.
-/

namespace Datra.Topology.Dependent

open CategoryTheory Datra.Executable
open LowerSet (Iic Iio)

universe u v
variable {I : Type u} [PartialOrder I] {V : I → Type v}

abbrev Values (V : I → Type v) (X : LowerSet I) := ∀ i : I, i ∈ X → V i
abbrev Rule (V : I → Type v) := ∀ i : I, Values V (Iio i) → V i → Prop

variable (R : Rule V)

/-- A complete well-typed assignment in a prerequisite-closed context. -/
structure Call (X : LowerSet I) where
  val : Values V X
  valid : ∀ i (hi : i ∈ X), R i (fun j hj => val j (X.lower (le_of_lt hj) hi)) (val i hi)

variable {R} {X Y Z : LowerSet I}

@[ext] theorem Call.ext {a b : Call R X} (h : ∀ i hi, a.val i hi = b.val i hi) : a = b := by
  cases a
  cases b
  congr
  exact funext fun i => funext (h i)

def Call.restrict (a : Call R X) (h : Y ≤ X) : Call R Y where
  val i hi := a.val i (h hi)
  valid i hi := a.valid i (h hi)

def assignments (R : Rule V) : (LowerSet I)ᵒᵖ ⥤ Type (max u v) where
  obj X := Call R X.unop
  map f a := a.restrict (leOfHom f.unop)

/-- Changing earlier arguments can change this type. -/
def Fiber {i : I} (b : Call R (Iio i)) := {v : V i // R i b.val v}

def Inferable (R : Rule V) (i : I) : Prop :=
  ∀ b : Call R (Iio i), Nonempty (SingletonDominion (Fiber b))

def view {i : I} (hi : i ∈ X) : Iic i ⟶ X := homOfLE (LowerSet.Iic_le.mpr hi)

def boundary (i : I) : Iio i ⟶ Iic i :=
  homOfLE (fun _ hj => le_of_lt hj)

/-- Observe a position with all its prerequisites unless it is forced
for every legal assignment of those prerequisites. -/
def assignmentTopology (R : Rule V) : GrothendieckTopology (LowerSet I) :=
  topologyFromObjects (fun Y => ∃ i : I, Y = Iic i ∧ ¬ Inferable R i)

theorem cover_iff (S : Sieve X) :
    S ∈ assignmentTopology R X ↔ ∀ i (hi : i ∈ X), ¬ S (view hi) → Inferable R i := by
  constructor
  · intro hs i hi hidden
    by_contra no
    exact hidden (hs _ ⟨i, rfl, no⟩ (view hi))
  · rintro h _ ⟨i, rfl, no⟩ f
    have hi := LowerSet.Iic_le.mp (leOfHom f)
    by_contra hidden
    exact no (h i hi (by rwa [Subsingleton.elim (view hi) f]))

section Reconstruction

/-- Pointwise constraints imposed by the local views. -/
def Fits (P : ∀ i, V i → Prop) (a : Call R X) : Prop :=
  ∀ i (hi : i ∈ X), P i (a.val i hi)

variable (P : ∀ i, V i → Prop)

/-- Unique solutions on principal views agree on their overlaps. -/
theorem assemble (localSol : ∀ i, i ∈ X → ∃! a : Call R (Iic i), Fits P a) :
    ∃! a : Call R X, Fits P a := by
  choose a good unique using fun i hi => show ∃ a : Call R (Iic i), Fits P a ∧ ∀ b, Fits P b → b = a from localSol i hi
  let val : Values V X := fun i hi => (a i hi).val i le_rfl
  have agree (i : I) (hi : i ∈ X) (j : I) (hj : j < i) :
      val j (X.lower hj.le hi) = (a i hi).val j hj.le := by
    have sub : Iic j ≤ Iic i := fun _ hk => le_trans hk hj.le
    have eq := unique j (X.lower hj.le hi) ((a i hi).restrict sub)
      (fun k hk => good i hi k (sub hk))
    exact congrArg (fun t => t.val j le_rfl) eq.symm
  have valid : ∀ i (hi : i ∈ X), R i (fun j hj => val j (X.lower (le_of_lt hj) hi)) (val i hi) := by
    intro i hi
    rw [show (fun j (hj : j ∈ Iio i) => val j (X.lower (le_of_lt hj) hi)) =
      (fun j hj => (a i hi).val j (le_of_lt hj)) from funext fun j => funext (agree i hi j)]
    exact (a i hi).valid i le_rfl
  refine ⟨⟨val, valid⟩, fun i hi => good i hi i le_rfl, ?_⟩
  intro b hb
  apply Call.ext
  intro i hi
  have sub := LowerSet.Iic_le.mpr hi
  have eq := unique i hi (b.restrict sub) (fun j hj => hb j (sub hj))
  exact congrArg (fun t => t.val i le_rfl) eq

end Reconstruction

variable {i : I}

def prerequisites (a : Call R (Iic i)) : Call R (Iio i) := a.restrict (leOfHom (boundary i))

/-- Adjoin an accepted value to its exact prerequisite assignment. -/
noncomputable def extend (b : Call R (Iio i)) (v : Fiber b) : Call R (Iic i) := by
  classical
  let a : Values V (Iic i) := fun j hj =>
    if h : j = i then h.symm ▸ v.val else b.val j (lt_of_le_of_ne hj h)
  have earlier (j) (hj : j < i) : a j hj.le = b.val j hj := dif_neg hj.ne
  refine ⟨a, ?_⟩
  intro j hj
  rcases lt_or_eq_of_le (show j ≤ i from hj) with h | rfl
  · have e : (fun k (hk : k ∈ Iio j) => a k (le_trans (le_of_lt hk) hj)) =
        (fun k hk => b.val k (lt_trans hk h)) :=
      funext fun k => funext fun hk => earlier k (lt_trans hk h)
    rw [e, earlier j h]
    exact b.valid j h
  · have e : (fun k (hk : k ∈ Iio j) => a k (le_of_lt hk)) = b.val :=
      funext fun k => funext (earlier k)
    rw [e]
    simpa only [a, dif_pos rfl] using v.property

@[simp] theorem extend_prefix (b : Call R (Iio i)) (v : Fiber b) :
    prerequisites (extend b v) = b := by
  apply Call.ext
  intro j hj
  exact dif_neg (ne_of_lt hj)

@[simp] theorem extend_top (b : Call R (Iio i)) (v : Fiber b) :
    (extend b v).val i le_rfl = v.val := by
  simp [extend]

def last (a : Call R (Iic i)) : Fiber (prerequisites a) := ⟨a.val i le_rfl, a.valid i le_rfl⟩

theorem extend_last (a : Call R (Iic i)) : extend (prerequisites a) (last a) = a := by
  apply Call.ext
  intro j hj
  rcases lt_or_eq_of_le (show j ≤ i from hj) with h | rfl
  · exact congrArg (fun t => t.val j h) (extend_prefix (prerequisites a) (last a))
  · rw [extend_top]; rfl

/-- A hidden position has a unique extension over each valid prefix. -/
theorem inferable_iff_bijective :
    Inferable R i ↔ Function.Bijective (prerequisites (R := R) (i := i)) := by
  constructor
  · intro cert
    constructor
    · intro a b eq
      rw [← extend_last a, ← extend_last b]
      generalize last a = v
      generalize last b = w
      revert v w
      generalize prerequisites a = x at *
      generalize prerequisites b = y at *
      subst y
      intro v w
      rw [(cert x).some.unique v, (cert x).some.unique w]
    · exact fun b => ⟨extend b (cert b).some.value, extend_prefix _ _⟩
  · intro bij b
    obtain ⟨a, rfl⟩ := bij.surjective b
    refine ⟨⟨last a, ?_⟩⟩
    intro w
    have e := bij.injective (extend_prefix (prerequisites a) w)
    apply Subtype.ext
    exact (extend_top _ w).symm.trans (congrArg (fun t => t.val i le_rfl) e)


/-- A missing principal view forces its whole boundary to cover after base change. -/
theorem topology_le_of_descent {J : GrothendieckTopology (LowerSet I)}
    (h : Presieve.IsSheaf J (assignments R)) : J ≤ assignmentTopology R := by
  intro X S hs
  apply (cover_iff S).mpr
  intro i hi hidden
  have cover : Sieve.generate (Presieve.singleton (boundary i)) ∈ J (Iic i) := by
    apply J.superset_covering _ (J.pullback_stable (view hi) hs)
    intro Y f hf
    have sub : Y ≤ Iio i := by
      intro j hj
      apply lt_of_le_of_ne (show j ≤ i from leOfHom f hj)
      intro e
      subst j
      apply hidden
      have mem := S.downward_closed (show S (f ≫ view hi) from hf) (view hj)
      rwa [Subsingleton.elim (view hj ≫ f ≫ view hi) (view hi)] at mem
    exact ⟨_, homOfLE sub, _, Presieve.singleton_self _, Subsingleton.elim _ _⟩
  have desc := (Presieve.isSheafFor_iff_generate (Presieve.singleton (boundary i))).mpr (h _ cover)
  apply inferable_iff_bijective.mpr
  apply (Function.bijective_iff_existsUnique _).mpr
  intro b
  exact (Presieve.isSheafFor_singleton.mp desc) b (fun p q _ => by rw [Subsingleton.elim p q])

/-- Reconstruct by well-founded induction. A visible view is read directly.
For a hidden one, first glue the predecessors and then extend uniquely. -/
theorem assignments_descent [WellFoundedLT I] (R : Rule V) :
    Presieve.IsSheaf (assignmentTopology R) (assignments R) := by
  intro X S hs x hx
  let P : ∀ i, V i → Prop := fun i v =>
    ∀ (Y : LowerSet I) (f : Y ⟶ X) (hf : S f) (hi : i ∈ Y), v = (x f hf).val i hi
  have principal : ∀ i, i ∈ X → ∃! a : Call R (Iic i), Fits P a := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      by_cases seen : S (view hi)
      · refine ⟨x (view hi) seen, ?_, ?_⟩
        · intro j hj Y f hf hjY
          have eq := hx (view hj) (view hjY) seen hf (Subsingleton.elim _ _)
          exact congrArg (fun t : Call R (Iic j) => t.val j le_rfl) eq
        · intro b hb
          exact Call.ext (fun j hj => hb j hj _ (view hi) seen hj)
      · have forced := (cover_iff S).mp hs i hi seen
        obtain ⟨b, hb, unique⟩ := assemble (X := Iio i) (R := R) P
          (fun j hj => ih j hj (X.lower (le_of_lt hj) hi))
        have bij := inferable_iff_bijective.mp forced
        obtain ⟨a, rfl⟩ := bij.surjective b
        refine ⟨a, ?_, ?_⟩
        · intro j hj
          rcases lt_or_eq_of_le (show j ≤ i from hj) with lt | rfl
          · exact hb j lt
          · intro Y f hf hjY
            have bad := S.downward_closed hf (view hjY)
            rw [Subsingleton.elim (view hjY ≫ f) (view hi)] at bad
            exact False.elim (seen bad)
        · intro c hc
          exact bij.injective (unique (prerequisites c) (fun j hj => hc j (le_of_lt hj)))
  obtain ⟨a, ha, unique⟩ := assemble P principal
  refine ⟨a, ?_, ?_⟩
  · intro Y f hf
    exact Call.ext (fun i hi => ha i (leOfHom f hi) Y f hf hi)
  · intro b hb
    apply unique
    intro i _ Y f hf hi
    exact congrArg (fun t : Call R Y => t.val i hi) (hb f hf)

/-- The finest topology admitting descent for this dependent signature. -/
theorem assignments_isSheaf_iff_le [WellFoundedLT I] (R : Rule V)
    (J : GrothendieckTopology (LowerSet I)) :
    Presieve.IsSheaf J (assignments R) ↔ J ≤ assignmentTopology R :=
  ⟨topology_le_of_descent, fun le _ S hs => assignments_descent R S (le _ hs)⟩

end Datra.Topology.Dependent
