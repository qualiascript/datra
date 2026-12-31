import DatraTopology.Basic

/-!
# Descent for argument omissions

Forcing every omission to cover makes the fully optional contexts decisive.
On a fixed set of slots, split covers instead keep each required slot visible.
-/

namespace Datra.Topology

open CategoryTheory Opposite

section Omission

variable {C : Type*} [Category C] (K : C ⥤ Type*) (D : ∀ X, Set (K.obj X))
    (h : PersistentDefaults K D)
include h

/-- The least topology in which every omission sieve covers. -/
def omissionTopology : GrothendieckTopology C :=
  topologyFromObjects (fun X => ∀ i : K.obj X, i ∈ D X)

/-- Asking to omit every position leaves precisely the fully optional sources. -/
theorem omission_cover_iff {Y : C} (S : Sieve Y) :
    S ∈ omissionTopology K D Y ↔ omissionSieve K D h (Y := Y) Set.univ ≤ S := by
  constructor
  · intro hs X f hf
    exact hs X (fun i => hf (Set.mem_univ (K.map f i))) f
  · intro hs X hx f
    exact hs f (fun {i} _ => hx i)

theorem omission_covers {Y : C} (U : Set (K.obj Y)) :
    omissionSieve K D h U ∈ omissionTopology K D Y :=
  fun _ hx _ {_} _ => hx _

/-- Universal property, without any assumption that the context category has pullbacks. -/
theorem omissionTopology_le_iff (J : GrothendieckTopology C) :
    omissionTopology K D ≤ J ↔
      ∀ (Y : C) (U : Set (K.obj Y)), omissionSieve K D h U ∈ J Y := by
  constructor
  · intro le Y U
    exact le Y (omission_covers K D h U)
  · intro all Y S hs
    exact J.superset_covering ((omission_cover_iff K D h S).mp hs) (all Y Set.univ)

/-- Descent only needs to be checked for the request to omit everything. -/
theorem omission_isSheaf_iff (F : Cᵒᵖ ⥤ Type*) :
    Presieve.IsSheaf (omissionTopology K D) F ↔
      ∀ Y, Presieve.IsSheafFor F (omissionSieve K D h (Y := Y) Set.univ).arrows := by
  constructor
  · intro hs Y
    exact hs _ (omission_covers K D h Set.univ)
  · intro test Y S hs
    apply Presieve.isSheafFor_subsieve F (S := omissionSieve K D h (Y := Y) Set.univ)
      ((omission_cover_iff K D h S).mp hs)
    intro X f
    rw [omissionSieve_pullback, Set.preimage_univ]
    exact test X

end Omission

/-! ### Pure restrictions of a fixed signature -/

namespace Signature

universe u v
variable {I : Type u} (D : Set I)

/-- A context is a subset of the positions of a single signature. -/
def slots (I : Type u) : Set I ⥤ Type u where
  obj X := X
  map f i := ⟨i.val, leOfHom f i.property⟩

def defaults (X : Set I) : Set ((slots I).obj X) := {i | i.val ∈ D}

theorem persistent : PersistentDefaults (slots I) (defaults D) := by
  intro X Y f i hi
  exact hi

/-- A request to omit all positions leaves just the optional part. -/
def optionalPart (X : Set I) : X ∩ D ⟶ X := homOfLE Set.inter_subset_left

theorem omitAll_eq (X : Set I) :
    omissionSieve (slots I) (defaults D) (persistent D) (Y := X) Set.univ =
      Sieve.generate (Presieve.singleton (optionalPart D X)) := by
  apply le_antisymm
  · intro Y f hf
    have sub : Y ⊆ X ∩ D := fun i hi =>
      ⟨leOfHom f hi, @hf ⟨i, hi⟩ trivial⟩
    exact ⟨_, homOfLE sub, _, Presieve.singleton_self _, Subsingleton.elim _ _⟩
  · rw [Sieve.generate_le_iff]
    intro Y f hf
    cases hf
    exact fun {i} _ => i.property.2

/-- A sheaf for unrestricted omissions can recover every section uniquely
from its restriction to the optional positions. -/
theorem isSheaf_iff (F : (Set I)ᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (omissionTopology (slots I) (defaults D)) F ↔
      ∀ X, Function.Bijective (F.map (optionalPart D X).op) := by
  rw [omission_isSheaf_iff _ _ (persistent D)]
  apply forall_congr'
  intro X
  rw [omitAll_eq, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_singleton]
  constructor
  · intro h
    apply (Function.bijective_iff_existsUnique _).mpr
    intro x
    exact h x (fun p q _ => by rw [Subsingleton.elim p q])
  · intro h x _
    exact (Function.bijective_iff_existsUnique _).mp h x

/-- Keep explicit values at every visible slot, including overrides. -/
def assignments (R : I → Type v) : (Set I)ᵒᵖ ⥤ Type (max u v) where
  obj X := ∀ i : X.unop, R i.val
  map f a i := a ⟨i.val, leOfHom f.unop i.property⟩

/-- A single required Boolean argument already refutes uniqueness. -/
theorem requiredBool_not_sheaf :
    ¬ Presieve.IsSheaf (omissionTopology (slots Unit) (defaults ∅))
      (assignments (fun _ : Unit => Bool)) := by
  intro hs
  have inj := ((isSheaf_iff ∅ _).mp hs Set.univ).injective
  have eq := inj (a₁ := fun _ => true) (a₂ := fun _ => false)
    (by funext i; exact False.elim i.property.2)
  have bad : true = false := congrFun eq ⟨(), trivial⟩
  contradiction

/-- The topology testing contexts with at most one required argument.
All optional arguments may be visible in each test. -/
def splitTopology : GrothendieckTopology (Set I) :=
  topologyFromObjects (fun X => (X \ D).Subsingleton)

/-- A local view may use any one of the indicated omissions. -/
def omissionFamily {A : Type*} {X : Set I} (U : A → Set X) : Sieve X where
  arrows _ f := ∃ a, omissionSieve (slots I) (defaults D) (persistent D) (U a) f
  downward_closed := by
    rintro _ _ _ ⟨a, ha⟩ g
    exact ⟨a, Sieve.downward_closed _ ha g⟩

/-- A family covers exactly when it is inhabited and every required
position is retained in at least one view. -/
theorem family_covers_iff {A : Type*} {X : Set I} (U : A → Set X) :
    omissionFamily D U ∈ splitTopology D X ↔
      Nonempty A ∧ ∀ i : X, i.val ∉ D → ∃ a, i ∉ U a := by
  constructor
  · intro hs
    constructor
    · obtain ⟨a, _⟩ := hs ∅ (by simp) (homOfLE (Set.empty_subset X))
      exact ⟨a⟩
    · intro i hi
      have small : ({i.val} \ D : Set I).Subsingleton :=
        (Set.subsingleton_singleton).anti Set.diff_subset
      obtain ⟨a, ha⟩ := hs {i.val} small (homOfLE (Set.singleton_subset_iff.mpr i.property))
      exact ⟨a, fun h => hi (@ha ⟨i.val, rfl⟩ h)⟩
  · rintro ⟨⟨a₀⟩, keeps⟩ Y small f
    by_cases h : ∃ i, i ∈ Y \ D
    · obtain ⟨i, hi⟩ := h
      obtain ⟨a, ha⟩ := keeps ⟨i, leOfHom f hi.1⟩ hi.2
      refine ⟨a, ?_⟩
      intro j hj
      change j.val ∈ D
      by_contra hD
      have e : (slots I).map f j = (⟨i, leOfHom f hi.1⟩ : X) :=
        Subtype.ext (small ⟨j.property, hD⟩ hi)
      exact ha (e ▸ (show (slots I).map f j ∈ U a from hj))
    · refine ⟨a₀, ?_⟩
      intro j _
      change j.val ∈ D
      exact by_contra fun hj => h ⟨j.val, j.property, hj⟩

/-- Keep the optional block and at most one additional position. The
`none` index supplies a view even for an empty signature. -/
def splitRequests (X : Set I) (a : Option X) : Set X := {i | some i ≠ a}

theorem splitRequests_mem_iff {X Y : Set I} (f : Y ⟶ X) :
    omissionFamily D (splitRequests X) f ↔ (Y \ D).Subsingleton := by
  constructor
  · rintro ⟨a, ha⟩
    have only : ∀ i : I, ∀ hi : i ∈ Y \ D, some (⟨i, leOfHom f hi.1⟩ : X) = a := by
      intro i hi
      by_contra neq
      exact hi.2 (@ha ⟨i, hi.1⟩ neq)
    intro i hi j hj
    exact congrArg Subtype.val (Option.some.inj ((only i hi).trans (only j hj).symm))
  · intro small
    have cover := (family_covers_iff D (splitRequests X)).mpr
      ⟨⟨none⟩, fun i _ => ⟨some i, fun h => h rfl⟩⟩
    exact cover Y small f

/-- This one family generates the minimum covering sieve at each context. -/
theorem split_cover_iff {X : Set I} (S : Sieve X) :
    S ∈ splitTopology D X ↔ omissionFamily D (splitRequests X) ≤ S :=
  ⟨fun hs _ f hf => hs _ ((splitRequests_mem_iff D f).mp hf) f,
   fun sub _ small f => sub f ((splitRequests_mem_iff D f).mpr small)⟩

/-- Checking the canonical split requests suffices for descent. -/
theorem split_isSheaf_iff (F : (Set I)ᵒᵖ ⥤ Type v) :
    Presieve.IsSheaf (splitTopology D) F ↔
      ∀ X, Presieve.IsSheafFor F (omissionFamily D (splitRequests X)).arrows := by
  have minimal (X : Set I) := (split_cover_iff D (omissionFamily D (splitRequests X))).mpr le_rfl
  constructor
  · exact fun h X => h _ (minimal X)
  · intro h X S hs
    apply Presieve.isSheafFor_subsieve F (S := omissionFamily D (splitRequests X))
      ((split_cover_iff D S).mp hs)
    intro Y f
    have eq : (omissionFamily D (splitRequests X)).pullback f =
        omissionFamily D (splitRequests Y) := by
      apply Sieve.ext
      intro Z g
      rw [Sieve.pullback_apply, splitRequests_mem_iff, splitRequests_mem_iff]
    rw [eq]
    exact h Y

end Signature

end Datra.Topology
