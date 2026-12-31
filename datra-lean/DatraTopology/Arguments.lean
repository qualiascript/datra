import DatraTopology.Omission
import Executable.Atlas.TotalMap

/-!
# The finest topology for matched assignments

The accepted carrier of a position is its full type of possible values.
A default is a preferred value. A singleton certificate proves uniqueness.
-/

namespace Datra.Topology.Signature

open CategoryTheory Datra.Executable

universe u v
variable {I : Type u} (R : I → Type v)

def view {X : Set I} (i : X) : ({i.val} : Set I) ⟶ X :=
  homOfLE (Set.singleton_subset_iff.mpr i.property)

/-- Test exactly the singleton contexts without a unique accepted value. -/
def assignmentTopology : GrothendieckTopology (Set I) :=
  topologyFromObjects (fun Y => ∃ i : I, Y = {i} ∧ ¬ Nonempty (SingletonDominion (R i)))

theorem assignment_cover_iff {X : Set I} (S : Sieve X) :
    S ∈ assignmentTopology R X ↔
      ∀ i : X, ¬ S (view i) → Nonempty (SingletonDominion (R i.val)) := by
  constructor
  · intro h i hi
    by_contra no
    exact hi (h _ ⟨i.val, rfl, no⟩ (view i))
  · rintro h _ ⟨i, rfl, no⟩ f
    let j : X := ⟨i, leOfHom f (Set.mem_singleton i)⟩
    by_contra hf
    exact no (h j (by rwa [Subsingleton.elim (view j) f]))

/-- Read each visible coordinate from its singleton view and recover each
invisible one from its certificate. Compatibility verifies the result. -/
theorem assignments_descent : Presieve.IsSheaf (assignmentTopology R) (assignments R) := by
  classical
  intro X S hs x hx
  have cert := (assignment_cover_iff R S).mp hs
  let a : ∀ i : X, R i.val := fun i =>
    if h : S (view i) then x (view i) h ⟨i.val, rfl⟩ else (cert i h).some.value
  refine ⟨a, ?_, ?_⟩
  · intro Y f hf
    funext i
    let j : X := ⟨i.val, leOfHom f i.property⟩
    let g : ({i.val} : Set I) ⟶ Y := view i
    have eq := hx.to_sieveCompatible f g hf
    have seen := S.downward_closed hf g
    rw [Subsingleton.elim (g ≫ f) (view j)] at eq seen
    change a j = x f hf i
    dsimp only [a]
    rw [dif_pos seen]
    exact congrFun eq ⟨i.val, rfl⟩
  · intro b hb
    funext i
    dsimp only [a]
    split
    · next hi => exact congrFun (hb (view i) hi) ⟨i.val, rfl⟩
    · next hi => exact (cert i hi).some.unique _

/-- If the empty context covers a single position, its unique empty
assignment must extend to exactly one value at that position. -/
theorem singleton_of_empty_cover {J : GrothendieckTopology (Set I)}
    (h : Presieve.IsSheaf J (assignments R)) (i : I)
    (cover : Sieve.generate (Presieve.singleton (homOfLE (Set.empty_subset ({i} : Set I)))) ∈
      J {i}) : Nonempty (SingletonDominion (R i)) := by
  let f := homOfLE (Set.empty_subset ({i} : Set I))
  have desc := (Presieve.isSheafFor_iff_generate (Presieve.singleton f)).mpr (h _ cover)
  let e : ∀ j : (∅ : Set I), R j.val := fun j => False.elim j.property
  obtain ⟨a, _, unique⟩ := (Presieve.isSheafFor_singleton.mp desc) e
    (fun p q _ => by rw [Subsingleton.elim p q])
  refine ⟨⟨a ⟨i, rfl⟩, ?_⟩⟩
  intro v
  let b : ∀ j : ({i} : Set I), R j.val := fun j => (show j.val = i from j.property).symm ▸ v
  have eq := unique b (by funext j; exact False.elim j.property)
  exact congrFun eq ⟨i, rfl⟩

/-- A topology admits descent for the assignment presheaf precisely when
it never hides an uncertified position. This includes empty carriers. -/
theorem assignments_isSheaf_iff_le (J : GrothendieckTopology (Set I)) :
    Presieve.IsSheaf J (assignments R) ↔ J ≤ assignmentTopology R := by
  constructor
  · intro h X S hs
    apply (assignment_cover_iff R S).mpr
    intro i hidden
    apply singleton_of_empty_cover R h i.val
    apply J.superset_covering _ (J.pullback_stable (view i) hs)
    intro Y g hg
    have empty : Y ⊆ ∅ := by
      intro j hj
      have e : j = i.val := leOfHom g hj
      subst j
      let k := homOfLE (Set.singleton_subset_iff.mpr hj)
      apply False.elim
      apply hidden
      have mem := S.downward_closed (show S (g ≫ view i) from hg) k
      rwa [Subsingleton.elim (k ≫ g ≫ view i) (view i)] at mem
    exact ⟨_, homOfLE empty, _, Presieve.singleton_self _, Subsingleton.elim _ _⟩
  · intro le X S hs
    exact assignments_descent R S (le X hs)

variable (D : Set I)

/-- Unrestricted omissions are sound exactly for signatures whose required
slots are all uniquely inferable. Optional slots may still be overridden. -/
theorem allOmissions_iff :
    Presieve.IsSheaf (omissionTopology (slots I) (defaults D)) (assignments R) ↔
      ∀ i : I, i ∉ D → Nonempty (SingletonDominion (R i)) := by
  rw [assignments_isSheaf_iff_le]
  constructor
  · intro le i hi
    let X : Set I := {i}
    let S := omissionSieve (slots I) (defaults D) (persistent D) (Y := X) Set.univ
    have cover : S ∈ assignmentTopology R X := le X (omission_covers _ _ _ _)
    exact (assignment_cover_iff R S).mp cover ⟨i, rfl⟩
      (fun seen => hi (@seen ⟨i, rfl⟩ trivial))
  · intro cert X S hs
    apply (assignment_cover_iff R S).mpr
    intro i hidden
    apply cert i.val
    intro hi
    apply hidden
    apply hs _ _ (view i)
    intro j
    change j.val ∈ D
    rwa [show j.val = i.val from j.property]

/-- Split requests need no assumption on the accepted carriers. -/
theorem assignments_isSheaf : Presieve.IsSheaf (splitTopology D) (assignments R) := by
  apply (assignments_isSheaf_iff_le R _).mpr
  intro X S hs
  apply (assignment_cover_iff R S).mpr
  intro i hidden
  exact False.elim (hidden (hs _ (Set.subsingleton_singleton.anti Set.diff_subset) (view i)))

/-- For inhabited families, precisely the required slots omitted by everyone
need certificates. A common optional slot can carry an explicit override. -/
theorem family_assignment_cover_iff {A : Type*} [Nonempty A] {X : Set I} (U : A → Set X) :
    omissionFamily D U ∈ assignmentTopology R X ↔
      ∀ i : X, i.val ∉ D → (∀ a, i ∈ U a) → Nonempty (SingletonDominion (R i.val)) := by
  rw [assignment_cover_iff]
  constructor
  · intro cert i req missing
    apply cert i
    rintro ⟨a, ha⟩
    exact req (@ha ⟨i.val, rfl⟩ (missing a))
  · intro cert i hidden
    have unseen (a : A) (h : i ∈ U a → i.val ∈ D) : False := by
      apply hidden
      refine ⟨a, ?_⟩
      intro j hj
      have eq : (slots I).map (view i) j = i := Subtype.ext j.property
      change j.val ∈ D
      rw [show j.val = i.val from j.property]
      exact h (eq ▸ (show (slots I).map (view i) j ∈ U a from hj))
    exact cert i (fun hi => unseen (Classical.arbitrary A) (fun _ => hi))
      (fun a => by_contra fun ha => unseen a (fun h => False.elim (ha h)))

end Datra.Topology.Signature

namespace Datra.Topology

open CategoryTheory Datra.Semantics Signature

/-- The choices of one value per retained region of a fixed Atlas Map. -/
def regionalAssignments (A : AtlMap) :=
  assignments (fun k : TerritoryIndex A.obj => (territory A.obj k).toDom.Carrier)

/-- With no distinguished defaults, totality is exactly unrestricted
omission descent for regional choices. Atlas coverage is supplied by A. -/
theorem total_iff_omission_descent (A : AtlMap) :
    IsTotalAtlasMap A ↔
      Presieve.IsSheaf (omissionTopology (slots (TerritoryIndex A.obj)) (defaults ∅))
        (regionalAssignments A) := by
  unfold regionalAssignments
  rw [allOmissions_iff]
  constructor
  · intro h k _
    obtain ⟨⟨v⟩, unique⟩ := h k
    exact ⟨⟨v, fun w => unique.allEq w v⟩⟩
  · intro h k
    obtain ⟨cert⟩ := h k (Set.notMem_empty k)
    exact cert.nonempty_subsingleton

/-- An existing executable total-map certificate supplies descent. -/
theorem executableTotal_descent {X : Datra.Executable.Atlas}
    (a : Datra.Executable.TotalAtlasMap X) :
    Presieve.IsSheaf (omissionTopology (slots (TerritoryIndex a.underlying.toSemantics.obj))
      (defaults ∅)) (regionalAssignments a.underlying.toSemantics) :=
  (total_iff_omission_descent _).mp a.isTotalAtlasMap

end Datra.Topology
