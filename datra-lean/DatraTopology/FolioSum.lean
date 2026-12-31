import DatraTopology.Dependent
import Executable.Ordinal

/-!
# Folio sums of indexed occurrences

An injective rank places occurrences on the number line. Successive cuts
group them into finite ordered blocks. Missing ranks contribute no entries.
The construction below concerns occurrence sets and compatible calls.
It does not construct an atlas merge or choose a matching algorithm.
-/

namespace Datra.Topology

open CategoryTheory Dependent
open Datra.Executable.Ordinal (pairNatural unpairNatural pairNatural_injective
  unpairNatural_pair pair_unpairNatural)

universe u v

/-- A layout for occurrences indexed by I. The rank also orders each block. -/
structure FolioSum (I : Type u) where
  rank : I ↪ ℕ
  cut : ℕ → ℕ
  start : cut 0 = 0
  grows : StrictMono cut

namespace FolioSum
variable {I : Type u} (L : FolioSum I)

/-- Intersect with the occupied positions before reading off a block. -/
def block (X : Set I) (d : ℕ) : Set I :=
  {i | i ∈ X ∧ L.cut d ≤ L.rank i ∧ L.rank i < L.cut (d + 1)}

theorem block_finite (X : Set I) (d : ℕ) : (L.block X d).Finite :=
  ((Set.finite_Iio (L.cut (d + 1))).preimage_embedding L.rank).subset
    (fun _ hi => hi.2.2)

/-- Each occurrence has a unique block, even when some ranks are skipped. -/
theorem block_unique {X : Set I} {i : I} (hi : i ∈ X) : ∃! d, i ∈ L.block X d := by
  have later : ∃ d, L.rank i < L.cut (d + 1) :=
    ⟨L.rank i, lt_of_lt_of_le (Nat.lt_succ_self _) (L.grows.id_le _)⟩
  let d := Nat.find later
  have upper : L.rank i < L.cut (d + 1) := Nat.find_spec later
  have lower : L.cut d ≤ L.rank i := by
    cases hd : d with
    | zero => simp [L.start]
    | succ n =>
      exact le_of_not_gt (Nat.find_min later (show n < d by omega))
  refine ⟨d, ⟨hi, lower, upper⟩, ?_⟩
  intro e he
  exact le_antisymm (Nat.le_of_lt_succ (L.grows.lt_iff_lt.mp (he.2.1.trans_lt upper)))
    (Nat.find_min' later he.2.2)

/-- Regrouping preserves the tagged occurrences, including equal-valued entries. -/
noncomputable def occurrences (X : Set I) : (Σ d, L.block X d) ≃ X :=
  Equiv.ofBijective (fun p => ⟨p.2.val, p.2.property.1⟩) (by
    constructor
    · rintro ⟨d, i, hi⟩ ⟨e, j, hj⟩ eq
      have h : i = j := congrArg Subtype.val eq
      subst j
      have : d = e := (L.block_unique hi.1).unique hi hj
      subst e
      rfl
    · rintro ⟨i, hi⟩
      obtain ⟨d, hd, _⟩ := L.block_unique hi
      exact ⟨⟨d, i, hd⟩, rfl⟩)

/-! ### The induced consolidation on occupied ranks -/

open Datra.Semantics

/-- A subset of the spine, with its inherited order. -/
def subchain (A : Set ℕ) : Chain where
  Obj := A
  linearOrder := inferInstance
  wellFoundedLT := inferInstance
  orderType_lt := by
    refine lt_of_le_of_lt ?_ Spine.orderType_lt
    exact Ordinal.type_le_iff'.mpr ⟨⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩

/-- Locate a code by its cuts, independently of whether it is occupied. -/
private def numbered : FolioSum ℕ where
  rank := Function.Embedding.refl _
  cut := L.cut
  start := L.start
  grows := L.grows

noncomputable def blockNumber (n : ℕ) : ℕ :=
  (L.numbered.block_unique (Set.mem_univ n)).choose

theorem blockNumber_spec (n : ℕ) :
    L.cut (L.blockNumber n) ≤ n ∧ n < L.cut (L.blockNumber n + 1) :=
  (L.numbered.block_unique (Set.mem_univ n)).choose_spec.1.2

theorem blockNumber_rank {X : Set I} {i : I} {d : ℕ} (h : i ∈ L.block X d) :
    L.blockNumber (L.rank i) = d :=
  (L.block_unique h.1).unique ⟨h.1, L.blockNumber_spec _⟩ h

theorem blockNumber_mono : Monotone L.blockNumber := by
  intro m n h
  exact Nat.le_of_lt_succ (L.grows.lt_iff_lt.mp
    (((L.blockNumber_spec m).1.trans h).trans_lt (L.blockNumber_spec n).2))

/-- Dropping unoccupied ranks and empty blocks gives one consolidation in
the preprint's category. The labels keep their original numerical values. -/
noncomputable def consolidation (X : Set I) :
    ConHom (subchain (L.rank '' X)) (subchain (L.blockNumber '' (L.rank '' X))) where
  toFun n := ⟨L.blockNumber n.val, Set.mem_image_of_mem _ n.property⟩
  monotone := fun _ _ h => L.blockNumber_mono h
  point_surjective := by
    rintro ⟨d, n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩

section Stages
variable [PartialOrder I] (X : LowerSet I)

/-- Read the first d blocks and retain every prerequisite of an entry read. -/
def stage (d : ℕ) : LowerSet I :=
  lowerClosure {i | i ∈ X ∧ L.rank i < L.cut d}

theorem stage_le (d : ℕ) : L.stage X d ≤ X := by
  rintro i ⟨j, ⟨hj, _⟩, le⟩
  exact X.lower le hj

theorem stage_mono : Monotone (L.stage X) := by
  rintro m n h i ⟨j, ⟨hj, hr⟩, le⟩
  exact ⟨j, ⟨hj, lt_of_lt_of_le hr (L.grows.monotone h)⟩, le⟩

theorem stage_finite [LocallyFiniteOrderBot I] (d : ℕ) :
    (L.stage X d : Set I).Finite := by
  have h : {i | i ∈ X ∧ L.rank i < L.cut d}.Finite :=
    ((Set.finite_Iio (L.cut d)).preimage_embedding L.rank).subset (fun _ hi => hi.2)
  rw [stage, coe_lowerClosure]
  exact h.biUnion (fun i _ => Set.finite_Iic i)

def inclusion (d : ℕ) : L.stage X d ⟶ X := homOfLE (L.stage_le X d)

def stageSieve : Sieve X :=
  Sieve.generate (Presieve.ofArrows (L.stage X) (L.inclusion X))

/-- Every finite view appears by some cut, independent of the layout. -/
theorem finite_mem {Y : LowerSet I} (f : Y ⟶ X) (fin : (Y : Set I).Finite) :
    L.stageSieve X f := by
  obtain ⟨m, bound⟩ := (fin.image L.rank).bddAbove
  have sub : Y ≤ L.stage X (m + 1) := by
    intro i hi
    have le : L.rank i ≤ m := bound (Set.mem_image_of_mem L.rank hi)
    exact ⟨i, ⟨leOfHom f hi, lt_of_lt_of_le (Nat.lt_succ_of_le le) (L.grows.id_le _)⟩, le_rfl⟩
  exact ⟨_, homOfLE sub, _, Presieve.ofArrows.mk (m + 1), Subsingleton.elim _ _⟩

theorem stageSieve_iff [LocallyFiniteOrderBot I] {Y : LowerSet I} (f : Y ⟶ X) :
    L.stageSieve X f ↔ (Y : Set I).Finite := by
  refine ⟨?_, L.finite_mem X f⟩
  rintro ⟨Z, g, _, ⟨d⟩, _⟩
  exact (L.stage_finite X d).subset (leOfHom g)

theorem same_sieve [LocallyFiniteOrderBot I] (M : FolioSum I) :
    L.stageSieve X = M.stageSieve X := by
  apply Sieve.ext
  intro Y f
  rw [stageSieve_iff, stageSieve_iff]

variable {V : I → Type v} (R : Rule V)

/-- Each principal view is present by the time its own code has been read.
No local finiteness is required for coverage. -/
theorem covers : L.stageSieve X ∈ assignmentTopology R X := by
  rintro _ ⟨i, rfl, _⟩ f
  have hi := LowerSet.Iic_le.mp (leOfHom f)
  have sub : LowerSet.Iic i ≤ L.stage X (L.rank i + 1) :=
    LowerSet.Iic_le.mpr ⟨i, ⟨hi, lt_of_lt_of_le (Nat.lt_succ_self _) (L.grows.id_le _)⟩, le_rfl⟩
  exact ⟨_, homOfLE sub, _, Presieve.ofArrows.mk _, Subsingleton.elim _ _⟩

/-- Compatible calls on cumulative stages specify exactly one global call. -/
theorem glue [WellFoundedLT I] (a : ∀ n, Call R (L.stage X n))
    (agree : ∀ m n (h : m ≤ n), (a n).restrict (L.stage_mono X h) = a m) :
    ∃! t : Call R X, ∀ n, t.restrict (L.stage_le X n) = a n := by
  have desc := (Presieve.isSheafFor_iff_generate
    (Presieve.ofArrows (L.stage X) (L.inclusion X))).mpr
      (assignments_descent R _ (L.covers X R))
  apply (Presieve.isSheafFor_arrows_iff _ _).mp desc a
  intro m n Y g h _
  rcases le_total m n with l | l
  · exact congrArg (fun b : Call R (L.stage X m) => b.restrict (leOfHom g)) (agree m n l).symm
  · exact congrArg (fun b : Call R (L.stage X n) => b.restrict (leOfHom h)) (agree n m l)

end Stages

abbrev Grid := ℕ × ℕ

/-- The countably many rows and columns of a prime folio sum. -/
abbrev Prime := FolioSum Grid

/-- The existing executable pairing and its decoder. -/
def antiDiagonal : Grid ≃ ℕ where
  toFun p := pairNatural p.1 p.2
  invFun := unpairNatural
  left_inv p := unpairNatural_pair p.1 p.2
  right_inv := pair_unpairNatural

def triangle (n : ℕ) := n * (n + 1) / 2

theorem triangle_succ (n : ℕ) : triangle (n + 1) = triangle n + n + 1 := by
  have := Nat.triangle_succ (n + 1)
  simpa [triangle, Nat.mul_comm, Nat.add_assoc] using this

def diagonal : Prime where
  rank := antiDiagonal.toEmbedding
  cut := triangle
  start := rfl
  grows := strictMono_nat_of_lt_succ (fun n => by rw [triangle_succ]; omega)

theorem rank_formula (p : Grid) :
    diagonal.rank p = triangle (p.1 + p.2) + p.1 := rfl

theorem rank_lt_cut (p : Grid) (d : ℕ) :
    diagonal.rank p < diagonal.cut d ↔ p.1 + p.2 < d := by
  have lower : diagonal.cut (p.1 + p.2) ≤ diagonal.rank p := Nat.le_add_right _ _
  have upper : diagonal.rank p < diagonal.cut (p.1 + p.2 + 1) := by
    change _ < triangle _
    rw [rank_formula, triangle_succ]
    omega
  exact ⟨fun h => diagonal.grows.lt_iff_lt.mp (lower.trans_lt h),
    fun h => upper.trans_le (diagonal.grows.monotone h)⟩

/-- Increasing row index orders the cells of each anti-diagonal. -/
theorem diagonal_block (X : Set Grid) (p : Grid) (d : ℕ) :
    p ∈ diagonal.block X d ↔ p ∈ X ∧ p.1 + p.2 = d := by
  unfold block
  change (_ ∧ diagonal.cut d ≤ diagonal.rank p ∧ diagonal.rank p < diagonal.cut (d + 1)) ↔ _
  rw [← not_lt, rank_lt_cut, rank_lt_cut]
  apply and_congr_right
  intro _
  omega

theorem diagonal_stage (X : LowerSet Grid) (p : Grid) (d : ℕ) :
    p ∈ diagonal.stage X d ↔ p ∈ X ∧ p.1 + p.2 < d := by
  constructor
  · rintro ⟨q, ⟨hq, hr⟩, le⟩
    exact ⟨X.lower le hq, lt_of_le_of_lt (Nat.add_le_add le.1 le.2)
      ((rank_lt_cut q d).mp hr)⟩
  · rintro ⟨hp, lt⟩
    exact ⟨p, ⟨hp, (rank_lt_cut p d).mpr lt⟩, le_rfl⟩

theorem prime_same_sieve (L : Prime) (X : LowerSet Grid) :
    L.stageSieve X = diagonal.stageSieve X :=
  L.same_sieve X diagonal

/-- Decode one finite block using the same order as the executable ordinal
pairing. An absent row or column contributes no value. -/
def diagonalCells (d : ℕ) : List Grid :=
  (List.range' (triangle d) (d + 1)).map unpairNatural

def readDiagonal {α : Type*} (row : Grid → Option α) (d : ℕ) : List α :=
  (diagonalCells d).filterMap row

theorem mem_diagonalCells (p : Grid) (d : ℕ) :
    p ∈ diagonalCells d ↔ p.1 + p.2 = d := by
  have inv (n : ℕ) : unpairNatural n = p ↔ n = diagonal.rank p :=
    ⟨fun e => by rw [← e]; exact (pair_unpairNatural n).symm,
     fun e => by rw [e]; exact unpairNatural_pair p.1 p.2⟩
  rw [diagonalCells, List.mem_map]
  simp only [inv, exists_eq_right, List.mem_range'_1]
  have blockLaw := diagonal_block Set.univ p d
  simp only [block, Set.mem_setOf_eq, Set.mem_univ, true_and] at blockLaw
  change (triangle d ≤ diagonal.rank p ∧ diagonal.rank p < triangle (d + 1)) ↔ _ at blockLaw
  rw [triangle_succ, Nat.add_assoc] at blockLaw
  exact blockLaw

/-- A value occurs exactly when it comes from an occupied cell on this diagonal. -/
theorem mem_readDiagonal {α : Type*} (row : Grid → Option α) (d : ℕ) (a : α) :
    a ∈ readDiagonal row d ↔ ∃ p : Grid, p.1 + p.2 = d ∧ row p = some a := by
  simp only [readDiagonal, List.mem_filterMap, mem_diagonalCells]

end FolioSum
end Datra.Topology
