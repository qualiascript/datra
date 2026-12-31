import Executable.Ordinal

namespace Datra.Executable.Ordinal
open _root_.Ordinal Order

-- ALIGN: ORDINAL-OMEGA-POWER.
theorem omegaPower_denote (n : Nat) : (omegaPower n).toSemantics = omega0 ^ (n : _root_.Ordinal) := by
  have zeros (k : Nat) : denoteCoefficients (List.replicate k 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, denoteCoefficients, ih]
  simp [omegaPower, toSemantics, ordinal, dropLeadingZeros, denoteCoefficients, zeros]

-- ALIGN: ORDINAL-COEFFICIENTS.
theorem ordinalCoefficients (value : Ordinal) : ordinal value.coefficients = value :=
  ext _ _ (dropLeadingZeros_of_canonical _ value.canonical)

-- ALIGN: ORDINAL-IS-ZERO.
def isZeroOrdinal (value : Ordinal) : Bool := value.coefficients.isEmpty

theorem isZeroOrdinal_correct (value : Ordinal) :
    isZeroOrdinal value = true ↔ value.toSemantics = 0 := by
  have h : (finiteOrdinal 0).toSemantics = 0 := by simp
  rw [← h, toSemantics_injective.eq_iff]
  constructor
  · intro empty
    apply ext
    simpa [isZeroOrdinal, List.isEmpty_iff] using empty
  · rintro rfl
    rfl

-- ALIGN: ORDINAL-IS-TRANSFINITE.
def isTransfiniteOrdinal (value : Ordinal) : Bool := (naturalAtOrdinal value).isNone

theorem isTransfiniteOrdinal_correct (value : Ordinal) :
    isTransfiniteOrdinal value = true ↔ omega0 ≤ value.toSemantics := by
  rw [← omega_denote, ← not_lt, ← ordinalLT_correct]
  cases h : naturalAtOrdinal value with
  | none =>
    simp only [isTransfiniteOrdinal, h, Option.isNone_none, true_iff]
    intro lt
    obtain ⟨n, hn, _⟩ := naturalAtOrdinal_complete value lt
    simp [h] at hn
  | some n =>
    have eq : value = finiteOrdinal n := by
      apply ext
      cases hc : value.coefficients with
      | nil => simp [naturalAtOrdinal, hc] at h; simp [← h, finiteOrdinal, ordinal, dropLeadingZeros]
      | cons a rest =>
        cases rest with
        | nil =>
          simp [naturalAtOrdinal, hc] at h
          have ha : 0 < a := by simpa [hc, canonicalCoefficients] using value.canonical
          simp [← h, finiteOrdinal, ordinal, dropLeadingZeros, ha]
        | cons b tail => simp [naturalAtOrdinal, hc] at h
    simp [isTransfiniteOrdinal, eq, finiteOrdinal_below_omega]

-- ALIGN: ORDINAL-LTE.
def ordinalLTE (left right : Ordinal) : Bool := !(ordinalLT right left)
-- ALIGN: ORDINAL-GT.
def ordinalGT (left right : Ordinal) : Bool := ordinalLT right left
-- ALIGN: ORDINAL-GTE.
def ordinalGTE (left right : Ordinal) : Bool := !(ordinalLT left right)

theorem ordinalLTE_correct (left right : Ordinal) :
    ordinalLTE left right = true ↔ left.toSemantics ≤ right.toSemantics := by
  rw [ordinalLTE, Bool.not_eq_true', ← Bool.not_eq_true, ordinalLT_correct, not_lt]
theorem ordinalGT_correct (left right : Ordinal) :
    ordinalGT left right = true ↔ right.toSemantics < left.toSemantics := ordinalLT_correct _ _
theorem ordinalGTE_correct (left right : Ordinal) :
    ordinalGTE left right = true ↔ right.toSemantics ≤ left.toSemantics := ordinalLTE_correct right left

def naturalsFrom (start limit : Nat) : List Nat :=
  if start < limit then start :: naturalsFrom (start + 1) limit else []
termination_by limit - start

-- ALIGN: ORDINAL-NATURALS-BELOW.
def naturalsBelow (limit : Nat) : List Nat := naturalsFrom 0 limit

theorem naturalsFrom_eq (start limit : Nat) :
    naturalsFrom start limit = List.range' start (limit - start) := by
  rw [naturalsFrom]
  split
  · rw [show limit - start = limit - (start + 1) + 1 by omega, List.range'_succ,
      naturalsFrom_eq (start + 1) limit]
  · rw [show limit - start = 0 by omega]; rfl
termination_by limit - start

theorem naturalsBelow_eq (limit : Nat) : naturalsBelow limit = List.range limit := by
  rw [naturalsBelow, naturalsFrom_eq, Nat.sub_zero, ← List.range_eq_range']

theorem naturalsFrom_bounds (start limit : Nat) (h : start ≤ limit) :
    (naturalsFrom start limit).length = limit - start ∧
    ∀ n ∈ naturalsFrom start limit, start ≤ n ∧ n < limit := by
  rw [naturalsFrom_eq]
  refine ⟨by simp, ?_⟩
  intro n hn
  rw [List.mem_range'] at hn
  omega

-- The finite bound is a premise of the Haskell worker. Its result is the
-- same list map, with every position below the bound.
theorem finitePositions (limit : Nat) (ns : List Nat) (bound : ∀ n ∈ ns, n < limit) :
    (ns.map finiteOrdinal).length = ns.length ∧
    ∀ p ∈ ns.map finiteOrdinal, ordinalLT p (finiteOrdinal limit) = true := by
  refine ⟨by simp, ?_⟩
  intro p hp
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
  rw [ordinalLT_correct, finiteOrdinal_denote, finiteOrdinal_denote]
  exact_mod_cast bound n hn

-- ALIGN: ORDINAL-FINITE-POSITIONS.
def finiteOrdinalPositions (value : Ordinal) : Option (List Ordinal) :=
  (naturalAtOrdinal value).map fun n => (naturalsBelow n).map finiteOrdinal

theorem finiteOrdinalPositions_finite (n : Nat) :
    finiteOrdinalPositions (finiteOrdinal n) = some ((List.range n).map finiteOrdinal) := by
  simp [finiteOrdinalPositions, naturalsBelow_eq]

theorem finiteOrdinalPositions_none (value : Ordinal) :
    finiteOrdinalPositions value = none ↔ omega0 ≤ value.toSemantics := by
  rw [← isTransfiniteOrdinal_correct]
  cases h : naturalAtOrdinal value <;> simp [finiteOrdinalPositions, isTransfiniteOrdinal, h]

def hasZeroTail : List Nat → Bool
  | [] => true
  | [n] => n == 0
  | _ :: rest => hasZeroTail rest

def splitCoefficients : List Nat → List Nat × Nat
  | [] => ([], 0)
  | [n] => ([0], n)
  | a :: rest => let (initial, n) := splitCoefficients rest; (a :: initial, n)

theorem splitCoefficients_exact (values : List Nat) :
    let (initial, n) := splitCoefficients values
    initial.length = values.length ∧ hasZeroTail initial = true ∧
      (1 < values.length → initial.head? = values.head?) ∧
      addCoefficients initial (finiteOrdinal n).coefficients = values := by
  induction values with
  | nil => simp [splitCoefficients, hasZeroTail, finiteOrdinal, ordinal, dropLeadingZeros, addCoefficients]
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases ha : a = 0
      · simp [splitCoefficients, hasZeroTail, finiteOrdinal, ordinal, dropLeadingZeros, addCoefficients, ha]
      · simp [splitCoefficients, hasZeroTail, finiteOrdinal, ordinal, dropLeadingZeros, addCoefficients,
          Nat.pos_of_ne_zero ha]
    | cons b tail =>
      cases h : splitCoefficients (b :: tail) with
      | mk front n =>
        rw [h] at ih
        obtain ⟨hlen, htail, _, hsum⟩ := ih
        cases front with
        | nil => simp at hlen
        | cons c rest =>
          simp only [splitCoefficients, h, hasZeroTail, List.length_cons, List.head?_cons]
          simp only [List.length_cons] at hlen
          refine ⟨by omega, htail, fun _ => trivial, ?_⟩
          by_cases hn : n = 0
          · subst n
            simpa [finiteOrdinal, ordinal, dropLeadingZeros, addCoefficients] using
              congrArg (List.cons a) hsum
          · simp [finiteOrdinal, ordinal, dropLeadingZeros, Nat.pos_of_ne_zero hn] at hsum ⊢
            rw [addCoefficients]
            simp
            exact hsum

-- ALIGN: ORDINAL-SPLIT-TAIL.
def splitFiniteTail (value : Ordinal) : Ordinal × Nat :=
  let (initial, n) := splitCoefficients value.coefficients
  (ordinal initial, n)

private theorem splitCoefficients_spec (values : List Nat) :
    let (initial, n) := splitCoefficients values
    initial.length = values.length ∧ denoteCoefficients initial + n = denoteCoefficients values ∧
      (denoteCoefficients initial = 0 ∨ IsSuccLimit (denoteCoefficients initial)) := by
  induction values with
  | nil => simp [splitCoefficients, denoteCoefficients]
  | cons a rest ih =>
    cases rest with
    | nil => simp [splitCoefficients, denoteCoefficients]
    | cons b tail =>
      cases h : splitCoefficients (b :: tail) with
      | mk initial n =>
        rw [h] at ih
        simp only [splitCoefficients, h, List.length_cons, denoteCoefficients]
        obtain ⟨hlen, hsum, hlim⟩ := ih
        rw [hlen, add_assoc _ (denoteCoefficients initial) (n : _root_.Ordinal), hsum, denoteCoefficients]
        refine ⟨by simp [Nat.add_assoc], rfl, ?_⟩
        rcases hlim with zero | limit
        · rw [zero, add_zero]
          by_cases ha : a = 0
          · simp [ha]
          · exact Or.inr (isSuccLimit_mul_left
              (isSuccLimit_opow_left isSuccLimit_omega0
                (by exact_mod_cast (show (b :: tail).length ≠ 0 by simp)))
              (by exact_mod_cast Nat.pos_of_ne_zero ha))
        · exact Or.inr (isSuccLimit_add _ limit)

theorem splitFiniteTail_reconstruct (value : Ordinal) :
    addOrdinals (splitFiniteTail value).1 (finiteOrdinal (splitFiniteTail value).2) = value := by
  apply toSemantics_injective
  rw [addOrdinals_denote, finiteOrdinal_denote]
  have spec := splitCoefficients_spec value.coefficients
  cases h : splitCoefficients value.coefficients with
  | mk initial n =>
    rw [h] at spec
    simpa [splitFiniteTail, h, toSemantics, ordinal, dropLeadingZeros_denote] using spec.2.1

theorem hasZeroTail_dropLeadingZeros (values : List Nat) (h : hasZeroTail values = true) :
    hasZeroTail (dropLeadingZeros values) = true := by
  induction values with
  | nil => rfl
  | cons a rest ih =>
    rw [dropLeadingZeros]
    split
    · exact h
    · apply ih
      cases rest with
      | nil => rfl
      | cons b tail => exact h

theorem splitFiniteTail_zeroTail (value : Ordinal) :
    hasZeroTail (splitFiniteTail value).1.coefficients = true := by
  have h := splitCoefficients_exact value.coefficients
  cases hs : splitCoefficients value.coefficients with
  | mk front n =>
    rw [hs] at h
    rw [splitFiniteTail, hs]
    exact hasZeroTail_dropLeadingZeros front h.2.1

theorem splitFiniteTail_limit (value : Ordinal) :
    (splitFiniteTail value).1.toSemantics = 0 ∨ IsSuccLimit (splitFiniteTail value).1.toSemantics := by
  have spec := splitCoefficients_spec value.coefficients
  cases h : splitCoefficients value.coefficients with
  | mk initial n =>
    rw [h] at spec
    simpa [splitFiniteTail, h, toSemantics, ordinal, dropLeadingZeros_denote] using spec.2.2

def zeroCoefficients : List Nat → List Nat
  | [] => []
  | _ :: rest => 0 :: zeroCoefficients rest

theorem zeroCoefficients_length (xs : List Nat) : (zeroCoefficients xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [zeroCoefficients, ih]

def multiplyByFiniteOrdinal : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: rest, 0 => 0 :: zeroCoefficients rest
  | a :: rest, n => (a * n) :: rest

theorem multiplyByFiniteOrdinal_length (left : List Nat) (factor : Nat) :
    (multiplyByFiniteOrdinal left factor).length = left.length := by
  cases left <;> cases factor <;> simp [multiplyByFiniteOrdinal, zeroCoefficients_length]

def multiplyCoefficients : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | left, [n] => multiplyByFiniteOrdinal left n
  | left, a :: rest => a :: multiplyCoefficients left rest

-- ALIGN: ORDINAL-MULTIPLY.
def multiplyOrdinals (left right : Ordinal) : Ordinal :=
  ordinal (multiplyCoefficients left.coefficients right.coefficients)

private theorem zeroCoefficients_denote (xs : List Nat) : denoteCoefficients (zeroCoefficients xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [zeroCoefficients, denoteCoefficients, ih]

private theorem multiplyByFiniteOrdinal_denote (a : Nat) (rest : List Nat) (ha : 0 < a) (n : Nat) :
    denoteCoefficients (multiplyByFiniteOrdinal (a :: rest) n) =
      denoteCoefficients (a :: rest) * n := by
  induction n with
  | zero => simp [multiplyByFiniteOrdinal, denoteCoefficients, zeroCoefficients_denote]
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← ih]
    cases n with
    | zero => simp [multiplyByFiniteOrdinal, denoteCoefficients, zeroCoefficients_denote]
    | succ k =>
      have absorb : denoteCoefficients rest + omega0 ^ (rest.length : _root_.Ordinal) * a =
          omega0 ^ (rest.length : _root_.Ordinal) * a := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        rw [Nat.cast_succ, show (m : _root_.Ordinal) + 1 = 1 + (m : _root_.Ordinal) by
          norm_cast; omega, mul_add, mul_one, ← add_assoc,
          add_omega0_opow (denoteCoefficients_lt rest)]
      rw [multiplyByFiniteOrdinal, multiplyByFiniteOrdinal, denoteCoefficients,
        denoteCoefficients, denoteCoefficients, Nat.mul_succ, Nat.cast_add, mul_add,
        add_assoc _ (denoteCoefficients rest), ← add_assoc (denoteCoefficients rest), absorb] <;> simp [add_assoc]

theorem multiplyCoefficients_length (a : Nat) (rest right : List Nat) (hr : right ≠ []) :
    (multiplyCoefficients (a :: rest) right).length = rest.length + right.length := by
  induction right with
  | nil => contradiction
  | cons b tail ih =>
    cases tail with
    | nil =>
      cases b <;> simp [multiplyCoefficients, multiplyByFiniteOrdinal,
        show (zeroCoefficients rest).length = rest.length by
          induction rest with
          | nil => rfl
          | cons _ xs h => simp [zeroCoefficients, h]]
    | cons c tail => simp [multiplyCoefficients, ih, Nat.add_assoc]

theorem multiplyCoefficients_width (left right : List Nat) :
    (multiplyCoefficients left right).length =
      if left.length = 0 ∨ right.length = 0 then 0 else left.length + right.length - 1 := by
  cases left with
  | nil => simp [multiplyCoefficients]
  | cons a rest =>
    cases right with
    | nil => simp [multiplyCoefficients]
    | cons b tail =>
      rw [multiplyCoefficients_length a rest (b :: tail) (by simp)]
      simp
      omega

private theorem multiplyOmega (a : Nat) (rest : List Nat) (ha : 0 < a) :
    denoteCoefficients (a :: rest) * omega0 =
      omega0 ^ ((rest.length + 1 : Nat) : _root_.Ordinal) := by
  have small := denoteCoefficients_lt rest
  have lower : omega0 ^ (rest.length : _root_.Ordinal) ≤ denoteCoefficients (a :: rest) := by
    have h : (1 : _root_.Ordinal) ≤ a := by exact_mod_cast ha
    simpa only [mul_one] using
      (mul_le_mul_left' h (omega0 ^ (rest.length : _root_.Ordinal))).trans
        (le_add_right _ (denoteCoefficients rest))
  have upper : denoteCoefficients (a :: rest) ≤ omega0 ^ (rest.length : _root_.Ordinal) * (a + 1 : Nat) := by
    rw [denoteCoefficients, Nat.cast_succ, mul_add, mul_one]
    exact add_le_add_left small.le _
  rw [Nat.cast_succ, opow_add, opow_one]
  refine le_antisymm ?_ (mul_le_mul_right' lower _)
  simpa only [mul_assoc, natCast_mul_omega0 (Nat.succ_pos a)] using mul_le_mul_right' upper omega0

private theorem multiplyCoefficients_denote (a : Nat) (rest : List Nat) (ha : 0 < a) (right : List Nat) :
    denoteCoefficients (multiplyCoefficients (a :: rest) right) =
      denoteCoefficients (a :: rest) * denoteCoefficients right := by
  induction right with
  | nil => simp [multiplyCoefficients, denoteCoefficients]
  | cons b tail ih =>
    cases tail with
    | nil =>
      simpa [multiplyCoefficients, denoteCoefficients] using multiplyByFiniteOrdinal_denote a rest ha b
    | cons c tail =>
      rw [multiplyCoefficients, denoteCoefficients, multiplyCoefficients_length _ _ _ (by simp), ih,
        (show denoteCoefficients (b :: c :: tail) =
          omega0 ^ ((c :: tail).length : _root_.Ordinal) * b + denoteCoefficients (c :: tail) from rfl),
        mul_add, ← mul_assoc]
      congr 2
      rw [List.length_cons, show rest.length + (tail.length + 1) = rest.length + 1 + tail.length by omega,
        Nat.cast_add, opow_add, Nat.cast_succ, opow_add, opow_one, Nat.add_comm tail.length 1,
        Nat.cast_add, opow_add, Nat.cast_one, opow_one, ← mul_assoc, multiplyOmega a rest ha,
        Nat.cast_succ, opow_add, opow_one]
      all_goals simp

theorem multiplyOrdinals_denote (left right : Ordinal) :
    (multiplyOrdinals left right).toSemantics = left.toSemantics * right.toSemantics := by
  simp only [multiplyOrdinals, toSemantics, ordinal, dropLeadingZeros_denote]
  rcases left with ⟨values, canonical⟩
  cases values with
  | nil => simp [multiplyCoefficients, denoteCoefficients]
  | cons a rest => exact multiplyCoefficients_denote a rest canonical _

-- ALIGN: ORDINAL-POWER.
def powerOrdinal (value : Ordinal) (power : Nat) : Ordinal :=
  if power = 0 then finiteOrdinal 1
  else if power % 2 = 0 then
    let half := powerOrdinal value (power / 2)
    multiplyOrdinals half half
  else multiplyOrdinals (powerOrdinal value (power - 1)) value
termination_by power

theorem powerOrdinal_denote (value : Ordinal) (power : Nat) :
    (powerOrdinal value power).toSemantics = value.toSemantics ^ power := by
  rw [powerOrdinal]
  split
  · next h => simp [h]
  · split
    · next h =>
      rw [multiplyOrdinals_denote, powerOrdinal_denote, ← pow_add, show power / 2 + power / 2 = power by omega]
    · rw [multiplyOrdinals_denote, powerOrdinal_denote, ← pow_succ, show power - 1 + 1 = power by omega]
termination_by power

end Datra.Executable.Ordinal
