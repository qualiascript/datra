import Executable.Chain
import Executable.Ordinal.Subtraction

namespace Datra.Executable

/-- The ordinal and callback retained when a checked chain is erased. -/
structure OrdinalSequence (A : Type) where
  orderType : Ordinal
  valueAt : Ordinal → Option A

namespace OrdinalSequence
open Ordinal

variable {A B : Type}

@[ext] theorem ext {s t : OrdinalSequence A} (order : s.orderType = t.orderType)
    (values : ∀ p, s.valueAt p = t.valueAt p) : s = t :=
  congrArg₂ OrdinalSequence.mk order (funext values)

def erase (c : Chain A) : OrdinalSequence A :=
  ⟨c.orderType, fun p => (c.chainIndex p).map ChainIndex.object⟩

def map (f : A → B) (s : OrdinalSequence A) : OrdinalSequence B :=
  ⟨s.orderType, fun p => (s.valueAt p).map f⟩

def empty : OrdinalSequence A := ⟨finiteOrdinal 0, fun _ => none⟩

def append (l r : OrdinalSequence A) : OrdinalSequence A :=
  ⟨addOrdinals l.orderType r.orderType, fun p =>
    if ordinalLT p l.orderType then l.valueAt p
    else (subtractOrdinal l.orderType p).bind r.valueAt⟩

def Bounded (s : OrdinalSequence A) : Prop :=
  ∀ p, ordinalLT p s.orderType = false → s.valueAt p = none

theorem erase_bounded (c : Chain A) : Bounded (erase c) := by
  intro p hp
  change ordinalLT p c.orderType = false at hp
  simp [erase, Chain.chainIndex_object, hp]

theorem map_id (s : OrdinalSequence A) : map id s = s := by
  refine ext rfl fun p => ?_
  simp [map]

theorem map_comp {C : Type} (g : B → C) (f : A → B) (s : OrdinalSequence A) :
    map g (map f s) = map (g ∘ f) s := by
  simp [map, Option.map_map]

theorem Bounded.map {s : OrdinalSequence A} (h : Bounded s) (f : A → B) :
    Bounded (s.map f) := by
  intro p hp
  simp [OrdinalSequence.map, h p hp]

theorem append_left (l r : OrdinalSequence A) (p : Ordinal)
    (h : ordinalLT p l.orderType = true) : (append l r).valueAt p = l.valueAt p := by
  simp [append, h]

theorem append_right (l r : OrdinalSequence A) (p : Ordinal) :
    (append l r).valueAt (addOrdinals l.orderType p) = r.valueAt p := by
  have h : ordinalLT (addOrdinals l.orderType p) l.orderType ≠ true :=
    fun lt => ordinalAddSeparatesLeft _ _ p lt rfl
  simp [append, h, subtractOrdinal_add]

private theorem split_position (a p : Ordinal) :
    ordinalLT p a = true ∨ ∃ q, p = addOrdinals a q := by
  cases h : ordinalLT p a with
  | true => exact .inl rfl
  | false => exact .inr ⟨_, (ordinalSubtractBetween_add a (finiteOrdinal 0) p h).symm⟩

/-- A raw success past the left bound is hidden. The right callback
is observable at every ordinal, including unused ones. -/
theorem append_bounded_iff (l r : OrdinalSequence A) :
    Bounded (append l r) ↔ Bounded r := by
  constructor
  · intro bounded p hp
    rw [← append_right l r p]
    exact bounded _ ((ordinalAddRightComparison _ _ _).trans hp)
  · intro bounded p hp
    rcases split_position l.orderType p with below | ⟨q, rfl⟩
    · exact Bool.noConfusion (hp.symm.trans (ordinalAddLeftBelow _ _ _ below))
    · rw [append_right]
      exact bounded q ((ordinalAddRightComparison _ _ _).symm.trans hp)

theorem empty_append (s : OrdinalSequence A) : append empty s = s := by
  have zero (p : Ordinal) : addOrdinals (empty : OrdinalSequence A).orderType p = p := by
    apply toSemantics_injective
    simp [empty]
  refine ext (zero s.orderType) fun p => ?_
  simpa only [zero] using append_right empty s p

theorem append_assoc (l m r : OrdinalSequence A) :
    append (append l m) r = append l (append m r) := by
  have assoc (p : Ordinal) : addOrdinals (append l m).orderType p =
      addOrdinals l.orderType (addOrdinals m.orderType p) := by
    apply toSemantics_injective
    simp [append, add_assoc]
  refine ext (assoc r.orderType) fun p => ?_
  rcases split_position l.orderType p with left | ⟨q, rfl⟩
  · rw [append_left (append l m) r p (ordinalAddLeftBelow _ _ _ left), append_left _ _ p left,
      append_left _ _ p left]
  · rw [append_right l (append m r)]
    rcases split_position m.orderType q with mid | ⟨t, rfl⟩
    · rw [append_left (append l m) r _ (ordinalAddRightBelow _ _ _ mid), append_right,
        append_left _ _ _ mid]
    · rw [← assoc, append_right, append_right]

/-- Right identity on the complete callback is precisely the missing
domain condition for an arbitrary sequence. -/
theorem right_identity_iff (s : OrdinalSequence A) : append s empty = s ↔ Bounded s := by
  have at_right : ∀ p, (append s empty).valueAt p =
      if ordinalLT p s.orderType then s.valueAt p else none := by
    intro p
    simp only [append, empty]
    cases subtractOrdinal s.orderType p <;> rfl
  constructor
  · intro h p hp
    simpa only [h, hp, Bool.false_eq_true, ↓reduceIte] using at_right p
  · intro bounded
    have order : (append s empty).orderType = s.orderType := by
      apply toSemantics_injective
      simp [append, empty]
    have lookup : (append s empty).valueAt = s.valueAt := by
      funext p
      rw [at_right]
      cases h : ordinalLT p s.orderType with
      | true => rfl
      | false => exact (bounded p h).symm
    exact congrArg₂ OrdinalSequence.mk order lookup

theorem map_append (f : A → B) (l r : OrdinalSequence A) :
    map f (append l r) = append (map f l) (map f r) := by
  unfold append map
  congr 1
  funext p
  dsimp only
  cases ordinalLT p l.orderType <;> cases subtractOrdinal l.orderType p <;> rfl

/-- The sum worker guards its upper bound explicitly. The right branch
of append gets the same bound from checked lookup after prefix subtraction.
This holds for every ordinal, even when a child's raw decoder aliases ranks. -/
theorem erase_sum (l : Chain A) (r : Chain B) :
    erase (Chain.sumChains l r) = append (map Sum.inl (erase l)) (map Sum.inr (erase r)) := by
  apply congrArg (OrdinalSequence.mk (addOrdinals l.orderType r.orderType))
  funext p
  have retain : ((Chain.sumChains l r).chainIndex p).map ChainIndex.object =
      Chain.sumChainLookup l r p := by
    rw [Chain.chainIndex_object]
    split
    · rfl
    · rename_i outside
      exact (Chain.sumChains_lookup_outside l r p (Bool.eq_false_iff.mpr outside)).symm
  simp only [erase, map, retain, Chain.sumChainLookup, Chain.chainIndex_object]
  cases lower : ordinalLT p l.orderType with
  | true => rfl
  | false =>
      have bound := ordinalAddRightComparison l.orderType
        (ordinalSubtractBetween l.orderType r.orderType p) r.orderType
      rw [ordinalSubtractBetween_add _ _ _ lower] at bound
      rw [subtractOrdinal_eq, lower, bound]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some]
      rw [apply_ite (Option.map Sum.inr)]
      rfl

end OrdinalSequence

namespace Chain

variable {A B : Type}

def positionMatches (position : A → Ordinal) (p : Ordinal) : Option A → Bool
  | none => false
  | some x => position x == p

theorem positionMatches_iff (position : A → Ordinal) (p : Ordinal) (result : Option A) :
    positionMatches position p result = true ↔ ∃ x, result = some x ∧ position x = p := by
  cases result <;> simp [positionMatches]

/-- The raw decoder can succeed outside the order type, but no object
has that position. The matching test therefore recovers the exact bound. -/
theorem lookup_matches (c : Chain A) (p : Ordinal) :
    positionMatches c.position p (c.lookup p) = true ↔ Ordinal.ordinalLT p c.orderType = true := by
  rw [positionMatches_iff]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact c.positionBelow x
  · exact c.positionSurjective p

/-- A restricted target is the subtype selected by the supplied predicate.
Reindexing maps the original decoder, including out-of-bounds successes. -/
theorem reindex_retains (c : Chain A) (accept : B → Prop) (f : A ≃ { b // accept b })
    (p : Ordinal) (x : { b // accept b }) :
    (c.reindex f).orderType = c.orderType ∧
      (c.reindex f).position x = c.position (f.symm x) ∧
      (c.reindex f).lookup p = (c.lookup p).map f ∧
      ((c.reindex f).chainIndex p).map ChainIndex.object =
        ((c.chainIndex p).map ChainIndex.object).map f := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [chainIndex_object, chainIndex_object]
  cases h : Ordinal.ordinalLT p c.orderType <;> simp [reindex, h]

theorem indexOf_retains (c : Chain A) (x : A) :
    (c.chainIndexOf x).position = c.position x ∧
      (c.chainIndexOf x).object = x ∧ c.lookup (c.position x) = some x :=
  ⟨rfl, rfl, c.lookup_position x⟩

private theorem list_lt (l r : List Nat) (width : l.length = r.length) :
    compare l r = .lt ↔ Ordinal.lexicographicLT l r = true := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [Ordinal.lexicographicLT]
  | cons x xs ih =>
      cases r with
      | nil => simp at width
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at width
          rw [List.compare_cons_cons, Ordering.then_eq_lt, Nat.compare_eq_lt,
            Nat.compare_eq_eq, ih ys width, Ordinal.lexicographicLT]
          rcases lt_trichotomy x y with h | h | h
          · simp [h]
          · simp [h]
          · simp [h, h.ne', h.not_gt]

/-- Haskell compares the coefficient counts first and only then compares
the two coefficient lists lexicographically. -/
def compareInChain (c : Chain A) (x y : A) : Ordering :=
  let a := (c.position x).coefficients
  let b := (c.position y).coefficients
  (compare a.length b.length).then (compare a b)

theorem compareInChain_lt (c : Chain A) (x y : A) :
    c.compareInChain x y = .lt ↔ (c.position x).toSemantics < (c.position y).toSemantics := by
  rw [← Ordinal.ordinalLT_correct]
  simp only [compareInChain, Ordering.then_eq_lt, Nat.compare_eq_lt, Nat.compare_eq_eq,
    Ordinal.ordinalLT, Ordinal.coefficientsLT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact or_congr Iff.rfl (and_congr_right (list_lt _ _))

theorem compareInChain_gt (c : Chain A) (x y : A) :
    c.compareInChain x y = .gt ↔ (c.position y).toSemantics < (c.position x).toSemantics := by
  have reversed : c.compareInChain x y = (c.compareInChain y x).swap := by
    unfold compareInChain
    rw [Ordering.swap_then, ← Std.OrientedOrd.eq_swap, ← Std.OrientedOrd.eq_swap]
  rw [reversed, ← compareInChain_lt]
  cases c.compareInChain y x <;> simp

theorem compareInChain_eq (c : Chain A) (x y : A) :
    c.compareInChain x y = .eq ↔ x = y := by
  rw [← c.positionInjective.eq_iff, ← Ordinal.toSemantics_injective.eq_iff]
  have lt := c.compareInChain_lt x y
  have gt := c.compareInChain_gt x y
  cases h : c.compareInChain x y <;> simp [h] at lt gt ⊢
  · exact lt.ne
  · exact le_antisymm gt lt
  · exact gt.ne'

def hasArrow (c : Chain A) (x y : A) : Bool := c.compareInChain x y != .gt

theorem hasArrow_correct (c : Chain A) (x y : A) :
    c.hasArrow x y = c.precedes x y := by
  apply Bool.eq_iff_iff.mpr
  simp [hasArrow, compareInChain_gt, precedes_correct]

end Chain
end Datra.Executable
