import Executable.Dominion

namespace Datra.Executable.Dominion

-- ALIGN: DOMINION-EMPTY-TAGS.
def empty : Dominion Empty := ⟨Empty.elim, fun _ => none, fun x => nomatch x⟩

-- ALIGN: DOMINION-UNIT-TAGS.
def unit : Dominion Unit :=
  ⟨fun _ => 0, fun n => if n = 0 then some () else none, fun _ => rfl⟩

variable {A B : Type*} (left : Dominion A) (right : Dominion B)

-- ALIGN: DOMINION-TAG-RANK.
def tagRank : A ⊕ B → Nat
  | .inl x => 2 * left.rank x
  | .inr y => 2 * right.rank y + 1

-- ALIGN: DOMINION-TAG-UNRANK.
def tagUnrank (n : Nat) : Option (A ⊕ B) :=
  if n % 2 = 0 then (left.unrank (n / 2)).map Sum.inl
  else (right.unrank (n / 2)).map Sum.inr

-- ALIGN: DOMINION-TAG-ROUNDTRIP.
theorem tagRoundTrip (tag : A ⊕ B) :
    tagUnrank left right (tagRank left right tag) = some tag := by
  cases tag <;> simp [tagRank, tagUnrank, Nat.add_div, coherence]

-- ALIGN: DOMINION-TAG-SUM.
def sumDominions : Dominion (A ⊕ B) :=
  ⟨tagRank left right, tagUnrank left right, tagRoundTrip left right⟩

/-- Checked reverse lookup verifies just the selected child. No assumption
about the partial inverse at unused ranks is required. -/
theorem lookupRank_sum (n : Nat) :
    (sumDominions left right).lookupRank n =
      if n % 2 = 0 then (left.lookupRank (n / 2)).map Sum.inl
      else (right.lookupRank (n / 2)).map Sum.inr := by
  simp only [lookupRank, sumDominions, tagUnrank]
  by_cases even : n % 2 = 0
  · simp only [if_pos even]
    cases left.unrank (n / 2) with
    | none => rfl
    | some x =>
        have eq : 2 * left.rank x = n ↔ left.rank x = n / 2 := by omega
        simp only [Option.map_some, tagRank, eq]
        split <;> rfl
  · simp only [if_neg even]
    cases right.unrank (n / 2) with
    | none => rfl
    | some y =>
        have eq : 2 * right.rank y + 1 = n ↔ right.rank y = n / 2 := by omega
        simp only [Option.map_some, tagRank, eq]
        split <;> rfl

theorem three_leaves :
    let l := sumDominions (sumDominions unit unit) unit
    let r := sumDominions unit (sumDominions unit unit)
    [l.rank (.inl (.inl ())), l.rank (.inl (.inr ())), l.rank (.inr ())] = [0, 2, 1] ∧
      [r.rank (.inl ()), r.rank (.inr (.inl ())), r.rank (.inr (.inr ()))] = [0, 1, 3] ∧
      r.lookupRank 2 = none := by decide

end Datra.Executable.Dominion
