import DatraTopology.FolioSum

/-! # The prime-support example of a prime folio sum

Use the nonzero mask n+1 for row n. The positive integers with empty
prime support consist of 1 alone, so that mask could not supply a row.
-/

namespace Datra.Topology.FolioSum

noncomputable section

def supportRow (n : ℕ) : Finset ℕ :=
  (n + 1).bitIndices.toFinset.image (Nat.nth Nat.Prime)

theorem supportRow_injective : Function.Injective supportRow := by
  intro n m e
  have h := Finset.image_injective (Nat.nth_strictMono Nat.infinite_setOf_prime).injective e
  have bits : (n + 1).bitIndices = (m + 1).bitIndices :=
    Nat.bitIndices_sorted.eq_of_mem_iff Nat.bitIndices_sorted fun i => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, h]
  have same := congrArg (fun l : List ℕ => (l.map (fun i => 2 ^ i)).sum) bits
  simpa using same

theorem supportRow_nonempty (n : ℕ) : (supportRow n).Nonempty := by
  rw [supportRow, Finset.image_nonempty, Finset.nonempty_iff_ne_empty]
  intro e
  have empty : (n + 1).bitIndices = [] := by simpa using e
  have h := Nat.twoPowSum_bitIndices (n + 1)
  simp [empty] at h

/-- Rank t stands for the integer t+2. -/
def inRow (n t : ℕ) : Prop := (t + 2).primeFactors = supportRow n

theorem row_infinite (n : ℕ) : (setOf (inRow n)).Infinite := by
  let b := ∏ p ∈ supportRow n, p
  have hb : b.primeFactors = supportRow n := by
    apply Nat.primeFactors_prod
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime i
  have two : 1 < b := by
    have ne : b.primeFactors ≠ ∅ := hb.symm ▸ (supportRow_nonempty n).ne_empty
    rw [Ne, Nat.primeFactors_eq_empty] at ne
    omega
  have bound (k : ℕ) : 2 ≤ b ^ (k + 1) := by
    have := Nat.lt_pow_self (n := k + 1) two
    omega
  have mono : StrictMono (fun k : ℕ => b ^ (k + 1) - 2) := by
    intro i j lt
    have grow : b ^ (i + 1) < b ^ (j + 1) := Nat.pow_lt_pow_right two (Nat.succ_lt_succ lt)
    have lo := bound i
    change b ^ (i + 1) - 2 < b ^ (j + 1) - 2
    omega
  apply Set.infinite_of_injective_forall_mem mono.injective
  intro k
  change (b ^ (k + 1) - 2 + 2).primeFactors = _
  rw [Nat.sub_add_cancel (bound k), Nat.primeFactors_pow_succ, hb]

def supportRank (p : Grid) := Nat.nth (inRow p.1) p.2

theorem supportRank_injective : Function.Injective supportRank := by
  rintro ⟨n, k⟩ ⟨m, l⟩ e
  change Nat.nth (inRow n) k = Nat.nth (inRow m) l at e
  have h := Nat.nth_mem_of_infinite (row_infinite n) k
  rw [e] at h
  have eq := supportRow_injective (Eq.trans (Eq.symm h)
    (Nat.nth_mem_of_infinite (row_infinite m) l))
  subst m
  rw [(Nat.nth_strictMono (row_infinite n)).injective e]

theorem supportRank_surjective : Function.Surjective supportRank := by
  classical
  intro t
  let s := (t + 2).primeFactors
  let indices := s.image (Nat.count Nat.Prime)
  let l := indices.sort (· ≤ ·)
  let mask := (l.map (fun i => 2 ^ i)).sum
  have bits : mask.bitIndices = l := Nat.bitIndices_twoPowsum indices.sort_sorted_lt
  have back : mask.bitIndices.toFinset.image (Nat.nth Nat.Prime) = s := by
    rw [bits, show l.toFinset = indices from Finset.sort_toFinset _ _, Finset.image_image]
    exact Finset.image_congr (fun p hp => Nat.nth_count (Nat.prime_of_mem_primeFactors hp))
      |>.trans Finset.image_id
  have pos : mask ≠ 0 := by
    intro h
    have empty : (t + 2).primeFactors = ∅ := by rw [← show _ = (t+2).primeFactors from back, h]; simp
    rw [Nat.primeFactors_eq_empty] at empty
    omega
  have h : inRow (mask - 1) t := by
    unfold inRow supportRow
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pos)]
    exact back.symm
  exact ⟨(mask - 1, Nat.count (inRow (mask - 1)) t), Nat.nth_count h⟩

def canonicalPrime : Prime where
  rank := ⟨supportRank, supportRank_injective⟩
  cut := id
  start := rfl
  grows := strictMono_id

theorem canonical_same_sieve (X : LowerSet Grid) :
    canonicalPrime.stageSieve X = diagonal.stageSieve X :=
  prime_same_sieve canonicalPrime X

end
end Datra.Topology.FolioSum
