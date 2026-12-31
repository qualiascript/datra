import DatraTopology.Addressed

/-! # Following addresses without a random-access primitive

The low bit determines one branch. The other subtree is shared on a
write. Counts are inspected or constructed nodes, with address bit
operations and pointers kept separate from the cost of navigation.
-/

namespace Datra.Topology.Exchange.Addressed

inductive Tree (A : Type) : ℕ → Type where
  | leaf (x : A) : Tree A 0
  | fork {h : ℕ} (l r : Tree A h) : Tree A (h+1)

namespace Tree
variable {A : Type} {h : ℕ}

/-- Share the blank child. Only the path to a changed cell will
subsequently need rebuilding. -/
def buildBlank (x : A) : (h : ℕ) → Tree A h × ℕ
  | 0 => (leaf x,1)
  | h+1 => let t := buildBlank x h; (fork t.1 t.1,t.2+1)

theorem blank_cost (x : A) (h : ℕ) : (buildBlank x h).2 = h+1 := by
  induction h <;> simp_all [buildBlank]

def blank (x : A) (h : ℕ) := (buildBlank x h).1

def lookup : {h : ℕ} → Tree A h → ℕ → A × ℕ
  | _, leaf x, _ => (x,1)
  | _, fork l r, i =>
    let t := if i % 2 = 0 then l else r
    let z := lookup t (i/2)
    (z.1,z.2+1)

def replace : {h : ℕ} → Tree A h → ℕ → A → Tree A h × ℕ
  | _, leaf _, _, x => (leaf x,1)
  | _, fork l r, i, x =>
    if i % 2 = 0 then
      let z := replace l (i/2) x
      (fork z.1 r,z.2+1)
    else
      let z := replace r (i/2) x
      (fork l z.1,z.2+1)

theorem lookup_cost (t : Tree A h) (i : ℕ) : (lookup t i).2 = h + 1 := by
  induction t generalizing i with
  | leaf => rfl
  | fork l r il ir =>
    by_cases e : i%2 = 0 <;> simp [lookup,e,il,ir]

theorem replace_cost (t : Tree A h) (i : ℕ) (x : A) : (replace t i x).2 = h + 1 := by
  induction t generalizing i with
  | leaf => rfl
  | fork l r il ir =>
    by_cases e : i%2 = 0 <;> simp [replace,e,il,ir]

theorem initial (x : A) (i h : ℕ) : (lookup (blank x h) i).1 = x := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    change (lookup (fork (blank x h) (blank x h)) i).1 = x
    simp [lookup,ih]

theorem after (t : Tree A h) (i : ℕ) (x : A) (j : ℕ) (hi : i < 2^h) (hj : j < 2^h) :
    (lookup (replace t i x).1 j).1 = if j = i then x else (lookup t j).1 := by
  induction t generalizing i j with
  | leaf =>
    simp only [pow_zero] at hi hj
    rw [if_pos (by omega : j = i)]
    rfl
  | @fork h l r il ir =>
    rw [pow_succ] at hi hj
    have a := il (i/2) (j/2) (by omega) (by omega)
    have b := ir (i/2) (j/2) (by omega) (by omega)
    by_cases e : i%2 = 0 <;> by_cases f : j%2 = 0
    · simp only [lookup,replace,e,f,↓reduceIte,a]
      split <;> split <;> first | rfl | omega
    · simp [lookup,replace,e,f, show j ≠ i by omega]
    · simp [lookup,replace,e,f, show j ≠ i by omega]
    · simp only [lookup,replace,e,f,↓reduceIte,b]
      split <;> split <;> first | rfl | omega

end Tree

def trees : Memory where
  Cells n A := Tree A (Nat.clog 2 n)
  init n x := Tree.blank x _
  read t i := (Tree.lookup t i.val).1
  write t i x := (Tree.replace t i.val x).1
  initial := by intros; apply Tree.initial
  after := by
    intro n A t i x j
    have h := Nat.le_pow_clog (by decide : 1 < 2) n
    rw [Tree.after _ _ _ _ (lt_of_lt_of_le i.isLt h) (lt_of_lt_of_le j.isLt h)]
    simp [Fin.val_inj]

/-- An access stream can mix reads and writes. The state threaded into
the next instruction is the result of the preceding one. -/
inductive Op (n : ℕ) (A : Type)
  | read (i : Fin n)
  | write (i : Fin n) (x : A)

variable {n : ℕ} {A : Type}

def runTree (t : Tree A (Nat.clog 2 n)) : List (Op n A) →
    Tree A (Nat.clog 2 n) × List A × ℕ
  | [] => (t,[],0)
  | .read i :: ops =>
    let z := t.lookup i.val
    let rest := runTree t ops
    (rest.1,z.1::rest.2.1,z.2+rest.2.2)
  | .write i x :: ops =>
    let z := t.replace i.val x
    let rest := runTree z.1 ops
    (rest.1,rest.2.1,z.2+rest.2.2)

theorem stream_cost (t : Tree A (Nat.clog 2 n)) (ops : List (Op n A)) :
    (runTree t ops).2.2 = ops.length * (Nat.clog 2 n + 1) := by
  induction ops generalizing t with
  | nil => simp [runTree]
  | cons op ops ih =>
    cases op <;> simp [runTree,Tree.lookup_cost,Tree.replace_cost,ih, Nat.add_mul, Nat.add_comm]

theorem width_iff (n w : ℕ) : Nat.clog 2 n ≤ w ↔ n ≤ 2^w :=
  Nat.clog_le_iff_le_pow (by decide)

/-- Any injective representation by w binary choices needs at
least this many bits, regardless of the order of the tests. -/
theorem bits_needed {w : ℕ} (code : Fin n → Fin w → Bool)
    (inj : Function.Injective code) : Nat.clog 2 n ≤ w := by
  rw [width_iff]
  simpa using Fintype.card_le_of_injective code inj

/-- A fixed branch budget cannot represent arbitrarily many distinct
cells. This is a statement about binary navigation, not all machines. -/
theorem no_uniform_bound (w : ℕ) : w < Nat.clog 2 (2^w+1) := by
  rw [← not_le, width_iff]
  omega

end Datra.Topology.Exchange.Addressed
