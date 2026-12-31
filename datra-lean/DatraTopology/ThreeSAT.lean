import DatraTopology.Exchange

/-!
# From a ternary Boolean formula to a second legal placement

Each occurrence has a separate port. An occurrence can vacate its port
only if the corresponding signed variable has the late signal slot.
Two final atoms sharing one early and one late slot select between the
known placement and the formula. All prerequisite paths have length ≤ 2.
-/

namespace Datra.Topology.Exchange.ThreeSAT

abbrev Occ (c : ℕ) := Fin c × Fin 3

structure Formula (v c : ℕ) where
  var : Occ c → Fin v
  sign : Occ c → Bool

variable {v c : ℕ} (F : Formula v c)

def Satisfiable := ∃ b : Fin v → Bool, ∀ j : Fin c, ∃ k : Fin 3,
  b (F.var (j,k)) = F.sign (j,k)

inductive Key (v c : ℕ) where
  | occ (o : Occ c)
  | signal (x : Fin v) (s : Bool)
  | clause (j : Fin c)
  deriving Fintype, DecidableEq

inductive Atom (v c : ℕ) where
  | main (i : Key v c)
  | second (j : Fin c)
  | helper (i : Key v c)
  | gate (s : Bool)
  deriving Fintype, DecidableEq

inductive Slot (v c : ℕ) where
  | own (i : Key v c)
  | aux (j : Fin c)
  | limit (s : Bool)
  | port (o : Occ c)
  | bit (x : Fin v) (s : Bool)
  | escape (o : Occ c)
  | spare (i : Key v c)
  deriving Fintype, DecidableEq

open Atom Slot Key

/-- The order of the private slots places occurrences before signals. -/
def keyNo : Key v c → ℕ
  | .occ (j,k) => 3*j.val + k.val
  | .signal x s => 3*c + 2*x.val + s.toNat
  | .clause j => 3*c + 2*v + j.val

abbrev keys (v c : ℕ) := 4*c + 2*v
abbrev width (v c : ℕ) := 2 * keys v c + c + 2 + 6*c + 2*v

theorem key_bound (i : Key v c) : keyNo i < keys v c := by
  cases i with
  | occ o => rcases o with ⟨j,k⟩; simp only [keyNo, keys]; omega
  | signal x s => cases s <;> simp [keyNo, keys] <;> omega
  | clause j => simp only [keyNo, keys]; omega

theorem key_inj : Function.Injective (keyNo (v := v) (c := c)) := by
  rintro (⟨j,k⟩|⟨x,s⟩|j) (⟨p,q⟩|⟨y,t⟩|p) <;>
    simp only [keyNo, Key.occ.injEq, Key.signal.injEq, Key.clause.injEq, Prod.mk.injEq]
  all_goals try cases s
  all_goals try cases t
  all_goals try simp
  all_goals omega

def number : Slot v c → ℕ
  | .own i => keyNo i
  | .aux j => keys v c + j.val
  | .limit false => keys v c + c
  | .port (j,k) => keys v c + c + 1 + 3*j.val + k.val
  | .bit x false => keys v c + 4*c + 1 + x.val
  | .escape (j,k) => keys v c + 4*c + 1 + v + 3*j.val + k.val
  | .bit x true => keys v c + 7*c + 1 + v + x.val
  | .spare i => keys v c + 7*c + 1 + 2*v + keyNo i
  | .limit true => width v c - 1

theorem number_bound (s : Slot v c) : number s < width v c := by
  cases s with
  | own i | spare i => have := key_bound i; simp only [number, width]; omega
  | aux j => simp only [number, width]; omega
  | limit b => cases b <;> simp only [number, width] <;> omega
  | bit x b => cases b <;> simp only [number, width] <;> omega
  | port o | escape o => rcases o with ⟨j,k⟩; simp only [number, width]; omega

set_option maxHeartbeats 1000000 in
theorem number_inj : Function.Injective (number (v := v) (c := c)) := by
  rintro (i|x|(_|_)|⟨x,k⟩|⟨x,(_|_)⟩|⟨x,k⟩|i)
    (j|y|(_|_)|⟨y,l⟩|⟨y,(_|_)⟩|⟨y,l⟩|j)
  all_goals
    simp only [number, width, Slot.own.injEq, Slot.spare.injEq, Slot.port.injEq,
      Slot.aux.injEq, Slot.limit.injEq, Slot.bit.injEq, Slot.escape.injEq, Prod.mk.injEq]
    try have hi := key_bound i
    try have hj := key_bound j
  all_goals try simp
  all_goals first | exact fun e => key_inj e | omega

instance : LinearOrder (Slot v c) := LinearOrder.lift' number number_inj

def encode (s : Slot v c) : Fin (width v c) := ⟨number s, number_bound s⟩

theorem encode_inj : Function.Injective (encode (v := v) (c := c)) :=
  fun _ _ h => number_inj (congrArg Fin.val h)

def choices : Atom v c → List (Slot v c)
  | main (.occ o) => [own (.occ o), port o, escape o]
  | main (.signal x s) => [own (.signal x s), bit x false, bit x true]
  | main (.clause j) => [own (.clause j), port (j,0), aux j]
  | second j => [aux j, port (j,1), port (j,2)]
  | helper i => [own i, spare i]
  | gate _ => [limit false, limit true]

def Allowed (i : Atom v c) (s : Slot v c) := s ∈ choices i

inductive Edge : Atom v c → Atom v c → Prop where
  | read (o : Occ c) : Edge (main (.occ o)) (main (.signal (F.var o) (F.sign o)))
  | before (i : Key v c) : Edge (main i) (gate true)
  | other (j : Fin c) : Edge (second j) (gate true)
  | help (i : Key v c) : Edge (helper i) (gate false)

abbrev Placement := Valid (Edge F) Allowed

def seed : Atom v c → Slot v c
  | main i => own i
  | second j => aux j
  | helper i => spare i
  | gate s => limit (!s)

theorem seed_valid : Placement F seed := by
  apply valid_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro (i|j|i|s)
    · cases i <;> simp [seed, Allowed, choices]
    · simp [seed, Allowed, choices]
    · simp [seed, Allowed, choices]
    · cases s <;> simp [seed, Allowed, choices]
  · intro i j
    cases i <;> cases j <;> simp [seed]
  · intro i j e
    change number (seed i) < number (seed j)
    cases e with
    | read o =>
      rcases o with ⟨j,k⟩
      simp only [seed, number, keyNo]
      omega
    | before i => simpa [seed, number] using lt_of_lt_of_le (key_bound i) (Nat.le_add_right _ c)
    | other j => simp [seed, number]
    | help i => have := key_bound i; simp [seed, number, width]; omega

end Datra.Topology.Exchange.ThreeSAT
