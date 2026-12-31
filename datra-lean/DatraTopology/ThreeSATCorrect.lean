import DatraTopology.ThreeSAT

/-! # Correctness of the two switch positions -/

namespace Datra.Topology.Exchange.ThreeSAT

open Atom Slot Key
variable {v c : ℕ} {F : Formula v c} {d : Atom v c → Slot v c}

theorem gates (h : Placement F d) :
    (d (gate true) = limit false ∧ d (gate false) = limit true) ∨
    (d (gate true) = limit true ∧ d (gate false) = limit false) := by
  have p := h.1 (gate true)
  have q := h.1 (gate false)
  have ne := (valid_iff.mp h).2.1.ne (show (gate true : Atom v c) ≠ gate false by simp)
  simp only [Allowed, choices, List.mem_cons, List.not_mem_nil, or_false] at p q
  grind

theorem low_unique (h : Placement F d) (low : d (gate true) = limit false) :
    d = seed := by
  obtain ⟨fit, inj, edge⟩ := valid_iff.mp h
  have earlier (a) (e : Edge F a (gate true)) : number (d a) < keys v c + c := by
    have lt := edge _ _ e
    rw [low] at lt
    exact lt
  have snd (j : Fin c) : d (second j) = aux j := by
    have m := fit (second j)
    have lt := earlier _ (.other j)
    simp [Allowed, choices] at m
    rcases m with e|e|e
    · exact e
    all_goals rw [e] at lt; simp [number] at lt; omega
  have fixed (i) : d (main i) = own i := by
    have m := fit (main i)
    have lt := earlier _ (.before i)
    cases i with
    | occ o =>
      rcases o with ⟨j,k⟩
      simp [Allowed, choices] at m
      rcases m with e|e|e
      · exact e
      all_goals rw [e] at lt; simp only [number] at lt; omega
    | signal x s =>
      simp [Allowed, choices] at m
      rcases m with e|e|e
      · exact e
      all_goals rw [e] at lt; simp only [number] at lt; omega
    | clause j =>
      simp [Allowed, choices] at m
      rcases m with e|e|e
      · exact e
      · rw [e] at lt; simp [number] at lt; omega
      · exact False.elim ((show main (.clause j) ≠ (second j : Atom v c) by simp)
          (inj (e.trans (snd j).symm)))
  funext i
  match i with
  | main k => exact fixed k
  | second j => exact snd j
  | helper k =>
    have m := fit (helper k)
    simp [Allowed, choices] at m
    exact m.resolve_left fun e => (show helper k ≠ main k by simp)
      (inj (e.trans (fixed k).symm))
  | gate true => exact low
  | gate false =>
    rcases gates h with ⟨_, e⟩|⟨e,_⟩
    · exact e
    · simp [low] at e

theorem read_high (h : Placement F d) (high : d (gate false) = limit false) :
    Satisfiable F := by
  obtain ⟨fit, inj, edge⟩ := valid_iff.mp h
  have moved (i) : d (main i) ≠ own i := by
    have m := fit (helper i)
    have lt := edge _ _ (.help i)
    rw [high] at lt
    change number (d (helper i)) < keys v c + c at lt
    simp [Allowed, choices] at m
    rcases m with e|e
    · exact fun eq => (show main i ≠ helper i by simp) (inj (eq.trans e.symm))
    · rw [e] at lt; simp only [number] at lt; omega
  have sig (x : Fin v) (s : Bool) :
      d (main (.signal x s)) = bit x false ∨ d (main (.signal x s)) = bit x true := by
    simpa [Allowed, choices, moved] using fit (main (.signal x s))
  let b (x : Fin v) := decide (d (main (.signal x true)) = bit x true)
  have late (x : Fin v) (s : Bool) (e : d (main (.signal x s)) = bit x true) :
      b x = s := by
    cases s
    · have ne : d (main (.signal x true)) ≠ bit x true := fun eq =>
        (show main (.signal x true) ≠ (main (.signal x false) : Atom v c) by simp)
          (inj (eq.trans e.symm))
      simp [b, ne]
    · simp [b, e]
  have witness (o : Occ c) (free : d (main (.occ o)) ≠ port o) :
      b (F.var o) = F.sign o := by
    have used : d (main (.occ o)) = escape o := by
      simpa [Allowed, choices, moved, free] using fit (main (.occ o))
    apply late
    apply (sig _ _).resolve_left
    intro e
    have lt := edge _ _ (.read o)
    rw [used, e] at lt
    change number (escape o : Slot v c) < number (bit (F.var o) false : Slot v c) at lt
    rcases o with ⟨j,k⟩
    simp only [number] at lt
    have := (F.var (j,k)).isLt
    omega
  refine ⟨b, fun j => ?_⟩
  have m : d (main (.clause j)) = port (j,0) ∨ d (main (.clause j)) = aux j := by
    simpa [Allowed, choices, moved] using fit (main (.clause j))
  rcases m with e|e
  · exact ⟨0, witness (j,0) fun eq => (show main (.occ (j,0)) ≠
      (main (.clause j) : Atom v c) by simp) (inj (eq.trans e.symm))⟩
  · have n := fit (second j)
    simp [Allowed, choices] at n
    rcases n with t|t|t
    · exact False.elim ((show second j ≠ (main (.clause j) : Atom v c) by simp)
        (inj (t.trans e.symm)))
    · exact ⟨1, witness (j,1) fun eq => (show main (.occ (j,1)) ≠
        (second j : Atom v c) by simp) (inj (eq.trans t.symm))⟩
    · exact ⟨2, witness (j,2) fun eq => (show main (.occ (j,2)) ≠
        (second j : Atom v c) by simp) (inj (eq.trans t.symm))⟩

end Datra.Topology.Exchange.ThreeSAT

namespace Datra.Topology.Exchange.ThreeSAT

open Atom Slot Key
variable {v c : ℕ} (F : Formula v c) (b : Fin v → Bool) (w : Fin c → Fin 3)

/-- The satisfying bit assignment and one true occurrence per clause. -/
def lift : Atom v c → Slot v c
  | main (.occ o) => if b (F.var o) = F.sign o then escape o else port o
  | main (.signal x s) => bit x (decide (b x = s))
  | main (.clause j) => if w j = 0 then port (j,0) else aux j
  | second j => if w j = 0 then aux j else port (j,w j)
  | helper i => own i
  | gate s => limit s

/-- A left inverse on occupied slots. In particular, clauses using the
same variable never compete for the same occurrence. -/
def occupant : Slot v c → Atom v c
  | own i => helper i
  | aux j => if w j = 0 then second j else main (.clause j)
  | limit s => gate s
  | port o => if b (F.var o) = F.sign o then
      (if o.2 = 0 then main (.clause o.1) else second o.1) else main (.occ o)
  | bit x s => main (.signal x (if s then b x else !b x))
  | escape o => main (.occ o)
  | spare i => helper i

theorem lift_inj (hw : ∀ j, b (F.var (j,w j)) = F.sign (j,w j)) :
    Function.Injective (lift F b w) := by
  apply Function.LeftInverse.injective (g := occupant F b w)
  rintro (i|j|i|s)
  · cases i with
    | occ o => by_cases e : b (F.var o) = F.sign o <;> simp [lift, occupant, e]
    | signal x s => cases s <;> cases h : b x <;> simp [lift, occupant, h]
    | clause j =>
      have t := hw j
      by_cases e : w j = 0
      · rw [e] at t
        simp [lift, occupant, e, t]
      · simp [lift, occupant, e]
  · by_cases e : w j = 0 <;> simp [lift, occupant, e, hw j]
  · rfl
  · rfl

theorem lift_valid (hw : ∀ j, b (F.var (j,w j)) = F.sign (j,w j)) :
    Placement F (lift F b w) := by
  apply valid_iff.mpr
  refine ⟨?_, lift_inj F b w hw, ?_⟩
  · rintro (i|j|i|s)
    · cases i with
      | occ o => by_cases e : b (F.var o) = F.sign o <;> simp [Allowed, choices, lift, e]
      | signal x s => cases e : decide (b x = s) <;> simp only [Allowed, choices, lift, e] <;> simp
      | clause j => by_cases e : w j = 0 <;> simp [Allowed, choices, lift, e]
    · have : w j = 0 ∨ w j = 1 ∨ w j = 2 := by omega
      rcases this with e|e|e <;> simp [Allowed, choices, lift, e]
    · simp [Allowed, choices, lift]
    · cases s <;> simp [Allowed, choices, lift]
  · intro i j e
    change number (lift F b w i) < number (lift F b w j)
    cases e with
    | read o =>
      rcases o with ⟨j,k⟩
      have hx := (F.var (j,k)).isLt
      by_cases t : b (F.var (j,k)) = F.sign (j,k) <;>
        simp [lift, t, number] <;> omega
    | before i =>
      cases i with
      | occ o =>
        rcases o with ⟨j,k⟩
        simp only [lift]
        split <;> simp only [number, width] <;> omega
      | signal x s =>
        simp only [lift]
        cases decide (b x = s) <;> simp only [number, width] <;> omega
      | clause j =>
        simp only [lift]
        split <;> simp [number, width] <;> omega
    | other j =>
      simp only [lift]
      split <;> simp only [number, width] <;> omega
    | help i =>
      have := key_bound i
      simp only [lift, number]; omega

/-- The input formula is satisfiable iff the specified valid seed has
a distinct competitor, with no condition on how many witnesses it has. -/
theorem second_iff : (∃ d, Placement F d ∧ d ≠ seed) ↔ Satisfiable F := by
  constructor
  · rintro ⟨d,h,ne⟩
    rcases gates h with ⟨low,_⟩|⟨_,high⟩
    · exact (ne (low_unique h low)).elim
    · exact read_high h high
  · rintro ⟨bits,h⟩
    choose witness hw using h
    refine ⟨_, lift_valid F bits witness hw, ?_⟩
    intro eq
    have e := congrFun eq (gate true)
    simp [lift, seed] at e

end Datra.Topology.Exchange.ThreeSAT
