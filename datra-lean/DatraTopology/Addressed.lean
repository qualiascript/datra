import DatraTopology.BinaryWork

/-!
# Addressed tables

The address function is part of the implementation. In particular a
literal is decoded by arithmetic on the atom index and two tags, without
enumerating a finite type. Candidate rows are supplied in a sized array.
-/

namespace Datra.Topology.Exchange.Addressed
open Imp

structure Memory where
  Cells : ℕ → Type → Type
  init : {A : Type} → (n : ℕ) → A → Cells n A
  read : {n : ℕ} → {A : Type} → Cells n A → Fin n → A
  write : {n : ℕ} → {A : Type} → Cells n A → Fin n → A → Cells n A
  initial : ∀ {n} {A : Type} (x : A) (i : Fin n), read (init n x) i = x
  after : ∀ {n} {A : Type} (t : Cells n A) (i : Fin n) (x : A) (j : Fin n),
    read (write t i x) j = if j = i then x else read t j

/-- A vector stores a Lean array and an erased proof of its length. -/
def arrays : Memory where
  Cells n A := Vector A n
  init n x := Vector.replicate n x
  read t i := t.get i
  write t i x := t.set i.val x i.isLt
  initial := by intros; simp
  after := by
    intro n A t i x j
    simp only [Vector.get_eq_getElem,Vector.getElem_set]
    by_cases e : j = i
    · subst j; simp
    · simp [e, show i.val ≠ j.val from fun h => e (Fin.ext h).symm]

structure Layout (K : Type) where
  size : ℕ
  addr : K → Fin size
  inj : Function.Injective addr

def direct (n : ℕ) : Layout (Fin n) := ⟨n,id,Function.injective_id⟩

variable {m : ℕ}
def literalAddress : Lit (Fin m) → Fin (6*m)
  | (.inl i,s) => ⟨6*i.val + s.toNat, by
      cases s <;> simp
      omega⟩
  | (.inr (i,t),s) => ⟨6*i.val + 2 + 2*t.toNat + s.toNat,
      by cases s <;> cases t <;> simp <;> omega⟩

def literalLayout (m : ℕ) : Layout (Lit (Fin m)) where
  size := 6*m
  addr := literalAddress
  inj := by
    intro l r eq
    have e := congrArg Fin.val eq
    rcases l with ⟨i|⟨i,t⟩,s⟩ <;> rcases r with ⟨j|⟨j,u⟩,b⟩
    all_goals try cases t
    all_goals try cases u
    all_goals cases s <;> cases b <;> simp [literalAddress] at e ⊢ <;> omega

variable {K A : Type} {M : Memory} {p : Layout K}

structure Table (M : Memory) (p : Layout K) (A : Type) where
  cells : M.Cells p.size A

namespace Table

def fill (M : Memory) (p : Layout K) (x : A) : Table M p A := ⟨M.init _ x⟩
def get (t : Table M p A) (i : K) : A := M.read t.cells (p.addr i)
def set (t : Table M p A) (i : K) (x : A) : Table M p A :=
  ⟨M.write t.cells (p.addr i) x⟩

@[simp] theorem get_fill (M : Memory) (p : Layout K) (x : A) :
    (fill M p x).get = fun _ => x := funext fun _ => M.initial _ _

@[simp] theorem get_set [DecidableEq K] (t : Table M p A) (i : K) (x : A) :
    (t.set i x).get = Function.update t.get i x := by
  funext j
  simp only [get,set,M.after]
  by_cases e : j = i
  · subst j; simp
  · simp [e, p.inj.ne e, get]

def push (t : Table M p (List A)) (i : K) (x : A) :=
  t.set i (x :: t.get i)

def bucket (M : Memory) (p : Layout K) (f : A → K) (xs : List A) :=
  xs.foldr (fun x t => push t (f x) x) (fill M p [])

theorem bucket_eq [DecidableEq K] (M : Memory) (p : Layout K) (f : A → K) (xs : List A) :
    (bucket M p f xs).get = DFS.scatter f xs := by
  induction xs with
  | nil => exact get_fill _ _ _
  | cons x xs ih =>
    change ((bucket M p f xs).push (f x) x).get = _
    rw [DFS.scatter_cons,push,get_set,ih]

def store (t : Table M p (Option A)) (f : A → K) (xs : List A) :=
  xs.foldr (fun x t => t.set (f x) (some x)) t

theorem store_eq [DecidableEq K] (t : Table M p (Option A)) (f : A → K) (xs : List A) :
    (t.store f xs).get = DFS.storeKey f xs t.get := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((t.store f xs).set (f x) (some x)).get = _
    rw [get_set,ih]
    rfl

end Table
end Datra.Topology.Exchange.Addressed
