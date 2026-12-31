import DatraTopology.Matching

/-!
# Written order in argumentative maps

Model the success projection of the resolver and its flat positional
scan. The runtime supplies the slot tests, the rows and the deduplication
of replacement maps. We do not decide Datra type membership here.
-/

namespace Datra.Topology.Signature.Matching

universe u v
variable {ρ : Type u} {α : Type v}

/-- The direct one-slot shortcut, hard failure, or the multi-slot path
of resolveReplacements. Lists of replacements have already gone through
nubBy sameReplacements. The guard is computed before written preference. -/
inductive Search (ρ : Type u) where
  | failed
  | direct (r : ρ)
  | routes (everyRow : Bool) (written pooled : List ρ)
  deriving DecidableEq

def Search.pick : Search ρ → Option ρ
  | .failed => none
  | .direct r => some r
  | .routes false _ _ => none
  | .routes true [r] _ => some r
  | .routes true [] [r] => some r
  | .routes true _ _ => none

theorem pick_iff (d : Search ρ) (r : ρ) :
    d.pick = some r ↔
      d = .direct r ∨ (∃ pool, d = .routes true [r] pool) ∨ d = .routes true [] [r] := by
  cases d with
  | failed | direct => simp [Search.pick]
  | routes ok w pool =>
    cases ok
    · simp [Search.pick]
    cases w with
    | nil =>
      match pool with
      | [] | [_] | _ :: _ :: _ => simp [Search.pick]
    | cons x xs => cases xs <;> simp [Search.pick]

/-- A local answer can survive a change of route when completion
identifies the results. This also covers a failing completion. -/
theorem completed_iff (d : Search ρ) (finish : ρ → Option α) (a : α) :
    d.pick.bind finish = some a ↔ ∃ r, finish r = some a ∧
      (d = .direct r ∨ (∃ pool, d = .routes true [r] pool) ∨ d = .routes true [] [r]) := by
  simp only [Option.bind_eq_some_iff, pick_iff]
  exact exists_congr fun _ => and_comm

/-- Build the multi-slot branch from successfully searched rows. Keep
deduplication as a parameter, since the evaluator uses proof of equality
of payloads and does not assume a decidable equality of Datra values. -/
def searchRows (dedup : List ρ → List ρ) (written : List ρ)
    (rows : List (List ρ)) : Search ρ :=
  .routes (rows.all fun row => !row.isEmpty) (dedup written) (dedup rows.flatten)

theorem written_priority (dedup : List ρ → List ρ) (written : List ρ)
    (rows : List (List ρ)) (r : ρ) (ok : ∀ row ∈ rows, row ≠ [])
    (unique : dedup written = [r]) :
    (searchRows dedup written rows).pick = some r := by
  have all : (rows.all fun row => !row.isEmpty) = true := by
    simpa using ok
  rw [searchRows, all, unique]
  rfl

theorem uncovered_row (dedup : List ρ → List ρ) (written : List ρ)
    (rows : List (List ρ)) (empty : [] ∈ rows) :
    (searchRows dedup written rows).pick = none := by
  have bad : (rows.all fun row => !row.isEmpty) = false := by
    simpa using empty
  rw [searchRows, bad]
  rfl

/- The resolver with its actual completion stage left as a parameter.
This criterion compares completed bindings on each view, even when
distinct replacement maps complete to the same specified values. -/
section
open CategoryTheory
variable {I : Type u} {R : I → Type u} {T : (Set I)ᵒᵖ ⥤ Type u}
variable (search : ∀ X, T.obj X → Search ρ)
  (finish : ∀ X, T.obj X → ρ → Option ((assignments R).obj X))

def resolve : Matcher T R := fun X t => (search X t).pick.bind (finish X t)

theorem stable_iff {X} (t : T.obj X) (a : (assignments R).obj X) :
    Stable (resolve search finish) X t a ↔
    ∀ ⦃Y⦄ (f : X ⟶ Y), ∃ r,
      finish Y (T.map f t) r = some ((assignments R).map f a) ∧
      (search Y (T.map f t) = .direct r ∨
       (∃ pool, search Y (T.map f t) = .routes true [r] pool) ∨
       search Y (T.map f t) = .routes true [] [r]) := by
  simp only [Stable, resolve, completed_iff]
end

/-- One slot of the reference trace after named reservations. A hole
consumed no token. A skip, when modeled, is an actual token. -/
structure Slot (α : Type v) where
  accepts : α → Bool
  token : Option α

abbrev Row (α : Type v) := List (Slot α)

def tokens (xs : Row α) : List α := xs.filterMap Slot.token

/-- Greedy matchPositional for fixed one-token tests, without variadic
packing. Only the acceptance predicates are consulted during search. -/
def scan : Row α → List α → Option (List (Option α))
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: xs, [] => (scan xs []).map (none :: ·)
  | s :: xs, a :: rest =>
      if s.accepts a then (scan xs rest).map (some a :: ·)
      else (scan xs (a :: rest)).map (none :: ·)

def Replays (xs : Row α) := scan xs (tokens xs) = some (xs.map Slot.token)

theorem replay_taken (p : α → Bool) (a : α) (xs : Row α) :
    Replays (⟨p, some a⟩ :: xs) ↔ p a = true ∧ Replays xs := by
  cases h : p a <;> simp [Replays, tokens, scan, h, Option.map_eq_some_iff]

theorem replay_hole (p : α → Bool) (xs : Row α) :
    Replays (⟨p, none⟩ :: xs) ↔
      (∀ a ∈ (tokens xs).head?, p a = false) ∧ Replays xs := by
  unfold Replays
  have eq : tokens (⟨p, none⟩ :: xs) = tokens xs := rfl
  rw [eq]
  cases h : tokens xs with
  | nil => simp [scan, Option.map_eq_some_iff]
  | cons a rest => cases ha : p a <;> simp [scan, ha, Option.map_eq_some_iff]

/-- No earlier unfilled slot can accept a later token, even when
deletion removes every intervening input. -/
def Safe : Row α → Prop
  | [] => True
  | ⟨p, some a⟩ :: xs => p a = true ∧ Safe xs
  | ⟨p, none⟩ :: xs => (∀ a ∈ tokens xs, p a = false) ∧ Safe xs

theorem Safe.replays {xs : Row α} (h : Safe xs) : Replays xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    obtain ⟨p, _ | a⟩ := s
    · exact (replay_hole p xs).mpr ⟨fun a ha => h.1 a (List.mem_of_mem_head? ha), ih h.2⟩
    · exact (replay_taken p a xs).mpr ⟨h.1, ih h.2⟩

theorem Safe.sublist {xs ys : Row α} (h : Safe xs) (sub : ys.Sublist xs) : Safe ys := by
  induction sub with
  | slnil => trivial
  | cons s _ ih =>
    obtain ⟨p, _ | a⟩ := s <;> exact ih h.2
  | cons₂ s sub ih =>
    obtain ⟨p, _ | a⟩ := s
    · exact ⟨fun a ha => h.1 a ((sub.filterMap Slot.token).subset ha), ih h.2⟩
    · exact ⟨h.1, ih h.2⟩

/-- It suffices to replay views of at most two slots. -/
theorem safe_of_pairs (xs : Row α)
    (h : ∀ ys : Row α, ys.Sublist xs → ys.length ≤ 2 → Replays ys) : Safe xs := by
  induction xs with
  | nil => trivial
  | cons s xs ih =>
    have tail := ih (fun ys sub => h ys (sub.cons s))
    obtain ⟨p, _ | a⟩ := s
    · refine ⟨?_, tail⟩
      intro a ha
      obtain ⟨⟨q,b⟩, mem, eq⟩ := List.mem_filterMap.mp ha
      change b = some a at eq
      subst b
      have two := h _ ((List.singleton_sublist.mpr mem).cons₂ ⟨p, none⟩) (by simp)
      exact ((replay_hole p _).mp two).1 a rfl
    · have one := h _ ((List.nil_sublist xs).cons₂ ⟨p, some a⟩) (by simp)
      exact ⟨((replay_taken p a _).mp one).1, tail⟩

theorem all_views_iff (xs : Row α) :
    (∀ ys : Row α, ys.Sublist xs → Replays ys) ↔ Safe xs :=
  ⟨fun h => safe_of_pairs xs fun ys sub _ => h ys sub,
   fun h _ sub => (h.sublist sub).replays⟩

/-- The string consumes the middle slot. Deleting that slot and the
string changes the position of the number, even though both scans succeed. -/
theorem exposed_hole :
    let a : Slot Bool := ⟨id, none⟩
    let b : Slot Bool := ⟨Bool.not, some false⟩
    let c : Slot Bool := ⟨id, some true⟩
    Replays [a,b,c] ∧ scan [a,c] [true] = some [some true,none] ∧ ¬ Replays [a,c] := by
  exact ⟨rfl, rfl, by intro h; cases h⟩

end Datra.Topology.Signature.Matching
