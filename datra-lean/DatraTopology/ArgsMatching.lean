import DatraTopology.Args
import DatraTopology.WrittenOrder

/-!
# Matching a finite prefix of homogeneous slots

Work after type checking and recognition of the generated names. A row is
split into reservations (arg i, value) and the remaining values in written
order. An unrecognized identifier contributes to the latter. One occurrence
consumes one slot. The split retains repeated values.
-/

namespace Datra.Topology.Args

open CategoryTheory Datra.Semantics

universe u v
variable {A : Type u} {B : Type v}

open Signature.Matching in
/-- In the positional part after reservations, every slot is filled.
The written scan of §27 replays on every retained sublist. -/
theorem replay_positional (xs : List A) :
    ∀ ys : Row A, ys.Sublist (xs.map (fun a => (⟨fun _ => true, some a⟩ : Slot A))) →
      Replays ys := by
  apply (all_views_iff _).mpr
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨rfl, ih⟩

/-- Remove the named positions, fill the remaining ones in order, then
restore each reserved value at its original position. -/
def fill (ks : List ℕ) : List (ℕ × A) → List A → Option (List A)
  | [], xs => if xs.length = ks.length then some xs else none
  | (i, a) :: rs, xs =>
    if i ∈ ks then (fill (ks.erase i) rs xs).map (fun ys => ys.insertIdx (ks.idxOf i) a)
    else none

/-- The order of the available positions is part of this invariant. -/
theorem fill_iff (ks : List ℕ) (distinct : ks.Nodup) (rs : List (ℕ × A)) (xs : List A) :
    (fill ks rs xs).isSome ↔
      rs.length + xs.length = ks.length ∧ (rs.map Prod.fst).Nodup ∧
        ∀ i ∈ rs.map Prod.fst, i ∈ ks := by
  induction rs generalizing ks with
  | nil => simp [fill]
  | cons r rs ih =>
    obtain ⟨i, a⟩ := r
    by_cases hi : i ∈ ks
    · have len := List.idxOf_lt_length_of_mem hi
      simp only [fill, if_pos hi, Option.isSome_map, ih _ (distinct.erase _),
        List.length_erase_of_mem hi, List.map_cons, List.nodup_cons, List.length_cons,
        distinct.mem_erase_iff, List.forall_mem_cons]
      constructor
      · rintro ⟨h, nd, sub⟩
        exact ⟨by omega, ⟨fun m => (sub i m).1 rfl, nd⟩, hi, fun j hj => (sub j hj).2⟩
      · rintro ⟨h, ⟨fresh, nd⟩, _, sub⟩
        exact ⟨by omega, nd, fun j hj => ⟨fun e => fresh (e ▸ hj), sub j hj⟩⟩
    · simp [fill, hi]

/-- Restoring a reservation changes only the order of the graph. -/
private theorem restore {ks : List ℕ} {i : ℕ} (hi : i ∈ ks) (a : A) (ys : List A)
    (hlen : ys.length = (ks.erase i).length) :
    (ks.zip (ys.insertIdx (ks.idxOf i) a)).Perm ((i, a) :: (ks.erase i).zip ys) := by
  induction ks generalizing ys with
  | nil => contradiction
  | cons k ks ih =>
    by_cases h : k = i
    · subst k; simp
    have ne : ¬ (k == i) = true := by simpa
    rw [List.erase_cons_tail ne] at hlen ⊢
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rw [List.idxOf_cons_ne _ h, List.insertIdx_succ_cons, List.zip_cons_cons,
        List.zip_cons_cons]
      have hi' : i ∈ ks := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      exact (List.Perm.cons _ (ih hi' ys (by simpa using hlen))).trans (.swap _ _ _)

/-- Every successful result has exactly the graph of the reservations
together with the increasing zip of the unused slots and positional inputs. -/
theorem fill_spec {ks : List ℕ} {rs : List (ℕ × A)} {xs ys : List A}
    (ok : fill ks rs xs = some ys) :
    ys.length = ks.length ∧
    (ks.zip ys).Perm (rs ++ (ks.diff (rs.map Prod.fst)).zip xs) := by
  induction rs generalizing ks ys with
  | nil =>
    simp only [fill] at ok
    split at ok
    · cases ok; simp_all
    · contradiction
  | cons r rs ih =>
    obtain ⟨i, a⟩ := r
    simp only [fill] at ok
    split at ok
    · next hi =>
      obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨len, perm⟩ := ih hz
      constructor
      · have h := List.idxOf_lt_length_of_mem hi
        rw [List.length_erase_of_mem hi] at len
        rw [List.length_insertIdx_of_le_length (by omega)]; omega
      · rw [List.map_cons, List.diff_cons]
        exact (restore hi a zs len).trans (.cons _ perm)
    · contradiction

def resolve (rs : List (ℕ × A)) (xs : List A) : Option (Word A) :=
  (fill (List.range (rs.length + xs.length)) rs xs).map erase.symm

theorem accepts_iff (rs : List (ℕ × A)) (xs : List A) :
    (resolve rs xs).isSome ↔ (rs.map Prod.fst).Nodup ∧
      ∀ i ∈ rs.map Prod.fst, i < rs.length + xs.length := by
  simp only [resolve, Option.isSome_map, fill_iff _ List.nodup_range, List.length_range,
    true_and, List.mem_range]

theorem page_iff (k : ℕ) (rs : List (ℕ × A)) (xs : List A) :
    (fill (List.range k) rs xs).isSome ↔
      k = rs.length + xs.length ∧ (resolve rs xs).isSome := by
  rw [fill_iff _ List.nodup_range, accepts_iff, List.length_range]
  simp only [List.mem_range]
  aesop

theorem positional (xs : List A) : resolve [] xs = some (erase.symm xs) := by
  simp [resolve, fill]

theorem result_spec {rs : List (ℕ × A)} {xs : List A} {w : Word A}
    (h : resolve rs xs = some w) :
    w.1 = rs.length + xs.length ∧
    ((List.range w.1).zip (erase w)).Perm
      (rs ++ ((List.range w.1).diff (rs.map Prod.fst)).zip xs) := by
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hl, hp⟩ := fill_spec hy
  rw [Equiv.apply_symm_apply]
  change ys.length = _ ∧ ((List.range ys.length).zip ys).Perm _
  rw [List.length_range] at hl
  simpa only [show (erase.symm ys).1 = ys.length from rfl, hl, true_and] using hp

def send (f : A → B) (rs : List (ℕ × A)) := rs.map fun r => (r.1, f r.2)

theorem fill_map (f : A → B) (ks : List ℕ) (rs : List (ℕ × A)) (xs : List A) :
    fill ks (send f rs) (xs.map f) = (fill ks rs xs).map (List.map f) := by
  induction rs generalizing ks with
  | nil => simp [send, fill]
  | cons r rs ih =>
    obtain ⟨i, a⟩ := r
    change fill ks ((i, f a) :: send f rs) _ = _
    simp only [fill, ih]
    split <;> simp [Option.map_map, Function.comp_def, List.map_insertIdx]

/-- No injectivity hypothesis on the payload transformation. -/
theorem resolve_map (f : A → B) (rs : List (ℕ × A)) (xs : List A) :
    resolve (send f rs) (xs.map f) = (resolve rs xs).map (revalue f) := by
  unfold resolve
  rw [show (send f rs).length = rs.length by simp [send], List.length_map, fill_map]
  cases fill (List.range (rs.length + xs.length)) rs xs with
  | none => rfl
  | some ys =>
    apply congrArg some
    apply erase.injective
    rw [erase_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A recognized arg index, or a positional occurrence. -/
abbrev Input (A : Type u) := Option ℕ × A

def splitRow : List (Input A) → List (ℕ × A) × List A
  | [] => ([], [])
  | (some i, a) :: rest =>
    let p := splitRow rest
    ((i, a) :: p.1, p.2)
  | (none, a) :: rest =>
    let p := splitRow rest
    (p.1, a :: p.2)

theorem split_length (row : List (Input A)) :
    (splitRow row).1.length + (splitRow row).2.length = row.length := by
  induction row with
  | nil => rfl
  | cons r row ih => obtain ⟨_ | i, a⟩ := r <;> simp [splitRow] <;> omega

def matchRow (row : List (Input A)) : Option (Word A) :=
  resolve (splitRow row).1 (splitRow row).2

def names (row : List (Input A)) := (splitRow row).1.map Prod.fst

theorem match_iff (row : List (Input A)) :
    (matchRow row).isSome ↔ (names row).Nodup ∧ ∀ i ∈ names row, i < row.length := by
  rw [matchRow, accepts_iff, split_length]; rfl

/-- If even one reservation lies beyond the prefix, no larger page can
make the call total. -/
theorem gap {row : List (Input A)} {i : ℕ} (h : i ∈ names row) (outside : row.length ≤ i) :
    ∀ k, fill (List.range k) (splitRow row).1 (splitRow row).2 = none := by
  intro k
  suffices ¬ (fill (List.range k) (splitRow row).1 (splitRow row).2).isSome by
    simpa using this
  rw [page_iff]
  exact fun pair => (Nat.not_lt_of_ge outside) (((match_iff row).mp pair.2).2 i h)

def act (f : A → B) (row : List (Input A)) : List (Input B) :=
  row.map fun r => (r.1, f r.2)

theorem match_map (f : A → B) (row : List (Input A)) :
    matchRow (act f row) = (matchRow row).map (revalue f) := by
  have eq : splitRow (act f row) =
      (send f (splitRow row).1, (splitRow row).2.map f) := by
    induction row with
    | nil => rfl
    | cons r row ih =>
      obtain ⟨_ | i, x⟩ := r <;>
        simp [act, splitRow, send] at ih ⊢ <;> simp [ih]
  unfold matchRow
  rw [eq]; exact resolve_map _ _ _

/-- A successful call keeps its input occurrences and the equality
certifying the value of the partial matcher. -/
structure Success (A : Type u) where
  row : List (Input A)
  value : Word A
  ok : matchRow row = some value

def Success.map (f : A → B) (s : Success A) : Success B where
  row := act f s.row
  value := revalue f s.value
  ok := by rw [match_map, s.ok]; rfl

def success (T : DaTra.{u}) : DaTra.{u} where
  obj X := Success (T.obj X)
  map f := Success.map (T.map f)
  map_id X := by
    funext s
    obtain ⟨row, w, h⟩ := s
    rw [T.map_id]
    have eq : act (𝟙 (T.obj X)) row = row := List.map_id _
    simp only [Success.map, eq]
    rfl
  map_comp f g := by
    funext s
    rw [T.map_comp]
    change _ = Success.map (T.map g) (Success.map (T.map f) s)
    simp only [Success.map, act, List.map_map]
    rfl

def answer (T : DaTra.{u}) : success T ⟶ obj T where
  app _ s := s.value

def spell {A : Type u} (w : Word A) : Success A where
  row := (erase w).map (fun a => (none, a))
  value := w
  ok := by
    have split (xs : List A) : splitRow (xs.map fun a => (none, a)) = ([], xs) := by
      induction xs <;> simp_all [splitRow]
    rw [matchRow, split, show resolve ([] : List (ℕ × A)) (erase w) =
      some (erase.symm (erase w)) from positional _, Equiv.symm_apply_apply]

def canonical (T : DaTra.{u}) : obj T ⟶ success T where
  app _ := spell
  naturality X Y f := by
    funext w
    change spell (revalue (T.map f) w) = Success.map (T.map f) (spell w)
    simp only [spell, Success.map, act, erase_map, List.map_map]
    rfl

theorem canonical_answer (T : DaTra.{u}) : canonical T ≫ answer T = 𝟙 _ := rfl

/-- The quotient by equality of completed bindings, internal to DaTra. -/
theorem quotient {T U : DaTra.{u}} (h : success T ⟶ U)
    (respects : ∀ X (s t : (success T).obj X), s.value = t.value → h.app X s = h.app X t) :
    ∃! b : obj T ⟶ U, answer T ≫ b = h := by
  refine ⟨canonical T ≫ h, ?_, ?_⟩
  · apply NatTrans.ext
    funext X s
    exact respects X (spell s.value) s rfl
  · intro b hb
    rw [← hb, ← Category.assoc, canonical_answer, Category.id_comp]

/-- The display convention from the integer example. -/
def display (row : List (Input ℤ)) : Option String :=
  (matchRow row).map fun w =>
    match (erase w).map toString with
    | [s] => s
    | ss => "(" ++ String.intercalate "; " ss ++ ")"

theorem examples :
    display [] = some "()" ∧
    display [(none, 1)] = some "1" ∧
    display [(none, 1), (none, 2), (none, 3)] = some "(1; 2; 3)" ∧
    display [(some 1, 10), (none, 4)] = some "(4; 10)" ∧
    (matchRow (A := ℤ) [(some 2, 10), (none, 4)]).isSome = false := by decide

/-- A later reservation is fine once two positional values fill its prefix. -/
theorem complete_prefix :
    display [(some 2, 10), (none, 4), (none, 7)] = some "(4; 7; 10)" := by decide

theorem missing_arg1 (k : ℕ) :
    fill (A := ℤ) (List.range k) [(2, 10)] [4] = none :=
  gap (row := [(some 2, 10), (none, 4)]) (i := 2) (by decide) (by decide) k

end Datra.Topology.Args
