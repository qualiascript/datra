import DatraTopology.BinaryDecision

/-! # End-to-end indexed work of binary filling

Charges count visits to table cells, lists and emitted records in the
indexed RAM model. Short-circuit scans are charged for the whole list.
The graph charges come from the traces of the computed decompositions.
-/

namespace Datra.Topology.Exchange.Binary
open DFS Imp Move PosetArgs
universe u v
variable {I : Type u} {J : Type v} [DecidableEq I] [LinearOrder J]
    {xs : List I} {js : List J} {es : List (I × I)}

/-- Enumerate and test literals, generate both incidences per atom,
bucket and scan them, check four pairs per edge and emit implications
and their contrapositives. The two slot sweeps include empty buckets. -/
def prepare (xs : List I) (js : List J) (es : List (I × I)) (ps : Pairs I) :=
  2*(literals xs).length + 6*xs.length + 2*js.length + 5*es.length + 2*(arcs ps).length

/-- Compute the destinations and their owners, generate and inspect
the forcing arcs, check the original edges, bucket the proposals,
write and compare representatives, store the flags and scan ranks. -/
def finish (xs : List I) (js : List J) (es : List (I × I)) (d a : I → J) :=
  let g := arrows xs es d a
  let bad := flags (componentNo xs g) xs js es g d a
  12*xs.length + 4*js.length + 3*es.length + 3*g.length + bad.length

/-- The second decomposition is charged exactly on a successful seed.
An empty candidate list returns before either search. -/
def Charge (all : ListsAll xs) (js : List J) (es : List (I × I))
    (rows : I → List J) (cost : ℕ) : Prop :=
  if h : nonemptyRows xs rows then
    let dest := two all rows h
    let ps := constraints (buckets all dest) js es
    ∃ p, Execution (literals xs) (arcs ps) p ∧
      match solve (literals xs) ps with
      | none => cost = 1 + xs.length + prepare xs js es ps + p
      | some b =>
        let d := fun i => dest i (b i)
        let a := fun i => dest i (!b i)
        ∃ q, Execution xs (arrows xs es d a) q ∧
          cost = 1 + xs.length + prepare xs js es ps + p + finish xs js es d a + q
  else cost = 1 + xs.length

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem charge_exists (all : ListsAll xs) (js : List J) (es : List (I × I)) (rows : I → List J) :
    ∃ cost, Charge all js es rows cost := by
  unfold Charge
  by_cases h : nonemptyRows xs rows = true
  · simp only [dif_pos h]
    let dest := two all rows h
    let ps := constraints (buckets all dest) js es
    obtain ⟨p,hp⟩ := executes (literals_all all) (arcs ps)
    cases eq : solve (literals xs) ps with
    | none =>
      refine ⟨1 + xs.length + prepare xs js es ps + p, p,hp,?_⟩
      rfl
    | some b =>
      let d := fun i => dest i (b i)
      let a := fun i => dest i (!b i)
      obtain ⟨q,hq⟩ := executes all (arrows xs es d a)
      refine ⟨1 + xs.length + prepare xs js es ps + p + finish xs js es d a + q,p,hp,?_⟩
      exact ⟨q,hq,rfl⟩
  · exact ⟨1 + xs.length,by simp [h]⟩

theorem indexed_work (all : ListsAll xs) (slots : ListsAll js) {rows : I → List J} {cost : ℕ}
    (run : Charge all js es rows cost) :
    cost ≤ 1 + 210 * xs.length + 6 * js.length + 90 * es.length := by
  unfold Charge at run
  split at run
  next h =>
    let dest := two all rows h
    let ps := constraints (buckets all dest) js es
    have ar : (arcs ps).length ≤ 12*xs.length + 8*es.length := by
      rw [all.length]
      exact arc_count _ slots _
    have lv : (literals xs).length = 6 * xs.length :=
      (lit_count (literals_all all)).trans (by rw [all.length])
    obtain ⟨p,hp,branch⟩ := run
    have bp : p ≤ 11*(literals xs).length + 5*(arcs ps).length :=
      linear (literals_all all) hp
    have pre : 1 + xs.length + prepare xs js es ps + p ≤
        1 + 169*xs.length + 2*js.length + 61*es.length := by
      unfold prepare
      omega
    cases eq : solve (literals xs) ps with
    | none =>
      simp only [ps,dest] at eq
      rw [eq] at branch
      have same : cost = 1 + xs.length + prepare xs js es ps + p := branch
      omega
    | some b =>
      simp only [ps,dest] at eq
      rw [eq] at branch
      let d := fun i => dest i (b i)
      let a := fun i => dest i (!b i)
      obtain ⟨q,hq,e⟩ := branch
      have same : cost = 1 + xs.length + prepare xs js es ps + p + finish xs js es d a + q := e
      have bq : q ≤ 11*xs.length + 5*(arrows xs es d a).length := linear all hq
      have ba := arrows_size xs es d a
      have bf := flags_size (componentNo xs (arrows xs es d a)) xs slots es (arrows xs es d a) d a
      dsimp only [finish] at same
      omega
  next => omega

omit [Fintype J] [LinearOrder J] in
theorem binary_filling [PartialOrder I] {n : ℕ} {slots : List (Fin n)}
    (all : ListsAll xs) (hs : ListsAll slots) {r : I → I → Prop}
    (listed : ∀ i j, r i j ↔ (i,j) ∈ es)
    (gen : ∀ i j, i < j ↔ Relation.TransGen r i j) (rows : I → List (Fin n))
    (bound : ∀ i, (rows i).length ≤ 2) :
    Spec (fun w : Routing.Plan I n => Routing.Legal (fun i j => j ∈ rows i) w)
      (classify all slots es rows) ∧
    (∃ t, Charge all slots es rows t) ∧
    ∀ t, Charge all slots es rows t →
      t ≤ 1 + 210 * Fintype.card I + 6 * n + 90 * es.length := by
  refine ⟨plans all hs listed gen rows bound, charge_exists all slots es rows, fun t run => ?_⟩
  simpa only [all.length, hs.length, Fintype.card_fin] using indexed_work all hs run

end Datra.Topology.Exchange.Binary
