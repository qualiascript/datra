import DatraTopology.StrictOrder
import Mathlib.Order.Hom.Lattice

/-! Run the graph pass on just the requested observation, or share its
traversal across a dependent family of independent observations. -/

namespace Datra.Topology.Order

variable {V D E : Type*} [DecidableEq V] [SemilatticeInf D] [SemilatticeInf E]

private theorem observeInf (observe : InfHom D E) (seed : D) (xs : List D) :
    observe (listInf seed xs) = listInf (observe seed) (xs.map observe) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => simp only [listInf, List.map_cons, ih, map_inf]

private theorem observeBlock (observe : InfHom D E)
    (push : Rel → D → D) (step : Rel → E → E)
    (commutes : ∀ r d, observe (push r d) = step r (observe d))
    (es : List (V × V × Rel)) (rank : V → ℕ) (init : V → D)
    (k : ℕ) (block : List V) (cur : V → D) :
    observe ∘ updateBlock es rank init push k block cur =
      updateBlock es rank (observe ∘ init) step k block (observe ∘ cur) := by
  cases block with
  | nil => rfl
  | cons x xs =>
    funext v
    simp only [updateBlock, Function.comp_apply, apply_ite (fun d => observe d),
      observeInf, List.map_map, List.map_filterMap, apply_ite (fun d => Option.map observe d),
      Option.map_some, Option.map_none, commutes]

/-- Projection can move *before* the pass under the two local
compatibility laws used here. No injectivity of the projection is needed. -/
theorem project_propagation (observe : InfHom D E)
    (push : Rel → D → D) (step : Rel → E → E)
    (commutes : ∀ r d, observe (push r d) = step r (observe d))
    (vs : List V) (es : List (V × V × Rel)) (init : V → D) :
    observe ∘ propagateForward vs es init push =
      propagateForward vs es (observe ∘ init) step := by
  suffices aux : ∀ (bs : List (List V)) (rank : V → ℕ) (k : ℕ) (cur : V → D),
      observe ∘ propagateBlocks es rank init push bs k cur =
        propagateBlocks es rank (observe ∘ init) step bs k (observe ∘ cur) from
    aux _ _ 0 init
  intro bs rank k cur
  induction bs generalizing k cur with
  | nil => rfl
  | cons block bs ih =>
    rw [propagateBlocks, propagateBlocks, ih, observeBlock observe push step commutes]

/-- Each coordinate can have a different type. This applies only when its
transfer depends on that coordinate alone. -/
theorem propagate_coordinate {I : Type*} {F : I → Type*} [∀ i, SemilatticeInf (F i)]
    (vs : List V) (es : List (V × V × Rel)) (init : V → ∀ i, F i)
    (push : ∀ i, Rel → F i → F i) (i : I) (v : V) :
    propagateForward vs es init (fun r d j => push j r (d j)) v i =
      propagateForward vs es (fun x => init x i) (push i) v := by
  let atIndex : InfHom (∀ j, F j) (F i) := ⟨fun d => d i, fun _ _ => rfl⟩
  exact congrFun (project_propagation atIndex (fun r d j => push j r (d j))
    (push i) (fun _ _ => rfl) vs es init) v

end Datra.Topology.Order
