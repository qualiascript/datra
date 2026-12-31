import Semantics

namespace Datra.Semantics
open CategoryTheory

noncomputable section

/-- The unit embeds a dominion into the covered data of its one-cell
presentation. Dropping the coverage proof is its inverse, naturally in D. -/
theorem dominionUnit_isIso : IsIso dominionAdjunction.unit := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro D
  let extract : Coa.obj (DomInc.obj D) ⟶ D :=
    { toFun := fun x => x.1
      inj' := fun _ _ same => Subtype.ext same }
  refine ⟨⟨extract, ?_, ?_⟩⟩
  · exact DomIns.hom_ext _ _ (fun _ => rfl)
  · exact DomIns.hom_ext _ _ (fun _ => Subtype.ext rfl)

/-- Datra's flat operation on stable transversals. The underlying
endofunctor takes the covered dominion and includes it as an Atlas. -/
def coalization : Comonad StaAtlTrav := dominionAdjunction.toComonad

theorem coalization_obj (X : StaAtlTrav) :
    coalization.obj X = DomInc.obj (Coa.obj X) := rfl

/-- Idempotence holds for the comonad's own comultiplication. -/
theorem coalization_idempotent : IsIso coalization.δ := by
  letI := dominionUnit_isIso
  change IsIso (Functor.whiskerRight (Functor.whiskerLeft Coa dominionAdjunction.unit) DomInc)
  infer_instance

/-- There is exactly one outer position. Its data are the entire covered
dominion of the input, including the original rank function. -/
theorem coalization_oneSlot (X : StaAtlTrav) :
    ∃ i : TerritoryIndex (coalization.obj X).obj.obj,
      (∀ j, j = i) ∧ territory (coalization.obj X).obj.obj i = Coa.obj X := by
  refine ⟨(), ?_, rfl⟩
  intro j
  cases j
  rfl

end
end Datra.Semantics
