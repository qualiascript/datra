import Executable.Atlas.CoalitionForward

namespace Datra.Executable.Atlas.NativeCoalitionSyntax
open RawCoalitionData

variable {X Y Z : Allocation}

/-- The object action uses the same code and partial decoder as the
canonical coalition, with all four stored fields retained. -/
def coalizingFunctorObject (X : Allocation) : Dominion (Source X) :=
  (coalitionDominion X.2.toAtlas).reindex (canonicalEquiv X.2).symm

theorem object_rank (source : Source X) :
    (coalizingFunctorObject X).rank source = source.val.code := rfl

theorem object_unrank (X : Allocation) (n : Nat) :
    ((coalizingFunctorObject X).unrank n).map Subtype.val = decode X.2 n := by
  rw [coalizingFunctorObject, Dominion.reindex_unrank, Option.map_map]
  rfl

/-- The public functor uses the scoped action. Enter its canonical
domain by changing presentations of the two endpoints only. -/
def coalizingFunctorHom (arrow : Syntax X Y) : DomanialInsertion (Source X) (Source Y) :=
  (StableCoalitionSyntax.scopedInsertion (interpreted arrow)).reindex
    (canonicalEquiv X.2).symm (canonicalEquiv Y.2).symm

theorem hom_map (arrow : Syntax X Y) (source : Source X) :
    (coalizingFunctorHom arrow).map source =
      mapped (X := X) (Y := Y) (toStable arrow).underlying source := by
  unfold coalizingFunctorHom
  rw [StableCoalitionSyntax.scopedInsertion_agrees]
  simp only [DomanialInsertion.reindex, StableTransversal.carrier_map]
  rfl

/-- Restrict the input of raw lookup, leaving its original result untouched. -/
theorem hom_preimage (arrow : Syntax X Y) (target : Source Y) :
    ((coalizingFunctorHom arrow).preimage target).map Subtype.val =
      rawPreimage arrow target.val := by
  have lookup := rawPreimage_canonical arrow (canonicalEquiv Y.2 target)
  rw [show ofElement Y.2 (canonicalEquiv Y.2 target).val = target.val from
    congrArg Subtype.val ((canonicalEquiv Y.2).symm_apply_apply target)] at lookup
  rw [lookup, coalizingFunctorHom, DomanialInsertion.reindex, Option.map_map]
  rfl

theorem hom_identity (X : Allocation) :
    coalizingFunctorHom (.identity : Syntax X X) = DomanialInsertion.identity _ :=
  DomanialInsertion.reindex_identity (canonicalEquiv X.2).symm

theorem hom_comp (second : Syntax Y Z) (first : Syntax X Y) :
    coalizingFunctorHom (AtlasHom.composeAtlasHoms second first) =
      (coalizingFunctorHom first).comp (coalizingFunctorHom second) := by
  unfold coalizingFunctorHom
  rw [interpreted_comp, StableCoalitionSyntax.scopedInsertion_comp]
  exact DomanialInsertion.reindex_comp _ _ _ _ _

theorem hom_forward_code (arrow : Syntax X Y) (source : Source X) :
    StableCoalitionSyntax.forwardCodes (interpreted arrow) source.val.code =
      some ((coalizingFunctorHom arrow).map source).val.code :=
  StableCoalitionSyntax.forwardCodes_at _ (canonicalEquiv X.2 source)

theorem hom_inverse_code (arrow : Syntax X Y) (target : Source Y) :
    StableCoalitionSyntax.inverseCodes (interpreted arrow) target.val.code =
      ((coalizingFunctorHom arrow).preimage target).map (fun value => value.val.code) := by
  rw [coalizingFunctorHom, DomanialInsertion.reindex, Option.map_map]
  exact StableCoalitionSyntax.inverseCodes_at _ (canonicalEquiv Y.2 target)

/-- Optional codes distinguish unsuccessful lookup from every successful
canonical source, including successes outside the forward image. -/
theorem maybe_code_injective (X : Allocation) :
    Function.Injective (Option.map (fun value : Source X => value.val.code)) :=
  Option.map_injective (coalizingFunctorObject X).rank_injective

theorem hom_interpretation (arrow : Syntax X Y) (source : Source X) :
    coalitionSemanticsEquiv Y.2.toAtlas
      (canonicalEquiv Y.2 ((coalizingFunctorHom arrow).map source)) =
      Datra.Semantics.Coa.map (toStable arrow).toSemantics
        (coalitionSemanticsEquiv X.2.toAtlas (canonicalEquiv X.2 source)) := by
  rw [hom_map, mapped, Equiv.apply_symm_apply, ← StableTransversal.carrier_map]
  exact StableTransversal.coalitionCarrierInsertion_interpretation _ _

end Datra.Executable.Atlas.NativeCoalitionSyntax
