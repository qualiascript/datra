import Executable.Atlas.DomanialInclusion

namespace Datra.Executable
open CategoryTheory

theorem DomanialInsertion.reindex_trans {A B C D E F : Type*} (i : DomanialInsertion A B)
    (a : A ≃ C) (b : B ≃ D) (c : C ≃ E) (d : D ≃ F) :
    i.reindex (a.trans c) (b.trans d) = (i.reindex a b).reindex c d := by
  apply DomanialInsertion.ext
  · rfl
  · funext y
    simp only [reindex, Option.map_map]
    rfl

/-- Reindexing commutes with validating a candidate at its forward rank,
even if the raw decoder also succeeds at unused ranks. -/
theorem Dominion.lookupRank_reindex {A B : Type*} (D : Dominion A) (e : A ≃ B) (n : Nat) :
    (D.reindex e).lookupRank n = (D.lookupRank n).map e := by
  cases decoded : D.unrank n with
  | none => simp [lookupRank, reindex, decoded]
  | some x =>
    by_cases h : D.rank x = n <;> simp [lookupRank, reindex, decoded, h]

namespace DomanialInclusion

variable {A : Type}

def CellData.valueEquiv (cell : PageElementCell) : CellData A cell ≃ A :=
  ⟨CellData.value, CellData.mk, fun _ => rfl, fun _ => rfl⟩

/-- Open a datum using the allocation's accepted carrier and then unwrap
the constant family. This operation alone makes no claim about the rank. -/
def DominionAtlas.cellValue (owner : DominionAtlas A) (x : owner.atlas.Element) :
    owner.atlas.cellData x.val.cell ≃ A :=
  (owner.carrierEquiv x).trans (CellData.valueEquiv _)

theorem cellValue_transport (owner : DominionAtlas A) {x y : owner.atlas.Element}
    (arrow : x ⟶ y) :
    (owner.atlas.data.action.normalizedMap arrow).reindex
      (owner.cellValue x) (owner.cellValue y) = DomanialInsertion.identity A := by
  unfold DominionAtlas.cellValue
  rw [DomanialInsertion.reindex_trans, owner.mapDataIdentity]
  rfl

variable (D : Dominion A) (x : (retainedDominionAtlas D).atlas.Element)

/-- This statement needs the actual allocation from D. A one-page shape
and identity transport by themselves do not identify the stored ranking. -/
theorem retained_rank (datum : (retainedDominionAtlas D).atlas.cellData x.val.cell) :
    ((retainedDominionAtlas D).atlas.dataAt x).rank datum =
      D.rank ((retainedDominionAtlas D).cellValue x datum) := by
  exact AtlasMembershipAction.canonical_rank onePagePagination
    (constantMembershipAction onePagePagination D)
    (constantMembershipLaws onePagePagination onePagePagination_depth D) x datum

theorem retained_unrank (n : Nat) :
    (((retainedDominionAtlas D).atlas.dataAt x).unrank n).map
      ((retainedDominionAtlas D).cellValue x) = D.unrank n := by
  have raw := (AtlasMembershipAction.canonical_unrank onePagePagination
    (constantMembershipAction onePagePagination D)
    (constantMembershipLaws onePagePagination onePagePagination_depth D) x n).trans
    (constantMembershipAction_unrank onePagePagination D x.normalize.val
      ((constantMembershipAction onePagePagination D).validElement x.normalize) n)
  have value := congrArg (Option.map CellData.value) raw
  rw [Option.map_map] at value
  refine value.trans ?_
  change ((D.unrank n).map CellData.mk).map CellData.value = _
  cases D.unrank n <;> rfl

/-- Equality of the whole Dominion includes the original optional decoder.
It is strictly stronger than equality of the interpreted injections. -/
theorem retained_dataAt :
    ((retainedDominionAtlas D).atlas.dataAt x).reindex
      ((retainedDominionAtlas D).cellValue x) = D := by
  have sameRank : (fun v => ((retainedDominionAtlas D).atlas.dataAt x).rank
      (((retainedDominionAtlas D).cellValue x).symm v)) = D.rank := by
    funext v
    rw [retained_rank, Equiv.apply_symm_apply]
  unfold Dominion.reindex
  congr 1
  exact funext (retained_unrank D x)

theorem retained_lookupRank (n : Nat) :
    (((retainedDominionAtlas D).atlas.dataAt x).lookupRank n).map
      ((retainedDominionAtlas D).cellValue x) = D.lookupRank n := by
  rw [← Dominion.lookupRank_reindex, retained_dataAt]

end DomanialInclusion
end Datra.Executable
