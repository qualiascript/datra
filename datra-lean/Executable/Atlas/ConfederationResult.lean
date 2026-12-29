import Executable.Atlas.Confederation
import Executable.Atlas.Empty
import Executable.Atlas.Merge.DataInterpretation

namespace Datra.Executable.AtlasConfederation
open CategoryTheory

namespace Presentation

/-- Evaluate the raw allocation at every node. No sorting, deduplication
or balancing is part of the Haskell eliminator. -/
def result : Presentation → Atlas :=
  fold EmptyAtlas.emptyAtlas AtlasWitness.owner AtlasMerge.rawAtlas

def withResult {B : Type*} : Presentation → (Atlas → B) → B :=
  fold (fun use => EmptyAtlas.withEmptyAtlas fun x _ => use x)
    (fun w use => withAtlasWitness w fun _ x _ => use x)
    (fun left right use => left fun x => right fun y => use (AtlasMerge.rawAtlas x y))

theorem withResult_eq {B : Type*} (t : Presentation) (use : Atlas → B) :
    t.withResult use = use t.result := by
  have h : (fun k : Atlas → B => k t.result) = t.withResult :=
    fold_fusion (fun (x : Atlas) (k : Atlas → B) => k x) rfl
      (fun _ => rfl) (fun _ _ => rfl) t
  exact (congrFun h use).symm

def pageCount : Presentation → Nat :=
  fold 1 (fun w => w.owner.pages.length) (fun x y => max x y + 1)

theorem result_pages (t : Presentation) : t.result.pages.length = t.pageCount :=
  fold_fusion (fun x : Atlas => x.pages.length) rfl (fun _ => rfl) AtlasMerge.folio_length t

theorem semantic_pages (t : Presentation) : t.interpret.toAtlas.Fo.length = t.pageCount := by
  unfold interpret pageCount
  apply fold_fusion (fun p : Datra.Semantics.AtlasMergePresentation => p.toAtlas.Fo.length)
  · rfl
  · exact fun w => (w.owner.pages.length_eq_depth w.owner.pagination.folio.valid).symm
  · exact fun _ _ => rfl

/-- Each merge is compared to the bouquet of its actual child allocations. -/
noncomputable def nodeIso (l r : Presentation) :
    (merge l r).result.toSemantics ≅ Datra.Semantics.AtlMerge
      l.result.toSemantics r.result.toSemantics :=
  AtlasMerge.rawInterpretationIso l.result r.result

/-- Rebracketing is visible even when every atom is the same witness. -/
theorem four_leaves (w : AtlasWitness) (one : w.owner.pages.length = 1) :
    let a := atom w
    let pair := merge a a
    let deep := merge (merge pair a) a
    let balanced := merge pair pair
    deep.size = balanced.size ∧ deep.result.pages.length = 4 ∧ balanced.result.pages.length = 3 := by
  dsimp only
  rw [result_pages, result_pages]
  simp [size, pageCount, fold, one]

end Presentation

def Family.forgetTags {I : Type} {B : Type*} (f : Family I) (use : Atlas → B) : B :=
  f.tree.withResult use

theorem Family.forgetTags_length {I : Type} (f : Family I) :
    f.forgetTags (fun atlas => atlas.pages.length) = f.interpret.forgetTags.Fo.length := by
  rw [forgetTags, Presentation.withResult_eq, Presentation.result_pages]
  exact f.tree.semantic_pages.symm

section
open Datra.Semantics Opposite

/-- Both families have no tags. The merge still has an occurrence on
page one, so an isomorphism to the singleton pagination is impossible. -/
theorem empty_merge_not_iso (e : AtlMerge AtlI AtlI ≅ AtlI) : False := by
  let B := AtlMerge AtlI AtlI
  let next : Fin B.Fo.length := ⟨1, by change 1 < 2; decide⟩
  let x : B.El := ⟨op next, B.Fo.pageValue next⟩
  let y := B.Fo.originElement
  have back (z : B.El) : e.inv.Pa.obj (e.hom.Pa.obj z) = z :=
    congrArg (fun f : B ⟶ B => f.Pa.obj z) e.hom_inv_id
  have same : e.hom.Pa.obj x = e.hom.Pa.obj y :=
    (onePage_cell_unique _).trans (onePage_cell_unique _).symm
  have xy : x = y := (back x).symm.trans ((congrArg e.inv.Pa.obj same).trans (back y))
  exact Nat.one_ne_zero (congrArg (fun z : B.El => z.1.unop.val) xy)

/-- Evaluating a presentation cannot be the object part of a functor
on the family category, even if the objects need only agree up to iso. -/
theorem no_result_functor (F : StableAtlasFamily ⥤ Atl)
    (result : ∀ f, F.obj f ≅ f.toAtlas) : False :=
  empty_merge_not_iso ((result (stableAtlasMerge stableAtlasUnit stableAtlasUnit)).symm ≪≫
    F.mapIso (stableAtlasLeftUnitor stableAtlasUnit)
    ≪≫ result stableAtlasUnit)

end

end Datra.Executable.AtlasConfederation
