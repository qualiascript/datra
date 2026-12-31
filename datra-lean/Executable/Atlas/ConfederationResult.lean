import Executable.Atlas.Confederation
import Executable.Atlas.Empty
import Executable.Atlas.Merge.BouquetComparison

namespace Datra.Executable.AtlasConfederation
open CategoryTheory

namespace Presentation

/-- Evaluate the raw allocation at every node. No sorting, deduplication
or balancing is part of the Haskell eliminator. -/
def result : Presentation → Atlas :=
  fold EmptyAtlas.emptyAtlas AtlasWitness.owner AtlasMerge.rawAtlas

def emptyResult : AtlasWitness :=
  EmptyAtlas.withEmptyAtlas fun x _ => atlasWitness x

def mergeResults (left right : AtlasWitness) : AtlasWitness :=
  withAtlasWitness left fun _ x _ =>
    withAtlasWitness right fun _ y _ => atlasWitness (AtlasMerge.rawAtlas x y)

def withResult {B : Type*} (t : Presentation) (use : Atlas → B) : B :=
  withAtlasWitness (t.fold emptyResult id mergeResults) fun _ x _ => use x

-- ALIGN: ATLAS-CONFEDERATION-RESULT.
theorem withResult_eq {B : Type*} (t : Presentation) (use : Atlas → B) :
    t.withResult use = use t.result := by
  change use (t.fold emptyResult id mergeResults).owner = use t.result
  exact congrArg use (fold_fusion AtlasWitness.owner rfl (fun _ => rfl) (fun _ _ => rfl) t)

def pageCount : Presentation → Nat :=
  fold 1 (fun w => w.owner.pages.length) (fun x y => max x y + 1)

theorem result_pages (t : Presentation) : t.result.pages.length = t.pageCount :=
  fold_fusion (fun x : Atlas => x.pages.length) rfl (fun _ => rfl) AtlasMerge.folio_length t

/-- Keep the finite page comparison and the image of each cell in the
extent. Both are needed by a parent, including at padded pages. -/
noncomputable def comparison : (t : Presentation) →
    t.result.OriginComparison t.interpret.toAtlas
  | .empty =>
    { folio := ⟨rfl, fun _ => Equiv.refl Unit, fun _ _ => @Subsingleton.elim Unit _ _ _⟩
      ranks := by
        intro x
        ext n
        constructor
        · rintro ⟨a, _⟩
          exact EmptyAtlas.absurdDatum a
        · rintro ⟨a, _⟩
          exact Empty.elim a }
  | .atom _ => ⟨⟨rfl, fun _ => Equiv.refl _, fun _ _ => rfl⟩, fun _ => rfl⟩
  | .merge l r =>
    (AtlasMerge.transportedComparison l.comparison r.comparison).toOriginComparison

theorem semantic_pages (t : Presentation) : t.interpret.toAtlas.Fo.length = t.pageCount :=
  t.comparison.folio.length_eq.symm.trans
    ((t.result.pages.length_eq_depth t.result.pagination.folio.valid).symm.trans t.result_pages)

/-- Compare the actual recursive allocation with the written evaluation
of the same tree. The merge step transports both of its child results. -/
-- ALIGN: ATLAS-CONFEDERATION-RESULT-ISO.
noncomputable def resultIso : (t : Presentation) → t.result.toSemantics ≅ t.interpret.toAtlas
  | .empty => EmptyAtlas.interpretationIso
  | .atom _ => Iso.refl _
  | .merge l r => (AtlasMerge.transportedComparison l.comparison r.comparison).iso

theorem resultIso_pages (t : Presentation) :
    t.resultIso.hom.Pa = t.comparison.folio.elements := by
  cases t with
  | empty => exact CategoryTheory.Functor.ext fun _ =>
      (Datra.Semantics.onePage_cell_unique _).trans (Datra.Semantics.onePage_cell_unique _).symm
  | atom _ | merge _ _ => rfl

-- ALIGN: ATLAS-CONFEDERATION-RESULT-RANK.
theorem resultIso_rank (t : Presentation) (x : t.result.toSemantics.El)
    (a : t.result.toSemantics.Da.obj x) :
    (t.interpret.toAtlas.Da.obj (t.resultIso.hom.Pa.obj x)).toDom.rank (t.resultIso.hom.Da.app x a) =
      (t.result.toSemantics.Da.obj x).toDom.rank a := by
  cases t with
  | empty => exact EmptyAtlas.absurdDatum a
  | atom _ => rfl
  | merge l r => exact (AtlasMerge.transportedComparison l.comparison r.comparison).data_rank x a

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

/-- Tag permutations preserve the complete owner, even when two leaves agree. -/
-- ALIGN: ATLAS-CONFEDERATION-TAGGED-RESULT.
theorem Tagged.result_owner {I : Type} (t : Tagged I) :
    (t.fold Presentation.emptyResult id Presentation.mergeResults).owner = t.presentation.result := by
  calc
    _ = t.fold EmptyAtlas.emptyAtlas AtlasWitness.owner AtlasMerge.rawAtlas :=
      Tagged.fold_fusion AtlasWitness.owner rfl (fun _ => rfl) (fun _ _ => rfl) t
    _ = _ := Tagged.fold_eq _ _ _ t

def Family.forgetTags {I : Type} {B : Type*} (f : Family I) (use : Atlas → B) : B :=
  f.tree.withResult use

/-- The existential eliminator exposes the Atlas of the original presentation. -/
-- ALIGN: ATLAS-CONFEDERATION-FORGET-TAGS.
noncomputable def Family.forgetTagsIso {I : Type} (f : Family I) :
    f.forgetTags Atlas.toSemantics ≅ f.interpret.forgetTags := by
  rw [forgetTags, Presentation.withResult_eq]
  exact f.tree.resultIso

-- ALIGN: ATLAS-CONFEDERATION-RESULT-LENGTH.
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
