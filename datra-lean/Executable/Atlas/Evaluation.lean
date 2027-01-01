import Executable.Atlas.IncludedPagination
import Executable.Atlas.PublicMorphism
import Executable.Pagination.Public

namespace Datra.Executable.Atlas.RawObject
open CategoryTheory TransversalIndex
variable {X M Y : Atlas}

/-- The Atlas identity is the normalization idempotent on padded inputs. -/
-- ALIGN: ATLAS-COHERENCE-RAW-ACTION.
theorem coherence_action (fits : X.pagination.Fits) :
    X.pagination.coherence.obj = normalizeElement X := by
  funext x
  rw [Pagination.normalize_element, Pagination.traceLimit_eq fits,
    X.pages.length_eq_depth X.pagination.folio.valid]
  rfl

theorem evaluated_identity (fits : X.pagination.Fits) :
    spine (.identity : Operation X X) trivial = X.pagination.coherence :=
  CategoryTheory.Functor.ext (fun x => congrFun (coherence_action fits).symm x)

/-- The primitive operation normalizes at both boundaries. Its law applies
to arbitrary raw inputs. Composition uses spine_composite. -/
theorem evaluated_primitive (p : Primitive X Y) (law : PreservesArrows (.primitive p))
    (src : X.pagination.Fits) (dst : Y.pagination.Fits) :
    let callback := Y.pagination.coherence.obj ∘ p.object ∘ X.pagination.coherence.obj
    ∃ proof : Pagination.Preserves callback,
      spine (.primitive p) law = Pagination.paginationMorphism callback proof := by
  dsimp only
  rw [coherence_action src, coherence_action dst]
  exact ⟨law, CategoryTheory.Functor.ext (fun _ => rfl)⟩

-- ALIGN: ATLAS-EVALUATED-PAGINATION.
theorem evaluated_pagination (op : Operation X Y) (law : PreservesArrows op) :
    (spine op law).obj = object op ∧
      Pagination.Restricts (spine op law) (pagination op law) ∧
      Pagination.Descends (pagination op law) := by
  refine ⟨rfl, pagination_restricts op law, fun x => ?_⟩
  exact congrArg FolioData.ValidElement.normalize ((erase op).mapObject_source_normalized x)

-- ALIGN: ATLAS-EVALUATED-ARROW.
theorem evaluated_arrow (op : Operation X Y) (law : PreservesArrows op)
    {x y : PageElement X.pages} (edge : x.Arrow y) :
    let result := PageElement.packArrow ((spine op law).map edge)
    result.left = object op x ∧ result.right = object op y ∧
      result.hom = mapArrow op law edge :=
  Pagination.map_arrow (spine op law) edge

/-- Use the actual endpoints of materialization, including the case in
which a primitive carries its own source witness. Reindex only at the two
proved owner equalities. -/
-- ALIGN: ATLASHOM-EVALUATED-PAGINATION.
theorem evaluated_at (f : Arrow X Y) (w : AtlasWitness)
    (compatible : Hom.ownersCompatible w (hom f))
    (actual : Hom.sourceOwner w (hom f) = atlasOwner X)
    (law : PreservesArrows f.materialize) :
    let endpoints := witnesses (hom f) w actual
    let op := forIndices (congrArg AtlasWitness.owner endpoints.1)
      (congrArg AtlasWitness.owner endpoints.2) (materializeAt f w compatible)
    (erase op).sourceOwner = Hom.sourceOwner w (hom f) ∧
      (erase op).targetOwner = Hom.targetOwner w (hom f) ∧ (erase op).ownersCompatible ∧
      ∃ h : PreservesArrows op, spine op h = spine f.materialize law ∧
        (spine op h).obj = symbolic f := by
  obtain ⟨same, source, target, valid, action⟩ := materializeAt_retains f w compatible actual
  refine ⟨source, target, valid, ?_⟩
  rw [same]
  exact ⟨law, rfl, materialize_symbolic f⟩

-- ALIGN: ATLASHOM-EVALUATED-ARROW.
theorem evaluated_hom_arrow (f : Arrow X Y) (law : PreservesArrows f.materialize)
    {x y : PageElement X.pages} (edge : x.Arrow y) :
    let result := PageElement.packArrow ((spine f.materialize law).map edge)
    result.left = symbolic f x ∧ result.right = symbolic f y ∧
      result.hom = mapArrow f.materialize law edge :=
  ⟨congrFun (materialize_symbolic f) x, congrFun (materialize_symbolic f) y, rfl⟩

/-- Restriction of the evaluator recovers the written page functor,
including its arrow action. -/
theorem evaluated_tall (op : Operation X Y) (law : PreservesArrows op) :
    (pagination op law).toTallFunctor = (erase op).toSemantics.f.Pa := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
  have h := (erase op).mapObject_interpretation
    ((FolioData.ValidElement.elementsEquivalence X.pages).inverse.obj x)
  rw [FolioData.ValidElement.functor_inverse_obj] at h
  exact h

theorem evaluated_finite (f : Arrow X Y) (law : PreservesArrows f.materialize) :
    Pagination.finite (pagination f.materialize law) = (hom f).finiteSemantics.Pa := by
  unfold Pagination.finite
  rw [evaluated_tall, erase_materialize]
  rfl

end Datra.Executable.Atlas.RawObject
