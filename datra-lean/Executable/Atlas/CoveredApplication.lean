import Executable.Atlas.Transversal

namespace Datra.Executable.Atlas

/-- Reindexing uses the same primitive and the same covered input. Both
owners and the evaluated dependent image survive hiding the indices. -/
theorem application_atIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (application : CoveredMorphismApplication X Y) :
    let native := transportCoveredMorphismApplication source target application
    atlasOwner X' = atlasOwner X ∧ atlasOwner Y' = atlasOwner Y ∧
      native.action = application.action.forIndices source target ∧
      native.input = (source ▸ application.input) ∧
      transversalImageIdentity (applicationImage native) =
        applicationIdentityImage (coveredMorphismApplicationIdentity application) := by
  obtain ⟨src, tgt, _⟩ := PrimitiveAtlasMorphism.forIndices_retains source target application.action
  obtain ⟨_, _, _, image, action, input⟩ :=
    transportCoveredMorphismApplication_retains source target application
  exact ⟨src, tgt, action, input, image⟩

/-- Use the certified input's occurrence to select its accepted carrier.
The resulting image includes the target occurrence as well as its datum. -/
theorem applicationImage_accepted {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (application : CoveredMorphismApplication X.toAtlas Y.toAtlas)
    (input : X.toAtlas.CertifiedCoveredElement) (original : input = application.input) :
    applicationImage application = actionTransversalImage application.action input.data.1
      (X.acceptedCarrierEquiv input.data.1 input.data.2) := by
  rw [applicationImageAt application input original, actionTransversalImage_agrees,
    Equiv.symm_apply_apply]
  rfl

/-- The semantic map uses the normalized occurrence. The stored input
may have a different presentation of that occurrence. -/
theorem applicationImage_interpretation {X Y : Atlas}
    (application : CoveredMorphismApplication X Y) :
    applicationImage application = fromSemanticData Y
      (mapSemanticData (Morphism.finiteSemantics (.primitive application.action))
        (toSemanticData X application.input.data)) :=
  mapData_finite (.primitive application.action) application.input.data

/-- A primitive reached through the ordered arrow has the same interpreted
image, including the datum at its dependent target. -/
theorem primitiveApplication_interpretation {X Y X' Y' : Atlas}
    (source : X = X') (target : Y = Y') (action : PrimitiveAtlasMorphism X Y)
    (ordered : OrderedTransposal X' Y')
    (retains : ordered.underlying.hom = .primitive (.primitive (action.forIndices source target)))
    (input : X.CertifiedCoveredElement) :
    transversalImageFor source target ordered input = fromSemanticData Y
      (mapSemanticData (Morphism.finiteSemantics (.primitive action)) (toSemanticData X input.data)) :=
  (primitiveApplicationImageAgrees source target action ordered retains input).trans
    (applicationImage_interpretation (coveredMorphismApplication action input))

/-- Unindexing keeps the native value. Trace validity and acceptance belong
to that same occurrence and datum at the target allocation. -/
theorem transversalImageFor_unindex {X X' Y' : Atlas} {Owner : Type}
    (Y : AtlasAllocation Owner) (source : X = X') (target : Y.toAtlas = Y')
    (ordered : OrderedTransposal X' Y') (covered : X.CertifiedCoveredElement) :
    let native := transversalImage ordered (source ▸ covered)
    let image := transversalImageFor source target ordered covered
    let raw := rawTransversalImage Y image
    unindexValidTransversalImage target native = image ∧
      Y.toAtlas.cellTraceValid raw.1 = true ∧ Y.acceptsDatum raw.1 raw.2 = true := by
  obtain ⟨valid, same⟩ := unindexValidTransversalImage_retains Y target
    (transversalImage ordered (source ▸ covered))
  have retained := transversalImageIdentity_agrees _ _
    (same.trans (transversalImageFor_identity source target ordered covered).symm)
  rw [retained] at valid
  exact ⟨retained, Bool.and_eq_true_iff.mp valid⟩

/-- Erase the result of the indexed ordered arrow, then certify the actual
raw pair. Its occurrence is already normalized and its datum is the one
selected by the symbolic hom on the original covered input. -/
theorem orderedMaterializedImageFor_ofRaw {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    {X' Y' : Atlas} (source : X.toAtlas = X') (target : Y.toAtlas = Y')
    (ordered : OrderedTransposal X' Y') (covered : X.toAtlas.CertifiedCoveredElement) :
    let hom : Hom X.toAtlas Y.toAtlas := source.symm ▸ target.symm ▸ ordered.underlying.hom
    let raw := rawTransversalImage Y (transversalImageFor source target ordered covered)
    normalizeRawTransversalImage Y raw = raw ∧
      ∃ (valid : rawTransversalImageValid Y raw = true)
        (payload : Y.toAtlas.pages.payloadMatches raw.1),
        transversalImageOfRaw Y raw valid payload = fromSemanticData Y.toAtlas
          (mapSemanticData hom.finiteSemantics (toSemanticData X.toAtlas covered.data)) := by
  cases source
  cases target
  obtain ⟨materialized, normalized⟩ := orderedMaterializedImageFor rfl rfl ordered covered
  refine ⟨?_, transversalImageForValid rfl rfl ordered covered,
    rawTransversalImage_payload Y _, ?_⟩
  · exact (rawTransversalImage_normalize Y _).symm.trans
      (congrArg (rawTransversalImage Y) normalized)
  · rw [transversalImageOfRaw_raw, materialized, mapMaterializedTransversalImage_agrees,
      Hom.finiteSemantics_materialize]
    exact mapData_finite ordered.underlying.hom.materialize covered.data

end Datra.Executable.Atlas
