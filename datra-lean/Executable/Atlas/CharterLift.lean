import Executable.Atlas.CharterTransversal
import Executable.Atlas.CharterLiftInverse

namespace Datra.Executable.Charter
open CategoryTheory

/-- Retain the selected witness for the Hom's whole dependent image. -/
private def coveredHomAction {X Y : Atlas} (hom : Atlas.Hom X Y)
    (coverage : (input : X.CertifiedCoveredElement) →
      {w : Y.CoverageWitness // w.Valid ∧
        Atlas.transversalImageWitnessCovers Y (hom.mapData input.data) w = true}) :
    Atlas.CoveredActionData X Y where
  witness := atlasWitness X
  witness_owner := rfl
  hom := hom
  forward input :=
    Atlas.coverTransversalImage Y (hom.mapData input.data) (coverage input).val
      (coverage input).property.2
  image input := by
    change Atlas.normalizeTransversalImage Y (hom.materialize.mapData input.data) = _
    apply Sigma.ext
    · exact (hom.materialize.mapObject_normalized input.data.1).2
    · rfl

/-- The lift composes the actual covered map with the unit, retaining both
the dependent data action and the complete raw partial inverse. -/
-- ALIGN: CHARTER-LIFT-CACHED-CONSTRUCTION.
def cachedLiftFor {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder : ∀ left right, Atlas.TransposalElementData.valid X left →
      Atlas.TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (Atlas.OwnedTransposalSyntax.mapObject native left).source
        (Atlas.OwnedTransposalSyntax.mapObject native right).source = true)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    Atlas.CoveredActionData X (cachedAtlas Y) ×
      {action : Atlas.TransposalAction X (cachedAtlas Y) // action.PreservesOrder} := by
  let mapped := cachedMapFor arrow native nativeOrder
    (cachedLiftBackward value) (cachedLiftLeftInverse value) forward forwardMatches
  let unit := cachedUnitOrderedAction value
  refine ⟨Atlas.composeCoveredActionData (coveredHomAction mapped.1.1 mapped.2)
    (Atlas.primitiveCoveredAction ⟨cachedUnitOrdered value, cachedUnitCoveredCoverage value⟩),
    ⟨Atlas.TransposalAction.comp mapped.1.2.val unit.raw, ?_⟩⟩
  intro left right leftValid rightValid ordered
  exact mapped.1.2.property _ _ (unit.raw.map_valid left leftValid)
    (unit.raw.map_valid right rightValid)
    (unit.preservesOrder left right leftValid rightValid ordered)

/-- Witness opening retains the actual composed lift, including the source
map's chosen coverage, the native partial inverse and the covered Hom. -/
-- ALIGN: CHARTER-LIFT-WITNESS-CONSTRUCTION.
def cachedLiftForWitness (sourceWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches) :=
  witnessConstruction sourceWitness targetWitness fun _ _ _ _ =>
    cachedLiftFor value arrow native nativeOrder forward forwardMatches

-- ALIGN: CHARTER-LIFT-WITNESSED-RETURNED-ARROW.
theorem cachedLiftForWitness_retains (sourceWitness targetWitness : AtlasWitness)
    (value : AtlasMap sourceWitness.owner)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (forward) (forwardMatches) :
    cachedLiftForWitness sourceWitness targetWitness value arrow native nativeOrder
      forward forwardMatches = cachedLiftFor value arrow native nativeOrder forward forwardMatches := rfl

-- ALIGN: CHARTER-LIFT-RETURNED-HOM.
theorem cachedLiftFor_hom {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (forward) (forwardMatches) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom =
      AtlasHom.composeAtlasHoms
        (cachedHom arrow (cachedLiftBackward value) (cachedLiftLeftInverse value))
        (cachedUnitHom value) := rfl

theorem cachedLiftFor_owner {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (forward) (forwardMatches) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.witness =
      atlasWitness X := rfl

theorem cachedLiftFor_map {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (forward) (forwardMatches)
    (source : Atlas.TransposalElementData X) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).2.val.map source =
      forward ((cachedUnitOrderedAction value).raw.map source) := rfl

/-- This equation includes failed lookups and inputs outside the owning domain. -/
theorem cachedLiftFor_preimage {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (forward) (forwardMatches)
    (target : Atlas.TransposalElementData (cachedAtlas Y)) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).2.val.preimage target =
      (cachedObjectPreimage native target).bind (cachedUnitObjectPreimage X) := by
  change (Atlas.TransposalAction.indexedPreimage (cachedObjectPreimage native) target).bind
    (cachedUnitObjectPreimage X) = _
  rw [Atlas.TransposalAction.indexedPreimage_retains]

theorem cachedLiftFor_coverage {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y) (nativeOrder) (forward) (forwardMatches)
    (input : X.CertifiedCoveredElement) :
    ((cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.forward input).val.witness =
      ((cachedMapFor arrow native nativeOrder (cachedLiftBackward value) (cachedLiftLeftInverse value)
        forward forwardMatches).2
        (Atlas.mapTransversalAction ⟨cachedUnitOrdered value, cachedUnitCoveredCoverage value⟩ input)).val := rfl

theorem cachedLiftFor_agrees {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (forward) (forwardMatches) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).2.val.Agrees
      (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom :=
  Atlas.TransposalAction.comp_agrees _ _ _ _
    (cachedObjectAction_agrees arrow native nativeAgrees
      (cachedLiftBackward value) (cachedLiftLeftInverse value) forward forwardMatches)
    (cachedUnitOrderedAction_agrees value)

/-- Wrap exactly the composite of the witnessed chart map and the unit. -/
def cachedLiftMap {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :=
  let mapped := cachedFunctorHom (atlasWitness X) (atlasWitness Y) arrow native nativeAgrees nativeOrder
    (cachedLiftBackward value) (cachedLiftLeftInverse value) forward forwardMatches
  (⟨Atlas.Transversal.comp mapped.transversal (cachedUnit value)⟩ : AtlasTransversalMap X (cachedAtlas Y))

/-- The raw lift and the interpreted composition have the same complete
covered action. The native path also retains both unrestricted callbacks. -/
-- ALIGN: CHARTER-LIFT-MAP-RETAINS.
theorem cachedLiftMap_retains {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :
    let mapped := cachedMapFor arrow native nativeOrder
      (cachedLiftBackward value) (cachedLiftLeftInverse value) forward forwardMatches
    let lower := AtlasHom.composite mapped.native (cachedUnitNative value)
    let raw := (cachedLiftMap value arrow native nativeAgrees nativeOrder forward forwardMatches).transversal
    let built := cachedLiftFor value arrow native nativeOrder forward forwardMatches
    Atlas.transversalCoveredAction raw = .mapped built.1 ∧
      Atlas.OwnedTransposalSyntax.mapObject lower = built.2.val.map ∧
      Atlas.OwnedTransposalSyntax.preimage lower = built.2.val.preimage ∧
      ChartMapOwners (atlasOwner X) (atlasOwner (cachedAtlas Y)) lower raw :=
  ⟨rfl, rfl, rfl, rfl, rfl, (Atlas.Transversal.coverage_indexed_owners _).1,
    ⟨trivial, trivial, Or.inr (Or.inr rfl)⟩, rfl, rfl,
    Atlas.Morphism.owners_compatible _, Atlas.Morphism.owners _⟩

theorem cachedLiftFor_interpretation {X Y : Atlas} (value : AtlasMap X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (forward) (forwardMatches) :
    Datra.Semantics.IsTransversal
      (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics :=
  (cachedLiftMap value arrow native nativeAgrees nativeOrder forward forwardMatches).transversal.toSemantics.property

-- ALIGN: CHARTER-LIFT-INTERPRETATION.
theorem cachedLiftFor_hom_interpretation {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (forward) (forwardMatches) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics =
      (Datra.Semantics.chartLift (A := value.toTransversalSemantics) arrow.toSemantics).val ≫
        (cachedInterpretationIso Y).inv := by
  rw [cachedLiftFor_hom, Atlas.Hom.finiteSemantics_compose]
  have unit := cachedUnit_interpretation value
  change (cachedUnitHom value).finiteSemantics = _ at unit
  rw [unit, cachedHom_interpretation]
  simp only [Category.assoc]
  rw [← Category.assoc (cachedInterpretationIso X).inv (cachedInterpretationIso X).hom,
    (cachedInterpretationIso X).inv_hom_id, Category.id_comp]
  rw [← Category.assoc, semanticLift_factor]

/-- Interpret the retained construction without turning scalar trace validity
into an executable owning-cell inverse. -/
noncomputable def cachedLiftForSemantics {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder : ∀ left right, Atlas.TransposalElementData.valid X left →
      Atlas.TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (Atlas.OwnedTransposalSyntax.mapObject native left).source
        (Atlas.OwnedTransposalSyntax.mapObject native right).source = true)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶
      WideSubcategory.mk (cachedAtlas Y).toSemantics :=
  AtlasTransversalMap.toSemantics value (cachedAtlasMap Y)
    (cachedLiftMap value arrow native nativeAgrees nativeOrder forward forwardMatches)

-- ALIGN: CHARTER-HOM-EQUIV-TO.
theorem cachedLiftFor_homEquiv {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (forward) (forwardMatches) :
    cachedLiftForSemantics value arrow native nativeAgrees nativeOrder forward forwardMatches =
      cachedCartographyHomEquiv value Y arrow.toSemantics := by
  apply Subtype.ext
  change _ = 𝟙 _ ≫
    (Datra.Semantics.chartLift (A := value.toTransversalSemantics) arrow.toSemantics).val ≫
      (cachedInterpretationIso Y).inv
  simpa only [Category.id_comp] using
    cachedLiftFor_hom_interpretation value arrow native nativeOrder forward forwardMatches

/-- The source map and the allocated cached target supply the full-subcategory
object proofs; forgetting that wrapper retains the entire interpreted lift. -/
-- ALIGN: CHARTER-LIFT-FULL-SUBCATEGORY.
theorem cachedLiftFor_subcategory {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :
    Datra.Semantics.AtlTravMapInc.map
        (show value.toTransversalSemantics ⟶ (cachedAtlasMap Y).toTransversalSemantics from
          cachedLiftForSemantics value arrow native nativeAgrees nativeOrder forward forwardMatches) =
      cachedCartographyHomEquiv value Y arrow.toSemantics :=
  cachedLiftFor_homEquiv value arrow native nativeAgrees nativeOrder forward forwardMatches

/-- The actual unit is the image of identity under the transported hom
equivalence, including the identification of the allocated cached object. -/
theorem cachedUnit_homEquiv {X : Atlas} (value : AtlasMap X) :
    (cachedUnit value).toSemantics = cachedCartographyHomEquiv value X (𝟙 _) := by
  apply Subtype.ext
  change (cachedUnit value).toSemantics.val = 𝟙 _ ≫
    (Datra.Semantics.chartLift (A := value.toTransversalSemantics) (𝟙 _)).val ≫
      (cachedInterpretationIso X).inv
  simpa only [Category.id_comp] using cachedUnit_interpretation value

/-- Lifting identity agrees with the existing unit construction. Raw inverse
callbacks remain described by the separate complete-operation equations. -/
theorem cachedLiftForSemantics_identity {X : Atlas} (value : AtlasMap X)
    (native : Atlas.OwnedTransposalSyntax.Syntax X X)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :
    cachedLiftForSemantics value (.identity : Atlas.Transversal X X) native nativeAgrees
        nativeOrder forward forwardMatches = (cachedUnit value).toSemantics := by
  rw [cachedLiftFor_homEquiv, Atlas.Transversal.toSemantics_identity, cachedUnit_homEquiv]

/-- The semantic factorization uses the returned covered map and the actual
unit, with the same source-cache inverse installed by the lift constructor. -/
theorem cachedLiftForSemantics_factor {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :
    cachedLiftForSemantics value arrow native nativeAgrees nativeOrder forward forwardMatches =
      (cachedUnit value).toSemantics ≫
        cachedMapForSemantics arrow native nativeAgrees nativeOrder
          (cachedLiftBackward value) (cachedLiftLeftInverse value) forward forwardMatches := by
  apply Subtype.ext
  change (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics =
    (cachedUnit value).toSemantics.val ≫
      (cachedMapFor arrow native nativeOrder (cachedLiftBackward value) (cachedLiftLeftInverse value)
        forward forwardMatches).1.1.finiteSemantics
  rw [cachedLiftFor_hom, Atlas.Hom.finiteSemantics_compose]
  rfl

/-- The counit after the actual unit is identity. This is an equation about
the checked lowering assembly, rather than only its pointwise data helper. -/
theorem cachedLower_unit {X : Atlas} (value : AtlasMap X)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedLower backward leftInverse ⟨cachedUnit value⟩).toSemantics =
      𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) := by
  rw [← cachedCartographyHomEquiv_from value backward leftInverse
    (⟨cachedUnit value⟩ : AtlasTransversalMap X (cachedAtlas X))]
  change (cachedCartographyHomEquiv value X).symm (cachedUnit value).toSemantics = _
  rw [cachedUnit_homEquiv]
  exact (cachedCartographyHomEquiv value X).symm_apply_apply (𝟙 _)

/-- The reverse hom map uses the same cached counit composition as
`cachedLower_interpretation`, and recovers the original whole semantic Hom. -/
theorem cachedLiftFor_lower_hom {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (forward) (forwardMatches) :
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics ≫
        (cachedInterpretationIso Y).hom ≫ Datra.Semantics.chartCounit Y.toSemantics =
      arrow.toSemantics.val := by
  have inverse := (cachedCartographyHomEquiv value Y).symm_apply_apply arrow.toSemantics
  rw [← cachedLiftFor_homEquiv value arrow native nativeAgrees nativeOrder forward forwardMatches] at inverse
  have underlying := congrArg Subtype.val inverse
  change (𝟙 _ ≫
    (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics ≫
      (cachedInterpretationIso Y).hom) ≫ Datra.Semantics.chartCounit Y.toSemantics = _ at underlying
  simpa only [Category.id_comp, Category.assoc] using underlying

/-- Lowering the returned lift through the actual cached counit recovers the
whole original semantic transversal, for any certified counit inverse. -/
theorem cachedLiftForSemantics_lower {X Y : Atlas} (value : AtlasMap X)
    (arrow : Atlas.Transversal X Y) (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    cachedLiftForSemantics value arrow native nativeAgrees nativeOrder forward forwardMatches ≫
        (cachedCounit Y backward leftInverse).toSemantics = arrow.toSemantics := by
  apply Subtype.ext
  change (cachedLiftFor value arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics ≫
    (cachedCounit Y backward leftInverse).toSemantics.val = arrow.toSemantics.val
  rw [cachedCounit_interpretation]
  exact cachedLiftFor_lower_hom value arrow native nativeAgrees nativeOrder forward forwardMatches

/-- Lift after the actual checked lowering construction returns the original
cached arrow under the full semantic interpretation. -/
theorem cachedLiftFor_lower {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y))
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement
          ((cachedLower backward leftInverse arrow).underlying.underlying.mapObject source))
    (nativeOrder) (forward) (forwardMatches) :
    cachedLiftForSemantics value (cachedLower backward leftInverse arrow) native nativeAgrees
        nativeOrder forward forwardMatches = arrow.transversal.toSemantics := by
  rw [cachedLiftFor_homEquiv, ← cachedCartographyHomEquiv_from value backward leftInverse arrow]
  exact (cachedCartographyHomEquiv value Y).apply_symm_apply arrow.transversal.toSemantics

/-- The actual counit is lowering of identity, so lifting it gives identity
on the allocated cached Atlas. -/
theorem cachedLiftForSemantics_counit (Y : Atlas)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (native : Atlas.OwnedTransposalSyntax.Syntax (cachedAtlas Y) Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :
    cachedLiftForSemantics (cachedAtlasMap Y) (cachedCounit Y backward leftInverse)
        native nativeAgrees nativeOrder forward forwardMatches =
      𝟙 (WideSubcategory.mk (cachedAtlas Y).toSemantics : Datra.Semantics.AtlTrav) := by
  rw [cachedLiftFor_homEquiv]
  have counit : (cachedCartographyHomEquiv (cachedAtlasMap Y) Y).symm (𝟙 _) =
      (cachedCounit Y backward leftInverse).toSemantics := by
    simpa only [cachedLower, AtlasTransversalMap.identity,
      Atlas.Transversal.toSemantics_comp, Atlas.Transversal.toSemantics_identity,
      Category.id_comp] using
      (cachedCartographyHomEquiv_from (cachedAtlasMap Y) backward leftInverse
        (AtlasTransversalMap.identity (cachedAtlas Y)))
  rw [← counit]
  exact (cachedCartographyHomEquiv (cachedAtlasMap Y) Y).apply_symm_apply (𝟙 _)

/-- The other triangle uses the actual cached unit followed by the returned
covered map of the counit, with native agreement explicitly required. -/
theorem cachedUnit_mapCounit (Y : Atlas)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (native : Atlas.OwnedTransposalSyntax.Syntax (cachedAtlas Y) Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches) :
    (cachedUnit (cachedAtlasMap Y)).toSemantics ≫
        cachedMapForSemantics (cachedCounit Y backward leftInverse) native nativeAgrees nativeOrder
          (cachedLiftBackward (cachedAtlasMap Y)) (cachedLiftLeftInverse (cachedAtlasMap Y))
          forward forwardMatches =
      𝟙 (WideSubcategory.mk (cachedAtlas Y).toSemantics : Datra.Semantics.AtlTrav) := by
  rw [← cachedLiftForSemantics_factor]
  exact cachedLiftForSemantics_counit Y backward leftInverse native nativeAgrees
    nativeOrder forward forwardMatches

theorem cachedLiftFor_naturality_left {A X Y : Atlas}
    (sourceMap : AtlasMap A) (middleMap : AtlasMap X)
    (before : Atlas.Transversal A X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax A Y)
    (nativeOrder) (forward) (forwardMatches)
    (compositeOrder) (compositeForward) (compositeMatches) :
    (cachedLiftFor sourceMap (Atlas.Transversal.comp arrow before) compositeNative
        compositeOrder compositeForward compositeMatches).1.hom.finiteSemantics =
      before.toSemantics.val ≫
        (cachedLiftFor middleMap arrow native nativeOrder forward forwardMatches).1.hom.finiteSemantics := by
  rw [cachedLiftFor_hom_interpretation, Atlas.Transversal.toSemantics_comp,
    cachedLiftFor_hom_interpretation]
  let beforeMap : sourceMap.toTransversalSemantics ⟶ middleMap.toTransversalSemantics := before.toSemantics
  have natural := congrArg Subtype.val
    (Datra.Semantics.chartHomEquiv_naturality_left beforeMap arrow.toSemantics)
  change (Datra.Semantics.chartLift (A := sourceMap.toTransversalSemantics)
      (before.toSemantics ≫ arrow.toSemantics)).val =
    before.toSemantics.val ≫
      (Datra.Semantics.chartLift (A := middleMap.toTransversalSemantics) arrow.toSemantics).val at natural
  rw [natural, Category.assoc]

/-- The target-side law uses the Hom actually installed in `cachedMapFor`;
its callback may be any inverse satisfying the canonical-cache round trip. -/
theorem cachedLiftFor_naturality_right {X Y Z : Atlas} (value : AtlasMap X)
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax X Z)
    (nativeOrder) (forward) (forwardMatches)
    (compositeOrder) (compositeForward) (compositeMatches)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedLiftFor value (Atlas.Transversal.comp second first) compositeNative
        compositeOrder compositeForward compositeMatches).1.hom.finiteSemantics =
      (cachedLiftFor value first native nativeOrder forward forwardMatches).1.hom.finiteSemantics ≫
        (cachedHom second backward leftInverse).finiteSemantics := by
  rw [cachedLiftFor_hom_interpretation, Atlas.Transversal.toSemantics_comp,
    cachedLiftFor_hom_interpretation, cachedHom_interpretation]
  have natural := congrArg Subtype.val
    (Datra.Semantics.chartHomEquiv_naturality_right
      (A := value.toTransversalSemantics) first.toSemantics second.toSemantics)
  change (Datra.Semantics.chartLift (A := value.toTransversalSemantics)
      (first.toSemantics ≫ second.toSemantics)).val =
    (Datra.Semantics.chartLift (A := value.toTransversalSemantics) first.toSemantics).val ≫
      Datra.Semantics.chartMap second.toSemantics at natural
  rw [natural]
  simp only [Category.assoc]
  rw [← Category.assoc (cachedInterpretationIso Y).inv (cachedInterpretationIso Y).hom,
    (cachedInterpretationIso Y).inv_hom_id, Category.id_comp]

/-- Source-side naturality for the interpreted covered constructions. Each
native action agrees with the Hom retained by its own returned lift. -/
theorem cachedLiftForSemantics_naturality_left {A X Y : Atlas}
    (sourceMap : AtlasMap A) (middleMap : AtlasMap X)
    (before : Atlas.Transversal A X) (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax A Y)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches)
    (compositeAgrees) (compositeOrder) (compositeForward) (compositeMatches) :
    cachedLiftForSemantics sourceMap (Atlas.Transversal.comp arrow before) compositeNative
        compositeAgrees compositeOrder compositeForward compositeMatches =
      before.toSemantics ≫
        cachedLiftForSemantics middleMap arrow native nativeAgrees nativeOrder forward forwardMatches :=
  Subtype.ext (cachedLiftFor_naturality_left sourceMap middleMap before arrow native
    compositeNative nativeOrder forward forwardMatches compositeOrder compositeForward compositeMatches)

/-- Target-side naturality uses the full returned covered map. The native
agreement premises identify each executable action with its retained Hom;
the original partial-inverse callbacks remain governed by their retention laws. -/
theorem cachedLiftForSemantics_naturality_right {X Y Z : Atlas} (value : AtlasMap X)
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (secondNative : Atlas.OwnedTransposalSyntax.Syntax Y Z)
    (compositeNative : Atlas.OwnedTransposalSyntax.Syntax X Z)
    (nativeAgrees) (nativeOrder) (forward) (forwardMatches)
    (secondAgrees) (secondOrder) (secondForward) (secondMatches)
    (compositeAgrees) (compositeOrder) (compositeForward) (compositeMatches)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    cachedLiftForSemantics value (Atlas.Transversal.comp second first) compositeNative
        compositeAgrees compositeOrder compositeForward compositeMatches =
      cachedLiftForSemantics value first native nativeAgrees nativeOrder forward forwardMatches ≫
        cachedMapForSemantics second secondNative secondAgrees secondOrder
          backward leftInverse secondForward secondMatches :=
  Subtype.ext (cachedLiftFor_naturality_right value first second native compositeNative
    nativeOrder forward forwardMatches compositeOrder compositeForward compositeMatches backward leftInverse)

end Datra.Executable.Charter
