import Executable.Atlas.CharterMap
import Executable.Atlas.CharterUnitWitness

namespace Datra.Executable.Charter
open CategoryTheory

/-- The charted owner is determined by the complete Atlas in the witness. -/
-- ALIGN: CHARTER-WITNESS-OWNER.
def chartWitnessOwner (witness : AtlasWitness) : AtlasOwner :=
  projectAtlasWitness (fun owner => atlasOwner (cachedAtlas owner)) witness

-- ALIGN: CHARTER-WITNESS-OWNER-ELIMINATION.
theorem chartWitnessOwnerAt (witness : AtlasWitness) (owner : Atlas)
    (same : atlasOwner owner = atlasWitnessOwner witness) :
    chartWitnessOwner witness = atlasOwner (cachedAtlas owner) :=
  projectAtlasWitnessOwner _ witness owner same

/-- Opening the unit's actual owner retains the exact charted target for both
coverage and the installed morphism. Equality here concerns the complete raw
owner, including its dependent payload action. -/
theorem cachedUnitWitness_owners (value : RawAtlasMap) :
    (cachedUnitWitness value).coverageSourceOwner =
        some (atlasWitnessOwner (atlasWitness value.owner.toAtlas)) ∧
      (cachedUnitWitness value).coverageTargetOwner =
        some (chartWitnessOwner (atlasWitness value.owner.toAtlas)) ∧
      (cachedUnitWitness value).underlying.underlying.hom.materialize.sourceOwner =
        atlasWitnessOwner (atlasWitness value.owner.toAtlas) ∧
      (cachedUnitWitness value).underlying.underlying.hom.materialize.targetOwner =
        chartWitnessOwner (atlasWitness value.owner.toAtlas) := by
  exact ⟨(cachedUnit_owners value.value).1, (cachedUnit_owners value.value).2,
    Atlas.Morphism.owners _⟩

/-- The interpreted transversal retains its coverage and materialized owners.
The raw Haskell boundary derives these facts from independent native and
coverage endpoint premises; nominal object indices alone do not supply them. -/
-- ALIGN: CHARTER-MAP-MATERIALIZED-OWNERS.
theorem cachedMapMorphismOwners {X Y : Atlas} (arrow : Atlas.Transversal X Y) :
    arrow.CoverageOwnedBy (atlasOwner X) ∧
      arrow.coveredTargetOwner (atlasOwner X) = atlasOwner Y ∧
      arrow.underlying.underlying.hom.materialize.ownersCompatible ∧
      arrow.underlying.underlying.hom.materialize.sourceOwner = atlasOwner X ∧
      arrow.underlying.underlying.hom.materialize.targetOwner = atlasOwner Y :=
  ⟨arrow.coverage_owned.1, arrow.coverage_owned.2,
    Atlas.Morphism.owners_compatible _, Atlas.Morphism.owners _⟩

/-- Store the action and the coverage operation at the same Hom. Agreement
with the native action is required only when interpreting the raw result. -/
abbrev CachedMapConstruction (X Y : Atlas) :=
  Σ ordered : Atlas.Hom X Y × {action : Atlas.TransposalAction X Y // action.PreservesOrder},
    (input : X.CertifiedCoveredElement) →
      {w : Y.CoverageWitness // w.Valid ∧
        Atlas.transversalImageWitnessCovers Y (ordered.1.mapData input.data) w = true}

/-- The lower arrow of a charted map always installs one action, including
when the input has no stored endpoints. -/
def CachedMapConstruction.native {X Y : Atlas} (built : CachedMapConstruction X Y) :
    Atlas.OwnedTransposalSyntax.Syntax X Y := .primitive built.1.2.val

/-- The map assembly retains the whole raw ordered action, including every
inverse lookup, and chooses coverage for its Hom's complete dependent image.
Raw trace validity is not used to manufacture an owning dependent element. -/
-- ALIGN: CHARTER-MAP-COVERED-CONSTRUCTION.
def cachedMapFor {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder : ∀ left right, Atlas.TransposalElementData.valid X left →
      Atlas.TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (Atlas.OwnedTransposalSyntax.mapObject native left).source
        (Atlas.OwnedTransposalSyntax.mapObject native right).source = true)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    CachedMapConstruction (cachedAtlas X) (cachedAtlas Y) :=
  let ordered := cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches
  ⟨ordered, fun input => cachedImageCoverage Y (ordered.1.mapData input.data)⟩

/-- Open the complete stored owners without replacing the chosen construction.
The nominal equality tokens are erased only after genuine index transport. -/
def witnessConstruction {Result : Sort*} (sourceWitness targetWitness : AtlasWitness)
    (construct : (source target : Atlas) →
      atlasOwner source = atlasWitnessOwner sourceWitness →
      atlasOwner target = atlasWitnessOwner targetWitness → Result) : Result :=
  projectAtlasWitnessWithIndex sourceWitness fun _ source sameSource =>
    projectAtlasWitnessWithIndex targetWitness fun _ target sameTarget =>
      construct source target sameSource sameTarget

-- ALIGN: CHARTER-MAP-WITNESS-CONSTRUCTION-AT.
-- ALIGN: CHARTER-LIFT-WITNESS-CONSTRUCTION-AT.
theorem witnessConstructionAt {Result : Sort*} (sourceWitness targetWitness : AtlasWitness)
    (construct : (source target : Atlas) →
      atlasOwner source = atlasWitnessOwner sourceWitness →
      atlasOwner target = atlasWitnessOwner targetWitness → Result)
    (source target : Atlas)
    (sameSource : atlasOwner source = atlasWitnessOwner sourceWitness)
    (sameTarget : atlasOwner target = atlasWitnessOwner targetWitness) :
    witnessConstruction sourceWitness targetWitness construct =
      construct source target sameSource sameTarget := by
  unfold witnessConstruction
  rw [projectAtlasWitnessWithIndexAt sourceWitness _ () source sameSource]
  exact projectAtlasWitnessWithIndexAt targetWitness _ () target sameTarget

/-- Instantiate the indexed observation with the actual cached-map constructor.
Complete owner agreement identifies the input Atlases; all stored operations
and the selected dependent-image coverage witness remain in the result. -/
-- ALIGN: CHARTER-MAP-WITNESS-CONSTRUCTION.
def cachedMapForWitness (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :=
  witnessConstruction sourceWitness targetWitness fun _ _ _ _ =>
    cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches

-- ALIGN: CHARTER-MAP-WITNESSED-RETURNED-ARROW.
theorem cachedMapForWitness_retains (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    cachedMapForWitness sourceWitness targetWitness arrow native nativeOrder backward leftInverse
      forward forwardMatches =
      cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches := rfl

-- ALIGN: CHARTER-MAP-RETURNED-HOM.
theorem cachedMapFor_hom {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1.1 =
      cachedHom arrow backward leftInverse := rfl

-- ALIGN: CHARTER-MAP-RETURNED-MATERIALIZATION.
theorem cachedMapFor_materialize {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1.1.materialize =
      cachedMorphism arrow backward leftInverse := by
  rw [cachedMapFor_hom]
  exact cachedHom_materialize arrow backward leftInverse

theorem cachedMapFor_retains {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1 =
      cachedOrderedConstruction arrow native nativeOrder backward leftInverse forward forwardMatches := rfl

/-- Coverage assembly preserves the installed Hom and both complete native
operations, including inverse lookups outside the owning domain. -/
theorem cachedMapFor_operations {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    let built := cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches
    built.1.1 = cachedHom arrow backward leftInverse ∧
      Atlas.OwnedTransposalSyntax.mapObject built.native = forward ∧
      Atlas.OwnedTransposalSyntax.preimage built.native = cachedObjectPreimage native :=
  cachedOrderedConstruction_retains arrow native nativeOrder backward leftInverse forward forwardMatches

theorem cachedMapFor_witness {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches)
    (input : (cachedAtlas X).CertifiedCoveredElement) :
    ((cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).2 input).val =
      (cachedImageCoverage Y ((cachedHom arrow backward leftInverse).mapData input.data)).val := rfl

/-- Wrap the chosen action at its actual endpoints. The coverage callback
already certifies the image of this Hom. -/
def chartMapAt {X Y : Atlas} (built : CachedMapConstruction X Y)
    (agrees : built.1.2.val.Agrees built.1.1) : AtlasTransversalMap X Y :=
  ⟨Atlas.atlasTransversal
    (built.1.2.val.toOrderedTransposal built.1.1 agrees built.1.2.property) built.2⟩

-- ALIGN: CHARTER-MAP-AT-RETAINS.
theorem chartMapAt_retains {X Y : Atlas} (built : CachedMapConstruction X Y)
    (agrees : built.1.2.val.Agrees built.1.1) :
    let result := chartMapAt built agrees
    result.transversal.underlying.underlying.hom = built.1.1 ∧
      (∀ input, (result.mapCovered input).val.witness = (built.2 input).val) ∧
      (∀ target, (result.objectInsertion.preimage target).map Atlas.TransposalElementData.ofElement =
        built.1.2.val.preimage (Atlas.TransposalElementData.ofElement target)) :=
  ⟨rfl, fun _ => rfl, built.1.2.val.toOrderedTransposal_preimage_raw built.1.1 agrees built.1.2.property⟩

theorem cachedMapFor_agrees {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1.2.val.Agrees
      (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1.1 :=
  cachedObjectAction_agrees arrow native nativeAgrees backward leftInverse forward forwardMatches

/-- The public functor uses the witnessed construction with the same owners,
inverse and coverage operation as the map itself. -/
-- ALIGN: CHARTER-FUNCTOR-HOM.
def cachedFunctorHom (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeAgrees) (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :=
  chartMapAt (cachedMapForWitness sourceWitness targetWitness arrow native nativeOrder
    backward leftInverse forward forwardMatches)
    (cachedMapFor_agrees arrow native nativeAgrees nativeOrder backward leftInverse forward forwardMatches)

/-- The coverage path and the native action path both store actual endpoints.
The materialized Hom must have those same owners. -/
def ChartMapOwners {X Y : Atlas} (source target : AtlasOwner)
    (lower : Atlas.OwnedTransposalSyntax.Syntax X Y) (raw : Atlas.Transversal X Y) : Prop :=
  raw.coverageSourceOwner = some source ∧ raw.coverageTargetOwner = some target ∧
    raw.CoverageCompatible ∧
    TransposalPath.OwnersCompatible (Primitive := Atlas.TransposalAction)
      (fun {X _} _ => atlasOwner X) (fun {_ Y} _ => atlasOwner Y) lower ∧
    Atlas.OwnedTransposalSyntax.sourceOwner lower = some source ∧
    Atlas.OwnedTransposalSyntax.targetOwner lower = some target ∧
    raw.underlying.underlying.hom.materialize.ownersCompatible ∧
    raw.underlying.underlying.hom.materialize.sourceOwner = source ∧
    raw.underlying.underlying.hom.materialize.targetOwner = target

/-- Both charted owners are present even when the input arrow is identity. -/
-- ALIGN: CHARTER-MAP-WITNESS-OWNERS.
theorem cachedFunctorHom_owners (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeAgrees) (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    let lower := (cachedMapForWitness sourceWitness targetWitness arrow native nativeOrder
      backward leftInverse forward forwardMatches).native
    let raw := (cachedFunctorHom sourceWitness targetWitness arrow native nativeAgrees nativeOrder
      backward leftInverse forward forwardMatches).transversal
    ChartMapOwners (chartWitnessOwner sourceWitness) (chartWitnessOwner targetWitness) lower raw :=
  ⟨rfl, rfl, trivial, trivial, rfl, rfl, Atlas.Morphism.owners_compatible _, Atlas.Morphism.owners _⟩

/-- The public map keeps the actual target and every component lookup.
The original inverse selects a candidate before the source decoder runs,
including when the target datum lies outside the forward image. -/
theorem cachedFunctorHom_preimage (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeAgrees) (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches)
    (source : sourceWitness.owner.Element) :
    let result := cachedFunctorHom sourceWitness targetWitness arrow native nativeAgrees nativeOrder
      backward leftInverse forward forwardMatches
    let image := result.transversal.underlying.underlying.hom.materialize.image source
    let original := arrow.underlying.underlying.hom.materialize.image source
    (⟨image.1, image.2.preimage⟩ :
      (target : targetWitness.owner.Element) ×
        (IndexedCachedCellData targetWitness.owner target.val.cell →
          Option (IndexedCachedCellData sourceWitness.owner source.val.cell))) =
      ⟨original.1, fun datum => (original.2.preimage datum.val.value).bind (backward source.normalize)⟩ := by
  let built := cachedMorphismConstruction arrow backward leftInverse
  have materialized :
      (cachedFunctorHom sourceWitness targetWitness arrow native nativeAgrees nativeOrder
        backward leftInverse forward forwardMatches).transversal.underlying.underlying.hom.materialize =
      built.value := rfl
  dsimp only
  rw [materialized, ← built.image_exact source]
  have images := built.images source
  change _ = arrow.underlying.underlying.hom.materialize.image source at images
  rw [← images]
  exact congrArg (Sigma.mk _) (funext (built.image_preimage source))

/-- The selected witness certifies the actual semantic image of the retained
Hom; the ordered part uses the explicit native/owning-action agreement. -/
theorem cachedMapFor_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    Datra.Semantics.IsTransversal
      (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1.1.finiteSemantics :=
  (cachedFunctorHom (atlasWitness X) (atlasWitness Y) arrow native nativeAgrees nativeOrder
    backward leftInverse forward forwardMatches).transversal.toSemantics.property

theorem cachedMapFor_hom_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapFor arrow native nativeOrder backward leftInverse forward forwardMatches).1.1.finiteSemantics =
      (cachedInterpretationIso X).hom ≫ Datra.Semantics.chartMap arrow.toSemantics ≫
        (cachedInterpretationIso Y).inv :=
  cachedHom_interpretation arrow backward leftInverse

/-- The public witness wrapper retains the Hom whose interpretation is the
written Charter map, with the original inverse and selected coverage intact. -/
-- ALIGN: CHARTER-MAP-INTERPRETATION.
theorem cachedMapForWitness_hom_interpretation (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapForWitness sourceWitness targetWitness arrow native nativeOrder backward leftInverse
      forward forwardMatches).1.1.finiteSemantics =
      (cachedInterpretationIso sourceWitness.owner).hom ≫
        Datra.Semantics.chartMap arrow.toSemantics ≫
        (cachedInterpretationIso targetWitness.owner).inv := by
  rw [cachedMapForWitness_retains]
  exact cachedMapFor_hom_interpretation arrow native nativeOrder backward leftInverse forward forwardMatches

/-- Identity concerns the whole interpreted Hom, independently of arbitrary
off-image behavior of the supplied canonical-cache inverse. -/
theorem cachedHom_identity (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedHom (.identity : Atlas.Transversal X X) backward leftInverse).finiteSemantics =
      𝟙 (cachedAtlas X).toSemantics := by
  have chartIdentity := congrArg Subtype.val
    (Datra.Semantics.Chr.map_id (WideSubcategory.mk X.toSemantics))
  change Datra.Semantics.chartMap (𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav)) =
    𝟙 (Datra.Semantics.chartAtlas X.toSemantics) at chartIdentity
  rw [cachedHom_interpretation, Atlas.Transversal.toSemantics_identity, chartIdentity,
    Category.id_comp]
  exact (cachedInterpretationIso X).hom_inv_id

theorem cachedHom_composition {X Y Z : Atlas}
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (backwardX : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverseX : ∀ source datum, backwardX source datum.val.value = some datum)
    (backwardY : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverseY : ∀ source datum, backwardY source datum.val.value = some datum) :
    (cachedHom (Atlas.Transversal.comp second first) backwardX leftInverseX).finiteSemantics =
      (cachedHom first backwardX leftInverseX).finiteSemantics ≫
        (cachedHom second backwardY leftInverseY).finiteSemantics := by
  have chartComposition := congrArg Subtype.val
    (Datra.Semantics.Chr.map_comp first.toSemantics second.toSemantics)
  change Datra.Semantics.chartMap (first.toSemantics ≫ second.toSemantics) =
    Datra.Semantics.chartMap first.toSemantics ≫ Datra.Semantics.chartMap second.toSemantics
      at chartComposition
  rw [cachedHom_interpretation, Atlas.Transversal.toSemantics_comp, chartComposition,
    cachedHom_interpretation, cachedHom_interpretation]
  simp only [Category.assoc]
  rw [← Category.assoc (cachedInterpretationIso Y).inv (cachedInterpretationIso Y).hom,
    (cachedInterpretationIso Y).inv_hom_id, Category.id_comp]

/-- The covered constructor's retained Hom satisfies identity. Raw execution
agrees with this Hom under the separate, explicit `cachedMapFor_agrees` premise. -/
theorem cachedMapFor_identity (X : Atlas)
    (native : Atlas.OwnedTransposalSyntax.Syntax X X)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    (cachedMapFor (.identity : Atlas.Transversal X X) native nativeOrder backward leftInverse
      forward forwardMatches).1.1.finiteSemantics = 𝟙 (cachedAtlas X).toSemantics :=
  cachedHom_identity X backward leftInverse

/-- Composition concerns the whole interpreted Hom of each returned map;
arbitrary off-image inverse callbacks remain governed by the retention law. -/
theorem cachedMapFor_composition {X Y Z : Atlas}
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (nativeFirst : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeSecond : Atlas.OwnedTransposalSyntax.Syntax Y Z)
    (nativeComposite : Atlas.OwnedTransposalSyntax.Syntax X Z)
    (firstOrder) (secondOrder) (compositeOrder)
    (backwardX) (leftInverseX) (backwardY) (leftInverseY)
    (firstForward) (firstMatches) (secondForward) (secondMatches) (compositeForward) (compositeMatches) :
    (cachedMapFor (Atlas.Transversal.comp second first) nativeComposite compositeOrder
      backwardX leftInverseX compositeForward compositeMatches).1.1.finiteSemantics =
      (cachedMapFor first nativeFirst firstOrder backwardX leftInverseX
        firstForward firstMatches).1.1.finiteSemantics ≫
      (cachedMapFor second nativeSecond secondOrder backwardY leftInverseY
        secondForward secondMatches).1.1.finiteSemantics :=
  cachedHom_composition first second backwardX leftInverseX backwardY leftInverseY

/-- Package the actual retained map in the full subcategory of Atlas maps.
The native action must agree on owning cells before it can supply the ordered
part of this semantic transversal. -/
noncomputable def cachedMapForSemantics {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees : ∀ source : X.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder : ∀ left right, Atlas.TransposalElementData.valid X left →
      Atlas.TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (Atlas.OwnedTransposalSyntax.mapObject native left).source
        (Atlas.OwnedTransposalSyntax.mapObject native right).source = true)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (forward : Atlas.TransposalElementData (cachedAtlas X) → Atlas.TransposalElementData (cachedAtlas Y))
    (forwardMatches : ∀ source, Atlas.TransposalElementData.valid (cachedAtlas X) source →
      forward source = Atlas.TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (Atlas.OwnedTransposalSyntax.mapObject native
          (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source))) :
    (cachedAtlasMap X).toTransversalSemantics ⟶ (cachedAtlasMap Y).toTransversalSemantics :=
  AtlasTransversalMap.toSemantics (cachedAtlasMap X) (cachedAtlasMap Y)
    (cachedFunctorHom (atlasWitness X) (atlasWitness Y) arrow native nativeAgrees nativeOrder
      backward leftInverse forward forwardMatches)

theorem cachedMapForSemantics_interpretation {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeAgrees) (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    Datra.Semantics.AtlTravMapInc.map
      (cachedMapForSemantics arrow native nativeAgrees nativeOrder backward leftInverse forward forwardMatches) =
      (cachedInterpretationTransversalIso X).hom ≫
        Datra.Semantics.AtlTravMapInc.map (Datra.Semantics.Chr.map arrow.toSemantics) ≫
        (cachedInterpretationTransversalIso Y).inv :=
  Subtype.ext (cachedMapFor_hom_interpretation arrow native nativeOrder backward leftInverse forward forwardMatches)

/-- Package the actual witnessed Hom in the full subcategory. The native
owning-action agreement is an explicit premise of its transversal evidence. -/
-- ALIGN: CHARTER-MAP-FULL-SUBCATEGORY.
theorem cachedMapForWitnessSemantics_interpretation (sourceWitness targetWitness : AtlasWitness)
    (arrow : Atlas.Transversal sourceWitness.owner targetWitness.owner)
    (native : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (nativeAgrees : ∀ source : sourceWitness.owner.TransposalElement,
      Atlas.OwnedTransposalSyntax.mapObject native (Atlas.TransposalElementData.ofElement source) =
        Atlas.TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source))
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    Datra.Semantics.AtlTravMapInc.map
      (AtlasTransversalMap.toSemantics (cachedAtlasMap sourceWitness.owner) (cachedAtlasMap targetWitness.owner)
        (cachedFunctorHom sourceWitness targetWitness arrow native nativeAgrees nativeOrder
          backward leftInverse forward forwardMatches)) =
      (cachedInterpretationTransversalIso sourceWitness.owner).hom ≫
        Datra.Semantics.AtlTravMapInc.map (Datra.Semantics.Chr.map arrow.toSemantics) ≫
        (cachedInterpretationTransversalIso targetWitness.owner).inv :=
  Subtype.ext (cachedMapForWitness_hom_interpretation sourceWitness targetWitness arrow native
    nativeOrder backward leftInverse forward forwardMatches)

theorem cachedMapForSemantics_identity (X : Atlas)
    (native : Atlas.OwnedTransposalSyntax.Syntax X X)
    (nativeAgrees) (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches) :
    cachedMapForSemantics (.identity : Atlas.Transversal X X) native nativeAgrees nativeOrder
      backward leftInverse forward forwardMatches = 𝟙 (cachedAtlasMap X).toTransversalSemantics :=
  Subtype.ext (cachedMapFor_identity X native nativeOrder backward leftInverse forward forwardMatches)

theorem cachedMapForSemantics_composition {X Y Z : Atlas}
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (nativeFirst : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeSecond : Atlas.OwnedTransposalSyntax.Syntax Y Z)
    (nativeComposite : Atlas.OwnedTransposalSyntax.Syntax X Z)
    (firstAgrees) (secondAgrees) (compositeAgrees) (firstOrder) (secondOrder) (compositeOrder)
    (backwardX) (leftInverseX) (backwardY) (leftInverseY)
    (firstForward) (firstMatches) (secondForward) (secondMatches) (compositeForward) (compositeMatches) :
    cachedMapForSemantics (Atlas.Transversal.comp second first) nativeComposite compositeAgrees compositeOrder
      backwardX leftInverseX compositeForward compositeMatches =
      cachedMapForSemantics first nativeFirst firstAgrees firstOrder backwardX leftInverseX
        firstForward firstMatches ≫
      cachedMapForSemantics second nativeSecond secondAgrees secondOrder backwardY leftInverseY
        secondForward secondMatches :=
  Subtype.ext (cachedMapFor_composition first second nativeFirst nativeSecond nativeComposite
    firstOrder secondOrder compositeOrder backwardX leftInverseX backwardY leftInverseY
    firstForward firstMatches secondForward secondMatches compositeForward compositeMatches)

end Datra.Executable.Charter
