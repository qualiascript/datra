import Executable.Atlas.CharterImage
import Executable.Atlas.CharterTransversal

open CategoryTheory

namespace Datra.Executable.Charter

-- ALIGN: CHARTER-MAP-ACTION-FORGET-IMAGE.
theorem cachedMapAction_forget {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (forward : (source : X.Element) → IndexedCachedCellData X source.val.cell →
      IndexedCachedCellData Y (action.object source).val.cell)
    (forwardValue : ∀ source datum, (forward source datum).val.value =
      (action.component source).map datum.val.value)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (image : (cachedAtlas X).DataElement) :
    forgetCachedData (Atlas.Morphism.mapData
      (.primitive (cachedMapAction action forward forwardValue backward leftInverse)) image) =
      Atlas.Morphism.mapData (.primitive action) (forgetCachedData image) := by
  change (⟨action.normalized.object image.1,
    (forward image.1.normalize image.2).val.value⟩ : Y.DataElement) = _
  rw [forwardValue]
  rfl

-- ALIGN: CHARTER-MAP-MORPHISM-FORGET-IMAGE.
theorem cachedMorphism_forget {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (image : (cachedAtlas X).DataElement) :
    forgetCachedData ((cachedMorphism arrow backward leftInverse).mapData image) =
      arrow.underlying.underlying.hom.mapData (forgetCachedData image) :=
  cachedMorphism_mapData arrow backward leftInverse image

-- ALIGN: CHARTER-MAP-RETURNED-FORGET-IMAGE.
theorem cachedMapFor_forget {X Y : Atlas} (arrow : Atlas.Transversal X Y)
    (native : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches)
    (image : (cachedAtlas X).DataElement) :
    forgetCachedData (((cachedMapFor arrow native nativeOrder backward leftInverse
      forward forwardMatches).1.1.materialize).mapData image) =
      arrow.underlying.underlying.hom.mapData (forgetCachedData image) := by
  rw [cachedMapFor_materialize]
  exact cachedMorphism_mapData arrow backward leftInverse image

/-- Canonical-cache uniqueness recovers the whole normalized cached image of
identity, rather than an equality of independently supplied scalar functions. -/
theorem cachedMorphism_identity_data (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (image : (cachedAtlas X).DataElement) :
    (cachedMorphism (.identity : Atlas.Transversal X X) backward leftInverse).mapData image =
      Atlas.normalizeTransversalImage (cachedAtlas X) image := by
  apply forgetCachedData_injective X
  rw [cachedMorphism_forget, forgetCachedData_normalized]
  rfl

-- ALIGN: CHARTER-MAP-RETURNED-IDENTITY-DATA.
theorem cachedMapFor_identity_data (X : Atlas)
    (native : Atlas.OwnedTransposalSyntax.Syntax X X)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches)
    (image : (cachedAtlas X).DataElement) :
    ((cachedMapFor (.identity : Atlas.Transversal X X) native nativeOrder backward leftInverse
      forward forwardMatches).1.1.materialize).mapData image =
        Atlas.normalizeTransversalImage (cachedAtlas X) image := by
  rw [cachedMapFor_materialize]
  exact cachedMorphism_identity_data X backward leftInverse image

/-- Composition of the actual returned maps agrees on complete dependent data,
including normalized occurrences and the canonical caches. -/
-- ALIGN: CHARTER-MAP-RETURNED-COMPOSITION-DATA.
theorem cachedMapFor_composition_data {X Y Z : Atlas}
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (nativeFirst : Atlas.OwnedTransposalSyntax.Syntax X Y)
    (nativeSecond : Atlas.OwnedTransposalSyntax.Syntax Y Z)
    (nativeComposite : Atlas.OwnedTransposalSyntax.Syntax X Z)
    (firstOrder) (secondOrder) (compositeOrder)
    (backwardX) (leftInverseX) (backwardY) (leftInverseY)
    (firstForward) (firstMatches) (secondForward) (secondMatches) (compositeForward) (compositeMatches)
    (image : (cachedAtlas X).DataElement) :
    ((cachedMapFor (Atlas.Transversal.comp second first) nativeComposite compositeOrder
      backwardX leftInverseX compositeForward compositeMatches).1.1.materialize).mapData image =
      ((cachedMapFor second nativeSecond secondOrder backwardY leftInverseY
        secondForward secondMatches).1.1.materialize).mapData
        (((cachedMapFor first nativeFirst firstOrder backwardX leftInverseX
          firstForward firstMatches).1.1.materialize).mapData image) := by
  let firstHom := (cachedMapFor first nativeFirst firstOrder backwardX leftInverseX
    firstForward firstMatches).1.1
  let secondHom := (cachedMapFor second nativeSecond secondOrder backwardY leftInverseY
    secondForward secondMatches).1.1
  let compositeHom := (cachedMapFor (Atlas.Transversal.comp second first) nativeComposite compositeOrder
    backwardX leftInverseX compositeForward compositeMatches).1.1
  apply Atlas.mapData_finite_congr compositeHom.materialize
    (.composite secondHom.materialize firstHom.materialize)
  change _ = _ ≫ _
  rw [← Atlas.Hom.finiteSemantics_materialize, ← Atlas.Hom.finiteSemantics_materialize,
    ← Atlas.Hom.finiteSemantics_materialize]
  exact cachedMapFor_composition first second nativeFirst nativeSecond nativeComposite
    firstOrder secondOrder compositeOrder backwardX leftInverseX backwardY leftInverseY
    firstForward firstMatches secondForward secondMatches compositeForward compositeMatches

/-- The witnessed public map retains the complete identity output after opening
its actual owner. The result includes the normalized occurrence and cache. -/
-- ALIGN: CHARTER-FUNCTOR-WITNESSED-IDENTITY-DATA.
theorem cachedMapForWitness_identity_data (witness : AtlasWitness)
    (native : Atlas.OwnedTransposalSyntax.Syntax witness.owner witness.owner)
    (nativeOrder) (backward) (leftInverse) (forward) (forwardMatches)
    (image : (cachedAtlas witness.owner).DataElement) :
    ((cachedMapForWitness witness witness (.identity : Atlas.Transversal witness.owner witness.owner)
      native nativeOrder backward leftInverse forward forwardMatches).1.1.materialize).mapData image =
        Atlas.normalizeTransversalImage (cachedAtlas witness.owner) image := by
  rw [cachedMapForWitness_retains]
  exact cachedMapFor_identity_data witness.owner native nativeOrder backward leftInverse
    forward forwardMatches image

/-- Witness elimination preserves the composition law of the actual returned
maps, with the same complete intermediate owner and dependent image. -/
-- ALIGN: CHARTER-FUNCTOR-WITNESSED-COMPOSITION-DATA.
theorem cachedMapForWitness_composition_data
    (sourceWitness middleWitness targetWitness : AtlasWitness)
    (first : Atlas.Transversal sourceWitness.owner middleWitness.owner)
    (second : Atlas.Transversal middleWitness.owner targetWitness.owner)
    (nativeFirst : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner middleWitness.owner)
    (nativeSecond : Atlas.OwnedTransposalSyntax.Syntax middleWitness.owner targetWitness.owner)
    (nativeComposite : Atlas.OwnedTransposalSyntax.Syntax sourceWitness.owner targetWitness.owner)
    (firstOrder) (secondOrder) (compositeOrder)
    (backwardX) (leftInverseX) (backwardY) (leftInverseY)
    (firstForward) (firstMatches) (secondForward) (secondMatches) (compositeForward) (compositeMatches)
    (image : (cachedAtlas sourceWitness.owner).DataElement) :
    ((cachedMapForWitness sourceWitness targetWitness (Atlas.Transversal.comp second first)
      nativeComposite compositeOrder backwardX leftInverseX compositeForward compositeMatches).1.1.materialize).mapData image =
      ((cachedMapForWitness middleWitness targetWitness second nativeSecond secondOrder
        backwardY leftInverseY secondForward secondMatches).1.1.materialize).mapData
        (((cachedMapForWitness sourceWitness middleWitness first nativeFirst firstOrder
          backwardX leftInverseX firstForward firstMatches).1.1.materialize).mapData image) := by
  rw [cachedMapForWitness_retains, cachedMapForWitness_retains, cachedMapForWitness_retains]
  exact cachedMapFor_composition_data first second nativeFirst nativeSecond nativeComposite
    firstOrder secondOrder compositeOrder backwardX leftInverseX backwardY leftInverseY
    firstForward firstMatches secondForward secondMatches compositeForward compositeMatches image

end Datra.Executable.Charter
