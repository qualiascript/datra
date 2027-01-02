import Executable.Atlas.CharterAdjunction
import Executable.Atlas.IncludedPagination
import Executable.Atlas.MapProjection

namespace Datra.Executable.Charter.NativeMap
open Atlas CategoryTheory

variable {X M Y : Atlas}

/-- Transport the original owning callback, including its choice of failure. -/
def chartedPreimage (native : OwnedTransposalSyntax.Syntax X Y)
    (target : OwnedTransposalElement (cachedAtlas Y)) :
    Option (OwnedTransposalElement (cachedAtlas X)) :=
  (OwnedTransposalSyntax.preimageOwned native
      (OwnedTransposalElement.relabel (X := cachedAtlas Y) (Y := Y) rfl target)).map
    (OwnedTransposalElement.relabel (X := X) (Y := cachedAtlas X) rfl)

-- ALIGN: CHARTER-MAP-OWNED-PREIMAGE.
theorem chartedPreimage_raw (native : OwnedTransposalSyntax.Syntax X Y)
    (target : OwnedTransposalElement (cachedAtlas Y)) :
    (chartedPreimage native target).map OwnedTransposalElement.raw =
      cachedObjectPreimage native target.raw := by
  unfold chartedPreimage cachedObjectPreimage
  rw [← OwnedTransposalElement.relabel_raw, ← OwnedTransposalSyntax.preimageOwned_raw]
  simp only [Option.map_map, Function.comp_def, OwnedTransposalElement.relabel_raw]

/-- The native path represents the whole stored transposal, including its
chosen inverse. Its order certificate also covers trace-valid raw inputs. -/
structure Represents (arrow : Transversal X Y) (tree : NativeTransposal.Syntax X Y) : Prop where
  stored : NativeTransposal.toTransposal tree = arrow.underlying.underlying
  ordered : NativeTransposal.Ordered tree

private theorem transposal_ext {f g : Transposal X Y} (sameHom : f.hom = g.hom)
    (sameInsertion : f.objectInsertion = g.objectInsertion) : f = g := by
  cases f
  cases g
  simp_all

theorem Represents.primitive (tree : NativeTransposal.Syntax X Y)
    (ordered : NativeTransposal.Ordered tree) (coverage) :
    Represents (atlasTransversal (NativeTransposal.toOrdered tree ordered) coverage) tree :=
  ⟨rfl, ordered⟩

theorem Represents.identity (X : Atlas) :
    Represents (.identity : Transversal X X) .identity :=
  ⟨transposal_ext rfl (NativeTransposal.identity_interpretation X).1, fun _ _ _ _ lt => lt⟩

/-- Normalizing a transversal can reassociate its path or eliminate identities.
Both the materialized Hom and the complete native insertion survive. -/
theorem Represents.comp {f : Transversal X M} {g : Transversal M Y}
    {first : NativeTransposal.Syntax X M} {second : NativeTransposal.Syntax M Y}
    (right : Represents g second) (left : Represents f first) :
    Represents (Transversal.comp g f) (.composite second first) := by
  refine ⟨transposal_ext ?_ ?_, ?_⟩
  · rw [Transversal.comp_hom, ← right.stored, ← left.stored]
    exact RawObject.hom_compose (NativeTransposal.included second) (NativeTransposal.included first)
  · rw [Transversal.comp_insertion, ← right.stored, ← left.stored]
    exact (NativeTransposal.composition_interpretation second first).1
  · intro x y hx hy lt
    exact right.ordered _ _ (OwnedTransposalSyntax.map_valid (NativeTransposal.actions first) x hx)
      (OwnedTransposalSyntax.map_valid (NativeTransposal.actions first) y hy) (left.ordered x y hx hy lt)

/-- Keep an ordered primitive's raw extension and both supplied lookups
together when interpreting it as a native path. -/
def orderedTree (action : OrderedMorphismAction X Y) : NativeTransposal.Syntax X Y :=
  .primitive (NativeTransposal.fromAction
    ⟨action.morphism, action.object, action.preservesTrace, action.objectMatches⟩
    action.backward action.backwardValid action.owningForward action.owningBackward
    action.forwardRetains action.backwardRetains action.leftInverse)

theorem Represents.unit (value : AtlasMap X) :
    Represents (cachedUnit value) (orderedTree (cachedUnitOrderedAction value)) := by
  refine ⟨?_, (cachedUnitOrderedAction value).preservesOrder⟩
  cases X
  rfl

variable (arrow : Transversal X Y) (tree : NativeTransposal.Syntax X Y)
  (path : Represents arrow tree)
  (backward : (source : X.Element) → X.cellData source.val.cell →
    Option (IndexedCachedCellData X source.val.cell))
  (leftInverse : ∀ source datum, backward source datum.val.value = some datum)

theorem Represents.counit :
    Represents (cachedCounit X backward leftInverse)
      (orderedTree (cachedCounitOrderedAction X backward leftInverse)) := by
  refine ⟨?_, (cachedCounitOrderedAction X backward leftInverse).preservesOrder⟩
  cases X
  rfl

include path in
/-- The retained transposal supplies the agreement required by the chart
constructor. No identification of two arbitrarily chosen inverses is used. -/
theorem native_agrees (source : X.TransposalElement) :
    OwnedTransposalSyntax.mapObject (NativeTransposal.actions tree) (TransposalElementData.ofElement source) =
      TransposalElementData.ofElement (arrow.underlying.underlying.mapObject source) := by
  rw [← path.stored, Transposal.mapObject, Transposal.object_eq]
  exact NativeTransposal.owning_agrees tree source

/-- Charting reuses the materialized native object function, including its
values on inputs without an owning certificate. Only the data changes. -/
def hom : RawObject.Arrow (cachedAtlas X) (cachedAtlas Y) :=
  let op := (NativeTransposal.included tree).materialize
  let native := arrow.underlying.underlying.hom.materialize
  .primitive (.primitive {
    operation := cachedMorphismAction native.action arrow native.action_image backward leftInverse
    object := RawObject.object (X := X) (Y := Y) op
    trace := RawObject.trace (X := X) (Y := Y) op
    agrees := by
      intro x
      have same : RawObject.hom (NativeTransposal.included tree) = arrow.underlying.underlying.hom :=
        congrArg Transposal.hom path.stored
      change RawObject.object (NativeTransposal.included tree).materialize x.val =
        (normalizedObject native.action.object x).val
      rw [RawObject.object_owning, RawObject.erase_materialize, same, Morphism.action_object]
  })

theorem hom_retains :
    RawObject.hom (hom arrow tree path backward leftInverse) = cachedHom arrow backward leftInverse :=
  rfl

/-- The chart primitive normalizes both ends. These normalizations preserve
the original materialized action even on padding and malformed traces. -/
theorem raw_object (source : PageElement X.pages) :
    RawObject.object (hom arrow tree path backward leftInverse).materialize source =
      RawObject.object (NativeTransposal.included tree).materialize source := by
  let op := (NativeTransposal.included tree).materialize
  exact (RawObject.normalized op (normalizeElement X source)).2.trans (RawObject.normalized op source).1

/-- The public object evaluator agrees with relabelling the native action
on the exact trace-valid normalized domain. -/
theorem forward_matches (source : TransposalElementData (cachedAtlas X))
    (valid : TransposalElementData.valid (cachedAtlas X) source) :
    (RawObject.objects (hom arrow tree path backward leftInverse)).map source =
      TransposalElementData.relabel (X := Y) (Y := cachedAtlas Y) rfl
        (OwnedTransposalSyntax.mapObject (NativeTransposal.actions tree)
          (TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source)) := by
  let original := TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl source
  have relabelled := TransposalElementData.relabel_valid (X := cachedAtlas X) (Y := X) rfl source valid
  have mapped := OwnedTransposalSyntax.map_valid (NativeTransposal.actions tree) original relabelled.1
  apply TransposalElementData.source_injective
  rw [(RawObject.map_source _ _).1, raw_object,
    (TransposalElementData.relabel_valid (X := Y) (Y := cachedAtlas Y) rfl _ mapped).2]
  change _ = (OwnedTransposalSyntax.mapObject (NativeTransposal.actions tree) original).source
  rw [NativeTransposal.map_agrees tree original relabelled.1, (RawObject.map_source _ _).1]
  exact congrArg (RawObject.object (NativeTransposal.included tree).materialize) relabelled.2.symm

/-- Supply the retained path and its order certificate to the actual
witnessed constructor. The raw object function is computed by the Hom. -/
def map :=
  cachedFunctorHom (atlasWitness X) (atlasWitness Y) arrow (NativeTransposal.actions tree)
    (native_agrees arrow tree path) path.ordered backward leftInverse
    (RawObject.objects (hom arrow tree path backward leftInverse)).map
    (forward_matches arrow tree path backward leftInverse)

/-- The charted result itself has a native presentation. It can therefore
be used as an input to charting or composition without extra hypotheses. -/
def mappedTree : NativeTransposal.Syntax (cachedAtlas X) (cachedAtlas Y) :=
  let raw := hom arrow tree path backward leftInverse
  let built := cachedMapFor arrow (NativeTransposal.actions tree) path.ordered backward leftInverse
    (RawObject.objects raw).map (forward_matches arrow tree path backward leftInverse)
  .primitive ⟨raw, built.1.2.val, fun _ _ => rfl⟩

theorem map_represents :
    Represents (map arrow tree path backward leftInverse).transversal
      (mappedTree arrow tree path backward leftInverse) :=
  ⟨rfl, cachedObjectAction_order (NativeTransposal.actions tree) path.ordered _
    (forward_matches arrow tree path backward leftInverse)⟩

/-- The original primitive arrow laws suffice on the entire padded spine.
No owning or scalar-validity hypothesis is needed at either endpoint. -/
theorem preserves_arrows (law : RawObject.PreservesArrows (NativeTransposal.included tree).materialize) :
    RawObject.PreservesArrows (hom arrow tree path backward leftInverse).materialize := by
  intro x y edge
  let op := (hom arrow tree path backward leftInverse).materialize
  have mapped : (RawObject.object op x).Arrow (RawObject.object op y) := by
    unfold op
    rw [raw_object, raw_object]
    exact RawObject.mapArrow _ law edge
  exact ⟨mapped.precedes, mapped.transported⟩

theorem spine (law : RawObject.PreservesArrows (NativeTransposal.included tree).materialize) :
    RawObject.spine (NativeTransposal.included (mappedTree arrow tree path backward leftInverse)).materialize
        (preserves_arrows arrow tree path backward leftInverse law) =
      RawObject.spine (NativeTransposal.included tree).materialize law :=
  CategoryTheory.Functor.ext (raw_object arrow tree path backward leftInverse)

/-- The same map supplies the raw callback, the witness for the full image
and the chosen partial inverse on every owning target. -/
theorem observations :
    let raw := hom arrow tree path backward leftInverse
    let native := NativeTransposal.actions (mappedTree arrow tree path backward leftInverse)
    let result := map arrow tree path backward leftInverse
    result.transversal.underlying.underlying.hom = RawObject.hom raw ∧
      OwnedTransposalSyntax.preimage native = cachedObjectPreimage (NativeTransposal.actions tree) ∧
      (∀ input, (result.mapCovered input).val.witness =
        (cachedImageCoverage Y ((RawObject.hom raw).mapData input.data)).val) ∧
      (∀ target, (result.objectInsertion.preimage target).map TransposalElementData.ofElement =
        cachedObjectPreimage (NativeTransposal.actions tree) (TransposalElementData.ofElement target)) := by
  have lookup := (cachedMapFor_operations arrow (NativeTransposal.actions tree) path.ordered backward
    leftInverse _ (forward_matches arrow tree path backward leftInverse)).2.2
  exact ⟨rfl, lookup, fun _ => rfl, fun target =>
    (NativeTransposal.preimage_retains (mappedTree arrow tree path backward leftInverse) target).trans
      (congrFun lookup (TransposalElementData.ofElement target))⟩

/-- Materializing the native chart retains the original component lookup,
including off-image successes, before decorating the recovered value. -/
theorem map_component_preimage (source : X.Element) :
    let result := map arrow tree path backward leftInverse
    let image := result.transversal.underlying.underlying.hom.materialize.image source
    let original := arrow.underlying.underlying.hom.materialize.image source
    (⟨image.1, image.2.preimage⟩ :
      (target : Y.Element) ×
        (IndexedCachedCellData Y target.val.cell → Option (IndexedCachedCellData X source.val.cell))) =
      ⟨original.1, fun datum => (original.2.preimage datum.val.value).bind (backward source.normalize)⟩ :=
  cachedFunctorHom_preimage (atlasWitness X) (atlasWitness Y) arrow (NativeTransposal.actions tree)
    (native_agrees arrow tree path) path.ordered backward leftInverse
    _ (forward_matches arrow tree path backward leftInverse) source

theorem mappedTree_ownedPreimage (target : OwnedTransposalElement (cachedAtlas Y)) :
    OwnedTransposalSyntax.preimageOwned
      (NativeTransposal.actions (mappedTree arrow tree path backward leftInverse)) target =
      chartedPreimage (NativeTransposal.actions tree) target := by
  apply Option.map_injective OwnedTransposalElement.raw_injective
  rw [OwnedTransposalSyntax.preimageOwned_raw, chartedPreimage_raw]
  exact congrFun (observations arrow tree path backward leftInverse).2.1 target.raw

theorem interpretation :
    Datra.Semantics.AtlTravMapInc.map
      (AtlasTransversalMap.toSemantics (cachedAtlasMap X) (cachedAtlasMap Y)
        (map arrow tree path backward leftInverse)) =
      (cachedInterpretationTransversalIso X).hom ≫
        Datra.Semantics.AtlTravMapInc.map (Datra.Semantics.Chr.map arrow.toSemantics) ≫
        (cachedInterpretationTransversalIso Y).inv :=
  cachedMapForWitnessSemantics_interpretation (atlasWitness X) (atlasWitness Y) arrow
    (NativeTransposal.actions tree) (native_agrees arrow tree path) path.ordered backward leftInverse
    _ (forward_matches arrow tree path backward leftInverse)

/-- The chosen source map supplies the lift's data decoder. The retained
path supplies its forward action and order certificate. -/
def lift (value : AtlasMap X) :=
  cachedLiftForWitness (atlasWitness X) (atlasWitness Y) value arrow
    (NativeTransposal.actions tree) path.ordered _
    (forward_matches arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value))

theorem lift_observations (value : AtlasMap X) :
    let result := lift arrow tree path value
    result.1.hom.finiteSemantics = (cachedCartographyHomEquiv value Y arrow.toSemantics).val ∧
      ∀ target, result.2.val.preimage target =
        (cachedObjectPreimage (NativeTransposal.actions tree) target).bind (cachedUnitObjectPreimage X) := by
  have agreement := forward_matches arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value)
  exact ⟨cachedWitnessLift_homEquiv (atlasWitness X) (atlasWitness Y) value arrow
    (NativeTransposal.actions tree) (native_agrees arrow tree path) path.ordered _ agreement,
    cachedLiftFor_preimage value arrow (NativeTransposal.actions tree) path.ordered _ agreement⟩

/-- The whole map produced by composing with the unit has the same
presentation and Hom as the witnessed lift. -/
theorem lift_represents (value : AtlasMap X) :
    let result := cachedLiftMap value arrow (NativeTransposal.actions tree)
      (native_agrees arrow tree path) path.ordered _
      (forward_matches arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value))
    Represents result.transversal (.composite
      (mappedTree arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value))
      (orderedTree (cachedUnitOrderedAction value))) ∧
      result.transversal.underlying.underlying.hom = (lift arrow tree path value).1.hom :=
  ⟨(map_represents arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value)).comp
    (Represents.unit value), rfl⟩

/-- The lift relabels only at the ends of a composite. Even off the owning
domain, the first inverse sees exactly the result of the second. -/
theorem lift_comp_preimage (value : AtlasMap X) (second : Transversal Y M)
    (next : NativeTransposal.Syntax Y M) (right : Represents second next)
    (target : TransposalElementData (cachedAtlas M)) :
    (lift (Transversal.comp second arrow) (.composite next tree) (right.comp path) value).2.val.preimage target =
      (((OwnedTransposalSyntax.preimage (NativeTransposal.actions next)
        (TransposalElementData.relabel (X := cachedAtlas M) (Y := M) rfl target)).bind
          (OwnedTransposalSyntax.preimage (NativeTransposal.actions tree))).map
            (TransposalElementData.relabel (X := X) (Y := cachedAtlas X) rfl)).bind
              (cachedUnitObjectPreimage X) :=
  (lift_observations _ _ (right.comp path) value).2 target

/-- Precomposition uses the stored map and the two selected source maps. -/
theorem naturality_left (value : AtlasMap X) (source : AtlasMap M) (before : AtlasTransversalMap M X)
    (first : NativeTransposal.Syntax M X) (left : Represents before.transversal first) (input : M.DataElement) :
    (lift (Transversal.comp arrow before.transversal) (.composite tree first)
      (path.comp left) source).1.hom.materialize.mapData input =
      (Hom.materialize (AtlasHom.composeAtlasHoms (lift arrow tree path value).1.hom
        before.transversal.underlying.underlying.hom)).mapData input :=
  cachedCartographyAdjunction.naturalityLeft (atlasWitness M) (atlasWitness X) (atlasWitness Y)
    source value before arrow (NativeTransposal.actions tree) (NativeTransposal.actions (.composite tree first))
    path.ordered _ (forward_matches arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value))
    (path.comp left).ordered _
    (forward_matches _ _ (path.comp left) (cachedLiftBackward source) (cachedLiftLeftInverse source)) input

variable (decode : (source : Y.Element) → Y.cellData source.val.cell →
  Option (IndexedCachedCellData Y source.val.cell))
  (inverse : ∀ source datum, decode source datum.val.value = some datum)

/-- Right naturality uses the actual native composite. Its two callbacks
and its order proof are computed from the two input presentations. -/
theorem naturality_right (value : AtlasMap X) (second : Transversal Y M)
    (next : NativeTransposal.Syntax Y M) (right : Represents second next) (input : X.DataElement) :
    (lift (Transversal.comp second arrow) (.composite next tree)
      (right.comp path) value).1.hom.materialize.mapData input =
      (Hom.materialize (AtlasHom.composeAtlasHoms
        (map second next right decode inverse).transversal.underlying.underlying.hom
        (lift arrow tree path value).1.hom)).mapData input :=
  cachedCartographyAdjunction.naturalityRight (atlasWitness X) (atlasWitness Y) (atlasWitness M)
    value arrow second (NativeTransposal.actions tree) (NativeTransposal.actions next)
    (NativeTransposal.actions (.composite next tree)) path.ordered _
    (forward_matches arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value))
    right.ordered _ (forward_matches second next right decode inverse) (right.comp path).ordered _
    (forward_matches _ _ (right.comp path) (cachedLiftBackward value) (cachedLiftLeftInverse value))
    decode inverse input

/-- Lowering the witnessed lift recovers the whole dependent image. -/
theorem lower_lift (value : AtlasMap X) (input : X.DataElement) :
    (Hom.materialize (AtlasHom.composeAtlasHoms
      (cachedCounit Y decode inverse).underlying.underlying.hom
      (lift arrow tree path value).1.hom)).mapData input =
        arrow.underlying.underlying.hom.materialize.mapData input :=
  cachedCartographyAdjunction.leftInverse (atlasWitness X) (atlasWitness Y) value arrow
    (NativeTransposal.actions tree) path.ordered _
    (forward_matches arrow tree path (cachedLiftBackward value) (cachedLiftLeftInverse value))
    decode inverse input

/-- The native presentation for the lower map is obtained by composing
with the actual counit, including its chosen partial inverse. -/
theorem lift_lower (value : AtlasMap X) (charted : AtlasTransversalMap X (cachedAtlas Y))
    (original : NativeTransposal.Syntax X (cachedAtlas Y)) (given : Represents charted.transversal original)
    (input : X.DataElement) :
    (lift (cachedLower decode inverse charted)
      (.composite (orderedTree (cachedCounitOrderedAction Y decode inverse)) original)
      ((Represents.counit decode inverse).comp given) value).1.hom.materialize.mapData input =
        charted.transversal.underlying.underlying.hom.materialize.mapData input := by
  have lower := (Represents.counit decode inverse).comp given
  exact cachedCartographyAdjunction.rightInverse (atlasWitness X) (atlasWitness Y) rfl value
    decode inverse charted _ lower.ordered _
    (forward_matches _ _ lower (cachedLiftBackward value) (cachedLiftLeftInverse value)) input

end Datra.Executable.Charter.NativeMap
