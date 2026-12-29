import Executable.Atlas.CoalitionFunctor
import Executable.Atlas.WitnessProjection
import Executable.DomanialInsertion.Associativity

namespace Datra.Executable.Atlas.NativeCoalitionSyntax
open RawCoalitionData CategoryTheory

variable {X Y Z W : Allocation}

/-- Only a restoring inverse stores a source owner. This distinguishes it
from identity even if all observations on the canonical carrier coincide. -/
def stableInverseSourceOwner : Inverse X Y → Option AtlasOwner
  | .unchanged => none
  | .restoring _ => some (atlasOwner X.2.toAtlas)

theorem stableInverseSourceOwner_comp (second : Inverse Y Z) (first : Inverse X Y) :
    stableInverseSourceOwner (second.comp first) =
      (stableInverseSourceOwner first).orElse (fun _ => stableInverseSourceOwner second) := by
  cases second <;> cases first <;> rfl

theorem stableInverseSourceOwner_arrow (arrow : Syntax X Y) :
    stableInverseSourceOwner (inverse arrow) =
      StableCoalitionSyntax.sourceOwner (interpreted arrow) := by
  induction arrow with
  | identity => rfl
  | primitive => rfl
  | composite second first ihSecond ihFirst =>
    change stableInverseSourceOwner ((inverse second).comp (inverse first)) = _
    rw [stableInverseSourceOwner_comp, ihFirst, ihSecond]
    exact (TransposalPath.composition_owners (fun {X _} _ => atlasOwner X)
      (fun {_ Y} _ => atlasOwner Y) (interpreted second) (interpreted first)).1.symm

/-- Compare the stored package before applying it. Injectivity of the
native record representation recovers the entire certified source. -/
-- ALIGN: ATLAS-STABLE-INVERSE-AGREEMENT.
theorem inverseAgreement (first second : Inverse X Y)
    (owner : stableInverseSourceOwner first = stableInverseSourceOwner second)
    (lookup : first.rawLookup = second.rawLookup) : first = second := by
  cases first <;> cases second <;> try rfl
  · contradiction
  · contradiction
  · congr 1
    funext target
    exact Option.map_injective
      (fun _ _ same => Subtype.ext (ofElement_injective same))
      (congrArg (fun packet => packet.callback target) lookup)

/-- The native category instance and the stable interpretation remove the
same identities and reassociate the same subtree before interpretation. -/
theorem toStable_comp (second : Syntax Y Z) (first : Syntax X Y) :
    toStable (AtlasHom.composeAtlasHoms second first) =
      StableTransversal.comp (toStable second) (toStable first) := by
  induction first with
  | identity => cases second <;> rfl
  | primitive action => cases second <;> rfl
  | composite middle first ih _ =>
    cases second with
    | identity => rfl
    | primitive action =>
      exact congrArg (fun tail => StableTransversal.composite tail (toStable first))
        (ih (.primitive action))
    | composite last step =>
      exact congrArg (fun tail => StableTransversal.composite tail (toStable first))
        (ih (.composite last step))

theorem toStable_comp_interpretation (second : Syntax Y Z) (first : Syntax X Y) :
    (toStable (AtlasHom.composeAtlasHoms second first)).toSemantics =
      (toStable first).toSemantics ≫ (toStable second).toSemantics := by
  rw [toStable_comp, StableTransversal.toSemantics_comp]

/-- The two allocation indices retain both owners. The Haskell insertion
can be called on a raw target even when its scoped domain excludes it.
Keep that callback and prove how its restriction acts on the certified carrier. -/
@[ext] structure ScopedInsertionData (X Y : Allocation) where
  value : DomanialInsertion (Source X) (Source Y)
  raw : RawCoalitionData Y.2 → Option (RawCoalitionData X.2)
  codes : StableCoalitionSyntax.CodeFunctions
  lookup : ∀ target : Source Y, (value.preimage target).map Subtype.val = raw target.val
  forward : ∀ source : Source X, codes.forward source.val.code = some (value.map source).val.code
  inverse : ∀ target : Source Y, codes.inverse target.val.code =
    (value.preimage target).map (fun source => source.val.code)

def stableCoalitionInsertionData (arrow : Syntax X Y) : ScopedInsertionData X Y where
  value := coalizingFunctorHom arrow
  raw := rawPreimage arrow
  codes := StableCoalitionSyntax.codeFunctions (interpreted arrow)
  lookup := hom_preimage arrow
  forward := hom_forward_code arrow
  inverse := hom_inverse_code arrow

/-- Open the witness's target index once. The action still belongs to the
original arrow and its inverse still accepts every raw record. -/
-- ALIGN: DOMINC-STABLE-MAP-FOR.
def stableCoalitionMapFor {actual : Allocation} (index : Y = actual)
    (arrow : Syntax X Y) : ScopedInsertionData X actual :=
  index ▸ stableCoalitionInsertionData arrow

/-- Transport between the explicit carriers and the object projections
keeps the complete owning Atlas. -/
-- ALIGN: DOMINC-INDEXED-ATLAS-OWNER.
theorem indexedAtlasOwner {actual : Allocation} (index : Y = actual) :
    atlasOwner Y.2.toAtlas = atlasOwner actual.2.toAtlas := by
  cases index
  rfl

/-- Opening the target and restoring it gives the same arrow, including
its original inverse on arbitrary raw inputs. -/
-- ALIGN: DOMINC-NATIVE-STABLE-TARGET.
theorem nativeStableTarget {actual : Allocation} (index : Y = actual) (arrow : Syntax X Y) :
    let opened : Syntax X actual := index ▸ arrow
    (index.symm ▸ opened : Syntax X Y) = arrow ∧
      HEq (rawPreimage opened) (rawPreimage arrow) := by
  cases index
  exact ⟨rfl, HEq.rfl⟩

/-- Transport the entire packet before projecting the scoped insertion.
Both code observations and the raw lookup follow the same change of index. -/
-- ALIGN: DOMINC-SCOPED-MAP-FOR.
theorem scopedMapFor_retains {actual : Allocation} (index : Y = actual) (arrow : Syntax X Y) :
    HEq (stableCoalitionMapFor index arrow) (stableCoalitionInsertionData arrow) := by
  cases index
  rfl

/-- The raw callback is available at every target. On a certified target,
it agrees with projecting the result of the scoped inverse. -/
-- ALIGN: DOMINC-SCOPED-RAW-CALLBACK.
theorem scopedRawCallback (arrow : Syntax X Y) :
    (stableCoalitionMapFor rfl arrow).raw = rawPreimage arrow ∧
      ∀ target : Source Y, ((stableCoalitionMapFor rfl arrow).value.preimage target).map
        Subtype.val = rawPreimage arrow target.val :=
  ⟨rfl, (stableCoalitionInsertionData arrow).lookup⟩

/-- The original arrow's code computes the forward code even when the
result is observed at the opened target index. -/
-- ALIGN: DOMINC-FORWARD-CODE-FOR.
theorem forwardCodeFor {actual : Allocation} (index : Y = actual)
    (arrow : Syntax X Y) (source : Source X) :
    (stableCoalitionInsertionData arrow).codes.forward source.val.code =
      some (((stableCoalitionMapFor index arrow).value.map source).val.code) := by
  cases index
  exact (stableCoalitionInsertionData arrow).forward source

/-- The index change preserves the whole lookup function, including failures
and successful off-image lookups. There is no validity premise on the input. -/
-- ALIGN: DOMINC-WITNESS-INVERSE-OBSERVATION.
theorem witnessInverseObservation {actual : Allocation} (witness : AtlasWitness)
    (same : atlasOwner actual.2.toAtlas = atlasWitnessOwner witness)
    (stored requested : Y = actual)
    (arrow : Syntax X Y) :
    HEq (projectAtlasWitnessWithIndex witness
      (fun _ _ _ => (stableCoalitionMapFor stored arrow).raw)) (inverse arrow).rawLookup.callback := by
  rw [projectAtlasWitnessWithEqualityAt witness stored requested
    (fun index _ _ => (stableCoalitionMapFor index arrow).raw) actual.2.toAtlas same]
  cases requested
  rfl

namespace ScopedInsertionData

/-- Identity leaves even a raw record with incorrect caches untouched. -/
def identity (X : Allocation) : ScopedInsertionData X X where
  value := DomanialInsertion.identity _
  raw := some
  codes := ⟨some, some⟩
  lookup _ := rfl
  forward _ := rfl
  inverse _ := rfl

/-- A source recovered through the raw inverse is the entire source record,
including its original occurrence, dependent datum and both caches. -/
theorem leftInverse (packet : ScopedInsertionData X Y) (source : Source X) :
    packet.raw (packet.value.map source).val = some source.val := by
  rw [← packet.lookup, packet.value.leftInverse]
  rfl

/-- The unit supplies a certified source. Only forward results must be
canonical. The unrestricted inverse runs the stored lookup first. -/
-- ALIGN: DOMINC-COMPOSE-UNIT-ON.
def composeUnitOn {A : Type} (packet : ScopedInsertionData X Y)
    (unit : DomanialInsertion A (RawCoalitionData X.2)) (valid : unit.HasRange Valid) :
    DomanialInsertion A (RawCoalitionData Y.2) where
  map x := (packet.value.map ⟨unit.map x, valid x⟩).val
  preimage raw := (packet.raw raw).bind unit.preimage
  leftInverse x := by
    rw [packet.leftInverse]
    exact unit.leftInverse x

theorem composeUnitOn_scoped {A : Type} (packet : ScopedInsertionData X Y)
    (unit : DomanialInsertion A (RawCoalitionData X.2)) (valid : unit.HasRange Valid) :
    (packet.composeUnitOn unit valid).restrictRange Valid
        (fun x => (packet.value.map ⟨unit.map x, valid x⟩).property) =
      (unit.restrictRange Valid valid).comp packet.value := by
  apply DomanialInsertion.ext
  · rfl
  · funext raw
    change (packet.raw raw.val).bind unit.preimage =
      (packet.value.preimage raw).bind (unit.restrictRange Valid valid).preimage
    rw [← packet.lookup]
    cases packet.value.preimage raw <;> rfl

/-- Match the intermediate allocation before invoking either observation.
The inverse uses the second packet first, including on noncanonical input. -/
def comp (first : ScopedInsertionData X Y) (second : ScopedInsertionData Y Z) :
    ScopedInsertionData X Z where
  value := first.value.comp second.value
  raw target := (second.raw target).bind first.raw
  codes :=
    { forward := fun n => (first.codes.forward n).bind second.codes.forward
      inverse := fun n => (second.codes.inverse n).bind first.codes.inverse }
  lookup target := by
    rw [← second.lookup]
    change ((second.value.preimage target).bind first.value.preimage).map Subtype.val = _
    cases second.value.preimage target with
    | none => rfl
    | some middle => exact first.lookup middle
  forward source := by
    change (first.codes.forward source.val.code).bind second.codes.forward = _
    rw [first.forward source]
    exact second.forward (first.value.map source)
  inverse target := by
    change (second.codes.inverse target.val.code).bind first.codes.inverse =
      ((second.value.preimage target).bind first.value.preimage).map (fun source => source.val.code)
    rw [second.inverse target]
    cases second.value.preimage target with
    | none => rfl
    | some middle => exact first.inverse middle

@[simp] theorem identity_comp (packet : ScopedInsertionData X Y) :
    (identity X).comp packet = packet := by
  apply ScopedInsertionData.ext
  · exact DomanialInsertion.identity_comp _
  · funext target
    change (packet.raw target).bind some = _
    cases packet.raw target <;> rfl
  · cases packet with
    | mk _ _ codes _ _ _ =>
      cases codes
      simp [identity, comp]

@[simp] theorem comp_identity (packet : ScopedInsertionData X Y) :
    packet.comp (identity Y) = packet := by
  apply ScopedInsertionData.ext
  · exact DomanialInsertion.comp_identity _
  · rfl
  · cases packet with
    | mk _ _ codes _ _ _ =>
      cases codes
      simp [identity, comp]

theorem comp_assoc (first : ScopedInsertionData X Y) (second : ScopedInsertionData Y Z)
    (third : ScopedInsertionData Z W) :
    (first.comp second).comp third = first.comp (second.comp third) := by
  apply ScopedInsertionData.ext
  · exact DomanialInsertion.comp_assoc _ _ _
  · exact (DomanialInsertion.associatedPartialInverse first.raw second.raw third.raw).symm
  · simp only [comp, Option.bind_assoc]

/-- Owner equality here compares the stored presentation. Equality after
restricting to accepted data would lose the actions on raw inputs. -/
def reown {S T : Type} {source requestedSource : AtlasAllocation S}
    {target requestedTarget : AtlasAllocation T}
    (packet : ScopedInsertionData ⟨S, source⟩ ⟨T, target⟩)
    (hs : source.atlasDescription = requestedSource.atlasDescription)
    (ht : target.atlasDescription = requestedTarget.atlasDescription) :
    ScopedInsertionData ⟨S, requestedSource⟩ ⟨T, requestedTarget⟩ :=
  have sourceEq : source = requestedSource := congrArg AtlasAllocation.mk hs
  have targetEq : target = requestedTarget := congrArg AtlasAllocation.mk ht
  sourceEq ▸ targetEq ▸ packet

theorem reown_retains {S T : Type} {source requestedSource : AtlasAllocation S}
    {target requestedTarget : AtlasAllocation T}
    (packet : ScopedInsertionData ⟨S, source⟩ ⟨T, target⟩)
    (hs : source.atlasDescription = requestedSource.atlasDescription)
    (ht : target.atlasDescription = requestedTarget.atlasDescription) :
    HEq (packet.reown hs ht) packet := by
  have sourceEq : source = requestedSource := congrArg AtlasAllocation.mk hs
  have targetEq : target = requestedTarget := congrArg AtlasAllocation.mk ht
  subst requestedSource requestedTarget
  rfl

end ScopedInsertionData

theorem stableCoalitionInsertionData_identity (X : Allocation) :
    stableCoalitionInsertionData (.identity : Syntax X X) = ScopedInsertionData.identity X := by
  apply ScopedInsertionData.ext
  · exact hom_identity X
  · rfl
  · rfl

/-- Specializing to the requested carrier preserves the actual stored map
and the original inverse at every raw target. -/
theorem stableCoalitionInsertionData_primitive (action : Action X Y) :
    let packet := stableCoalitionInsertionData (.primitive action)
    (∀ source, (packet.value.map source).val = (rawInsertion action).map source) ∧
    (∀ target, packet.raw target = ((rawInsertion action).preimage target).map Subtype.val) := by
  constructor
  · intro source
    change ((coalizingFunctorHom (.primitive action)).map source).val = _
    rw [hom_map, rawInsertion_map]
    rfl
  · exact fun target => (rawInsertion_preimage action target).symm

/-- The recursive branch of withStableScopedPackage joins the two stored
insertions without first rewriting the arrow into normal form. -/
theorem stableCoalitionInsertionData_composite (second : Syntax Y Z) (first : Syntax X Y) :
    stableCoalitionInsertionData (.composite second first) =
      (stableCoalitionInsertionData first).comp (stableCoalitionInsertionData second) := by
  apply ScopedInsertionData.ext
  · exact DomanialInsertion.reindex_comp _ _ _ _ _
  · exact funext (rawPreimage_composite second first)
  · rfl

/-- The complete inverse of a normalized composite runs the second lookup
first, including when the supplied record has stale caches. -/
-- ALIGN: DOMINC-COMPOSITE-RAW-CALLBACK.
theorem compositeRawCallback (second : Syntax Y Z) (first : Syntax X Y) :
    rawPreimage (AtlasHom.composeAtlasHoms second first) =
      DomanialInsertion.composePartialInverses (rawPreimage first) (rawPreimage second) :=
  funext (rawPreimage_comp second first)

/-- Compare the entire result of normalized composition, independently of
whether a code decodes or the supplied target lies in the forward image. -/
-- ALIGN: DOMINC-SCOPED-COMPOSITION-AT.
theorem stableCoalitionInsertionData_comp (second : Syntax Y Z) (first : Syntax X Y) :
    stableCoalitionInsertionData (AtlasHom.composeAtlasHoms second first) =
      (stableCoalitionInsertionData first).comp (stableCoalitionInsertionData second) := by
  apply ScopedInsertionData.ext
  · exact hom_comp second first
  · exact compositeRawCallback second first
  · simp only [stableCoalitionInsertionData, ScopedInsertionData.comp,
      StableCoalitionSyntax.codeFunctions, interpreted_comp,
      StableCoalitionSyntax.forwardCodes_comp, StableCoalitionSyntax.inverseCodes_comp]

theorem stableCoalitionInsertionData_normalized (second : Syntax Y Z) (first : Syntax X Y) :
    stableCoalitionInsertionData (AtlasHom.composeAtlasHoms second first) =
      stableCoalitionInsertionData (.composite second first) :=
  (stableCoalitionInsertionData_comp second first).trans
    (stableCoalitionInsertionData_composite second first).symm

theorem stableCoalitionInsertionData_assoc (third : Syntax Z W) (second : Syntax Y Z)
    (first : Syntax X Y) :
    stableCoalitionInsertionData (AtlasHom.composeAtlasHoms third
      (AtlasHom.composeAtlasHoms second first)) =
    stableCoalitionInsertionData (AtlasHom.composeAtlasHoms
      (AtlasHom.composeAtlasHoms third second) first) := by
  simp only [stableCoalitionInsertionData_comp, ScopedInsertionData.comp_assoc]

end Datra.Executable.Atlas.NativeCoalitionSyntax
