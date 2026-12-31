import Executable.Atlas.DomanialInclusionNative
import Executable.Atlas.StableInsertion
import Executable.Atlas.RankedDominionCoalition
import Executable.Atlas.ChainedDominionCoalition

namespace Datra.Executable.DomanialInclusion.Native
open CategoryTheory
open Atlas.RawCoalitionData

variable {A B Owner : Type}

/-- The object action packages the complete one-page Atlas of this owner. -/
-- ALIGN: DOMINC-FUNCTOR-OBJECT-OWNER.
theorem domanialInclusionFunctorObject_owner (owner : DominionAtlas A) :
    atlasWitnessOwner (atlasWitness owner.atlas) = atlasOwner owner.allocation.toAtlas :=
  atlasWitness_owner owner.atlas

theorem ownedCoalitionElement_produced (owner : DominionAtlas A) (value : A) :
    Produced owner.allocation (ownedCoalitionElement owner value) :=
  .factory _ rfl rfl rfl _ _ _

theorem ranked_produced (owner : RankedDominionAtlas.RetainedAtlas Owner A) (value : A) :
    Produced (RankedDominionAtlas.rankedDominionAtlas owner) (ofElement _
      (RankedDominionAtlas.rankedDominionCoalitionElement owner value).val) :=
  producedAtOrigin _ _ _

theorem chained_produced (owner : ChainedDominionAtlas.RetainedAtlas Owner A) (value : A) :
    Produced (ChainedDominionAtlas.chainedDominionAtlas owner) (ofElement _
      (ChainedDominionAtlas.chainedDominionCoalitionElement owner value).val) :=
  producedAtOrigin _ _ _

/-- The public insertion's forward function has the abstract Haskell carrier
as its codomain. Its original inverse remains defined on the raw record. -/
structure PublicInsertion (A : Type) (target : AtlasAllocation Owner) (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas) where
  insertion : DomanialInsertion A (Atlas.RawCoalitionData target)
  produced : insertion.HasRange (Produced target)
  backward : ∀ occurrence : PageElement target.atlasDescription.pagination.pages,
    target.atlasDescription.cellData occurrence.cell → Option A
  leftInverse : ∀ (occurrence : target.toAtlas.Element)
    (same : occurrence = FolioData.ValidElement.originElement target.toAtlas.pages) value,
    backward occurrence.val
      (witnessDatum witness sameOwner (insertion.map value)
        (produced value).sourceInvariant.carrier occurrence
        (((insertion.map value).toElement (produced value).sourceInvariant.carrier).source.toOrigin ≫
          eqToHom same.symm)) = some value

variable {target : AtlasAllocation Owner} {witness : AtlasWitness}
  {sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas}

namespace PublicInsertion

def sources (input : PublicInsertion A target witness sameOwner) :
    input.insertion.HasRange SourceInvariant := producedRange _ input.produced

/-- Given only the private source invariant, the public witness predicate
characterizes the forward range exactly. The insertion is unchanged. -/
theorem produced_iff_checked (insertion : DomanialInsertion A (Atlas.RawCoalitionData target))
    (owns : insertion.HasRange SourceInvariant) :
    insertion.HasRange (Produced target) ↔
      ∀ value, witnessValid witness sameOwner (insertion.map value) (owns value).carrier = true := by
  unfold DomanialInsertion.HasRange
  apply forall_congr'
  intro value
  rw [produced_iff_valid, witnessValidAt, valid_iff_cache _ (owns value)]

/-- Opening the actual witness checks the same caches as the producing
allocation. This is a consequence of the forward range, with no constraint
on the inverse domain. -/
theorem checked (input : PublicInsertion A target witness sameOwner) (value : A) :
    witnessValid witness sameOwner (input.insertion.map value)
      (input.sources value).carrier = true :=
  (produced_iff_checked (sameOwner := sameOwner) input.insertion input.sources).mp input.produced value

def range (input : PublicInsertion A target witness sameOwner) :
    input.insertion.HasRange Valid :=
  witnessRange witness sameOwner input.insertion input.sources input.checked

def nativeArrow (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner) :
    Atlas.NativeCoalitionSyntax.Syntax ⟨Unit, owner.allocation⟩ ⟨Owner, target⟩ :=
  syntaxAtWitness owner target witness sameOwner input.insertion input.sources input.checked
    input.backward input.leftInverse

def arrow (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner) :
    Atlas.StableTransversal owner.atlas target.toAtlas :=
  Atlas.NativeCoalitionSyntax.toStable (nativeArrow owner input)

theorem raw_preimage (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)
    (raw : Atlas.RawCoalitionData target) :
    Atlas.NativeCoalitionSyntax.rawPreimage (nativeArrow owner input) raw =
      (input.insertion.preimage raw).map (ownedCoalitionElement owner) :=
  syntaxAtWitness_raw_preimage owner target witness sameOwner input.insertion input.sources
    input.checked input.backward input.leftInverse raw

theorem image (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)
    (value : A) :
    ofElement target (Atlas.mapCoalitionElement (arrow owner input).underlying
      (dominionCoalitionElement owner value)).val = input.insertion.map value :=
  atWitness_image owner target witness sameOwner input.insertion input.sources input.checked
    input.backward input.leftInverse value

theorem component (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)
    (source : owner.atlas.Element) :
    dominionComponentMap owner (arrow owner input).underlying source =
      originalComponentInverse owner input.backward
        (dominionComponentMap owner (arrow owner input).underlying source) :=
  atWitness_component owner target witness sameOwner input.insertion input.sources input.checked
    input.backward input.leftInverse source

theorem semantics (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)
    (D : Dominion A) :
    (arrow owner input).toSemantics.val.val =
      (sourceInterpretation owner D).toSemantics ≫ interpretationHom D ≫
        (Datra.Semantics.coaToDomInc (coalitionInsertionToSemantics D target.toAtlas
          (valueInsertion target input.insertion input.range))).val.val :=
  atWitness_semantics owner target witness sameOwner input.insertion input.sources input.checked
    input.backward input.leftInverse D

end PublicInsertion

/-- The Dominion unit's inverse reads the constant datum even when the raw
occurrence or caches fail canonicality. -/
def rawValue (owner : DominionAtlas A) (raw : Atlas.RawCoalitionData owner.allocation) : A :=
  (cast (congrFun owner.carrier raw.source.cell) raw.datum).value

theorem rawValue_ofElement (owner : DominionAtlas A) (element : owner.atlas.CoalitionElement) :
    rawValue owner (ofElement owner.allocation element) = coalitionValue owner element := rfl

/-- The constant family can be reconstructed at the very occurrence
selected by the view, even before its caches have been checked. -/
theorem raw_view_reconstruct (owner : DominionAtlas A) (raw : Atlas.RawCoalitionData owner.allocation) :
    (⟨raw.source, cast (congrFun owner.carrier raw.source.cell).symm
      (CellData.mk (rawValue owner raw))⟩ :
        (source : PageElement owner.allocation.atlasDescription.pagination.pages) ×
          owner.allocation.atlasDescription.cellData source.cell) = raw.view := by
  simp [rawValue, view]
  change cast (congrFun owner.carrier raw.source.cell).symm
    (cast (congrFun owner.carrier raw.source.cell) raw.datum) = raw.datum
  rw [cast_cast, cast_eq]

-- ALIGN: DOMINC-NATIVE-UNIT.
def unit (owner : DominionAtlas A) : DomanialInsertion A (Atlas.RawCoalitionData owner.allocation) where
  map := ownedCoalitionElement owner
  preimage raw := some (rawValue owner raw)
  leftInverse value := by
    rw [ownedCoalitionElement_interpretation, rawValue_ofElement, dominionCoalitionElement_value]

theorem unit_valid (owner : DominionAtlas A) : (unit owner).HasRange Valid :=
  ownedCoalitionElement_valid owner

/-- Only the counit's source is restricted. Its inverse retains the same
complete record constructed by the raw unit. -/
def counit (owner : DominionAtlas A) :
    DomanialInsertion {raw : Atlas.RawCoalitionData owner.allocation // raw.Valid} A :=
  (dominionCoalitionCounit owner).reindex (canonicalEquiv owner.allocation).symm (Equiv.refl A)

-- ALIGN: DOMINC-NATIVE-COUNIT-MAP.
theorem counit_map (owner : DominionAtlas A)
    (source : {raw : Atlas.RawCoalitionData owner.allocation // raw.Valid}) :
    (counit owner).map source = rawValue owner source.val := rfl

-- ALIGN: DOMINC-NATIVE-COUNIT-PREIMAGE.
theorem counit_preimage (owner : DominionAtlas A) (value : A) :
    ((counit owner).preimage value).map Subtype.val = some ((unit owner).map value) :=
  congrArg some (ownedCoalitionElement_interpretation owner value).symm

theorem raw_reconstruct (owner : DominionAtlas A) (raw : Atlas.RawCoalitionData owner.allocation)
    (valid : raw.Valid) : ownedCoalitionElement owner (rawValue owner raw) = raw := by
  have lookup := congrArg (Option.map Subtype.val) ((counit owner).leftInverse ⟨raw, valid⟩)
  rw [counit_preimage, counit_map] at lookup
  exact Option.some.inj lookup

/-- Interpret the public cache predicate using the private origin invariant.
No part of the input is replaced with a projected rank during reconstruction. -/
-- ALIGN: DOMINC-NATIVE-CHECKED-RECONSTRUCTION.
theorem checked_reconstruct (owner : DominionAtlas A) (raw : Atlas.RawCoalitionData owner.allocation)
    (produced : Produced owner.allocation raw)
    (checked : raw.coalitionElementValid produced.sourceInvariant.carrier = true) :
    (unit owner).map (rawValue owner raw) = raw :=
  raw_reconstruct owner raw ((valid_iff_cache raw produced.sourceInvariant).mpr checked)

/-- Both projections of the public pair, with the raw inverse still
available on an unrestricted record. -/
def coaDomIncIso (owner : DominionAtlas A) := (counit owner, unit owner)

-- ALIGN: DOMINC-COALITION-EQUIVALENCE.
theorem coaDomIncIso_retains (owner : DominionAtlas A)
    (source : {raw : Atlas.RawCoalitionData owner.allocation // raw.Valid})
    (value : A) (raw : Atlas.RawCoalitionData owner.allocation) :
    (coaDomIncIso owner).1.map source = rawValue owner source.val ∧
    ((coaDomIncIso owner).1.preimage value).map Subtype.val = some (ownedCoalitionElement owner value) ∧
    (coaDomIncIso owner).2.map value = ownedCoalitionElement owner value ∧
    (coaDomIncIso owner).2.preimage raw = some (rawValue owner raw) :=
  ⟨counit_map owner source, counit_preimage owner value, rfl, rfl⟩

-- ALIGN: DOMINC-ORIGIN-FORWARD.
theorem originForward_retains (insertion : DomanialInsertion A (Atlas.RawCoalitionData target))
    (range : insertion.HasRange Valid) (value : A) (origin : target.toAtlas.Element)
    (same : origin = FolioData.ValidElement.originElement target.toAtlas.pages) :
    let result := coalitionOriginForward target.toAtlas (valueInsertion target insertion range) value
    ofElement target result.val = insertion.map value ∧
    Atlas.coalitionElementReaches result.val origin = true :=
  ⟨valueInsertion_map target insertion range value,
    coalitionOriginForward_reaches target.toAtlas _ value origin same⟩

-- ALIGN: DOMINC-RAW-COALITION-LEFT-INVERSE.
theorem rawInsertionLeftInverse (owner : DominionAtlas A)
    (insertion : DomanialInsertion A (Atlas.RawCoalitionData target))
    (source : Atlas.RawCoalitionData owner.allocation) (valid : source.Valid)
    (image : Atlas.RawCoalitionData target) (same : image = insertion.map (rawValue owner source)) :
    (insertion.preimage image).map (ownedCoalitionElement owner) = some source := by
  rw [same, insertion.leftInverse, Option.map_some, raw_reconstruct owner source valid]

abbrev Hom (owner : DominionAtlas A) (target : AtlasAllocation Owner) :=
  Atlas.NativeCoalitionSyntax.Syntax ⟨Unit, owner.allocation⟩ ⟨Owner, target⟩

/-- The scoped forward action uses the canonical source. The inverse runs the
same native callback as stableCoalitionRawPreimage on the original target. -/
def domIncToCoa (owner : DominionAtlas A) (arrow : Hom owner target) :
    DomanialInsertion A (Atlas.RawCoalitionData target) where
  map value := ofElement target
    ((Atlas.NativeCoalitionSyntax.toStable arrow).coalitionCarrierInsertion.map
      (dominionCoalitionElement owner value)).val
  preimage raw := (Atlas.NativeCoalitionSyntax.rawPreimage arrow raw).bind (unit owner).preimage
  leftInverse value := by
    rw [Atlas.NativeCoalitionSyntax.rawPreimage_stable, DomanialInsertion.leftInverse]
    change (unit owner).preimage (ofElement owner.allocation (dominionCoalitionElement owner value).val) = _
    rw [← ownedCoalitionElement_interpretation]
    exact (unit owner).leftInverse value

/-- On every native path the composition with the Dominion unit gives the
same stored record as the covered action of its underlying transversal. -/
theorem domIncToCoa_forward (owner : DominionAtlas A) (arrow : Hom owner target) (value : A) :
    (domIncToCoa owner arrow).map value =
      ofElement target (Atlas.mapCoalitionElement (Atlas.NativeCoalitionSyntax.toStable arrow).underlying
        (dominionCoalitionElement owner value)).val := by
  simp only [domIncToCoa, Atlas.StableTransversal.carrier_map]

theorem domIncToCoa_produced (owner : DominionAtlas A) (arrow : Hom owner target) :
    (domIncToCoa owner arrow).HasRange (Produced target) := by
  intro value
  rw [domIncToCoa_forward]
  exact map_produced _ _

-- ALIGN: DOMINC-HOM-RAW-PREIMAGE.
theorem domIncToCoa_preimage (owner : DominionAtlas A) (arrow : Hom owner target)
    (raw : Atlas.RawCoalitionData target) :
    (domIncToCoa owner arrow).preimage raw =
      (Atlas.NativeCoalitionSyntax.rawPreimage arrow raw).map (rawValue owner) := by
  cases h : Atlas.NativeCoalitionSyntax.rawPreimage arrow raw <;> simp [domIncToCoa, unit, h]

/-- Changing only the cached rank distinguishes the raw identity callback
from the one reconstructed via the hom map. The original datum still decodes. -/
theorem identity_raw_counterexample (owner : DominionAtlas A) (value : A) :
    ∃ raw : Atlas.RawCoalitionData owner.allocation, ¬raw.Valid ∧
      (domIncToCoa owner .identity).preimage raw = some value ∧
      ((domIncToCoa owner .identity).preimage raw).map (ownedCoalitionElement owner) ≠
        Atlas.NativeCoalitionSyntax.rawPreimage (.identity : Hom owner owner.allocation) raw := by
  let canonical := ownedCoalitionElement owner value
  let raw := {canonical with originRank := canonical.originRank + 1}
  have different : canonical ≠ raw := fun same =>
    Nat.ne_of_lt (Nat.lt_succ_self canonical.originRank)
      (congrArg Atlas.RawCoalitionData.originRank same)
  have datum : rawValue owner raw = value := by
    change rawValue owner (ownedCoalitionElement owner value) = value
    rw [ownedCoalitionElement_interpretation, rawValue_ofElement, dominionCoalitionElement_value]
  have lookup : (domIncToCoa owner .identity).preimage raw = some value := congrArg some datum
  refine ⟨raw, ?_, lookup, ?_⟩
  · intro valid
    have same := raw_reconstruct owner raw valid
    rw [datum] at same
    exact different same
  · rw [lookup]
    exact fun same => different (Option.some.inj same)

-- ALIGN: DOMINC-NATIVE-HOM-CANONICAL-PREIMAGE.
theorem domIncToCoa_canonical (owner : DominionAtlas A) (arrow : Hom owner target)
    (value : target.toAtlas.Coalition) :
    (domIncToCoa owner arrow).preimage (ofElement target value.val) =
      ((Atlas.NativeCoalitionSyntax.toStable arrow).coalitionCarrierInsertion.preimage value).map
        (fun source => coalitionValue owner source.val) := by
  rw [domIncToCoa_preimage, Atlas.NativeCoalitionSyntax.rawPreimage_stable, Option.map_map]
  rfl

-- ALIGN: DOMINC-NATIVE-HOM-TO-IMAGE.
theorem domIncToCoa_image (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)
    (value : A) :
    (domIncToCoa owner (input.nativeArrow owner)).map value = input.insertion.map value := by
  rw [domIncToCoa_forward]
  exact input.image owner value

theorem domIncToCoa_valid (owner : DominionAtlas A) (arrow : Hom owner target) :
    (domIncToCoa owner arrow).HasRange Valid :=
  fun value => (domIncToCoa_produced owner arrow value).valid

/-- Composing the unit with the native packet gives the actual hom map,
including every failed and successful lookup on a raw target. -/
-- ALIGN: DOMINC-NATIVE-HOM-AT.
theorem nativeHomAt (owner : DominionAtlas A) (arrow : Hom owner target) :
    domIncToCoa owner arrow =
      (Atlas.NativeCoalitionSyntax.stableCoalitionInsertionData arrow).composeUnitOn
        (unit owner) (unit_valid owner) := by
  apply DomanialInsertion.ext
  · funext value
    have source : ((unit owner).restrictRange Valid (unit_valid owner)).map value =
        (canonicalEquiv owner.allocation).symm (dominionCoalitionElement owner value) :=
      Subtype.ext (ownedCoalitionElement_interpretation owner value)
    change _ = ((Atlas.NativeCoalitionSyntax.coalizingFunctorHom arrow).map
      (((unit owner).restrictRange Valid (unit_valid owner)).map value)).val
    rw [source, Atlas.NativeCoalitionSyntax.hom_map]
    rw [Atlas.NativeCoalitionSyntax.mapped_stable, Equiv.apply_symm_apply]
    rfl
  · rfl

/-- On the certified carrier the same insertion composes the actual unit
with the coalizing functor. -/
theorem domIncToCoa_scoped (owner : DominionAtlas A) (arrow : Hom owner target) :
    (domIncToCoa owner arrow).restrictRange Valid (domIncToCoa_valid owner arrow) =
      ((unit owner).restrictRange Valid (unit_valid owner)).comp
        (Atlas.NativeCoalitionSyntax.stableCoalitionInsertionData arrow).value := by
  let packet := Atlas.NativeCoalitionSyntax.stableCoalitionInsertionData arrow
  refine Eq.trans ?_ (packet.composeUnitOn_scoped (unit owner) (unit_valid owner))
  apply DomanialInsertion.ext
  · funext value
    exact Subtype.ext (congrArg (fun i => i.map value) (nativeHomAt owner arrow))
  · rfl

/-- Open the target witness after composing with the unit. The result
retains both operations of the original insertion on its certified carrier. -/
-- ALIGN: DOMINC-HOM-AT-OWNER.
theorem homAtOwner (owner : DominionAtlas A) (arrow : Hom owner target)
    {actual : Atlas.NativeCoalitionSyntax.Allocation}
    (index : (⟨Owner, target⟩ : Atlas.NativeCoalitionSyntax.Allocation) = actual) :
    HEq ((domIncToCoa owner arrow).restrictRange Valid (domIncToCoa_valid owner arrow))
      (((unit owner).restrictRange Valid (unit_valid owner)).comp
        (Atlas.NativeCoalitionSyntax.stableCoalitionMapFor index arrow).value) := by
  cases index
  exact heq_of_eq (domIncToCoa_scoped owner arrow)

/-- The public forward result satisfies both parts of DomanialTarget
at the specified witness, for arbitrary composites as well as primitives. -/
theorem domIncToCoa_target (owner : DominionAtlas A) (arrow : Hom owner target)
    (value : A) (agrees : atlasWitnessOwner witness = atlasOwner target.toAtlas) :
    let raw := (domIncToCoa owner arrow).map value
    witnessValid witness agrees raw (domIncToCoa_produced owner arrow value).sourceInvariant.carrier = true ∧
      raw.source = (witnessOrigin witness agrees).val :=
  (witnessTarget_iff witness agrees _ _).mpr (domIncToCoa_valid owner arrow value)

/-- The native hom map uses the mathematical coalization of the same
stable arrow at the original one-page source. -/
-- ALIGN: DOMINC-NATIVE-HOM-TO-SEMANTICS.
theorem domIncToCoa_semantics (owner : DominionAtlas A) (arrow : Hom owner target)
    (D : Dominion A) (value : A) :
    coalitionInsertionToSemantics D target.toAtlas
        (valueInsertion target (domIncToCoa owner arrow) (domIncToCoa_valid owner arrow)) value =
      Datra.Semantics.stableCoalitionMap (Atlas.NativeCoalitionSyntax.toStable arrow).toSemantics
        (Atlas.coalitionSemanticsEquiv owner.atlas (dominionCoalitionElement owner value)) := by
  let image := (Atlas.NativeCoalitionSyntax.toStable arrow).coalitionCarrierInsertion.map
    (dominionCoalitionElement owner value)
  let mapped := (valueInsertion target (domIncToCoa owner arrow) (domIncToCoa_valid owner arrow)).map value
  have presentation : mapped.presentation = image := by
    apply Subtype.ext
    apply ofElement_injective
    exact valueInsertion_map target (domIncToCoa owner arrow) (domIncToCoa_valid owner arrow) value
  have carrier : mapped = Atlas.coalitionValueEquiv target.toAtlas image := by
    rw [← presentation]
    exact ((Atlas.coalitionValueEquiv target.toAtlas).right_inv mapped).symm
  change Atlas.CoalitionValue.semanticsEquiv target.toAtlas mapped = _
  rw [carrier]
  exact (Atlas.NativeCoalitionSyntax.toStable arrow).coalitionCarrierInsertion_interpretation _

/-- Reconstruct a coalition only on a successful lookup. Projecting the
value gives the original result, even for targets outside the image. -/
-- ALIGN: DOMINC-COALITION-LOOKUP-VALUE.
theorem coalitionLookupValue (owner : DominionAtlas A)
    (insertion : DomanialInsertion A (Atlas.RawCoalitionData target))
    (raw : Atlas.RawCoalitionData target) :
    ((insertion.preimage raw).map (ownedCoalitionElement owner)).map (rawValue owner) =
      insertion.preimage raw := by
  cases insertion.preimage raw with
  | none => rfl
  | some value => exact (unit owner).leftInverse value

-- ALIGN: DOMINC-NATIVE-HOM-RIGHT-INVERSE.
theorem domIncToCoa_coaToDomInc (owner : DominionAtlas A)
    (input : PublicInsertion A target witness sameOwner) :
    domIncToCoa owner (input.nativeArrow owner) = input.insertion := by
  apply DomanialInsertion.ext
  · funext value
    exact domIncToCoa_image owner input value
  · funext raw
    rw [domIncToCoa_preimage, input.raw_preimage, coalitionLookupValue]

-- ALIGN: DOMINC-NATIVE-HOM-NATURALITY-RIGHT-RAW.
theorem domIncToCoa_naturality_right_raw {Other : Type} {destination : AtlasAllocation Other}
    (owner : DominionAtlas A) (first : Hom owner target)
    (second : Atlas.NativeCoalitionSyntax.Syntax ⟨Owner, target⟩ ⟨Other, destination⟩)
    (raw : Atlas.RawCoalitionData destination) :
    (domIncToCoa owner (AtlasHom.composeAtlasHoms second first)).preimage raw =
      (Atlas.NativeCoalitionSyntax.rawPreimage second raw).bind (domIncToCoa owner first).preimage := by
  change (Atlas.NativeCoalitionSyntax.rawPreimage _ _).bind _ = _
  rw [Atlas.NativeCoalitionSyntax.rawPreimage_comp, Option.bind_assoc]
  rfl

/-- The second map consumes the certified output of the first. Its inverse
still runs on the original raw target, independently of the forward range. -/
-- ALIGN: DOMINC-NATIVE-HOM-NATURALITY-RIGHT.
theorem domIncToCoa_naturality_right {Other : Type} {destination : AtlasAllocation Other}
    (owner : DominionAtlas A) (first : Hom owner target)
    (second : Atlas.NativeCoalitionSyntax.Syntax ⟨Owner, target⟩ ⟨Other, destination⟩) :
    domIncToCoa owner (AtlasHom.composeAtlasHoms second first) =
      (Atlas.NativeCoalitionSyntax.stableCoalitionMapFor rfl second).composeUnitOn
        (domIncToCoa owner first) (domIncToCoa_valid owner first) := by
  apply DomanialInsertion.ext
  · funext value
    have composite := domIncToCoa_scoped owner (AtlasHom.composeAtlasHoms second first)
    rw [Atlas.NativeCoalitionSyntax.stableCoalitionInsertionData_comp] at composite
    refine (congrArg (fun i => (i.map value).val) composite).trans ?_
    exact congrArg (fun i =>
      ((Atlas.NativeCoalitionSyntax.stableCoalitionMapFor rfl second).value.map (i.map value)).val)
      (domIncToCoa_scoped owner first).symm
  · exact funext (domIncToCoa_naturality_right_raw owner first second)

theorem domIncToCoa_naturality_right_image {Other : Type} {destination : AtlasAllocation Other}
    (owner : DominionAtlas A) (first : Hom owner target)
    (second : Atlas.NativeCoalitionSyntax.Syntax ⟨Owner, target⟩ ⟨Other, destination⟩)
    (value : A) :
    (domIncToCoa owner (AtlasHom.composeAtlasHoms second first)).map value =
      ofElement destination ((Atlas.NativeCoalitionSyntax.toStable second).coalitionCarrierInsertion.map
        ((Atlas.NativeCoalitionSyntax.toStable first).coalitionCarrierInsertion.map
          (dominionCoalitionElement owner value))).val := by
  simp only [domIncToCoa, Atlas.NativeCoalitionSyntax.toStable,
    Atlas.NativeCoalitionSyntax.interpreted_comp, ← Atlas.StableCoalitionSyntax.scopedInsertion_agrees,
    Atlas.StableCoalitionSyntax.scopedInsertion_comp_map]

-- ALIGN: DOMINC-NATIVE-DATUM-AT.
theorem rawValue_witnessDatum (owner : DominionAtlas A) (raw : Atlas.RawCoalitionData owner.allocation)
    (carrier : raw.HasCarrier) (occurrence : owner.atlas.Element)
    (arrow : (raw.toElement carrier).source ⟶ occurrence) :
    (cast (congrFun owner.carrier occurrence.val.cell)
      (witnessDatum (atlasWitness owner.atlas) rfl raw carrier occurrence arrow)).value =
        rawValue owner raw := by
  rw [witnessDatumAt]
  change (owner.carrierEquiv occurrence (Atlas.coalitionElementAt (raw.toElement carrier)
    occurrence arrow)).value = _
  exact congrArg CellData.value (owner.carrierEquiv_map arrow (raw.toElement carrier).datum)

/-- The actual Dominion functor uses the target unit after the original
insertion and its supplied decoder on the constant target datum. -/
-- ALIGN: DOMINC-DOMINION-INPUT.
def dominionInput (middle : DominionAtlas B) (insertion : DomanialInsertion A B) :
    PublicInsertion A middle.allocation (atlasWitness middle.atlas) rfl where
  insertion := insertion.comp (unit middle)
  produced value := ownedCoalitionElement_produced middle (insertion.map value)
  backward occurrence datum :=
    insertion.preimage (cast (congrFun middle.carrier occurrence.cell) datum).value
  leftInverse occurrence _ value := by
    rw [rawValue_witnessDatum]
    change insertion.preimage (rawValue middle (ownedCoalitionElement middle (insertion.map value))) = _
    rw [ownedCoalitionElement_interpretation, rawValue_ofElement, dominionCoalitionElement_value]
    exact insertion.leftInverse value

def dominionMap (owner : DominionAtlas A) (middle : DominionAtlas B) (insertion : DomanialInsertion A B) :
    Hom owner middle.allocation :=
  (dominionInput middle insertion).nativeArrow owner

-- ALIGN: DOMINC-DOMINION-MAP-HOM.
theorem domIncToCoa_dominionMap (owner : DominionAtlas A) (middle : DominionAtlas B)
    (insertion : DomanialInsertion A B) :
    domIncToCoa owner (dominionMap owner middle insertion) = insertion.comp (unit middle) :=
  domIncToCoa_coaToDomInc owner (dominionInput middle insertion)

theorem dominionMap_raw (owner : DominionAtlas A) (middle : DominionAtlas B)
    (insertion : DomanialInsertion A B) (raw : Atlas.RawCoalitionData middle.allocation) :
    Atlas.NativeCoalitionSyntax.rawPreimage (dominionMap owner middle insertion) raw =
      ((domIncToCoa owner (dominionMap owner middle insertion)).preimage raw).map
        (ownedCoalitionElement owner) := by
  rw [domIncToCoa_dominionMap]
  exact (dominionInput middle insertion).raw_preimage owner raw

/-- A failed lookup never needs an intermediate record. A successful one
uses the original insertion's inverse at the recovered datum. -/
-- ALIGN: DOMINC-FOLD-DOMINION-LOOKUP.
theorem foldDominionLookup (middle : DominionAtlas B) (insertion : DomanialInsertion A B)
    (step : Atlas.RawCoalitionData middle.allocation → Option A)
    (found : Option (Atlas.RawCoalitionData middle.allocation))
    (agrees : ∀ x, step x = insertion.preimage (rawValue middle x)) :
    found.bind step = (found.bind (unit middle).preimage).bind insertion.preimage := by
  cases found with
  | none => rfl
  | some x => exact agrees x

theorem domIncToCoa_naturality_left_raw (owner : DominionAtlas A) (middle : DominionAtlas B)
    (insertion : DomanialInsertion A B) (second : Hom middle target)
    (raw : Atlas.RawCoalitionData target) :
    (domIncToCoa owner (AtlasHom.composeAtlasHoms second (dominionMap owner middle insertion))).preimage raw =
      (insertion.comp (domIncToCoa middle second)).preimage raw := by
  rw [domIncToCoa_naturality_right_raw]
  refine foldDominionLookup middle insertion _ _ ?_
  intro found
  rw [domIncToCoa_dominionMap]
  rfl

theorem domIncToCoa_naturality_left_image (owner : DominionAtlas A) (middle : DominionAtlas B)
    (insertion : DomanialInsertion A B) (second : Hom middle target) (value : A) :
    (domIncToCoa owner (AtlasHom.composeAtlasHoms second (dominionMap owner middle insertion))).map value =
      (insertion.comp (domIncToCoa middle second)).map value := by
  rw [domIncToCoa_naturality_right_image]
  have h := congrArg (fun i => i.map value) (domIncToCoa_dominionMap owner middle insertion)
  change ofElement middle.allocation
    ((Atlas.NativeCoalitionSyntax.toStable (dominionMap owner middle insertion)).coalitionCarrierInsertion.map
      (dominionCoalitionElement owner value)).val = ownedCoalitionElement middle (insertion.map value) at h
  rw [ownedCoalitionElement_interpretation] at h
  have same := Subtype.ext (ofElement_injective h)
  rw [same]
  rfl

-- ALIGN: DOMINC-NATIVE-HOM-NATURALITY-LEFT.
theorem domIncToCoa_naturality_left (owner : DominionAtlas A) (middle : DominionAtlas B)
    (insertion : DomanialInsertion A B) (second : Hom middle target) :
    domIncToCoa owner (AtlasHom.composeAtlasHoms second (dominionMap owner middle insertion)) =
      insertion.comp (domIncToCoa middle second) :=
  DomanialInsertion.ext _ _ (funext (domIncToCoa_naturality_left_image owner middle insertion second))
    (funext (domIncToCoa_naturality_left_raw owner middle insertion second))

private theorem semanticOrigin (owner : DominionAtlas A) (source : owner.atlas.toSemantics.El) :
    source = owner.atlas.toSemantics.Fo.originElement := by
  rw [← Atlas.TransposalElement.toSemantics_fromSemantics owner.atlas source,
    owner.element_unique (Atlas.TransposalElement.fromSemantics owner.atlas source),
    Atlas.stableOrigin_interpretation]

private theorem originCovered (owner : DominionAtlas A)
    (datum : owner.atlas.toSemantics.Da.obj owner.atlas.toSemantics.Fo.originElement) :
    Datra.Semantics.Covered owner.atlas.toSemantics owner.atlas.toSemantics.Fo.originElement datum := by
  let origin := FolioData.ValidElement.originElement owner.atlas.pages
  let value := (Atlas.originDatumEquiv owner.atlas).symm datum
  rw [← (Atlas.originDatumEquiv owner.atlas).apply_symm_apply datum,
    ← Atlas.originDatumEquiv_covered]
  have covered := (Atlas.coalitionElement_checked (X := owner.atlas) origin rfl value
    (onePageCoverage owner.atlas owner.onePage origin value)
    (onePageCoverage_spec owner.atlas owner.onePage origin value)).value.property
  change owner.atlas.Covered origin (owner.atlas.originImage origin value) at covered
  rw [Atlas.originImage_origin] at covered
  exact covered

private theorem stableOriginImage {X Y : Atlas} (arrow : Atlas.StableTransversal X Y)
    (datum : Datra.Semantics.coveredDom X.toSemantics X.toSemantics.Fo.originElement) :
    Atlas.mapSemanticData arrow.toSemantics.val.val ⟨X.toSemantics.Fo.originElement, datum.val⟩ =
      ⟨Y.toSemantics.Fo.originElement, (Datra.Semantics.stableCoalitionMap arrow.toSemantics datum).val⟩ := by
  let action := arrow.toSemantics.val.val
  have h : action.Pa.obj X.toSemantics.Fo.originElement = Y.toSemantics.Fo.originElement :=
    arrow.toSemantics.property
  change (⟨_, action.Da.app X.toSemantics.Fo.originElement datum.val⟩ : Y.SemanticDataElement) =
    ⟨_, Y.toSemantics.Da.map (eqToHom h) (action.Da.app X.toSemantics.Fo.originElement datum.val)⟩
  have transport {cell : Y.toSemantics.El} (same : cell = Y.toSemantics.Fo.originElement)
      (value : Y.toSemantics.Da.obj cell) :
      (⟨cell, value⟩ : Y.SemanticDataElement) =
        ⟨_, Y.toSemantics.Da.map (eqToHom same) value⟩ := by
    cases same
    simp
    rfl
  exact transport h _

/-- On a one-page source every semantic datum is covered at the origin.
The forward coalition map therefore determines the entire semantic arrow. -/
theorem semantic_ext (owner : DominionAtlas A) {X : Atlas}
    (first second : Atlas.StableTransversal owner.atlas X)
    (agree : ∀ value, first.coalitionCarrierInsertion.map (dominionCoalitionElement owner value) =
        second.coalitionCarrierInsertion.map (dominionCoalitionElement owner value)) :
    first.toSemantics = second.toSemantics := by
  apply Subtype.ext
  apply Subtype.ext
  apply Atlas.semanticHom_ext
  · refine CategoryTheory.Functor.ext (fun cell => ?_) (fun _ _ _ => ?_)
    · rw [semanticOrigin owner cell]
      exact first.toSemantics.property.trans second.toSemantics.property.symm
    · apply CategoryOfElements.ext
      apply Subsingleton.elim
  · rintro ⟨cell, datum⟩
    have h := semanticOrigin owner cell
    subst cell
    let covered : Datra.Semantics.coveredDom owner.atlas.toSemantics owner.atlas.toSemantics.Fo.originElement :=
      ⟨datum, originCovered owner datum⟩
    let source := (Atlas.coalitionSemanticsEquiv owner.atlas).symm covered
    have image := agree (coalitionValue owner source.val)
    rw [dominionCoalitionElement_reconstruct] at image
    have equality := congrArg (Atlas.coalitionSemanticsEquiv X) image
    rw [first.coalitionCarrierInsertion_interpretation, second.coalitionCarrierInsertion_interpretation,
      Equiv.apply_symm_apply] at equality
    rw [stableOriginImage first covered, stableOriginImage second covered, equality]

/-- At the public hom boundary the identity agrees on the whole insertion.
Both callbacks extract the same value, even from a record with stale caches.
This does not equate their raw coalition records (see identity_raw_counterexample). -/
-- ALIGN: DOMINC-NATIVE-MAP-IDENTITY.
theorem dominionMap_identity_insertion (owner : DominionAtlas A) :
    domIncToCoa owner (dominionMap owner owner (DomanialInsertion.identity A)) =
      domIncToCoa owner (.identity : Hom owner owner.allocation) := by
  rw [domIncToCoa_dominionMap, DomanialInsertion.identity_comp]
  apply DomanialInsertion.ext
  · funext value
    change ownedCoalitionElement owner value = ofElement owner.allocation
      ((Atlas.StableTransversal.identity : Atlas.StableTransversal owner.atlas owner.atlas).coalitionCarrierInsertion.map
        (dominionCoalitionElement owner value)).val
    rw [Atlas.StableTransversal.coalitionCarrierInsertion_identity]
    exact ownedCoalitionElement_interpretation owner value
  · rfl

/-- The order of the two original partial decoders is observable on arbitrary
raw targets, including misses and successes outside the forward image. -/
-- ALIGN: DOMINC-NATIVE-MAP-COMPOSITION.
theorem dominionMap_composition_insertion {C : Type} (owner : DominionAtlas A)
    (middle : DominionAtlas B) (destination : DominionAtlas C)
    (first : DomanialInsertion A B) (second : DomanialInsertion B C) :
    domIncToCoa owner (dominionMap owner destination (first.comp second)) =
      domIncToCoa owner (AtlasHom.composeAtlasHoms
        (dominionMap middle destination second) (dominionMap owner middle first)) := by
  rw [domIncToCoa_dominionMap, domIncToCoa_naturality_left, domIncToCoa_dominionMap,
    DomanialInsertion.comp_assoc]

/-- Before reading the source datum, the native identity passes a target
through unchanged. The mapped identity reconstructs its canonical record. -/
theorem dominionMap_identity_raw_iff (owner : DominionAtlas A)
    (raw : Atlas.RawCoalitionData owner.allocation) :
    Atlas.NativeCoalitionSyntax.rawPreimage
      (dominionMap owner owner (DomanialInsertion.identity A)) raw =
      Atlas.NativeCoalitionSyntax.rawPreimage (.identity : Hom owner owner.allocation) raw ↔
    raw.Valid := by
  rw [dominionMap_raw, dominionMap_identity_insertion, domIncToCoa_preimage,
    Atlas.NativeCoalitionSyntax.rawPreimage_identity, Option.map_some, Option.map_some, Option.some.injEq]
  exact ⟨fun same => same ▸ ownedCoalitionElement_valid owner (rawValue owner raw),
    raw_reconstruct owner raw⟩

/-- Both paths restore the complete source record on success. No target
validity premise is required for composition. -/
theorem dominionMap_composition_raw {C : Type} (owner : DominionAtlas A)
    (middle : DominionAtlas B) (destination : DominionAtlas C)
    (first : DomanialInsertion A B) (second : DomanialInsertion B C)
    (raw : Atlas.RawCoalitionData destination.allocation) :
    Atlas.NativeCoalitionSyntax.rawPreimage (dominionMap owner destination (first.comp second)) raw =
      Atlas.NativeCoalitionSyntax.rawPreimage (AtlasHom.composeAtlasHoms
        (dominionMap middle destination second) (dominionMap owner middle first)) raw := by
  rw [dominionMap_raw, dominionMap_composition_insertion owner middle destination first second,
    domIncToCoa_naturality_right_raw, Atlas.NativeCoalitionSyntax.rawPreimage_comp]
  cases Atlas.NativeCoalitionSyntax.rawPreimage (dominionMap middle destination second) raw with
  | none => rfl
  | some found => exact (dominionMap_raw owner middle first found).symm

theorem dominionMap_identity (owner : DominionAtlas A) :
    (Atlas.NativeCoalitionSyntax.toStable
      (dominionMap owner owner (DomanialInsertion.identity A))).toSemantics =
      (Atlas.StableTransversal.identity : Atlas.StableTransversal owner.atlas owner.atlas).toSemantics := by
  apply semantic_ext
  intro value
  apply Subtype.ext
  apply ofElement_injective
  exact congrArg (fun insertion => insertion.map value) (dominionMap_identity_insertion owner)

theorem dominionMap_composition {C : Type} (owner : DominionAtlas A) (middle : DominionAtlas B)
    (destination : DominionAtlas C) (first : DomanialInsertion A B) (second : DomanialInsertion B C) :
    (Atlas.NativeCoalitionSyntax.toStable
      (dominionMap owner destination (first.comp second))).toSemantics =
    (Atlas.NativeCoalitionSyntax.toStable (AtlasHom.composeAtlasHoms
      (dominionMap middle destination second) (dominionMap owner middle first))).toSemantics := by
  apply semantic_ext
  intro value
  apply Subtype.ext
  apply ofElement_injective
  exact congrArg (fun insertion => insertion.map value)
    (dominionMap_composition_insertion owner middle destination first second)

-- ALIGN: DOMINC-NATIVE-HOM-LEFT-INVERSE.
theorem coaToDomInc_domIncToCoa (owner : DominionAtlas A) (arrow : Hom owner target)
    (input : PublicInsertion A target witness sameOwner)
    (same : input.insertion = domIncToCoa owner arrow) :
    (input.arrow owner).toSemantics = (Atlas.NativeCoalitionSyntax.toStable arrow).toSemantics := by
  apply semantic_ext
  intro value
  apply Subtype.ext
  apply ofElement_injective
  change (domIncToCoa owner (input.nativeArrow owner)).map value = (domIncToCoa owner arrow).map value
  rw [domIncToCoa_coaToDomInc, same]

/-- An identity-only path passes through malformed targets verbatim. Every
path with a primitive restores a canonical source on success, even off image. -/
theorem coaToDomInc_domIncToCoa_raw_iff (owner : DominionAtlas A) (arrow : Hom owner target)
    (input : PublicInsertion A target witness sameOwner)
    (same : input.insertion = domIncToCoa owner arrow) (raw : Atlas.RawCoalitionData target) :
    Atlas.NativeCoalitionSyntax.rawPreimage (input.nativeArrow owner) raw =
      Atlas.NativeCoalitionSyntax.rawPreimage arrow raw ↔
      raw.Valid ∨ Atlas.StableCoalitionSyntax.sourceOwner
        (Atlas.NativeCoalitionSyntax.interpreted arrow) ≠ none := by
  refine Iff.trans ?_ (Atlas.NativeCoalitionSyntax.rawPreimage_valid_iff arrow raw)
  rw [input.raw_preimage, same, domIncToCoa_preimage, Option.map_map]
  cases Atlas.NativeCoalitionSyntax.rawPreimage arrow raw with
  | none => simp
  | some source =>
    simp only [Option.map_some, Option.some.injEq, forall_eq', Function.comp_apply]
    constructor
    · intro eq
      exact eq ▸ ownedCoalitionElement_valid owner (rawValue owner source)
    · exact raw_reconstruct owner source

/-- A retained owner witnesses a primitive somewhere in the syntax. -/
theorem coaToDomInc_domIncToCoa_raw (owner : DominionAtlas A) (arrow : Hom owner target)
    (input : PublicInsertion A target witness sameOwner)
    (same : input.insertion = domIncToCoa owner arrow)
    (retained : Atlas.StableCoalitionSyntax.sourceOwner
      (Atlas.NativeCoalitionSyntax.interpreted arrow) ≠ none) :
    Atlas.NativeCoalitionSyntax.rawPreimage (input.nativeArrow owner) =
      Atlas.NativeCoalitionSyntax.rawPreimage arrow :=
  funext fun raw => (coaToDomInc_domIncToCoa_raw_iff owner arrow input same raw).mpr (.inr retained)

/-- The public canonical law checks the supplied record at its witness.
Neither the target nor a successful source is rebuilt before comparison. -/
-- ALIGN: DOMINC-NATIVE-HOM-LEFT-INVERSE-CANONICAL.
theorem coaToDomInc_domIncToCoa_canonical (owner : DominionAtlas A) (arrow : Hom owner target)
    (input : PublicInsertion A target witness sameOwner)
    (same : input.insertion = domIncToCoa owner arrow) (raw : Atlas.RawCoalitionData target)
    (carrier : raw.HasCarrier) (checked : witnessValid witness sameOwner raw carrier = true)
    (origin : raw.source = (witnessOrigin witness sameOwner).val) :
    Atlas.NativeCoalitionSyntax.rawPreimage (input.nativeArrow owner) raw =
      Atlas.NativeCoalitionSyntax.rawPreimage arrow raw :=
  (coaToDomInc_domIncToCoa_raw_iff owner arrow input same raw).mpr
    (.inl ((witnessTarget_iff witness sameOwner raw carrier).mp ⟨checked, origin⟩))

/-- The two public inverse laws and both naturalities. Equality of arrows
uses their interpretation. The reverse lookup keeps the actual supplied
callback on every raw target, including records outside the image. -/
structure DominionAdjunction : Prop where
  leftInverse : ∀ {A Owner : Type} {target : AtlasAllocation Owner} {witness : AtlasWitness}
    {sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas}
    (owner : DominionAtlas A) (arrow : Hom owner target)
    (input : PublicInsertion A target witness sameOwner),
    input.insertion = domIncToCoa owner arrow →
    (input.arrow owner).toSemantics = (Atlas.NativeCoalitionSyntax.toStable arrow).toSemantics ∧
    (∀ value, ofElement target (Atlas.mapCoalitionElement (input.arrow owner).underlying
      (dominionCoalitionElement owner value)).val = (domIncToCoa owner arrow).map value) ∧
    ∀ raw, Atlas.NativeCoalitionSyntax.rawPreimage (input.nativeArrow owner) raw =
      ((domIncToCoa owner arrow).preimage raw).map (ownedCoalitionElement owner)
  rightInverse : ∀ {A Owner : Type} {target : AtlasAllocation Owner} {witness : AtlasWitness}
    {sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas}
    (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner),
    domIncToCoa owner (input.nativeArrow owner) = input.insertion
  naturalityLeft : ∀ {A B Owner : Type} {target : AtlasAllocation Owner}
    (owner : DominionAtlas A) (middle : DominionAtlas B)
    (insertion : DomanialInsertion A B) (second : Hom middle target),
    domIncToCoa owner (AtlasHom.composeAtlasHoms second (dominionMap owner middle insertion)) =
      insertion.comp (domIncToCoa middle second)
  naturalityRight : ∀ {A Owner Other : Type} {target : AtlasAllocation Owner}
    {destination : AtlasAllocation Other} (owner : DominionAtlas A) (first : Hom owner target)
    (second : Atlas.NativeCoalitionSyntax.Syntax ⟨Owner, target⟩ ⟨Other, destination⟩),
    domIncToCoa owner (AtlasHom.composeAtlasHoms second first) =
      (Atlas.NativeCoalitionSyntax.stableCoalitionMapFor rfl second).composeUnitOn
        (domIncToCoa owner first) (domIncToCoa_valid owner first)

-- ALIGN: DOMINC-NATIVE-ADJUNCTION.
def dominionAdjunction : DominionAdjunction where
  leftInverse owner arrow input same := by
    refine ⟨coaToDomInc_domIncToCoa owner arrow input same, ?_, ?_⟩
    · intro value
      rw [input.image, same]
    · intro raw
      rw [input.raw_preimage, same]
  rightInverse owner input := domIncToCoa_coaToDomInc owner input
  naturalityLeft owner middle insertion second :=
    domIncToCoa_naturality_left owner middle insertion second
  naturalityRight owner first second := domIncToCoa_naturality_right owner first second

-- ALIGN: DOMINC-NATIVE-LEMMA.
theorem dominionLemma : DominionAdjunction := dominionAdjunction

end Datra.Executable.DomanialInclusion.Native
