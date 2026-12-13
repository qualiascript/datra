import Executable.Atlas.OrderedTransposal
import Executable.Atlas.Coverage
import Executable.Atlas.MorphismIndex

namespace Datra.Executable.TransposalPath

/-- Coverage ownership follows the retained primitive, independently of any
native expansion. This also preserves rejection of incompatible raw joins. -/
-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-COVERAGE-OWNERS.
theorem coverage_normalized_owners {Object : Type*} {Primitive : Object → Object → Type*}
    {Owner : Type*} (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M Y} (second : AtlasHom Primitive M Y) (first : AtlasHom Primitive X M) :
    SameOwners @sourceOf @targetOf (AtlasHom.composeAtlasHoms second first) (.composite second first) := by
  have expanded {A B : Object} (arrow : AtlasHom Primitive A B) :
      arrow.expandPrimitives (fun action => .primitive action) = arrow := by
    induction arrow <;> simp_all [AtlasHom.expandPrimitives]
  simpa only [expanded] using normalized_expansion_owners
    (fun action : Primitive _ _ => .primitive action) @sourceOf @targetOf first second

-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE-OWNED-COMPOSITION.
theorem coverage_comp_owned {Object : Type*} {Primitive : Object → Object → Type*}
    {Owner : Type*} (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M Y} (first : AtlasHom Primitive X M) (second : AtlasHom Primitive M Y) (owner : Owner)
    (firstCompatible : OwnersCompatible @sourceOf @targetOf first)
    (secondCompatible : OwnersCompatible @sourceOf @targetOf second)
    (firstOwner : sourceOwner @sourceOf first = none ∨ sourceOwner @sourceOf first = some owner)
    (secondOwner : sourceOwner @sourceOf second = none ∨ sourceOwner @sourceOf second =
      some ((targetOwner @targetOf first).getD owner)) :
    OwnersCompatible @sourceOf @targetOf (AtlasHom.composeAtlasHoms second first) ∧
      (sourceOwner @sourceOf (AtlasHom.composeAtlasHoms second first) = none ∨
        sourceOwner @sourceOf (AtlasHom.composeAtlasHoms second first) = some owner) := by
  have recovered := targetEvidence_owner (Evidence := fun _ : Object => Owner)
    @targetOf (fun {_} (value : Owner) => value) first owner
  have joined := ownerCompatible_comp (Evidence := fun _ : Object => Owner)
    @targetOf (fun {_} (value : Owner) => value) @sourceOf first second owner
    firstCompatible secondCompatible firstOwner (by simpa only [recovered] using secondOwner)
  have normalized := coverage_normalized_owners @sourceOf @targetOf second first
  exact ⟨normalized.2.2.mpr joined.1, by simpa only [normalized.1] using joined.2⟩

end Datra.Executable.TransposalPath

namespace Datra.Executable.Atlas
open CategoryTheory

/-- Public covered elements retain the invariant of their hidden constructor. -/
abbrev CertifiedCoveredElement (X : Atlas) := {c : X.CoveredPageElement // c.Valid}

def CertifiedCoveredElement.data {X : Atlas} (c : X.CertifiedCoveredElement) : X.DataElement :=
  ⟨c.val.source, c.val.datum⟩

def DataElement.Covered {X : Atlas} (c : X.DataElement) : Prop := X.Covered c.1 c.2

theorem fromSemanticData_covered (X : Atlas) (c : X.SemanticDataElement) :
    (fromSemanticData X c).Covered ↔ Datra.Semantics.Covered X.toSemantics c.1 c.2 :=
  X.covered_interpretation c.1 c.2

noncomputable def CertifiedCoveredElement.fromSemantics {X : Atlas}
    (c : Datra.Semantics.CoveredPageElement X.toSemantics) : X.CertifiedCoveredElement :=
  let source : X.DataElement := fromSemanticData X ⟨c.pageElement, c.datum⟩
  let covered : X.Covered source.1 source.2 :=
    (X.covered_interpretation c.pageElement c.datum).mpr c.covered
  ⟨⟨source.1, source.2, X.findAtlasCoverage source.1 source.2 covered⟩,
    X.findAtlasCoverage_spec source.1 source.2 covered⟩

theorem CertifiedCoveredElement.fromSemantics_data {X : Atlas}
    (c : Datra.Semantics.CoveredPageElement X.toSemantics) :
    (CertifiedCoveredElement.fromSemantics c).data = fromSemanticData X ⟨c.pageElement, c.datum⟩ := rfl

theorem CertifiedCoveredElement.covered {X : Atlas} (c : X.CertifiedCoveredElement) :
    c.data.Covered := CoveredPageElement.covered c.property

abbrev TransversalImage (Y : Atlas) := Y.DataElement

/-- The native pair retains arbitrary raw occurrences and dependent data,
before either membership or the original cell's ownership is certified. -/
abbrev RawTransversalImage {Owner : Type} (owner : AtlasAllocation Owner) :=
  (source : PageElement owner.atlasDescription.pagination.pages) ×
    owner.atlasDescription.cellData source.cell

/-- The runtime predicate observes the raw occurrence and datum separately.
Its truth supplies admission, while ownership of the cell is a separate premise. -/
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-VALIDITY.
def rawTransversalImageValid {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner) : Bool :=
  owner.toAtlas.cellTraceValid image.1 && owner.acceptsDatum image.1 image.2

def rawTransversalImage {Owner : Type} (owner : AtlasAllocation Owner)
    (image : TransversalImage owner.toAtlas) : RawTransversalImage owner :=
  ⟨image.1.val, (owner.acceptedCarrierEquiv image.1 image.2).val⟩

theorem rawTransversalImage_valid {Owner : Type} (owner : AtlasAllocation Owner)
    (image : TransversalImage owner.toAtlas) :
    rawTransversalImageValid owner (rawTransversalImage owner image) = true := by
  change (owner.toAtlas.cellTraceValid image.1.val &&
    owner.acceptsDatum image.1.val (owner.acceptedCarrierEquiv image.1 image.2).val) = true
  rw [show owner.toAtlas.cellTraceValid image.1.val = true from
    image.1.traceValid owner.toAtlas.pagination.folio.valid,
    (owner.acceptedCarrierEquiv image.1 image.2).property]
  rfl

/-- Recover the native dependent image when its original cell belongs to the
retained folio and its datum passes that owner's membership predicate. -/
def transversalImageOfRaw {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner)
    (valid : rawTransversalImageValid owner image = true)
    (payload : owner.toAtlas.pages.payloadMatches image.1) :
    TransversalImage owner.toAtlas :=
  let accepted := Bool.and_eq_true_iff.mp valid
  let occurrence := FolioData.ValidElement.ofTraceAndPayload owner.toAtlas.pages
    owner.toAtlas.pagination.folio.valid image.1 accepted.1 payload
  ⟨occurrence, (owner.acceptedCarrierEquiv occurrence).symm ⟨image.2, accepted.2⟩⟩

@[simp] theorem rawTransversalImage_ofRaw {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner)
    (valid : rawTransversalImageValid owner image = true)
    (payload : owner.toAtlas.pages.payloadMatches image.1) :
    rawTransversalImage owner (transversalImageOfRaw owner image valid payload) = image := by
  cases image
  rfl

theorem rawTransversalImage_payload {Owner : Type} (owner : AtlasAllocation Owner)
    (image : TransversalImage owner.toAtlas) :
    owner.toAtlas.pages.payloadMatches (rawTransversalImage owner image).1 :=
  ((owner.toAtlas.pages.owning_iff_trace_payload owner.toAtlas.pagination.folio.valid
    image.1.val).mp image.1.property).2

@[simp] theorem transversalImageOfRaw_raw {Owner : Type} (owner : AtlasAllocation Owner)
    (image : TransversalImage owner.toAtlas) :
    transversalImageOfRaw owner (rawTransversalImage owner image)
      (rawTransversalImage_valid owner image) (rawTransversalImage_payload owner image) = image := by
  cases image
  rfl

/-- Scalar admission and the original owning cell characterize exactly the
raw dependent images represented by the executable Atlas model. -/
theorem rawTransversalImage_iff {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner) :
    (∃ certified, rawTransversalImage owner certified = image) ↔
      rawTransversalImageValid owner image = true ∧ owner.toAtlas.pages.payloadMatches image.1 := by
  constructor
  · rintro ⟨certified, rfl⟩
    exact ⟨rawTransversalImage_valid owner certified, rawTransversalImage_payload owner certified⟩
  · rintro ⟨valid, payload⟩
    exact ⟨transversalImageOfRaw owner image valid payload,
      rawTransversalImage_ofRaw owner image valid payload⟩

/-- Native successful lookup supplies the cell-ownership premise. The datum
is retained at that exact selected cell, including on the padded tail. -/
theorem indexedTransversalImage_representable {Owner : Type} (owner : AtlasAllocation Owner)
    (page : Nat) (position : Ordinal)
    (selected : Σ current, PageElementIndexData owner.toAtlas.pagination.origin current)
    (found : owner.toAtlas.pages.indexInFolio owner.toAtlas.pagination.folio.valid
      page position = some selected)
    (datum : owner.AcceptedDatum (selected.2.toRaw owner.toAtlas.pages)) :
    ∃ image, rawTransversalImage owner image =
      (⟨selected.2.toRaw owner.toAtlas.pages, datum.val⟩ : RawTransversalImage owner) := by
  let source : owner.toAtlas.Element :=
    ⟨selected.2.toRaw owner.toAtlas.pages, owner.toAtlas.pages.indexInFolio_owning
      owner.toAtlas.pagination.folio.valid page position selected found⟩
  exact ⟨⟨source, (owner.acceptedCarrierEquiv source).symm datum⟩, rfl⟩

def normalizeTransversalImage (Y : Atlas) (image : TransversalImage Y) : TransversalImage Y :=
  ⟨image.1.normalize, image.2⟩

/-- Native normalization is defined even for malformed raw traces. The
complete cell and its datum are retained without a new lookup. -/
-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-NORMALIZATION.
def normalizeRawTransversalImage {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner) : RawTransversalImage owner :=
  ⟨image.1.normalize (owner.toAtlas.pages.depth - 1) owner.toAtlas.pages.depth, image.2⟩

theorem normalizeRawTransversalImage_idempotent {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner) :
    normalizeRawTransversalImage owner (normalizeRawTransversalImage owner image) =
      normalizeRawTransversalImage owner image := by
  cases image with
  | mk source datum =>
    apply Sigma.ext
    · exact PageElement.normalize_idempotent _ _ _
    · rfl

/-- Raw normalization and certification agree on the whole dependent pair. -/
@[simp] theorem rawTransversalImage_normalize {Owner : Type} (owner : AtlasAllocation Owner)
    (image : TransversalImage owner.toAtlas) :
    rawTransversalImage owner (normalizeTransversalImage owner.toAtlas image) =
      normalizeRawTransversalImage owner (rawTransversalImage owner image) := rfl

theorem normalizeTransversalImage_ofRaw {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner)
    (valid : rawTransversalImageValid owner image = true)
    (payload : owner.toAtlas.pages.payloadMatches image.1) :
    rawTransversalImage owner (normalizeTransversalImage owner.toAtlas
      (transversalImageOfRaw owner image valid payload)) =
        normalizeRawTransversalImage owner image := by
  rw [rawTransversalImage_normalize, rawTransversalImage_ofRaw]

theorem normalizeRawTransversalImage_owned {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner)
    (valid : rawTransversalImageValid owner image = true)
    (payload : owner.toAtlas.pages.payloadMatches image.1) :
    rawTransversalImageValid owner (normalizeRawTransversalImage owner image) = true ∧
      owner.toAtlas.pages.payloadMatches (normalizeRawTransversalImage owner image).1 := by
  rw [← normalizeTransversalImage_ofRaw owner image valid payload]
  exact ⟨rawTransversalImage_valid owner _, rawTransversalImage_payload owner _⟩

structure TransversalImageIdentity where
  payload : Σ Carrier : Type _, Carrier
  carrier_shape : ∃ Y : Atlas, payload.1 = TransversalImage Y

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-IDENTITY.
def transversalImageIdentity {Y : Atlas} (image : TransversalImage Y) : TransversalImageIdentity :=
  ⟨⟨TransversalImage Y, image⟩, ⟨Y, rfl⟩⟩

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-IDENTITY-AGREES.
theorem transversalImageIdentity_agrees {Y : Atlas} (first second : TransversalImage Y)
    (same : transversalImageIdentity first = transversalImageIdentity second) :
    first = second := eq_of_heq (Sigma.mk.inj (congrArg TransversalImageIdentity.payload same)).2

/-- An action and its certified input travel together through object-index
conversion, so observing the result requires no separately cast argument. -/
structure CoveredMorphismApplication (X Y : Atlas) where
  action : PrimitiveAtlasMorphism X Y
  input : X.CertifiedCoveredElement

-- ALIGN: ATLAS-COVERED-APPLICATION.
def coveredMorphismApplication {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (input : X.CertifiedCoveredElement) : CoveredMorphismApplication X Y :=
  ⟨action, input⟩

-- ALIGN: ATLAS-COVERED-APPLICATION-IMAGE.
def applicationImage {X Y : Atlas} (application : CoveredMorphismApplication X Y) :
    TransversalImage Y := Morphism.mapData (.primitive application.action) application.input.data

/-- Eliminate the covered input at its retained dependent carrier, then evaluate
the very same primitive insertion. This is the public beta rule used by Charter. -/
-- ALIGN: ATLAS-COVERED-APPLICATION-AT.
theorem applicationImageAt {X Y : Atlas} (application : CoveredMorphismApplication X Y)
    (input : X.CertifiedCoveredElement) (retains : input = application.input) :
    applicationImage application = Morphism.mapData (.primitive application.action) input.data := by
  rw [retains]
  rfl

abbrev CoveredMorphismApplicationIdentity := Σ X : Atlas, Σ Y : Atlas, CoveredMorphismApplication X Y

-- ALIGN: ATLAS-COVERED-APPLICATION-IDENTITY.
def coveredMorphismApplicationIdentity {X Y : Atlas} (application : CoveredMorphismApplication X Y) :
    CoveredMorphismApplicationIdentity := ⟨X, Y, application⟩

-- ALIGN: ATLAS-COVERED-APPLICATION-OBSERVATION.
def applicationIdentityImage (identity : CoveredMorphismApplicationIdentity) : TransversalImageIdentity :=
  transversalImageIdentity (applicationImage identity.2.2)

def transportCoveredMorphismApplication {X X' Y Y' : Atlas} (source : X = X') (target : Y = Y')
    (application : CoveredMorphismApplication X Y) : CoveredMorphismApplication X' Y' :=
  source ▸ target ▸ application

-- ALIGN: ATLAS-COVERED-APPLICATION-INDEX.
theorem transportCoveredMorphismApplication_retains {X X' Y Y' : Atlas}
    (source : X = X') (target : Y = Y') (application : CoveredMorphismApplication X Y) :
    let native := transportCoveredMorphismApplication source target application
    coveredMorphismApplicationIdentity native = coveredMorphismApplicationIdentity application ∧
      PrimitiveAtlasMorphism.actionIdentity native.action = PrimitiveAtlasMorphism.actionIdentity application.action ∧
      coveredPageElementIdentity native.input.val = coveredPageElementIdentity application.input.val ∧
      transversalImageIdentity (applicationImage native) = transversalImageIdentity (applicationImage application) ∧
      native.action = (source ▸ target ▸ application.action) ∧
      native.input = (source ▸ application.input) := by
  cases source
  cases target
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Apply the retained insertion to the accepted source datum and keep the
dependent target occurrence with its resulting datum. -/
-- ALIGN: ATLAS-TRANSVERSAL-ACCEPTED-PAYLOAD.
def acceptedTransversalImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    {source : X.toAtlas.Element} (datum : X.AcceptedDatum source.val)
    (image : Morphism.AcceptedImage X Y source) : TransversalImage Y.toAtlas :=
  ⟨image.target, (Y.acceptedCarrierEquiv image.target).symm (image.insertion.map datum)⟩

-- ALIGN: ATLAS-ACTION-TRANSVERSAL-IMAGE.
def actionTransversalImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.AcceptedDatum source.val) : TransversalImage Y.toAtlas :=
  acceptedTransversalImage datum (Morphism.actionAcceptedImage action source)

-- ALIGN: ATLAS-ACTION-TRANSVERSAL-IMAGE-AGREES.
theorem actionTransversalImage_agrees {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.AcceptedDatum source.val) :
    actionTransversalImage action source datum =
      ⟨action.normalized.object source,
        (action.normalized.component source).map ((X.acceptedCarrierEquiv source).symm datum)⟩ := by
  unfold actionTransversalImage
  rw [← Morphism.primitive_acceptedImage]
  simp [acceptedTransversalImage, Morphism.acceptedImage, Morphism.acceptImage,
    Morphism.ownedImage, Morphism.image, DomanialInsertion.reindex,
    Morphism.mapObject, Morphism.component, PrimitiveAtlasMorphism.normalized, normalizedObject]

/-- The raw identity packet retains its occurrence even outside the owning
trace domain; only the supplied datum must belong to its accepted carrier. -/
def identityRawPayload (owner : RawAtlasOwner) (source : PageElement owner.pagination.pages)
    (datum : {value : owner.cellData source.cell // owner.accepts source value = true}) :
    (target : PageElement owner.pagination.pages) × owner.cellData target.cell :=
  ⟨source, ((DomanialInsertion.identity _).map datum).val⟩

-- ALIGN: ATLAS-IDENTITY-TRANSVERSAL-PAYLOAD.
theorem identityTransversalPayload (owner : RawAtlasOwner) (source : PageElement owner.pagination.pages)
    (datum : {value : owner.cellData source.cell // owner.accepts source value = true}) :
    identityRawPayload owner source datum = ⟨source, datum.val⟩ := rfl

theorem identityCertifiedPayload (X : Atlas) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    (⟨(PrimitiveAtlasMorphism.identity X).object source,
      ((PrimitiveAtlasMorphism.identity X).component source).map datum⟩ : X.DataElement) =
      ⟨source, datum⟩ := rfl

-- ALIGN: ATLAS-COMPOSITE-TRANSVERSAL-PAYLOAD.
theorem compositeTransversalPayload {X Y Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    (⟨(PrimitiveAtlasMorphism.comp second first).object source,
      ((PrimitiveAtlasMorphism.comp second first).component source).map datum⟩ : Z.DataElement) =
      ⟨second.object (first.object source).normalize.normalize,
        (second.component (first.object source).normalize.normalize).map
          ((first.component source).map datum)⟩ := rfl

-- ALIGN: ATLAS-NORMALIZED-ACTION-PAYLOAD.
theorem normalizedActionPayload {X Y : Atlas} (action : PrimitiveAtlasMorphism X Y)
    (source : X.Element) (datum : X.cellData source.val.cell) :
    (⟨action.normalized.object source, (action.normalized.component source).map datum⟩ : Y.DataElement) =
      normalizeTransversalImage Y
        ⟨action.object source.normalize, (action.component source.normalize).map datum⟩ := rfl

-- ALIGN: ATLAS-NORMALIZED-COMPOSITE-PAYLOAD.
theorem normalizedCompositePayload {X Y Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    (⟨(PrimitiveAtlasMorphism.comp second first).normalized.object source,
      ((PrimitiveAtlasMorphism.comp second first).normalized.component source).map datum⟩ : Z.DataElement) =
      ⟨second.normalized.object (first.normalized.object source),
        (second.normalized.component (first.normalized.object source)).map
          ((first.normalized.component source).map datum)⟩ := rfl

-- ALIGN: ATLAS-ACTION-TRANSVERSAL-IMAGE-NORMALIZATION.
theorem actionTransversalImage_normalizedInput {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.toAtlas.cellData source.val.cell) :
    actionTransversalImage action source.normalize (X.acceptedCarrierEquiv source.normalize datum) =
      actionTransversalImage action source (X.acceptedCarrierEquiv source datum) := by
  simp only [actionTransversalImage_agrees, Equiv.symm_apply_apply]
  exact Morphism.mapData_normalize (.primitive action) ⟨source, datum⟩

-- ALIGN: ATLAS-COMPOSITE-ACTION-TRANSVERSAL-IMAGE.
theorem compositeActionTransversalImage {SourceOwner MiddleOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation MiddleOwner}
    {Z : AtlasAllocation TargetOwner}
    (second : PrimitiveAtlasMorphism Y.toAtlas Z.toAtlas)
    (first : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.AcceptedDatum source.val) :
    actionTransversalImage (PrimitiveAtlasMorphism.comp second first) source datum =
      actionTransversalImage second (first.normalized.object source)
        (Y.acceptedCarrierEquiv (first.normalized.object source)
          ((first.normalized.component source).map ((X.acceptedCarrierEquiv source).symm datum))) := by
  simp only [actionTransversalImage_agrees, Equiv.symm_apply_apply]
  exact normalizedCompositePayload second first source ((X.acceptedCarrierEquiv source).symm datum)

-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-NORMALIZATION.
theorem materializedTransversalImage_normalizedInput {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.toAtlas.cellData source.val.cell) :
    acceptedTransversalImage (X.acceptedCarrierEquiv source.normalize datum)
        (morphism.acceptedImage source.normalize) =
      acceptedTransversalImage (X.acceptedCarrierEquiv source datum) (morphism.acceptedImage source) := by
  change morphism.mapData ⟨source.normalize, datum⟩ = morphism.mapData ⟨source, datum⟩
  exact morphism.mapData_normalize ⟨source, datum⟩

-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-NORMALIZED-OUTPUT.
theorem materializedTransversalImage_normalizedOutput {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.toAtlas.cellData source.val.cell) :
    normalizeTransversalImage Y.toAtlas
        (acceptedTransversalImage (X.acceptedCarrierEquiv source datum) (morphism.acceptedImage source)) =
      acceptedTransversalImage (X.acceptedCarrierEquiv source datum) (morphism.acceptedImage source) := by
  change normalizeTransversalImage _ (morphism.mapData ⟨source, datum⟩) = morphism.mapData ⟨source, datum⟩
  apply Sigma.ext
  · exact (morphism.mapObject_normalized source).2
  · rfl

-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-VALIDITY.
theorem materializedTransversalImage_valid {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element)
    (datum : X.AcceptedDatum source.val) :
    rawTransversalImageValid Y
      (rawTransversalImage Y (acceptedTransversalImage datum (morphism.acceptedImage source))) = true :=
  rawTransversalImage_valid Y _

-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-MAP.
def mapMaterializedTransversalImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    TransversalImage Y.toAtlas :=
  acceptedTransversalImage (X.acceptedCarrierEquiv image.1 image.2) (morphism.acceptedImage image.1)

theorem mapMaterializedTransversalImage_agrees {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    mapMaterializedTransversalImage morphism image = morphism.mapData image := rfl

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-NORMALIZED-INPUT.
theorem mapMaterializedTransversalImageNormalizedInput {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    rawTransversalImageValid X (rawTransversalImage X (normalizeTransversalImage X.toAtlas image)) = true ∧
      mapMaterializedTransversalImage morphism (normalizeTransversalImage X.toAtlas image) =
        mapMaterializedTransversalImage morphism image :=
  ⟨rawTransversalImage_valid X _, morphism.mapData_normalize image⟩

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-NORMALIZED-OUTPUT.
theorem mapMaterializedTransversalImageNormalizedOutput {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (morphism : Morphism X.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    normalizeTransversalImage Y.toAtlas (mapMaterializedTransversalImage morphism image) =
      mapMaterializedTransversalImage morphism image := by
  exact materializedTransversalImage_normalizedOutput morphism image.1 image.2

/-- Complete owner equality changes only the evidence at the two ends of
an evaluated dependent image. The raw validity conclusion retains both fields. -/
-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-OWNERS.
theorem materializedTransversalImageOwners {SourceOwner TargetOwner : Type}
    (X X' : AtlasAllocation SourceOwner) (Y Y' : AtlasAllocation TargetOwner)
    (sourceOwner : X = X') (targetOwner : Y = Y')
    (morphism : Morphism X.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    let otherImage : TransversalImage X'.toAtlas := sourceOwner ▸ image
    let otherMorphism : Morphism X'.toAtlas Y'.toAtlas := sourceOwner ▸ targetOwner ▸ morphism
    rawTransversalImageValid X' (rawTransversalImage X' otherImage) = true ∧
      HEq (normalizeTransversalImage X.toAtlas image) (normalizeTransversalImage X'.toAtlas otherImage) ∧
      HEq (mapMaterializedTransversalImage morphism image)
        (mapMaterializedTransversalImage otherMorphism otherImage) := by
  cases sourceOwner
  cases targetOwner
  exact ⟨rawTransversalImage_valid X image, HEq.rfl, HEq.rfl⟩

-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-TRANSVERSAL-IMAGE.
theorem materializedIdentityTransversalImage {Owner : Type} {X : AtlasAllocation Owner}
    (morphism : Morphism X.toAtlas X.toAtlas) (identity : morphism.isIdentity = true)
    (image : TransversalImage X.toAtlas) :
    mapMaterializedTransversalImage morphism image = normalizeTransversalImage X.toAtlas image := by
  cases morphism <;> simp_all [Morphism.isIdentity]
  rfl

-- ALIGN: ATLAS-MATERIALIZED-COMPOSITE-TRANSVERSAL-IMAGE.
theorem materializedCompositeTransversalImage {SourceOwner MiddleOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation MiddleOwner}
    {Z : AtlasAllocation TargetOwner} (second : Morphism Y.toAtlas Z.toAtlas)
    (first : Morphism X.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    mapMaterializedTransversalImage (.composite second first) image =
      mapMaterializedTransversalImage second (mapMaterializedTransversalImage first image) := rfl

/-- The materialized identity retains the original native datum while
normalizing its occurrence. No decoded replacement is introduced. -/
theorem rawMaterializedIdentityTransversalImage {Owner : Type} (owner : AtlasAllocation Owner)
    (morphism : Morphism owner.toAtlas owner.toAtlas) (identity : morphism.isIdentity = true)
    (image : RawTransversalImage owner)
    (valid : rawTransversalImageValid owner image = true)
    (payload : owner.toAtlas.pages.payloadMatches image.1) :
    rawTransversalImage owner (mapMaterializedTransversalImage morphism
      (transversalImageOfRaw owner image valid payload)) =
        normalizeRawTransversalImage owner image := by
  rw [materializedIdentityTransversalImage morphism identity,
    normalizeTransversalImage_ofRaw]

/-- Passing the erased intermediate pair to the next owning stage gives the
same complete raw result as materializing the composite. -/
theorem rawMaterializedCompositeTransversalImage {SourceOwner MiddleOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} (Y : AtlasAllocation MiddleOwner)
    (Z : AtlasAllocation TargetOwner)
    (second : Morphism Y.toAtlas Z.toAtlas) (first : Morphism X.toAtlas Y.toAtlas)
    (image : RawTransversalImage X)
    (valid : rawTransversalImageValid X image = true)
    (payload : X.toAtlas.pages.payloadMatches image.1) :
    let input := transversalImageOfRaw X image valid payload
    let middle := mapMaterializedTransversalImage first input
    rawTransversalImage Z (mapMaterializedTransversalImage (.composite second first) input) =
      rawTransversalImage Z (mapMaterializedTransversalImage second
        (transversalImageOfRaw Y (rawTransversalImage Y middle)
          (rawTransversalImage_valid Y middle) (rawTransversalImage_payload Y middle))) := by
  dsimp only
  rw [transversalImageOfRaw_raw]
  rfl

def transversalImage {X Y : Atlas} (ordered : OrderedTransposal X Y)
    (covered : X.CertifiedCoveredElement) : TransversalImage Y :=
  ordered.underlying.hom.mapData covered.data

-- ALIGN: ATLAS-NATIVE-COVERED-IMAGE-VALIDITY.
theorem transversalImageValidAtTarget {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (ordered : OrderedTransposal X.toAtlas Y.toAtlas)
    (covered : X.toAtlas.CertifiedCoveredElement) :
    rawTransversalImageValid Y (rawTransversalImage Y (transversalImage ordered covered)) = true :=
  rawTransversalImage_valid Y _

-- ALIGN: ATLAS-ORDERED-COVERED-APPLICATION.
theorem orderedApplicationImageAgrees {X Y : Atlas} (application : CoveredMorphismApplication X Y)
    (ordered : OrderedTransposal X Y)
    (agrees : ∀ source, ordered.underlying.hom.materialize.image source =
      Morphism.image (.primitive application.action) source) :
    transversalImage ordered application.input = applicationImage application := by
  exact congrArg (fun image : Morphism.Image X Y application.input.data.1 =>
    (⟨image.1, image.2.map application.input.data.2⟩ : Y.DataElement)) (agrees application.input.data.1)

def transversalImageFor {X X' Y Y' : Atlas} (source : X = X') (target : Y = Y')
    (ordered : OrderedTransposal X' Y') (covered : X.CertifiedCoveredElement) :
    TransversalImage Y := target.symm ▸ transversalImage ordered (source ▸ covered)

-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IMAGE.
theorem transversalImageFor_identity {X X' Y Y' : Atlas} (source : X = X') (target : Y = Y')
    (ordered : OrderedTransposal X' Y') (covered : X.CertifiedCoveredElement) :
    transversalImageIdentity (transversalImageFor source target ordered covered) =
      transversalImageIdentity (transversalImage ordered (source ▸ covered)) := by
  cases target
  rfl

-- ALIGN: ATLAS-PRIMITIVE-COVERED-APPLICATION.
theorem primitiveApplicationImageAgrees {X X' Y Y' : Atlas}
    (source : X = X') (target : Y = Y') (action : PrimitiveAtlasMorphism X Y)
    (ordered : OrderedTransposal X' Y')
    (retains : ordered.underlying.hom = .primitive (.primitive (source ▸ target ▸ action)))
    (input : X.CertifiedCoveredElement) :
    transversalImageFor source target ordered input =
      applicationImage (coveredMorphismApplication action input) := by
  cases source
  cases target
  apply orderedApplicationImageAgrees (coveredMorphismApplication action input) ordered
  intro occurrence
  rw [retains]
  rfl

-- ALIGN: ATLAS-NATIVE-INDEX-IMAGE-VALIDITY.
theorem transversalImageForValid {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    {X' Y' : Atlas} (source : X.toAtlas = X') (target : Y.toAtlas = Y')
    (ordered : OrderedTransposal X' Y') (covered : X.toAtlas.CertifiedCoveredElement) :
    rawTransversalImageValid Y
      (rawTransversalImage Y (transversalImageFor source target ordered covered)) = true :=
  rawTransversalImage_valid Y _

-- ALIGN: ATLAS-NATIVE-IMAGE-UNINDEX.
def unindexValidTransversalImage {Y Y' : Atlas} (same : Y = Y')
    (image : TransversalImage Y') : TransversalImage Y := same.symm ▸ image

theorem unindexValidTransversalImage_retains {Owner : Type} (Y : AtlasAllocation Owner)
    {Y' : Atlas} (same : Y.toAtlas = Y') (image : TransversalImage Y') :
    rawTransversalImageValid Y (rawTransversalImage Y (unindexValidTransversalImage same image)) = true ∧
      transversalImageIdentity (unindexValidTransversalImage same image) = transversalImageIdentity image := by
  cases same
  exact ⟨rawTransversalImage_valid Y image, rfl⟩

-- ALIGN: ATLAS-TRANSVERSAL-ACCEPTED-IMAGE.
theorem transversalImage_accepted {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (ordered : OrderedTransposal X.toAtlas Y.toAtlas)
    (covered : X.toAtlas.CertifiedCoveredElement) :
    transversalImage ordered covered =
      acceptedTransversalImage (X.acceptedCarrierEquiv covered.data.1 covered.data.2)
        (ordered.acceptedImage covered.data.1) := rfl

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE.
def withTransversalImage {X Y : Atlas} {Result : Sort*} (ordered : OrderedTransposal X Y)
    (covered : X.CertifiedCoveredElement)
    (useImage : (target : Y.Element) → Y.cellData target.val.cell → Result) : Result :=
  let image := transversalImage ordered covered
  useImage image.1 image.2

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-WITNESS.
def transversalImageWitnessCovers (Y : Atlas) (image : TransversalImage Y)
    (witness : Y.CoverageWitness) : Bool :=
  Y.coverageWitnessCovers image.1 image.2 witness

-- ALIGN: ATLAS-COVERED-TRANSVERSAL-IMAGE.
def coveredTransversalImage {Y : Atlas} (covered : Y.CoveredPageElement) : TransversalImage Y :=
  ⟨covered.source, covered.datum⟩

-- ALIGN: ATLAS-COVER-TRANSVERSAL-IMAGE.
def coverTransversalImage (Y : Atlas) (image : TransversalImage Y)
    (witness : Y.CoverageWitness)
    (covers : transversalImageWitnessCovers Y image witness = true) : Y.CertifiedCoveredElement :=
  Y.atlasCoveredByWitness image.1 image.2 witness covers

theorem coverTransversalImage_image (Y : Atlas) (image : TransversalImage Y)
    (witness : Y.CoverageWitness)
    (covers : transversalImageWitnessCovers Y image witness = true) :
    coveredTransversalImage (coverTransversalImage Y image witness covers).val = image := rfl

theorem coverTransversalImage_witness (Y : Atlas) (image : TransversalImage Y)
    (witness : Y.CoverageWitness)
    (covers : transversalImageWitnessCovers Y image witness = true) :
    (coverTransversalImage Y image witness covers).val.witness = witness := rfl

/-- Certifying and covering a native image preserves both fields of the
original dependent pair and the exact supplied coverage witness. -/
theorem coverTransversalImage_ofRaw {Owner : Type} (owner : AtlasAllocation Owner)
    (image : RawTransversalImage owner)
    (valid : rawTransversalImageValid owner image = true)
    (payload : owner.toAtlas.pages.payloadMatches image.1)
    (witness : owner.toAtlas.CoverageWitness)
    (covers : transversalImageWitnessCovers owner.toAtlas
      (transversalImageOfRaw owner image valid payload) witness = true) :
    let covered := coverTransversalImage owner.toAtlas
      (transversalImageOfRaw owner image valid payload) witness covers
    rawTransversalImage owner (coveredTransversalImage covered.val) = image ∧
      covered.val.witness = witness := by
  exact ⟨rawTransversalImage_ofRaw owner image valid payload, rfl⟩

-- ALIGN: ATLAS-COVERED-TRANSVERSAL-IMAGE-WITNESS.
theorem coveredTransversalImageWitness (Y : Atlas) (covered : Y.CertifiedCoveredElement) :
    transversalImageWitnessCovers Y (coveredTransversalImage covered.val)
      covered.val.witness = true ∧
    transversalImageWitnessCovers Y
      (normalizeTransversalImage Y (coveredTransversalImage covered.val))
      covered.val.witness = true :=
  ⟨covered.property.2,
    (Y.coverageWitnessNormalized covered.val.source covered.val.datum covered.val.witness).symm.trans
      covered.property.2⟩

/- The materialized primitive evaluates the same complete accepted input as
the covered application, preserving both fields of its dependent image. -/
-- ALIGN: ATLAS-MATERIALIZED-COVERED-APPLICATION.
theorem materializedApplicationImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (input : X.toAtlas.CertifiedCoveredElement) :
    rawTransversalImageValid X (rawTransversalImage X (coveredTransversalImage input.val)) = true ∧
      mapMaterializedTransversalImage (.primitive action) (coveredTransversalImage input.val) =
        applicationImage (coveredMorphismApplication action input) := by
  exact ⟨rawTransversalImage_valid X _, rfl⟩

-- ALIGN: ATLAS-TRANSVERSAL-IMAGE-COVERAGE.
def transversalImageCovered {X Y : Atlas} (ordered : OrderedTransposal X Y)
    (covered : X.CertifiedCoveredElement) (witness : Y.CoverageWitness) : Bool :=
  transversalImageWitnessCovers Y (transversalImage ordered covered) witness

private theorem normalizeImage_fromSemanticData (X : Atlas) (source : X.SemanticDataElement) :
    normalizeTransversalImage X (fromSemanticData X source) = fromSemanticData X source := by
  apply Sigma.ext
  · exact FolioData.ValidElement.normalize_fromFinite X.pages source.1
  · rfl

private theorem mapData_finite {X Y : Atlas} (f : Morphism X Y) (source : X.DataElement) :
    f.mapData source = fromSemanticData Y
      (mapSemanticData f.finiteSemantics (toSemanticData X source)) := by
  rw [Morphism.mapData_interpretation, fromSemanticData_toSemanticData]
  exact (f.mapData_normalize source).symm

/-- Equality of interpreted arrows gives equality of their complete normalized
dependent outputs. It does not equate arbitrary raw inverse callbacks. -/
theorem mapData_finite_congr {X Y : Atlas} (f g : Morphism X Y)
    (same : f.finiteSemantics = g.finiteSemantics) (source : X.DataElement) :
    f.mapData source = g.mapData source := by
  rw [mapData_finite f, mapData_finite g, same]

theorem symbolicMaterializedImage_composite {X M Y : Atlas}
    (first : Hom X M) (second : Hom M Y) (image : X.DataElement) :
    (Hom.materialize (AtlasHom.composeAtlasHoms second first)).mapData image =
      second.materialize.mapData (first.materialize.mapData image) := by
  apply mapData_finite_congr (Hom.materialize (AtlasHom.composeAtlasHoms second first))
    (.composite second.materialize first.materialize)
  change (Hom.materialize (AtlasHom.composeAtlasHoms second first)).finiteSemantics =
    first.materialize.finiteSemantics ≫ second.materialize.finiteSemantics
  rw [← Hom.finiteSemantics_materialize, ← Hom.finiteSemantics_materialize,
    ← Hom.finiteSemantics_materialize]
  exact Hom.finiteSemantics_compose second first

-- ALIGN: ATLAS-COVERED-IMAGE-VALIDITY.
theorem coveredTransversalImageValid {Owner : Type} (X : AtlasAllocation Owner)
    (covered : X.toAtlas.CertifiedCoveredElement) :
    rawTransversalImageValid X (rawTransversalImage X (coveredTransversalImage covered.val)) = true :=
  rawTransversalImage_valid X _

-- ALIGN: ATLAS-ORDERED-MATERIALIZED-IMAGE.
theorem orderedMaterializedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (ordered : OrderedTransposal X.toAtlas Y.toAtlas) (covered : X.toAtlas.CertifiedCoveredElement) :
    transversalImage ordered covered =
      mapMaterializedTransversalImage ordered.underlying.hom.materialize (coveredTransversalImage covered.val) ∧
    rawTransversalImageValid Y (rawTransversalImage Y (transversalImage ordered covered)) = true ∧
    normalizeTransversalImage Y.toAtlas (transversalImage ordered covered) = transversalImage ordered covered :=
  ⟨rfl, rawTransversalImage_valid Y _,
    mapMaterializedTransversalImageNormalizedOutput ordered.underlying.hom.materialize covered.data⟩

-- ALIGN: ATLAS-ORDERED-MATERIALIZED-INDEX-IMAGE.
theorem orderedMaterializedImageFor {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    {NativeSource NativeTarget : Atlas} (source : X.toAtlas = NativeSource)
    (target : Y.toAtlas = NativeTarget) (ordered : OrderedTransposal NativeSource NativeTarget)
    (covered : X.toAtlas.CertifiedCoveredElement) :
    let morphism : Morphism X.toAtlas Y.toAtlas := source.symm ▸ target.symm ▸ ordered.underlying.hom.materialize
    transversalImageFor source target ordered covered =
      mapMaterializedTransversalImage morphism (coveredTransversalImage covered.val) ∧
    normalizeTransversalImage Y.toAtlas (transversalImageFor source target ordered covered) =
      transversalImageFor source target ordered covered := by
  cases source
  cases target
  exact ⟨(orderedMaterializedImage ordered covered).1, (orderedMaterializedImage ordered covered).2.2⟩

/-- The retained arrow certifies the normalized complete image of every result.
The covered value itself keeps the selected coverage witness. -/
structure CoveredActionData (X Y : Atlas) where
  witness : AtlasWitness
  witness_owner : atlasWitnessOwner witness = atlasOwner X
  hom : Hom X Y
  forward : X.CertifiedCoveredElement → Y.CertifiedCoveredElement
  image : ∀ source, normalizeTransversalImage Y (coveredTransversalImage (forward source).val) =
    hom.materialize.mapData source.data

-- ALIGN: ATLAS-COVERED-ACTION-COMPOSITION.
def composeCoveredActionData {X M Y : Atlas} (second : CoveredActionData M Y)
    (first : CoveredActionData X M) : CoveredActionData X Y where
  witness := first.witness
  witness_owner := first.witness_owner
  hom := AtlasHom.composeAtlasHoms second.hom first.hom
  forward := second.forward ∘ first.forward
  image source := by
    change normalizeTransversalImage Y (coveredTransversalImage (second.forward (first.forward source)).val) = _
    rw [second.image]
    rw [← second.hom.materialize.mapData_normalize (first.forward source).data]
    change second.hom.materialize.mapData
      (normalizeTransversalImage M (coveredTransversalImage (first.forward source).val)) = _
    rw [first.image]
    exact (symbolicMaterializedImage_composite first.hom second.hom source.data).symm

theorem composeCoveredActionData_retains {X M Y : Atlas}
    (second : CoveredActionData M Y) (first : CoveredActionData X M) :
    (composeCoveredActionData second first).witness = first.witness ∧
      (composeCoveredActionData second first).hom = AtlasHom.composeAtlasHoms second.hom first.hom ∧
      (composeCoveredActionData second first).forward = second.forward ∘ first.forward :=
  ⟨rfl, rfl, rfl⟩

/-- A primitive action stores the law of its exact image with the callback. -/
structure TransversalAction (X Y : Atlas) where
  ordered : OrderedTransposal X Y
  preserves : (c : X.CertifiedCoveredElement) →
    {w : Y.CoverageWitness // w.Valid ∧ transversalImageCovered ordered c w = true}

-- ALIGN: ATLAS-TRANSVERSAL-PRIMITIVE-COVERED.
def mapTransversalAction {X Y : Atlas} (action : TransversalAction X Y)
    (covered : X.CertifiedCoveredElement) : Y.CertifiedCoveredElement :=
  let witness := action.preserves covered
  let image := transversalImage action.ordered covered
  coverTransversalImage Y image witness.val witness.property.2

theorem mapTransversalAction_image {X Y : Atlas} (action : TransversalAction X Y)
    (covered : X.CertifiedCoveredElement) :
    coveredTransversalImage (mapTransversalAction action covered).val =
      transversalImage action.ordered covered := rfl

theorem mapTransversalAction_valid {X Y : Atlas} (action : TransversalAction X Y)
    (covered : X.CertifiedCoveredElement) :
    Y.coveredPageElementValid (mapTransversalAction action covered).val = true :=
  (mapTransversalAction action covered).property.2

theorem mapTransversalAction_witness {X Y : Atlas} (action : TransversalAction X Y)
    (covered : X.CertifiedCoveredElement) :
    (mapTransversalAction action covered).val.witness = (action.preserves covered).val := rfl

/-- Carrier reindexing retains the primitive action as one dependent record. -/
def nativeTransversalAction {X Y : Atlas} (action : TransversalAction X Y) : TransversalAction X Y := action

def primitiveCoveredAction {X Y : Atlas} (action : TransversalAction X Y) : CoveredActionData X Y where
  witness := atlasWitness X
  witness_owner := rfl
  hom := (nativeTransversalAction action).ordered.underlying.hom
  forward := mapTransversalAction (nativeTransversalAction action)
  image source := by
    change normalizeTransversalImage _ (action.ordered.underlying.hom.materialize.mapData source.data) = _
    apply Sigma.ext
    · exact (action.ordered.underlying.hom.materialize.mapObject_normalized source.data.1).2
    · rfl

inductive Transversal : Atlas → Atlas → Type 2
  | primitive {X Y} (action : TransversalAction X Y) : Transversal X Y
  | identity {X} : Transversal X X
  | composite {X Y Z} : Transversal Y Z → Transversal X Y → Transversal X Z

def atlasTransversal {X Y : Atlas} (ordered : OrderedTransposal X Y)
    (preserves : (c : X.CertifiedCoveredElement) →
      {w : Y.CoverageWitness // w.Valid ∧ transversalImageCovered ordered c w = true}) : Transversal X Y :=
  .primitive ⟨ordered, preserves⟩

/-- Resolve the owner for the entire operation before consuming a source.
Identity retains its caller's owner; a mapped operation certifies every result
for the same target Atlas, including when followed by identity. -/
inductive TransversalCoveredAction : Atlas → Atlas → Type 2
  | unchanged {X} : TransversalCoveredAction X X
  | mapped {X Y} (action : CoveredActionData X Y) : TransversalCoveredAction X Y

def TransversalCoveredAction.includedHom {X Y : Atlas} : TransversalCoveredAction X Y → Hom X Y
  | .unchanged => .identity
  | .mapped action => action.hom

def TransversalCoveredAction.resolve {X Y : Atlas} :
    TransversalCoveredAction X Y → X.CertifiedCoveredElement → Y.CertifiedCoveredElement
  | .unchanged => id
  | .mapped action => action.forward

def TransversalCoveredAction.comp {X Y Z : Atlas} :
    TransversalCoveredAction Y Z → TransversalCoveredAction X Y → TransversalCoveredAction X Z
  | .unchanged, first => first
  | .mapped second, .unchanged => .mapped second
  | .mapped second, .mapped first => .mapped (composeCoveredActionData second first)

-- ALIGN: ATLAS-TRANSVERSAL-COVERED-COMPOSITION-HOM.
theorem TransversalCoveredAction.comp_hom {X Y Z : Atlas}
    (second : TransversalCoveredAction Y Z) (first : TransversalCoveredAction X Y) :
    (second.comp first).includedHom = AtlasHom.composeAtlasHoms second.includedHom first.includedHom := by
  cases second <;> cases first <;> simp [comp, includedHom, composeCoveredActionData]

theorem TransversalCoveredAction.resolve_comp {X Y Z : Atlas}
    (second : TransversalCoveredAction Y Z) (first : TransversalCoveredAction X Y)
    (source : X.CertifiedCoveredElement) :
    (comp second first).resolve source = second.resolve (first.resolve source) := by
  cases second with
  | unchanged => rfl
  | mapped forward => cases first <;> rfl

theorem TransversalCoveredAction.resolve_image {X Y : Atlas} (action : TransversalCoveredAction X Y)
    (source : X.CertifiedCoveredElement) :
    normalizeTransversalImage Y (coveredTransversalImage (action.resolve source).val) =
      action.includedHom.materialize.mapData source.data := by
  cases action with
  | unchanged => rfl
  | mapped operation => exact operation.image source

-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ACTION.
def transversalCoveredAction {X Y : Atlas} : Transversal X Y → TransversalCoveredAction X Y
  | .identity => .unchanged
  | .primitive action => .mapped (primitiveCoveredAction action)
  | .composite second first =>
      .comp (transversalCoveredAction second) (transversalCoveredAction first)

namespace Transversal

def underlying {X Y : Atlas} : Transversal X Y → OrderedTransposal X Y
  | .primitive action => action.ordered
  | .identity => .identity
  | .composite second first => OrderedTransposal.comp second.underlying first.underlying

-- ALIGN: ATLAS-TRANSVERSAL-COVERED-HOM.
theorem coveredAction_hom {X Y : Atlas} (arrow : Transversal X Y) :
    (transversalCoveredAction arrow).includedHom = arrow.underlying.underlying.hom := by
  induction arrow with
  | identity => rfl
  | primitive action => rfl
  | composite second first ih₂ ih₁ =>
      change ((transversalCoveredAction second).comp (transversalCoveredAction first)).includedHom = _
      rw [TransversalCoveredAction.comp_hom, ih₂, ih₁]
      exact (OrderedTransposal.comp_hom second.underlying first.underlying).symm

end Transversal

/-- The retained materialized morphism determines the complete normalized image. -/
def CoveredImageAgrees {X Y : Atlas} (morphism : Morphism X Y)
    (forward : X.CertifiedCoveredElement → Y.CertifiedCoveredElement) : Prop :=
  ∀ source, normalizeTransversalImage Y (coveredTransversalImage (forward source).val) =
    morphism.mapData source.data

/-- A consumer retains its materialized arrow and the complete callback law
while its carrier indices change. -/
structure CoveredActionConsumer (X Y : Atlas) (Result : Sort*) where
  morphism : Morphism X Y
  use : (forward : X.CertifiedCoveredElement → Y.CertifiedCoveredElement) →
    CoveredImageAgrees morphism forward → Result

def coveredActionConsumer {X Y : Atlas} {Result : Sort*} (morphism : Morphism X Y)
    (use : (forward : X.CertifiedCoveredElement → Y.CertifiedCoveredElement) →
      CoveredImageAgrees morphism forward → Result) : CoveredActionConsumer X Y Result :=
  ⟨morphism, use⟩

def transportCoveredConsumer {X Y Y' : Atlas} {Result : Sort*}
    (target : Y = Y') (consumer : CoveredActionConsumer X Y Result) :
    CoveredActionConsumer X Y' Result := target ▸ consumer

-- ALIGN: ATLAS-COVERED-CONSUMER-TARGET-TRANSPORT.
theorem transportCoveredConsumer_retains {X Y Y' : Atlas} {Result : Sort*}
    (target : Y = Y') (consumer : CoveredActionConsumer X Y Result)
    (forward : X.CertifiedCoveredElement → Y.CertifiedCoveredElement)
    (law : CoveredImageAgrees consumer.morphism forward) :
    HEq (transportCoveredConsumer target consumer).morphism consumer.morphism ∧
      (transportCoveredConsumer target consumer).use (target ▸ forward)
        (by cases target; exact law) = consumer.use forward law := by
  cases target
  exact ⟨HEq.rfl, rfl⟩

def nativeCoveredConsumer {X X' Y Y' : Atlas} {Result : Sort*}
    (source : X = X') (target : Y = Y') (consumer : CoveredActionConsumer X Y Result) :
    CoveredActionConsumer X' Y' Result := source ▸ target ▸ consumer

-- ALIGN: ATLAS-COVERED-CONSUMER-NATIVE-TRANSPORT.
theorem nativeCoveredConsumer_retains {X X' Y Y' : Atlas} {Result : Sort*}
    (source : X = X') (target : Y = Y') (consumer : CoveredActionConsumer X Y Result)
    (forward : X.CertifiedCoveredElement → Y.CertifiedCoveredElement)
    (law : CoveredImageAgrees consumer.morphism forward) :
    HEq (nativeCoveredConsumer source target consumer).morphism consumer.morphism ∧
      (nativeCoveredConsumer source target consumer).use (source ▸ target ▸ forward)
        (by cases source; cases target; exact law) = consumer.use forward law := by
  cases source
  cases target
  exact ⟨HEq.rfl, rfl⟩

-- ALIGN: ATLAS-COVERED-CONSUMER-IDENTITY-ELIMINATION.
def useIdentityCoveredAction {X : Atlas} {Result : Sort*}
    (consumer : CoveredActionConsumer X X Result) (same : consumer.morphism = .identity) : Result :=
  consumer.use id (by intro source; rw [same]; rfl)

-- ALIGN: ATLAS-COVERED-CONSUMER-MAPPED-ELIMINATION.
def useMappedCoveredAction {X Y : Atlas} {Result : Sort*}
    (consumer : CoveredActionConsumer X Y Result) (action : CoveredActionData X Y)
    (same : consumer.morphism = action.hom.materialize) : Result :=
  consumer.use action.forward (by intro source; rw [same]; exact action.image source)

def CoveredActionConsumer.apply {X Y : Atlas} {Result : Sort*}
    (consumer : CoveredActionConsumer X Y Result) (action : TransversalCoveredAction X Y)
    (same : consumer.morphism = action.includedHom.materialize) : Result :=
  consumer.use action.resolve (by intro source; rw [same]; exact action.resolve_image source)

theorem CoveredActionConsumer.apply_identity {X : Atlas} {Result : Sort*}
    (consumer : CoveredActionConsumer X X Result) (same : consumer.morphism = .identity) :
    consumer.apply .unchanged same = useIdentityCoveredAction consumer same := rfl

theorem CoveredActionConsumer.apply_mapped {X Y : Atlas} {Result : Sort*}
    (consumer : CoveredActionConsumer X Y Result) (action : CoveredActionData X Y)
    (same : consumer.morphism = action.hom.materialize) :
    consumer.apply (.mapped action) same = useMappedCoveredAction consumer action same := rfl

-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ACTION-ELIMINATION.
def withAtlasTransversalCoveredAction {X Y : Atlas} {Result : Sort*}
    (f : Transversal X Y)
    (useAction : (X.CertifiedCoveredElement → Y.CertifiedCoveredElement) → Result) : Result :=
  (coveredActionConsumer f.underlying.underlying.hom.materialize (fun forward _ => useAction forward)).apply
    (transversalCoveredAction f) (congrArg Hom.materialize f.coveredAction_hom.symm)

-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ELIMINATION.
def withAtlasTransversalCoveredImage {X Y : Atlas} {Result : Sort*}
    (f : Transversal X Y) (covered : X.CertifiedCoveredElement)
    (useImage : Y.CertifiedCoveredElement → Result) : Result :=
  withAtlasTransversalCoveredAction f (fun forward => useImage (forward covered))

namespace Transversal

/-- Retain coverage primitives themselves, including those whose included
native operation is an identity. -/
def coverageSyntax {X Y : Atlas} : Transversal X Y → AtlasHom TransversalAction X Y
  | .primitive action => .primitive action
  | .identity => .identity
  | .composite second first => .composite second.coverageSyntax first.coverageSyntax

-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE-SOURCE-OWNER.
def coverageSourceOwner {X Y : Atlas} (arrow : Transversal X Y) : Option AtlasOwner :=
  TransposalPath.sourceOwner (fun {X _} _ => atlasOwner X) arrow.coverageSyntax

-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE-TARGET-OWNER.
def coverageTargetOwner {X Y : Atlas} (arrow : Transversal X Y) : Option AtlasOwner :=
  TransposalPath.targetOwner (fun {_ Y} _ => atlasOwner Y) arrow.coverageSyntax

def CoverageCompatible {X Y : Atlas} (arrow : Transversal X Y) : Prop :=
  TransposalPath.OwnersCompatible (fun {X _} _ => atlasOwner X)
    (fun {_ Y} _ => atlasOwner Y) arrow.coverageSyntax

-- ALIGN: ATLAS-TRANSVERSAL-COVERED-TARGET-OWNER.
def coveredTargetOwner {X Y : Atlas} (owner : AtlasOwner) (arrow : Transversal X Y) : AtlasOwner :=
  arrow.coverageTargetOwner.getD owner

def CoverageOwnedBy {X Y : Atlas} (owner : AtlasOwner) (arrow : Transversal X Y) : Prop :=
  arrow.CoverageCompatible ∧
    (arrow.coverageSourceOwner = none ∨ arrow.coverageSourceOwner = some owner)

/-- Atlas indices fix the retained coverage owners. Only a tree of structural
identities has no stored owners, in which case its two Atlas indices agree. -/
theorem coverage_indexed_owners {X Y : Atlas} (arrow : Transversal X Y) :
    arrow.CoverageCompatible ∧
      ((arrow.coverageSourceOwner = none ∧ arrow.coverageTargetOwner = none ∧ X = Y) ∨
        (arrow.coverageSourceOwner = some (atlasOwner X) ∧
          arrow.coverageTargetOwner = some (atlasOwner Y))) := by
  induction arrow with
  | primitive action => exact ⟨trivial, Or.inr ⟨rfl, rfl⟩⟩
  | identity => exact ⟨trivial, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | composite second first ih₂ ih₁ =>
      rcases ih₁ with ⟨c₁, h₁⟩
      rcases ih₂ with ⟨c₂, h₂⟩
      rcases h₁ with ⟨s₁, t₁, rfl⟩ | ⟨s₁, t₁⟩ <;>
        rcases h₂ with ⟨s₂, t₂, rfl⟩ | ⟨s₂, t₂⟩ <;>
        simp_all [CoverageCompatible, coverageSourceOwner, coverageTargetOwner,
          coverageSyntax, TransposalPath.OwnersCompatible,
          TransposalPath.sourceOwner, TransposalPath.targetOwner]

theorem coverage_owned {X Y : Atlas} (arrow : Transversal X Y) :
    arrow.CoverageOwnedBy (atlasOwner X) ∧
      arrow.coveredTargetOwner (atlasOwner X) = atlasOwner Y := by
  rcases arrow.coverage_indexed_owners with ⟨compatible, empty | retained⟩
  · rcases empty with ⟨source, target, rfl⟩
    exact ⟨⟨compatible, Or.inl source⟩, by simp [coveredTargetOwner, target]⟩
  · exact ⟨⟨compatible, Or.inr retained.1⟩, by simp [coveredTargetOwner, retained.2]⟩

-- ALIGN: ATLAS-TRANSVERSAL-CONSTRUCTOR-OWNERS.
theorem constructor_owners {X Y : Atlas} (ordered : OrderedTransposal X Y)
    (preserves : (c : X.CertifiedCoveredElement) →
      {w : Y.CoverageWitness // w.Valid ∧ transversalImageCovered ordered c w = true}) :
    (atlasTransversal ordered preserves).underlying = ordered ∧
      Hom.SymbolicOwned (atlasWitness X) ordered.underlying.hom ∧
      Hom.targetOwner (atlasWitness X) ordered.underlying.hom = atlasOwner Y := by
  refine ⟨rfl, Hom.indexed_owned _, ?_⟩
  rw [← Hom.targetWitness_owner, Hom.targetWitness_eq _ _ rfl]
  rfl

-- ALIGN: ATLAS-TRANSVERSAL-INCLUDED-HOM-OWNERS.
theorem hom_owned {X Y : Atlas} (arrow : Transversal X Y) :
    Hom.SymbolicOwned (atlasWitness X) arrow.underlying.underlying.hom ∧
      Hom.targetOwner (atlasWitness X) arrow.underlying.underlying.hom = atlasOwner Y := by
  refine ⟨Hom.indexed_owned _, ?_⟩
  rw [← Hom.targetWitness_owner, Hom.targetWitness_eq _ _ rfl]
  rfl

-- ALIGN: ATLAS-TRANSVERSAL-INCLUDED-HOM-OBJECT.
theorem hom_objects {X Y : Atlas} (arrow : Transversal X Y) (source : X.TransposalElement) :
    arrow.underlying.mapObject source =
      TransposalElement.mapHom arrow.underlying.underlying.hom source :=
  arrow.underlying.underlying.object_eq source

def mapCovered {X Y : Atlas} (f : Transversal X Y)
    (c : X.CertifiedCoveredElement) : Y.CertifiedCoveredElement :=
  (transversalCoveredAction f).resolve c

theorem mapCovered_composite {X Y Z : Atlas} (second : Transversal Y Z) (first : Transversal X Y)
    (c : X.CertifiedCoveredElement) :
    (composite second first).mapCovered c = second.mapCovered (first.mapCovered c) :=
  TransversalCoveredAction.resolve_comp (transversalCoveredAction second) (transversalCoveredAction first) c

theorem withCoveredImage_agrees {X Y : Atlas} {Result : Sort*} (f : Transversal X Y)
    (c : X.CertifiedCoveredElement) (useImage : Y.CertifiedCoveredElement → Result) :
    withAtlasTransversalCoveredImage f c useImage = useImage (f.mapCovered c) := rfl

/-- Coverage callbacks may choose different witnesses, but the dependent image
is determined by the source cell and datum. -/
theorem mapCovered_data_congr {X Y : Atlas} (f : Transversal X Y)
    (left right : X.CertifiedCoveredElement) (same : left.data = right.data) :
    (f.mapCovered left).data = (f.mapCovered right).data := by
  induction f with
  | identity => exact same
  | primitive action =>
      change action.ordered.underlying.hom.mapData left.data =
        action.ordered.underlying.hom.mapData right.data
      rw [same]
  | composite second first ih₂ ih₁ =>
      rw [mapCovered_composite, mapCovered_composite]
      exact ih₂ _ _ (ih₁ left right same)

theorem underlying_composite {X Y Z : Atlas} (second : Transversal Y Z) (first : Transversal X Y) :
    (composite second first).underlying.underlying.hom.finiteSemantics =
      first.underlying.underlying.hom.finiteSemantics ≫ second.underlying.underlying.hom.finiteSemantics :=
  congrArg Subtype.val (OrderedTransposal.toSemantics_comp second.underlying first.underlying)

-- ALIGN: ATLASHOM-COMPOSITE-TRANSVERSAL-IMAGE.
theorem symbolicCompositeTransversalImage {SourceOwner MiddleOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {M : AtlasAllocation MiddleOwner}
    {Y : AtlasAllocation TargetOwner} (first : Hom X.toAtlas M.toAtlas)
    (second : Hom M.toAtlas Y.toAtlas) (image : TransversalImage X.toAtlas) :
    mapMaterializedTransversalImage (Hom.materialize (AtlasHom.composeAtlasHoms second first)) image =
      mapMaterializedTransversalImage second.materialize (mapMaterializedTransversalImage first.materialize image) :=
  symbolicMaterializedImage_composite first second image

/-- Structural identity retains a possibly padded occurrence in the covered
record. Normalizing that occurrence, without changing its datum, gives the
native image for every primitive, identity and composite. -/
theorem mapCovered_nativeImage {X Y : Atlas} (f : Transversal X Y)
    (covered : X.CertifiedCoveredElement) :
    normalizeTransversalImage Y (coveredTransversalImage (f.mapCovered covered).val) =
      transversalImage f.underlying covered := by
  change normalizeTransversalImage Y
    (coveredTransversalImage ((transversalCoveredAction f).resolve covered).val) =
      f.underlying.underlying.hom.materialize.mapData covered.data
  rw [TransversalCoveredAction.resolve_image, coveredAction_hom]

/-- The public operation eliminator supplies one map whose complete image law
holds for every covered input, including padded structural identities. -/
-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ACTION-IMAGE.
theorem withCoveredAction_nativeImage {X Y : Atlas} (f : Transversal X Y) :
    withAtlasTransversalCoveredAction f (fun forward => ∀ source,
      normalizeTransversalImage Y (coveredTransversalImage (forward source).val) =
        transversalImage f.underlying source) :=
  f.mapCovered_nativeImage

/-- Pointwise public elimination retains the same complete native image law. -/
-- ALIGN: ATLAS-TRANSVERSAL-OWNED-IMAGE-AGREEMENT.
theorem withCoveredImage_nativeImage {X Y : Atlas} (f : Transversal X Y)
    (source : X.CertifiedCoveredElement) :
    withAtlasTransversalCoveredImage f source (fun image =>
      normalizeTransversalImage Y (coveredTransversalImage image.val) =
        transversalImage f.underlying source) :=
  f.mapCovered_nativeImage source

/-- A caller's result property survives elimination of the complete operation. -/
-- ALIGN: ATLAS-TRANSVERSAL-OWNED-ACTION-RESULT.
theorem withCoveredAction_result {X Y : Atlas} {Result : Sort*} (f : Transversal X Y)
    (useAction : (X.CertifiedCoveredElement → Y.CertifiedCoveredElement) → Result)
    (property : Result → Prop)
    (certifies : ∀ forward, (∀ source,
      normalizeTransversalImage Y (coveredTransversalImage (forward source).val) =
        transversalImage f.underlying source) → property (useAction forward)) :
    property (withAtlasTransversalCoveredAction f useAction) :=
  certifies f.mapCovered f.mapCovered_nativeImage

/-- The pointwise callback can return a dependently certified construction. -/
-- ALIGN: ATLAS-TRANSVERSAL-OWNED-IMAGE-RESULT.
theorem withCoveredImage_result {X Y : Atlas} {Result : Sort*} (f : Transversal X Y)
    (source : X.CertifiedCoveredElement) (useImage : Y.CertifiedCoveredElement → Result)
    (property : Result → Prop)
    (certifies : ∀ image,
      normalizeTransversalImage Y (coveredTransversalImage image.val) =
        transversalImage f.underlying source → property (useImage image)) :
    property (withAtlasTransversalCoveredImage f source useImage) :=
  certifies (f.mapCovered source) (f.mapCovered_nativeImage source)

/-- The runtime mapper's chosen witness covers the exact native image, including
when its covered output retains an unnormalized identity occurrence. -/
theorem mapCovered_nativeImageWitness {X Y : Atlas} (f : Transversal X Y)
    (covered : X.CertifiedCoveredElement) :
    transversalImageWitnessCovers Y (transversalImage f.underlying covered)
      (f.mapCovered covered).val.witness = true := by
  rw [← mapCovered_nativeImage]
  exact (coveredTransversalImageWitness Y (f.mapCovered covered)).2

/-- The operational mapper produces precisely the semantic image, including
the dependent datum rather than only its page element. -/
-- ALIGN: ATLAS-TRANSVERSAL-COVERED-IMAGE.
theorem mapCovered_interpretation {X Y : Atlas} (f : Transversal X Y)
    (c : X.CertifiedCoveredElement) (source : X.SemanticDataElement)
    (h : c.data = fromSemanticData X source) :
    (f.mapCovered c).data = fromSemanticData Y
      (mapSemanticData f.underlying.underlying.hom.finiteSemantics source) := by
  induction f with
  | primitive action =>
      change action.ordered.underlying.hom.mapData c.data = _
      rw [h]
      exact (action.ordered.underlying.hom.mapData_interpretation source).symm
  | identity =>
      change c.data = fromSemanticData _ (mapSemanticData (Hom.finiteSemantics .identity) source)
      rw [Hom.finiteSemantics_identity]
      exact h
  | composite second first ih₂ ih₁ =>
      rw [underlying_composite, mapCovered_composite]
      exact ih₂ (first.mapCovered c)
        (mapSemanticData first.underlying.underlying.hom.finiteSemantics source) (ih₁ c source h)

theorem mapCovered_covers_semantic {X Y : Atlas} (f : Transversal X Y)
    (c : X.CertifiedCoveredElement) (source : X.SemanticDataElement)
    (h : c.data = fromSemanticData X source) :
    Datra.Semantics.Covered Y.toSemantics
      (mapSemanticData f.underlying.underlying.hom.finiteSemantics source).1
      (mapSemanticData f.underlying.underlying.hom.finiteSemantics source).2 := by
  have imageCovered := (f.mapCovered c).covered
  rw [f.mapCovered_interpretation c source h] at imageCovered
  exact (fromSemanticData_covered Y
    (mapSemanticData f.underlying.underlying.hom.finiteSemantics source)).mp imageCovered

-- ALIGN: ATLAS-TRANSVERSAL-COVERAGE.
theorem semantic_preservesCoverage {X Y : Atlas} (f : Transversal X Y) :
    Datra.Semantics.PreservesCoveredPageElements f.underlying.underlying.hom.finiteSemantics := by
  intro c
  exact f.mapCovered_covers_semantic (CertifiedCoveredElement.fromSemantics c)
    ⟨c.pageElement, c.datum⟩ (CertifiedCoveredElement.fromSemantics_data c)

/-- The coverage contract applies to the complete executable component at
every occurrence, including padding. No factorwise coverage is required. -/
theorem preservesData {X Y : Atlas} (f : Transversal X Y) (source : X.DataElement)
    (covered : source.Covered) : (f.underlying.underlying.hom.mapData source).Covered := by
  have sourceCovered : Datra.Semantics.Covered X.toSemantics
      (toSemanticData X source).1 (toSemanticData X source).2 := by
    apply (fromSemanticData_covered X (toSemanticData X source)).mp
    rw [fromSemanticData_toSemanticData]
    exact (X.covered_normalize_iff source.1 source.2).mpr covered
  have imageCovered := f.semantic_preservesCoverage
    ⟨(toSemanticData X source).1, (toSemanticData X source).2, sourceCovered⟩
  have executable := (fromSemanticData_covered Y
    (mapSemanticData f.underlying.underlying.hom.finiteSemantics (toSemanticData X source))).mpr imageCovered
  rw [Hom.mapData_interpretation, fromSemanticData_toSemanticData] at executable
  change (f.underlying.underlying.hom.materialize.mapData ⟨source.1.normalize, source.2⟩).Covered at executable
  rw [Morphism.mapData_normalize] at executable
  exact executable

-- ALIGN: ATLAS-TRANSVERSAL-INTERPRETATION.
theorem semantic_transversal {X Y : Atlas} (f : Transversal X Y) :
    Datra.Semantics.IsTransversal f.underlying.underlying.hom.finiteSemantics :=
  ⟨f.underlying.semantic_order, f.semantic_preservesCoverage⟩

noncomputable def toSemantics {X Y : Atlas} (f : Transversal X Y) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶
      (WideSubcategory.mk Y.toSemantics : Datra.Semantics.AtlTrav) :=
  ⟨f.underlying.underlying.hom.finiteSemantics, f.semantic_transversal⟩

def comp {X Y Z : Atlas} : Transversal Y Z → Transversal X Y → Transversal X Z
  | .identity, first => first
  | second, .identity => second
  | second, .composite middle first => .composite (comp second middle) first
  | second, first => .composite second first

theorem coverageSyntax_comp {X M Y : Atlas} (second : Transversal M Y) (first : Transversal X M) :
    (comp second first).coverageSyntax =
      AtlasHom.composeAtlasHoms second.coverageSyntax first.coverageSyntax := by
  induction first with
  | identity => cases second <;> rfl
  | primitive _ => cases second <;> rfl
  | composite middle first ih _ =>
      cases second <;> simp_all [comp, coverageSyntax, AtlasHom.composeAtlasHoms]

theorem normalized_coverage_owners {X M Y : Atlas}
    (second : Transversal M Y) (first : Transversal X M) :
    (comp second first).coverageSourceOwner = (composite second first).coverageSourceOwner ∧
    (comp second first).coverageTargetOwner = (composite second first).coverageTargetOwner ∧
    ((comp second first).CoverageCompatible ↔ (composite second first).CoverageCompatible) := by
  have retained := TransposalPath.coverage_normalized_owners
    (fun {X _} _ => atlasOwner X) (fun {_ Y} _ => atlasOwner Y)
    second.coverageSyntax first.coverageSyntax
  simpa only [TransposalPath.SameOwners, coverageSourceOwner, coverageTargetOwner,
    CoverageCompatible, coverageSyntax_comp, coverageSyntax] using retained

theorem compose_coverage_owned {X M Y : Atlas} (owner : AtlasOwner)
    (first : Transversal X M) (second : Transversal M Y)
    (firstOwned : first.CoverageOwnedBy owner)
    (secondOwned : second.CoverageOwnedBy (first.coveredTargetOwner owner)) :
    (comp second first).CoverageOwnedBy owner := by
  have joined := TransposalPath.coverage_comp_owned
    (fun {X _} (_ : TransversalAction X _) => atlasOwner X)
    (fun {_ Y} (_ : TransversalAction _ Y) => atlasOwner Y)
    first.coverageSyntax second.coverageSyntax owner firstOwned.1 secondOwned.1 firstOwned.2
    (by simpa only [coveredTargetOwner, coverageSourceOwner, coverageTargetOwner]
          using secondOwned.2)
  simpa only [CoverageOwnedBy, CoverageCompatible, coverageSourceOwner, coverageSyntax_comp] using joined

-- ALIGN: ATLAS-TRANSVERSAL-IDENTITY.
@[simp] theorem toSemantics_identity (X : Atlas) :
    (identity : Transversal X X).toSemantics =
      𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) := by
  apply Subtype.ext
  exact Hom.finiteSemantics_identity X

@[simp] theorem toSemantics_composite {X Y Z : Atlas} (second : Transversal Y Z) (first : Transversal X Y) :
    (composite second first).toSemantics = first.toSemantics ≫ second.toSemantics := by
  apply Subtype.ext
  exact underlying_composite second first

-- ALIGN: ATLAS-TRANSVERSAL-COMPOSITION.
theorem toSemantics_comp {X Y Z : Atlas} (second : Transversal Y Z) (first : Transversal X Y) :
    (comp second first).toSemantics = first.toSemantics ≫ second.toSemantics := by
  induction first with
  | identity => cases second <;> simp [comp]
  | primitive _ => cases second <;> simp [comp]
  | composite middle first ih _ => cases second <;> simp_all [comp, Category.assoc]

end Transversal
end Datra.Executable.Atlas

namespace Datra.Executable.TransposalPath

/-- Transversal inclusion normalizes ordered composition, then expands it
into the native syntax whose composition retains its nodes. -/
def transversalNative {Object : Type*}
    {Outer Ordered Native : Object → Object → Type*}
    (orderedOperation : ∀ {X Y}, Outer X Y → AtlasHom Ordered X Y)
    (nativeOperation : ∀ {X Y}, Ordered X Y → AtlasHom Native X Y)
    {X Y} (arrow : AtlasHom Outer X Y) : AtlasHom Native X Y :=
  (arrow.expandNormalized @orderedOperation).expandPrimitives @nativeOperation

theorem transversalNative_compose {Object : Type*}
    {Outer Ordered Native : Object → Object → Type*}
    (orderedOperation : ∀ {X Y}, Outer X Y → AtlasHom Ordered X Y)
    (nativeOperation : ∀ {X Y}, Ordered X Y → AtlasHom Native X Y)
    {X M Y} (first : AtlasHom Outer X M) (second : AtlasHom Outer M Y) :
    transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first) =
      (AtlasHom.composeAtlasHoms (second.expandNormalized @orderedOperation)
        (first.expandNormalized @orderedOperation)).expandPrimitives @nativeOperation := by
  simp only [transversalNative, AtlasHom.expandNormalized_compose]

-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-OWNERS.
theorem transversal_normalized_owners {Object : Type*}
    {Outer Ordered Native : Object → Object → Type*} {Owner : Type*}
    (orderedOperation : ∀ {X Y}, Outer X Y → AtlasHom Ordered X Y)
    (nativeOperation : ∀ {X Y}, Ordered X Y → AtlasHom Native X Y)
    (sourceOf targetOf : ∀ {X Y}, Native X Y → Owner)
    {X M Y} (second : AtlasHom Outer M Y) (first : AtlasHom Outer X M) :
    SameOwners @sourceOf @targetOf
      (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first))
      (.composite (transversalNative @orderedOperation @nativeOperation second)
        (transversalNative @orderedOperation @nativeOperation first)) := by
  rw [transversalNative_compose]
  exact normalized_expansion_owners @nativeOperation @sourceOf @targetOf
    (first.expandNormalized @orderedOperation) (second.expandNormalized @orderedOperation)

/-- Both inclusion stages preserve sequential raw execution when the outer
transversal composition removes identities and reassociates its syntax. -/
-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-ACTION.
theorem transversal_normalized_actions {Object : Type*}
    {Outer Ordered Native : Object → Object → Type*} {Raw : Object → Type*}
    (orderedOperation : ∀ {X Y}, Outer X Y → AtlasHom Ordered X Y)
    (nativeOperation : ∀ {X Y}, Ordered X Y → AtlasHom Native X Y)
    (domain : ∀ {X Y}, Native X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Native X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Native X Y → Raw Y → Option (Raw X))
    {X M Y} (second : AtlasHom Outer M Y) (first : AtlasHom Outer X M) :
    mapObject @forward (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first)) =
      (fun source => mapObject @forward (transversalNative @orderedOperation @nativeOperation second)
        (mapObject @forward (transversalNative @orderedOperation @nativeOperation first) source)) ∧
    preimage @backward (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first)) =
      (fun target => (preimage @backward (transversalNative @orderedOperation @nativeOperation second) target).bind
        (preimage @backward (transversalNative @orderedOperation @nativeOperation first))) ∧
    pathValid @domain @forward (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first)) =
      (fun source => pathValid @domain @forward (transversalNative @orderedOperation @nativeOperation first) source ∧
        pathValid @domain @forward (transversalNative @orderedOperation @nativeOperation second)
          (mapObject @forward (transversalNative @orderedOperation @nativeOperation first) source)) := by
  rw [transversalNative_compose]
  exact normalized_expansion_actions @nativeOperation @domain @forward @backward
    (first.expandNormalized @orderedOperation) (second.expandNormalized @orderedOperation)

-- ALIGN: ATLAS-TRANSVERSAL-COMPOSE-OWNED.
theorem transversal_compose_owned {Object : Type*}
    {Outer Ordered Native : Object → Object → Type*} {Evidence : Object → Type*} {Owner : Type*}
    (orderedOperation : ∀ {X Y}, Outer X Y → AtlasHom Ordered X Y)
    (nativeOperation : ∀ {X Y}, Ordered X Y → AtlasHom Native X Y)
    (primitiveEvidence : ∀ {X Y}, Native X Y → Evidence Y)
    (owner : ∀ {X}, Evidence X → Owner)
    (sourceOf : ∀ {X Y}, Native X Y → Owner)
    {X M Y} (first : AtlasHom Outer X M) (second : AtlasHom Outer M Y) (witness : Evidence X)
    (firstCompatible : OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation))
      (transversalNative @orderedOperation @nativeOperation first))
    (secondCompatible : OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation))
      (transversalNative @orderedOperation @nativeOperation second))
    (firstOwner : sourceOwner @sourceOf (transversalNative @orderedOperation @nativeOperation first) = none ∨
      sourceOwner @sourceOf (transversalNative @orderedOperation @nativeOperation first) = some (owner witness))
    (secondOwner : sourceOwner @sourceOf (transversalNative @orderedOperation @nativeOperation second) = none ∨
      sourceOwner @sourceOf (transversalNative @orderedOperation @nativeOperation second) =
        some (owner ((transversalNative @orderedOperation @nativeOperation first).targetEvidence @primitiveEvidence witness))) :
    OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation))
      (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first)) ∧
      (sourceOwner @sourceOf (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first)) = none ∨
        sourceOwner @sourceOf (transversalNative @orderedOperation @nativeOperation (AtlasHom.composeAtlasHoms second first)) =
          some (owner witness)) := by
  have joined := ownerCompatible_comp @primitiveEvidence @owner @sourceOf
    (transversalNative @orderedOperation @nativeOperation first)
    (transversalNative @orderedOperation @nativeOperation second) witness
    firstCompatible secondCompatible firstOwner secondOwner
  have normalized := transversal_normalized_owners @orderedOperation @nativeOperation
    @sourceOf (fun operation => owner (primitiveEvidence operation)) second first
  exact ⟨normalized.2.2.mpr joined.1, by simpa only [normalized.1] using joined.2⟩

end Datra.Executable.TransposalPath
