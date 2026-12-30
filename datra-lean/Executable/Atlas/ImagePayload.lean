import Executable.Atlas.Transversal

namespace Datra.Executable.Atlas

variable {SourceOwner TargetOwner : Type}
  {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}

/-- A packet can be applied to accepted data even when its endpoint
occurrences are raw. Keep the insertion's target and actual output together. -/
def acceptedTransversalPayload
    {source : PageElement X.atlasDescription.pagination.pages}
    {target : PageElement Y.atlasDescription.pagination.pages}
    (datum : X.AcceptedDatum source)
    (insertion : DomanialInsertion (X.AcceptedDatum source) (Y.AcceptedDatum target)) :
    RawTransversalImage Y :=
  ⟨target, (insertion.map datum).val⟩

/-- The caller and packet can expose different nominal scopes. Equality of
the retained presentation and occurrence transfers the original datum. -/
theorem acceptedTransversalPayload_owner {Other : Type} (caller : AtlasAllocation Other)
    (owner : caller.atlasDescription = X.atlasDescription)
    {occurrence : PageElement caller.atlasDescription.pagination.pages}
    {source : PageElement X.atlasDescription.pagination.pages}
    (same : HEq occurrence source)
    {target : PageElement Y.atlasDescription.pagination.pages}
    (datum : caller.AcceptedDatum occurrence)
    (insertion : DomanialInsertion (X.AcceptedDatum source) (Y.AcceptedDatum target)) :
    ∃ original : X.AcceptedDatum source, HEq original.val datum.val ∧
      acceptedTransversalPayload original insertion = ⟨target, (insertion.map original).val⟩ ∧
      insertion.preimage (insertion.map original) = some original := by
  cases caller
  cases X
  unfold AtlasAllocation.atlasDescription at owner
  cases owner
  cases eq_of_heq same
  exact ⟨datum, HEq.rfl, rfl, insertion.leftInverse datum⟩

/-- The stored insertion supplies target membership. The remaining
requirements to recover a certified pair concern exactly its target cell. -/
theorem acceptedTransversalPayload_iff
    {source : PageElement X.atlasDescription.pagination.pages}
    {target : PageElement Y.atlasDescription.pagination.pages}
    (datum : X.AcceptedDatum source)
    (insertion : DomanialInsertion (X.AcceptedDatum source) (Y.AcceptedDatum target)) :
    (∃ image, rawTransversalImage Y image = acceptedTransversalPayload datum insertion) ↔
      Y.toAtlas.cellTraceValid target = true ∧ Y.toAtlas.pages.payloadMatches target := by
  rw [rawTransversalImage_iff]
  simp only [rawTransversalImageValid, acceptedTransversalPayload, (insertion.map datum).property,
    Bool.and_true]

/-- Opening an evaluated image runs the very insertion in its packet.
Erasure neither normalizes that target again nor selects another datum. -/
theorem acceptedTransversalImage_raw {source : X.toAtlas.Element}
    (datum : X.AcceptedDatum source.val) (packet : Morphism.AcceptedImage X Y source) :
    rawTransversalImage Y (acceptedTransversalImage datum packet) =
      Morphism.withImage packet fun actual _ =>
        acceptedTransversalPayload datum actual.insertion := rfl

/-- The same equation holds for every input presentation of a primitive,
including a non-normalized source. -/
theorem actionTransversalImage_raw (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) (datum : X.AcceptedDatum source.val) :
    let image := actionTransversalImage action source datum
    let packet := Morphism.actionAcceptedImage action source
    rawTransversalImage Y image = acceptedTransversalPayload datum packet.insertion ∧
      image = fromSemanticData Y.toAtlas
        (mapSemanticData (Morphism.finiteSemantics (.primitive action))
          (toSemanticData X.toAtlas ⟨source, (X.acceptedCarrierEquiv source).symm datum⟩)) := by
  refine ⟨acceptedTransversalImage_raw datum _, ?_⟩
  dsimp only [actionTransversalImage]
  rw [← Morphism.primitive_acceptedImage]
  have mapped := mapData_finite (.primitive action)
    (⟨source, (X.acceptedCarrierEquiv source).symm datum⟩ : X.toAtlas.DataElement)
  rw [← mapped, ← mapMaterializedTransversalImage_agrees]
  simp only [mapMaterializedTransversalImage, Equiv.apply_symm_apply]

/-- Hiding the cell family does not require validity. Equality at common
indices also compares malformed raw images without normalizing them. -/
def rawTransversalImageIdentity (Y : AtlasAllocation TargetOwner)
    (image : RawTransversalImage Y) : Σ Carrier : Type _, Carrier :=
  ⟨RawTransversalImage Y, image⟩

theorem rawTransversalImageIdentity_iff (Y : AtlasAllocation TargetOwner)
    (first second : RawTransversalImage Y) :
    rawTransversalImageIdentity Y first = rawTransversalImageIdentity Y second ↔ first = second :=
  ⟨fun same => eq_of_heq (Sigma.mk.inj same).2, congrArg (rawTransversalImageIdentity Y)⟩

/-- Erasing and opening the complete image at the same allocation reflects
exactly the equality observed by the hidden image identity. -/
theorem transversalImageIdentity_raw (Y : AtlasAllocation TargetOwner)
    (first second : TransversalImage Y.toAtlas) :
    transversalImageIdentity first = transversalImageIdentity second ↔
      rawTransversalImageIdentity Y (rawTransversalImage Y first) =
        rawTransversalImageIdentity Y (rawTransversalImage Y second) := by
  rw [rawTransversalImageIdentity_iff]
  constructor
  · exact fun same => congrArg _ (transversalImageIdentity_agrees first second same)
  · intro same
    have recover (raw : RawTransversalImage Y) (valid payload)
        (original : raw = rawTransversalImage Y second) :
        transversalImageOfRaw Y raw valid payload = second := by
      subst raw
      exact transversalImageOfRaw_raw Y second
    exact congrArg _ ((transversalImageOfRaw_raw Y first).symm.trans
      (recover _ (rawTransversalImage_valid Y first) (rawTransversalImage_payload Y first) same))

/-- Reopening the raw pair with the chosen covering witness recovers the
entire input. Normalizing the occurrence keeps the raw datum and that witness. -/
theorem coveredTransversalImage_repackage (Y : AtlasAllocation TargetOwner)
    (covered : Y.toAtlas.CertifiedCoveredElement) :
    let image := coveredTransversalImage covered.val
    let raw := rawTransversalImage Y image
    let normalized := normalizeTransversalImage Y.toAtlas image
    coverTransversalImage Y.toAtlas image covered.val.witness
      (coveredTransversalImageWitness Y.toAtlas covered).1 = covered ∧
      rawTransversalImage Y normalized = normalizeRawTransversalImage Y raw ∧
      (coverTransversalImage Y.toAtlas normalized covered.val.witness
        (coveredTransversalImageWitness Y.toAtlas covered).2).val.witness = covered.val.witness :=
  ⟨rfl, rawTransversalImage_normalize Y _, rfl⟩

end Datra.Executable.Atlas
