import Executable.Atlas.RawImageSyntax

namespace Datra.Executable.Atlas

/-- The target index transports the very witness used for the test.
Neither the selected occurrence nor the datum is recovered by rank. -/
theorem transversalImageCoveredFor {X X' Y Y' : Atlas}
    (source : X = X') (target : Y = Y') (ordered : OrderedTransposal X' Y')
    (input : X.CertifiedCoveredElement) (witness : Y.CoverageWitness) :
    transversalImageWitnessCovers Y (transversalImageFor source target ordered input) witness =
      transversalImageCovered ordered (source ▸ input) (target ▸ witness) := by
  cases source
  cases target
  rfl

namespace RawImageSyntax

variable {Index : Type*} {Owner : Index → Type}
  {allocation : ∀ i, AtlasAllocation (Owner i)} {X Y : Index}

/-- The raw evaluator consumes the exact pair opened by the covered
eliminator. The stored witness certifies the input and is not an extra
argument to the insertion. -/
def coveredResult (arrow : Arrow allocation X Y)
    (input : (allocation X).toAtlas.CertifiedCoveredElement) : AdmittedImage (allocation Y) :=
  execute arrow.materialize
    (RawImageAction.ofCertified (allocation X) (coveredTransversalImage input.val))

theorem coveredResult_image (arrow : Arrow allocation X Y)
    (ordered : OrderedTransposal (allocation X).toAtlas (allocation Y).toAtlas)
    (retains : hom arrow = ordered.underlying.hom)
    (input : (allocation X).toAtlas.CertifiedCoveredElement) :
    (coveredResult arrow input).val =
      rawTransversalImage (allocation Y) (transversalImage ordered input) := by
  have found := materialize_certified arrow
    (RawImageAction.ofCertified (allocation X) (coveredTransversalImage input.val))
    (rawTransversalImage_payload (allocation X) (coveredTransversalImage input.val))
  rw [retains] at found
  simpa only [coveredResult, RawImageAction.ofCertified, transversalImageOfRaw_raw,
    (orderedMaterializedImage ordered input).1] using found

theorem coveredResult_insertion (arrow : Arrow allocation X Y)
    (ordered : OrderedTransposal (allocation X).toAtlas (allocation Y).toAtlas)
    (retains : hom arrow = ordered.underlying.hom)
    (input : (allocation X).toAtlas.CertifiedCoveredElement) :
    (coveredResult arrow input).val =
      acceptedTransversalPayload ((allocation X).acceptedCarrierEquiv input.data.1 input.data.2)
        (ordered.acceptedImage input.data.1).insertion := by
  rw [coveredResult_image arrow ordered retains, transversalImage_accepted]
  rfl

/-- Eliminate the result with an arbitrary dependent consumer of the
unhidden occurrence and datum. -/
theorem coveredResult_eliminate {Result : Sort*} (arrow : Arrow allocation X Y)
    (ordered : OrderedTransposal (allocation X).toAtlas (allocation Y).toAtlas)
    (retains : hom arrow = ordered.underlying.hom)
    (input : (allocation X).toAtlas.CertifiedCoveredElement)
    (use : (target : PageElement (allocation Y).toAtlas.pages) →
      (allocation Y).atlasDescription.cellData target.cell → Result) :
    use (coveredResult arrow input).val.1 (coveredResult arrow input).val.2 =
      withTransversalImage ordered input (fun target datum => use target.val datum.val) := by
  rw [coveredResult_image arrow ordered retains]
  rfl

end RawImageSyntax
end Datra.Executable.Atlas
