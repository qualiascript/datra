import Executable.Atlas.ImagePayload

namespace Datra.Executable.Atlas

variable {A B C : Type}
  {X : AtlasAllocation A} {Y : AtlasAllocation B} {Z : AtlasAllocation C}

/-- The runtime domain of an image action checks the trace and the datum.
The stored cell need not have been obtained by a successful folio lookup. -/
abbrev AdmittedImage (X : AtlasAllocation A) :=
  {image : RawTransversalImage X // rawTransversalImageValid X image = true}

/-- The two fields actually used by the payload evaluator, with the trace
law needed to feed its output to the next component. -/
structure RawImageAction (X : AtlasAllocation A) (Y : AtlasAllocation B) where
  object : PageElement X.toAtlas.pages → PageElement Y.toAtlas.pages
  trace : ∀ source, X.toAtlas.cellTraceValid source = true →
    Y.toAtlas.cellTraceValid (object source) = true
  component : ∀ source, X.toAtlas.cellTraceValid source = true →
    DomanialInsertion (X.AcceptedDatum source) (Y.AcceptedDatum (object source))

namespace RawImageAction

def apply (action : RawImageAction X Y) (input : AdmittedImage X) : AdmittedImage Y :=
  let h := Bool.and_eq_true_iff.mp input.property
  let datum : X.AcceptedDatum input.val.1 := ⟨input.val.2, h.2⟩
  let insertion := action.component input.val.1 h.1
  ⟨acceptedTransversalPayload datum insertion,
    Bool.and_eq_true_iff.mpr ⟨action.trace _ h.1, (insertion.map datum).property⟩⟩

theorem representable (action : RawImageAction X Y) (input : AdmittedImage X) :
    (∃ image, rawTransversalImage Y image = (action.apply input).val) ↔
      Y.toAtlas.pages.payloadMatches (action.object input.val.1) := by
  rw [rawTransversalImage_iff, and_iff_right (action.apply input).property]
  rfl

def identity (X : AtlasAllocation A) : RawImageAction X X where
  object := id
  trace _ h := h
  component _ _ := DomanialInsertion.identity _

theorem identity_apply (input : AdmittedImage X) : (identity X).apply input = input := rfl

/-- Normalization changes the trace, leaving the data in the same cell. -/
def normalization (X : AtlasAllocation A) : RawImageAction X X where
  object := normalizeElement X.toAtlas
  trace x h := X.toAtlas.pages.traceValid_normalize X.toAtlas.pagination.folio.valid x h
  component x _ :=
    let same := fun value => X.atlasDescription.action.acceptsAt_normalize
      (X.toAtlas.pages.depth - 1) X.toAtlas.pages.depth x value
    { map datum := ⟨datum.val, (same datum.val).trans datum.property⟩
      preimage datum := some ⟨datum.val, (same datum.val).symm.trans datum.property⟩
      leftInverse _ := rfl }

theorem normalization_apply (input : AdmittedImage X) :
    ((normalization X).apply input).val = normalizeRawTransversalImage X input.val := rfl

theorem normalization_idempotent (input : AdmittedImage X) :
    (normalization X).apply ((normalization X).apply input) = (normalization X).apply input :=
  Subtype.ext (normalizeRawTransversalImage_idempotent X input.val)

/-- Connect the actual insertions without changing either occurrence. -/
def followedBy (first : RawImageAction X Y) (second : RawImageAction Y Z) : RawImageAction X Z where
  object := second.object ∘ first.object
  trace x h := second.trace _ (first.trace x h)
  component x h := (first.component x h).comp (second.component _ (first.trace x h))

theorem followedBy_apply (first : RawImageAction X Y) (second : RawImageAction Y Z)
    (input : AdmittedImage X) :
    (first.followedBy second).apply input = second.apply (first.apply input) := rfl

def normalized (action : RawImageAction X Y) : RawImageAction X Y :=
  ((normalization X).followedBy action).followedBy (normalization Y)

/-- The first target and second source are the same allocation. Each side
normalizes its middle occurrence when the composition packet is built. -/
def composite (second : RawImageAction Y Z) (first : RawImageAction X Y) : RawImageAction X Z :=
  (first.followedBy (normalization Y)).followedBy ((normalization Y).followedBy second)

theorem composite_apply (second : RawImageAction Y Z) (first : RawImageAction X Y)
    (input : AdmittedImage X) :
    (composite second first).apply input =
      second.apply ((normalization Y).apply ((normalization Y).apply (first.apply input))) := rfl

theorem normalized_input (action : RawImageAction X Y) (input : AdmittedImage X) :
    action.normalized.apply ((normalization X).apply input) = action.normalized.apply input := by
  simp only [normalized, followedBy_apply, normalization_idempotent]

theorem normalized_output (action : RawImageAction X Y) (input : AdmittedImage X) :
    (normalization Y).apply (action.normalized.apply input) = action.normalized.apply input :=
  normalization_idempotent (action.apply ((normalization X).apply input))

theorem normalized_identity (input : AdmittedImage X) :
    (identity X).normalized.apply input = (normalization X).apply input :=
  normalization_idempotent _

theorem normalized_owners {X' : AtlasAllocation A} {Y' : AtlasAllocation B}
    (source : X.atlasDescription = X'.atlasDescription)
    (target : Y.atlasDescription = Y'.atlasDescription)
    (action : RawImageAction X Y) (input : AdmittedImage X) :
    let hs : X = X' := congrArg AtlasAllocation.mk source
    let ht : Y = Y' := congrArg AtlasAllocation.mk target
    let other : RawImageAction X' Y' := hs ▸ ht ▸ action
    let argument : AdmittedImage X' := hs ▸ input
    HEq input.val argument.val ∧
      HEq (action.normalized.apply input).val (other.normalized.apply argument).val := by
  have hs : X = X' := congrArg AtlasAllocation.mk source
  have ht : Y = Y' := congrArg AtlasAllocation.mk target
  subst X' Y'
  exact ⟨HEq.rfl, HEq.rfl⟩

theorem normalized_composite (second : RawImageAction Y Z) (first : RawImageAction X Y)
    (input : AdmittedImage X) :
    (composite second first).normalized.apply input =
      second.normalized.apply (first.normalized.apply input) := rfl

/-- A matching nominal middle scope is insufficient. The runtime check
compares the complete presentations before handing the first result on. -/
def compositeAlong {M : AtlasAllocation B} (second : RawImageAction M Z)
    (first : RawImageAction X Y) (owner : Y.atlasDescription = M.atlasDescription) :
    RawImageAction X Z :=
  have same : Y = M := congrArg AtlasAllocation.mk owner
  composite second (same ▸ first)

theorem normalized_along_owner {M : AtlasAllocation B} (second : RawImageAction M Z)
    (first : RawImageAction X Y) (owner : Y.atlasDescription = M.atlasDescription)
    (input : AdmittedImage X) :
    ∃ middle : AdmittedImage M, HEq middle (first.normalized.apply input) ∧
      (compositeAlong second first owner).normalized.apply input = second.normalized.apply middle := by
  have same : Y = M := congrArg AtlasAllocation.mk owner
  subst M
  exact ⟨_, HEq.rfl, normalized_composite second first input⟩

def ofCertified (X : AtlasAllocation A) (image : TransversalImage X.toAtlas) : AdmittedImage X :=
  ⟨rawTransversalImage X image, rawTransversalImage_valid X image⟩

/-- An extension must implement the primitive's object and datum on genuine
inputs. It remains free to behave differently on a forged matching trace. -/
def Extends (action : RawImageAction X Y) (p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) : Prop :=
  ∀ image : TransversalImage X.toAtlas, action.apply (ofCertified X image) =
    ofCertified Y ⟨p.object image.1, (p.component image.1).map image.2⟩

theorem identity_extends (X : AtlasAllocation A) :
    (identity X).Extends (PrimitiveAtlasMorphism.identity X.toAtlas) := fun _ => rfl

theorem normalization_ofCertified (image : TransversalImage X.toAtlas) :
    (normalization X).apply (ofCertified X image) =
      ofCertified X (normalizeTransversalImage X.toAtlas image) := rfl

theorem Extends.composite {first : RawImageAction X Y} {second : RawImageAction Y Z}
    {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas} {q : PrimitiveAtlasMorphism Y.toAtlas Z.toAtlas}
    (h₂ : second.Extends q) (h₁ : first.Extends p) :
    (RawImageAction.composite second first).Extends (PrimitiveAtlasMorphism.comp q p) := by
  intro image
  rw [composite_apply, h₁, normalization_ofCertified, normalization_ofCertified, h₂]
  rfl

theorem Extends.normalized {action : RawImageAction X Y} {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas}
    (h : action.Extends p) : action.normalized.Extends p.normalized := by
  intro image
  rw [RawImageAction.normalized, followedBy_apply, followedBy_apply, normalization_ofCertified,
    h, normalization_ofCertified]
  rfl

theorem Extends.evaluator {action : RawImageAction X Y} {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas}
    (h : action.Extends p) (source : X.toAtlas.Element) (datum : X.AcceptedDatum source.val) :
    action.normalized.apply (ofCertified X ⟨source, (X.acceptedCarrierEquiv source).symm datum⟩) =
      ofCertified Y (actionTransversalImage p source datum) := by
  rw [h.normalized, actionTransversalImage_agrees]

/-- Reopen the caller's own raw packet, rather than a separately selected
representative. Only this interpretation step needs payload ownership. -/
theorem Extends.atRaw {action : RawImageAction X Y} (f : Morphism X.toAtlas Y.toAtlas)
    (h : action.Extends f.action) (input : AdmittedImage X)
    (payload : X.toAtlas.pages.payloadMatches input.val.1) :
    (action.normalized.apply input).val = rawTransversalImage Y
      (mapMaterializedTransversalImage f
        (transversalImageOfRaw X input.val input.property payload)) := by
  let image := transversalImageOfRaw X input.val input.property payload
  have restore : ofCertified X image = input :=
    Subtype.ext (rawTransversalImage_ofRaw X input.val input.property payload)
  have applied := h.evaluator image.1 (X.acceptedCarrierEquiv image.1 image.2)
  rw [Equiv.symm_apply_apply] at applied
  change action.normalized.apply (ofCertified X image) =
    ofCertified Y (acceptedTransversalImage _ (Morphism.acceptedImage (.primitive f.action.normalized) image.1))
      at applied
  rw [restore, Morphism.accepted_normalized_action_image] at applied
  exact congrArg Subtype.val applied

end RawImageAction
end Datra.Executable.Atlas
