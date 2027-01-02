import Executable.Atlas.CompleteAction
import Executable.Atlas.Public
import Executable.Atlas.RawImageSyntax
import Executable.Atlas.IncludedPagination
import Executable.PageElementOwnership

namespace Datra.Executable
open CategoryTheory

namespace AtlasAllocation
variable {A : Type} (X : AtlasAllocation A)

/-- Transport along any valid raw arrow in the stored domain. -/
def traceInsertion {x y : PageElement X.toAtlas.pages}
    (hx : X.toAtlas.cellTraceValid x = true) (hy : X.toAtlas.cellTraceValid y = true)
    (h : x.Arrow y) : DomanialInsertion (X.AcceptedDatum x) (X.AcceptedDatum y) := by
  letI := X.atlasDescription.ownership
  apply X.atlasDescription.action.traceMap (x := x) (y := y) _ _ h
  · rw [X.atlasDescription.ownership.domain_eq]
    exact hx
  · rw [X.atlasDescription.ownership.domain_eq]
    exact hy

-- ALIGN: ATLAS-RAW-ARROW-TRANSPORT.
theorem traceInsertion_owned {x y : X.toAtlas.Element} (h : x ⟶ y) :
    X.traceInsertion (x.traceValid X.toAtlas.pagination.folio.valid)
      (y.traceValid X.toAtlas.pagination.folio.valid) h = X.mapData h := rfl

end AtlasAllocation

namespace Atlas.RawImageAction
variable {A B : Type} {X : AtlasAllocation A} {Y : AtlasAllocation B}
variable (r : RawImageAction X Y)

/-- Only outputs on genuine inputs need a payload certificate. -/
def PreservesPayload : Prop :=
  ∀ x : X.toAtlas.Element, Y.toAtlas.pages.payloadMatches (r.object x.val)

def ownedObject (owns : r.PreservesPayload) (x : X.toAtlas.Element) : Y.toAtlas.Element :=
  FolioData.ValidElement.ofTraceAndPayload _ Y.toAtlas.pagination.folio.valid _
    (r.trace _ (x.traceValid X.toAtlas.pagination.folio.valid)) (owns x)

-- ALIGN: ATLAS-RAW-OBJECT-PAYLOAD.
theorem payload_iff : r.PreservesPayload ↔
    ∃ f : X.toAtlas.Element → Y.toAtlas.Element, ∀ x, (f x).val = r.object x.val := by
  refine ⟨fun p => ⟨r.ownedObject p, fun _ => rfl⟩, ?_⟩
  rintro ⟨f, hf⟩ x
  rw [← hf]
  exact ((Y.toAtlas.pages.owning_iff_trace_payload Y.toAtlas.pagination.folio.valid _).mp
    (f x).property).2

/-- These are the two raw law callbacks of the action. The first accepts
all arrows. The second uses exactly the traces and accepted carriers. -/
structure Laws where
  page : ∀ {x y : PageElement X.toAtlas.pages}, x.Arrow y →
    (r.normalized.object x).Arrow (r.normalized.object y)
  naturality : ∀ {x y : PageElement X.toAtlas.pages}
    (hx : X.toAtlas.cellTraceValid x = true) (hy : X.toAtlas.cellTraceValid y = true)
    (h : x.Arrow y) (d : X.AcceptedDatum x),
    ((r.normalized.component y hy).map ((X.traceInsertion hx hy h).map d)).val =
      ((Y.traceInsertion (r.normalized.trace x hx) (r.normalized.trace y hy) (page h)).map
        ((r.normalized.component x hx).map d)).val

/-- Restrict to actual inputs and change only the two carrier certificates. -/
def asPrimitive (laws : r.Laws) (owns : r.PreservesPayload) :
    PrimitiveAtlasMorphism X.toAtlas Y.toAtlas where
  object := r.ownedObject owns
  component x := (r.component x.val (x.traceValid X.toAtlas.pagination.folio.valid)).reindex
    (X.acceptedCarrierEquiv x).symm (Y.acceptedCarrierEquiv (r.ownedObject owns x)).symm
  arrow {x y} f := laws.page (x := x.val) (y := y.val) f
  naturality {x y} f d := by
    apply Subtype.ext
    rw [← X.mapData_indexed f, ← Y.mapData_indexed]
    exact laws.naturality (x.traceValid X.toAtlas.pagination.folio.valid)
      (y.traceValid X.toAtlas.pagination.folio.valid) f (X.acceptedCarrierEquiv x d)

theorem asPrimitive_extends (laws : r.Laws) (owns : r.PreservesPayload) :
    r.Extends (r.asPrimitive laws owns) := fun _ => rfl

-- ALIGN: ATLAS-OWNED-PRIMITIVE-COMPONENT.
theorem asPrimitive_component (laws : r.Laws) (owns : r.PreservesPayload)
    (x : X.toAtlas.Element) :
    (r.asPrimitive laws owns).componentAccepted x =
      r.component x.val (x.traceValid X.toAtlas.pagination.folio.valid) := by
  apply DomanialInsertion.ext
  · rfl
  · funext d
    simp [PrimitiveAtlasMorphism.componentAccepted, asPrimitive, DomanialInsertion.reindex,
      Function.comp_def]
    rfl

/-- Keep the target in the same dependent pair as the full insertion. Equality
therefore tests the choice of inverse even if no source datum maps to it. -/
structure Observation (X : AtlasAllocation A) (Y : AtlasAllocation B)
    (x : PageElement X.toAtlas.pages) where
  target : PageElement Y.toAtlas.pages
  valid : Y.toAtlas.cellTraceValid target = true
  insertion : DomanialInsertion (X.AcceptedDatum x) (Y.AcceptedDatum target)

def observe (x : PageElement X.toAtlas.pages) (hx : X.toAtlas.cellTraceValid x = true) :
    Observation X Y x :=
  ⟨r.object x, r.trace x hx, r.component x hx⟩

def indexed (p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) (x : X.toAtlas.Element) :
    Observation X Y x.val :=
  ⟨(p.object x).val, (p.object x).traceValid Y.toAtlas.pagination.folio.valid, p.componentAccepted x⟩

def Realizes (p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) : Prop :=
  ∀ x : X.toAtlas.Element, r.observe x.val (x.traceValid X.toAtlas.pagination.folio.valid) =
    indexed (X := X) (Y := Y) p x

theorem asPrimitive_realizes (laws : r.Laws) (owns : r.PreservesPayload) :
    r.Realizes (r.asPrimitive laws owns) := by
  intro x
  unfold indexed observe
  rw [r.asPrimitive_component laws owns x]
  rfl

theorem Realizes.payload {r : RawImageAction X Y} {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas}
    (ok : r.Realizes p) : r.PreservesPayload :=
  r.payload_iff.mpr ⟨p.object, fun x => (congrArg Observation.target (ok x)).symm⟩

-- ALIGN: ATLAS-OWNED-PRIMITIVE.
theorem realizes_iff (laws : r.Laws) :
    (∃ p, r.Realizes p) ↔ r.PreservesPayload :=
  ⟨fun ⟨_, ok⟩ => ok.payload, fun owns => ⟨_, r.asPrimitive_realizes laws owns⟩⟩

-- ALIGN: ATLAS-OWNED-IDENTITY-COMPONENT.
theorem identity_realizes (X : AtlasAllocation A) :
    (identity X).Realizes (PrimitiveAtlasMorphism.identity X.toAtlas) := fun _ => rfl

variable {C : Type} {Z : AtlasAllocation C}

def Observation.connect {x : PageElement X.toAtlas.pages}
    (before : Observation X Y x) (next : Observation Y Z before.target) : Observation X Z x :=
  ⟨next.target, next.valid, before.insertion.comp next.insertion⟩

def Observation.follow {x : PageElement X.toAtlas.pages}
    (before : Observation X Y x) (after : RawImageAction Y Z) : Observation X Z x :=
  before.connect (after.observe before.target before.valid)

theorem observe_followedBy (a : RawImageAction X Y) (b : RawImageAction Y Z)
    (x : PageElement X.toAtlas.pages) (hx : X.toAtlas.cellTraceValid x = true) :
    (a.followedBy b).observe x hx = (a.observe x hx).follow b := rfl

def canonical (X : AtlasAllocation A) (x : X.toAtlas.Element) : Observation X X x.val :=
  (normalization X).observe x.val (x.traceValid X.toAtlas.pagination.folio.valid)

-- ALIGN: ATLAS-OWNED-NORMALIZED-COMPONENT.
theorem Realizes.normalized {r : RawImageAction X Y} {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas}
    (ok : r.Realizes p) : r.normalized.Realizes p.normalized := by
  intro x
  change ((canonical X x).connect (r.observe x.normalize.val
    (x.normalize.traceValid X.toAtlas.pagination.folio.valid))).follow (normalization Y) = _
  rw [ok x.normalize]
  change ((canonical X x).connect (indexed p x.normalize)).connect
    (canonical Y (p.object x.normalize)) = _
  unfold Observation.connect indexed
  congr 1
  apply DomanialInsertion.ext
  · rfl
  · funext d
    simp [canonical, observe, normalization, DomanialInsertion.comp,
      DomanialInsertion.composePartialInverses, PrimitiveAtlasMorphism.componentAccepted,
      PrimitiveAtlasMorphism.normalized, DomanialInsertion.reindex, Function.comp_def, Option.bind_map]
    have rewrap {S T : Type} (o : Option S) (f : S → T) :
        o.bind (fun a => some (f a)) = o.map f := by cases o <;> rfl
    exact rewrap _ (X.acceptedCarrierEquiv x)

-- ALIGN: ATLAS-OWNED-COMPOSITE-COMPONENT.
theorem Realizes.composite {a : RawImageAction X Y} {b : RawImageAction Y Z}
    {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas} {q : PrimitiveAtlasMorphism Y.toAtlas Z.toAtlas}
    (second : b.Realizes q) (first : a.Realizes p) :
    (RawImageAction.composite b a).Realizes (PrimitiveAtlasMorphism.comp q p) := by
  intro x
  rw [RawImageAction.composite, observe_followedBy, observe_followedBy, first x]
  let m := (p.object x).normalize
  change ((indexed (X := X) (Y := Y) p x).connect (canonical Y (p.object x))).connect
    ((canonical Y m).connect (b.observe m.normalize.val
      (m.normalize.traceValid Y.toAtlas.pagination.folio.valid))) = _
  rw [second m.normalize]
  unfold Observation.connect indexed
  congr 1
  apply DomanialInsertion.ext
  · rfl
  · funext d
    simp [canonical, observe, normalization, DomanialInsertion.comp,
      DomanialInsertion.composePartialInverses, PrimitiveAtlasMorphism.componentAccepted,
      PrimitiveAtlasMorphism.comp_component, DomanialInsertion.reindex, Function.comp_def, Option.bind_map, Option.bind_assoc]
    rfl

/-- The page projection keeps the same raw callback outside the owning domain. -/
def Realizes.asObject {r : RawImageAction X Y} {p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas}
    (ok : r.Realizes p) : RawObject.Primitive X.toAtlas Y.toAtlas :=
  ⟨p, r.object, r.trace, fun x => congrArg Observation.target (ok x)⟩

-- ALIGN: ATLAS-OWNED-PRIMITIVE-PAGE.
theorem asObject_preserves (laws : r.Laws) (owns : r.PreservesPayload) :
    RawObject.PreservesArrows (.primitive (r.asPrimitive_realizes laws owns).asObject) := by
  intro x y h
  exact ⟨(laws.page h).precedes, (laws.page h).transported⟩

end Atlas.RawImageAction

namespace Atlas.RawImageSyntax
variable {Index : Type*} {Owner : Index → Type} {allocation : ∀ i, AtlasAllocation (Owner i)}
  {X Y : Index}

def ofAction (r : RawImageAction (allocation X) (allocation Y))
    (laws : r.Laws) (owns : r.PreservesPayload) : Primitive allocation X Y :=
  ⟨r, r.asPrimitive laws owns, r.asPrimitive_extends laws owns⟩

/-- Each leaf must keep the actual action, in both directions. The forward
evaluator alone cannot determine the behavior of an off-image inverse. -/
def RetainsComponents {X Y : Index} : Operation allocation X Y → Prop
  | .primitive leaf => leaf.raw.Realizes leaf.operation
  | .identity => True
  | .composite second first => RetainsComponents second ∧ RetainsComponents first

theorem ofAction_retains (r : RawImageAction (allocation X) (allocation Y))
    (laws : r.Laws) (owns : r.PreservesPayload) :
    RetainsComponents (.primitive (ofAction (X := X) (Y := Y) (allocation := allocation) r laws owns)) :=
  r.asPrimitive_realizes laws owns

-- ALIGN: ATLAS-CHECKED-RAW-SYNTAX.
theorem action_realizes (op : Operation allocation X Y) (ok : RetainsComponents op) :
    (action op).Realizes (erase op).action := by
  induction op with
  | primitive => exact ok
  | identity => exact RawImageAction.identity_realizes _
  | composite second first ih₂ ih₁ => exact (ih₂ ok.1).composite (ih₁ ok.2)

/-- Project each leaf to the unindexed callback used by the page evaluator.
This is defined even when the particular input has no valid trace. -/
def pageOperation {X Y : Index} : (op : Operation allocation X Y) → RetainsComponents op →
    RawObject.Operation (allocation X).toAtlas (allocation Y).toAtlas
  | .primitive p, ok => .primitive (RawImageAction.Realizes.asObject (r := p.raw) (p := p.operation) ok)
  | .identity, _ => .identity
  | .composite second first, ok => .composite (pageOperation second ok.1) (pageOperation first ok.2)

theorem pageOperation_erase (op : Operation allocation X Y) (ok : RetainsComponents op) :
    RawObject.erase (pageOperation op ok) = erase op := by
  induction op with
  | primitive | identity => rfl
  | composite second first ih₂ ih₁ => exact congrArg₂ AtlasMorphism.composite (ih₂ ok.1) (ih₁ ok.2)

theorem pageOperation_object (op : Operation allocation X Y) (ok : RetainsComponents op) :
    RawObject.object (pageOperation op ok) = (action op).normalized.object := by
  induction op with
  | primitive => rfl
  | identity =>
      funext x
      change normalizeElement _ x = normalizeElement _ (normalizeElement _ x)
      exact (PageElement.normalize_idempotent _ _ _).symm
  | composite second first ih₂ ih₁ =>
      funext x
      change RawObject.object (pageOperation second ok.1) (RawObject.object (pageOperation first ok.2) x) = _
      rw [ih₁ ok.2, ih₂ ok.1]
      rfl

end Atlas.RawImageSyntax

namespace Atlas.Morphism
variable {S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}

/-- Hide the map index while retaining the very same action. -/
-- ALIGN: ATLAS-COMPLETE-PRIMITIVE.
def completePrimitive (packet : CompleteAction X Y) : Morphism X.toAtlas Y.toAtlas :=
  .primitive packet.action

-- ALIGN: ATLAS-SELECTED-ACTION-IMAGE.
theorem completePrimitive_image (op : Morphism X.toAtlas Y.toAtlas) (x : X.toAtlas.Element) :
    (completePrimitive (completeAction (X := X) (Y := Y) op)).acceptedImage x = op.acceptedImage x :=
  congrArg acceptImage (op.action_image x)

end Atlas.Morphism

namespace Atlas.RawImageAction
variable {S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}

def fromImage {x : X.toAtlas.Element} (image : Morphism.AcceptedImage X Y x) :
    Observation X Y x.val :=
  ⟨image.target.val, image.target.traceValid Y.toAtlas.pagination.folio.valid, image.insertion⟩

theorem indexed_normalized (p : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas) (x : X.toAtlas.Element) :
    indexed (X := X) (Y := Y) p.normalized x =
      fromImage (Morphism.acceptedImage (.primitive p) x) := by
  rfl

end Atlas.RawImageAction

namespace Atlas.RawImageSyntax
variable {Index : Type*} {Owner : Index → Type} {allocation : ∀ i, AtlasAllocation (Owner i)}
  {X M Y : Index}

def observation (op : Operation allocation X Y) (x : (allocation X).toAtlas.Element) :=
  (action op).normalized.observe x.val (x.traceValid (allocation X).toAtlas.pagination.folio.valid)

/-- Erasure, raw page evaluation and complete data evaluation all use the
same stored actions. Only the last assertion requires an owning input. -/
-- ALIGN: ATLAS-RAW-ACCEPTED-IMAGE.
theorem complete_observations (op : Operation allocation X Y) (ok : RetainsComponents op) :
    RawObject.erase (pageOperation op ok) = erase op ∧
    RawObject.object (pageOperation op ok) = (action op).normalized.object ∧
    ∀ x : (allocation X).toAtlas.Element,
      observation op x = RawImageAction.fromImage ((erase op).acceptedImage x) := by
  refine ⟨pageOperation_erase op ok, pageOperation_object op ok, fun x => ?_⟩
  unfold observation
  rw [(action_realizes op ok).normalized x, RawImageAction.indexed_normalized]
  exact congrArg RawImageAction.fromImage (Morphism.completePrimitive_image (erase op) x)

-- ALIGN: ATLAS-RAW-MATERIALIZED-IMAGE.
theorem materialize_image (f : Arrow allocation X Y) (ok : RetainsComponents f.materialize)
    (x : (allocation X).toAtlas.Element) :
    observation f.materialize x = RawImageAction.fromImage ((hom f).acceptedImage x) := by
  rw [(complete_observations _ ok).2.2 x, erase_materialize]
  rfl

theorem compose_retains (second : Arrow allocation M Y) (first : Arrow allocation X M)
    (s : RetainsComponents second.materialize) (f : RetainsComponents first.materialize) :
    RetainsComponents (AtlasHom.composeAtlasHoms second first).materialize ∧
      hom (AtlasHom.composeAtlasHoms second first) = AtlasHom.composeAtlasHoms (hom second) (hom first) := by
  induction first generalizing Y with
  | identity => cases second <;> exact ⟨s, rfl⟩
  | primitive op =>
      cases second with
      | identity => exact ⟨f, rfl⟩
      | primitive | composite => exact ⟨⟨s, f⟩, rfl⟩
  | composite middle first ih _ =>
      cases second with
      | identity => exact ⟨f, rfl⟩
      | primitive op =>
          obtain ⟨retains, eq⟩ := ih (.primitive op) s f.1
          exact ⟨⟨retains, f.2⟩, congrArg (fun t => AtlasHom.composite t (hom first)) eq⟩
      | composite last next =>
          obtain ⟨retains, eq⟩ := ih (.composite last next) s f.1
          exact ⟨⟨retains, f.2⟩, congrArg (fun t => AtlasHom.composite t (hom first)) eq⟩

-- ALIGN: ATLAS-RAW-COMPOSED-IMAGE.
theorem compose_image (second : Arrow allocation M Y) (first : Arrow allocation X M)
    (s : RetainsComponents second.materialize) (f : RetainsComponents first.materialize)
    (x : (allocation X).toAtlas.Element) :
    observation (AtlasHom.composeAtlasHoms second first).materialize x =
      RawImageAction.fromImage (Hom.acceptedImage (AtlasHom.composeAtlasHoms (hom second) (hom first)) x) := by
  obtain ⟨ok, eq⟩ := compose_retains second first s f
  rw [materialize_image _ ok, eq]

end Atlas.RawImageSyntax

end Datra.Executable
