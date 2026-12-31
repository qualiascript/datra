import Executable.Atlas.RawImageAction

namespace Datra.Executable.Atlas.RawImageSyntax

variable {Index : Type*} {Owner : Index → Type}

/-- Materialized primitives retain their own implementation on raw inputs.
Agreement with the indexed primitive is required on genuine inputs only. -/
structure Primitive (allocation : ∀ i, AtlasAllocation (Owner i)) (X Y : Index) where
  raw : RawImageAction (allocation X) (allocation Y)
  operation : PrimitiveAtlasMorphism (allocation X).toAtlas (allocation Y).toAtlas
  agrees : raw.Extends operation

abbrev Operation (allocation : ∀ i, AtlasAllocation (Owner i)) := AtlasMorphism (Primitive allocation)
abbrev Arrow (allocation : ∀ i, AtlasAllocation (Owner i)) := AtlasHom (Operation allocation)

variable {allocation : ∀ i, AtlasAllocation (Owner i)} {X M Y : Index}

def action {X Y : Index} : Operation allocation X Y → RawImageAction (allocation X) (allocation Y)
  | .primitive p => p.raw
  | .identity => .identity _
  | .composite second first => .composite (action second) (action first)

def erase {X Y : Index} : Operation allocation X Y → Morphism (allocation X).toAtlas (allocation Y).toAtlas
  | .primitive p => .primitive p.operation
  | .identity => .identity
  | .composite second first => .composite (erase second) (erase first)

theorem action_extends (op : Operation allocation X Y) :
    (action op).Extends (erase op).action := by
  induction op with
  | primitive p => exact p.agrees
  | identity => exact RawImageAction.identity_extends _
  | composite second first ih₂ ih₁ => exact ih₂.composite ih₁

def execute (op : Operation allocation X Y) (input : AdmittedImage (allocation X)) :
    AdmittedImage (allocation Y) :=
  (action op).normalized.apply input

theorem identity (input : AdmittedImage (allocation X)) :
    execute (.identity : Operation allocation X X) input =
      (RawImageAction.normalization (allocation X)).apply input :=
  RawImageAction.normalized_identity input

theorem composite (second : Operation allocation M Y) (first : Operation allocation X M)
    (input : AdmittedImage (allocation X)) :
    execute (.composite second first) input = execute second (execute first input) :=
  RawImageAction.normalized_composite (action second) (action first) input

theorem execute_certified (op : Operation allocation X Y) (input : AdmittedImage (allocation X))
    (payload : (allocation X).toAtlas.pages.payloadMatches input.val.1) :
    (execute op input).val = rawTransversalImage (allocation Y)
      (mapMaterializedTransversalImage (erase op)
        (transversalImageOfRaw (allocation X) input.val input.property payload)) :=
  (action_extends op).atRaw (erase op) input payload

theorem execute_representable (op : Operation allocation X Y) (input : AdmittedImage (allocation X)) :
    (∃ result, rawTransversalImage (allocation Y) result = (execute op input).val) ↔
      (allocation Y).toAtlas.pages.payloadMatches (execute op input).val.1 :=
  (action op).normalized.representable input

theorem identity_after (op : Operation allocation X Y) (input : AdmittedImage (allocation X)) :
    execute (.identity : Operation allocation Y Y) (execute op input) = execute op input := by
  rw [identity]
  exact (action op).normalized_output input

/-- Symbolic identity elimination and reassociation are valid before
restricting to the semantic carrier. A padded occurrence can therefore
be used directly in either identity branch. -/
theorem compose (second : Arrow allocation M Y) (first : Arrow allocation X M)
    (input : AdmittedImage (allocation X)) :
    execute (AtlasHom.composeAtlasHoms second first).materialize input =
      execute second.materialize (execute first.materialize input) := by
  induction first generalizing Y with
  | identity =>
    simp only [AtlasHom.composeAtlasHoms_right_identity, AtlasHom.materialize, identity]
    exact ((action second.materialize).normalized_input input).symm
  | primitive op =>
    cases second with
    | identity => exact (identity_after op input).symm
    | primitive | composite => rfl
  | composite middle first ih _ =>
    cases second with
    | identity => exact (identity_after (.composite middle.materialize first.materialize) input).symm
    | primitive op => exact ih (.primitive op) (execute first.materialize input)
    | composite last next => exact ih (.composite last next) (execute first.materialize input)

def hom {X Y : Index} : Arrow allocation X Y → Hom (allocation X).toAtlas (allocation Y).toAtlas
  | .primitive op => .primitive (erase op)
  | .identity => .identity
  | .composite second first => .composite (hom second) (hom first)

theorem erase_materialize (arrow : Arrow allocation X Y) :
    erase arrow.materialize = (hom arrow).materialize := by
  induction arrow with
  | primitive | identity => rfl
  | composite second first ih₂ ih₁ => exact congrArg₂ AtlasMorphism.composite ih₂ ih₁

theorem owners (arrow : Arrow allocation X Y) (source : AtlasWitness)
    (same : source.owner = (allocation X).toAtlas) :
    Hom.SymbolicOwned source (hom arrow) ∧
      Hom.targetWitness source (hom arrow) = atlasWitness (allocation Y).toAtlas := by
  have owns : source = atlasWitness (allocation X).toAtlas :=
    AtlasWitness.owner_injective _ _ (congrArg atlasOwner same)
  exact ⟨owns.symm ▸ Hom.indexed_owned (hom arrow), Hom.targetWitness_eq _ _ same⟩

/-- The raw result is the exact erasure of the materialized result on a
genuine source. No choice of extension on other inputs enters this law. -/
theorem materialize_certified (arrow : Arrow allocation X Y) (input : AdmittedImage (allocation X))
    (payload : (allocation X).toAtlas.pages.payloadMatches input.val.1) :
    (execute arrow.materialize input).val = rawTransversalImage (allocation Y)
      (mapMaterializedTransversalImage (hom arrow).materialize
        (transversalImageOfRaw (allocation X) input.val input.property payload)) := by
  rw [execute_certified arrow.materialize input payload, erase_materialize]

/-- Reopen the exact intermediate pair produced by the first action.
Interpreting the normalized symbolic composite gives the same final pair. -/
theorem compose_certified (second : Arrow allocation M Y) (first : Arrow allocation X M)
    (input : AdmittedImage (allocation X))
    (payload : (allocation X).toAtlas.pages.payloadMatches input.val.1) :
    (execute (AtlasHom.composeAtlasHoms second first).materialize input).val =
      rawTransversalImage (allocation Y)
        (mapMaterializedTransversalImage
          (Hom.materialize (AtlasHom.composeAtlasHoms (hom second) (hom first)))
          (transversalImageOfRaw (allocation X) input.val input.property payload)) := by
  let middle := mapMaterializedTransversalImage (hom first).materialize
    (transversalImageOfRaw (allocation X) input.val input.property payload)
  have saved : execute first.materialize input = RawImageAction.ofCertified (allocation M) middle :=
    Subtype.ext (materialize_certified first input payload)
  rw [compose, saved, Transversal.symbolicCompositeTransversalImage
    (X := allocation X) (M := allocation M) (Y := allocation Y) (hom first) (hom second)]
  have result := materialize_certified second (RawImageAction.ofCertified (allocation M) middle)
    (rawTransversalImage_payload (allocation M) middle)
  simpa only [RawImageAction.ofCertified, transversalImageOfRaw_raw] using result

end Datra.Executable.Atlas.RawImageSyntax
