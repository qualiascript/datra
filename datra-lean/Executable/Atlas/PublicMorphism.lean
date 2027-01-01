import Executable.Atlas.TransposalObjects
import Executable.Atlas.MaterializationIndex
import Executable.Atlas.ImagePayload

namespace Datra.Executable.Atlas.RawObject
open TransversalIndex
variable {X M Y : Atlas}

/-- Promote an action without changing its dependent insertion or its raw
object function. The latter is normalized at both ends of the action. -/
theorem primitive_fields (p : Primitive X Y) :
    let m : Operation X Y := .primitive p
    (erase m).sourceOwner = atlasOwner X ∧ (erase m).targetOwner = atlasOwner Y ∧
      (erase m).ownersCompatible ∧ (erase m).isIdentity = false ∧
      (erase m).action = p.operation ∧
      object m = normalizeElement Y ∘ p.object ∘ normalizeElement X :=
  ⟨rfl, rfl, trivial, rfl, rfl, rfl⟩

/-- Direct traversal of the public Hom, including an identity at a padded
or malformed occurrence. -/
def symbolic {X Y : Atlas} : Arrow X Y → PageElement X.pages → PageElement Y.pages
  | .identity, x => normalizeElement X x
  | .primitive op, x => object op x
  | .composite second first, x => symbolic second (symbolic first x)

theorem materialize_symbolic (f : Arrow X Y) : object f.materialize = symbolic f := by
  induction f with
  | identity | primitive => rfl
  | composite second first ih₂ ih₁ =>
      funext x
      change object second.materialize (object first.materialize x) = _
      rw [ih₁, ih₂]
      rfl

/-- Direct traversal and materialization agree even outside the valid
carrier. On owning elements erasure gives the dependent object action. -/
theorem symbolic_owning (f : Arrow X Y) (x : X.Element) :
    symbolic f x.val = ((hom f).symbolicObject x).val := by
  rw [← materialize_symbolic, object_owning, erase_materialize, Hom.materialize_symbolicObject]

theorem symbolic_compose (second : Arrow M Y) (first : Arrow X M) :
    symbolic (AtlasHom.composeAtlasHoms second first) = symbolic second ∘ symbolic first := by
  simp only [← materialize_symbolic]
  exact funext (compose_object second first)

/-- The compatibility proof checks all joins. Use the recovered source
owner to restore the indices, including when a primitive ignores the
supplied witness. This preserves the entire raw syntax. -/
theorem materializeAt_retains (f : Arrow X Y) (w : AtlasWitness)
    (compatible : Hom.ownersCompatible w (hom f))
    (actual : Hom.sourceOwner w (hom f) = atlasOwner X) :
    let endpoints := witnesses (hom f) w actual
    let op := forIndices (congrArg AtlasWitness.owner endpoints.1)
      (congrArg AtlasWitness.owner endpoints.2) (materializeAt f w compatible)
    op = f.materialize ∧ (erase op).sourceOwner = Hom.sourceOwner w (hom f) ∧
      (erase op).targetOwner = Hom.targetOwner w (hom f) ∧
      (erase op).ownersCompatible ∧ object op = symbolic f := by
  intro endpoints op
  have recover {S T : Atlas} (m : Operation S T) (s : S = X) (t : T = Y)
      (equal : HEq m f.materialize) : forIndices s t m = f.materialize := by
    cases s
    cases t
    exact eq_of_heq equal
  have same : op = f.materialize := recover _ _ _ (materializeAt_agrees f w compatible actual)
  rw [same]
  have target := Hom.targetWitness_owner (hom f) w
  rw [endpoints.2] at target
  exact ⟨rfl, (Morphism.owners _).1.trans actual.symm, (Morphism.owners _).2.trans target,
    Morphism.owners_compatible _, materialize_symbolic f⟩

end Datra.Executable.Atlas.RawObject

namespace Datra.Executable.Atlas
variable {S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}
variable {x : PageElement X.atlasDescription.pagination.pages}
variable {y : PageElement Y.atlasDescription.pagination.pages}

/-- Applying a raw packet checks membership at its own endpoints. Neither
endpoint needs an occurrence certificate to use this insertion. -/
theorem applyRawInsertion (mapping : DomanialInsertion (X.AcceptedDatum x) (Y.AcceptedDatum y))
    (datum : X.AcceptedDatum x) :
    let result := mapping.map datum
    acceptedTransversalPayload datum mapping = ⟨y, result.val⟩ ∧
      Y.acceptsDatum y result.val = true ∧
      (mapping.preimage result).map Subtype.val = some datum.val := by
  exact ⟨rfl, (mapping.map datum).property, by simp only [mapping.leftInverse, Option.map_some]⟩

/-- Characterize every successful raw inverse, including a chosen value
outside the forward image. No search for a replacement inverse is involved. -/
theorem rawPreimage_iff (mapping : DomanialInsertion (X.AcceptedDatum x) (Y.AcceptedDatum y))
    (datum : Y.AcceptedDatum y) (a : X.atlasDescription.cellData x.cell) :
    (mapping.preimage datum).map Subtype.val = some a ↔
      ∃ h : X.acceptsDatum x a = true, mapping.preimage datum = some ⟨a, h⟩ := by
  constructor
  · intro found
    obtain ⟨⟨value, h⟩, inverse, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨h, inverse⟩
  · rintro ⟨h, inverse⟩
    rw [inverse]
    rfl

end Datra.Executable.Atlas

namespace Datra.Executable.PrimitiveAtlasMorphism
variable {S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}
variable {x : X.toAtlas.Element} {y : Y.toAtlas.Element}

/-- Change only the membership proofs of the two actual endpoint carriers.
The stored inverse can also succeed outside the image. -/
def OwnedAtlasInsertion.accepted (p : OwnedAtlasInsertion X.toAtlas Y.toAtlas x y) :
    DomanialInsertion (X.AcceptedDatum x.val) (Y.AcceptedDatum y.val) :=
  p.insertion.reindex (X.acceptedCarrierEquiv x) (Y.acceptedCarrierEquiv y)

theorem applyOwnedInsertion_accepted (p : OwnedAtlasInsertion X.toAtlas Y.toAtlas x y)
    (datum : X.AcceptedDatum x.val) :
    let result := p.accepted.map datum
    Y.acceptsDatum y.val result.val = true ∧
      result.val = (applyOwnedInsertion p ((X.acceptedCarrierEquiv x).symm datum)).val ∧
      p.accepted.preimage result = some datum :=
  ⟨(p.accepted.map datum).property, rfl, p.accepted.leftInverse datum⟩

theorem OwnedAtlasInsertion.accepted_preimage (p : OwnedAtlasInsertion X.toAtlas Y.toAtlas x y)
    (datum : Y.AcceptedDatum y.val) :
    (p.accepted.preimage datum).map Subtype.val =
      (p.insertion.preimage ((Y.acceptedCarrierEquiv y).symm datum)).map Subtype.val := by
  simp only [accepted, DomanialInsertion.reindex, Option.map_map,
    Function.comp_def, AtlasAllocation.acceptedCarrierEquiv_val]

end Datra.Executable.PrimitiveAtlasMorphism
