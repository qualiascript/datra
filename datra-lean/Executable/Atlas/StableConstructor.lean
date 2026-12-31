import Executable.Atlas.NativeCoalitionAction
import Executable.Atlas.TransposalSyntax

namespace Datra.Executable.Atlas

namespace NativeTransposal

variable {X Y : Atlas}

/-- The endpoint test on the supplied lower transposal. An identity carries
no stored target, so this branch needs the equality of the actual owners. -/
def EndpointOwners (tree : Syntax X Y) : Prop :=
  TransposalPath.OwnersCompatible (fun {X _} _ => atlasOwner X)
      (fun {_ Y} _ => atlasOwner Y) tree ∧
    (TransposalPath.sourceOwner (fun {X _} _ => atlasOwner X) tree = none ∨
      TransposalPath.sourceOwner (fun {X _} _ => atlasOwner X) tree = some (atlasOwner X)) ∧
    ((TransposalPath.targetOwner (fun {_ Y} _ => atlasOwner Y) tree = none ∧
        atlasOwner X = atlasOwner Y) ∨
      TransposalPath.targetOwner (fun {_ Y} _ => atlasOwner Y) tree = some (atlasOwner Y))

theorem EndpointOwners.included {tree : Syntax X Y} (owners : EndpointOwners tree) :
    Hom.SymbolicOwned (atlasWitness X) (RawObject.hom (included tree)) ∧
      Hom.targetOwner (atlasWitness X) (RawObject.hom (included tree)) = atlasOwner Y := by
  obtain ⟨compatible, source, target⟩ := owners
  obtain ⟨owned, witness⟩ := included_owned tree (atlasWitness X) compatible source
  refine ⟨owned, witness.trans ?_⟩
  have resolved := TransposalPath.targetEvidence_owner (Evidence := fun _ => AtlasWitness)
    (fun {_ Y} _ => atlasWitness Y) (fun w => atlasWitnessOwner w) tree (atlasWitness X)
  refine resolved.trans ?_
  change (TransposalPath.targetOwner (fun {_ Y} _ => atlasOwner Y) tree).getD (atlasOwner X) =
    atlasOwner Y
  rcases target with ⟨empty, same⟩ | retained
  · rw [empty]
    exact same
  · rw [retained]
    rfl

end NativeTransposal

namespace NativeCoalitionSyntax
open RawCoalitionData

variable {X Y : Allocation}

/-- Source recovery follows the stable action, even if the lower
transposal is identity. Only a path of identities uses its argument. -/
def sourceWitness {X Y : Allocation} : Syntax X Y → AtlasWitness → AtlasWitness
  | .primitive _ => fun _ => atlasWitness X.2.toAtlas
  | .identity => id
  | .composite second first => sourceWitness first ∘ sourceWitness second

theorem sourceWitness_owner (arrow : Syntax X Y) (target : AtlasWitness) :
    atlasWitnessOwner (sourceWitness arrow target) =
      (StableCoalitionSyntax.sourceOwner (interpreted arrow)).getD (atlasWitnessOwner target) := by
  induction arrow generalizing target with
  | primitive | identity => rfl
  | composite second first ih₂ ih₁ =>
    simp only [sourceWitness, Function.comp_apply, ih₁, ih₂, interpreted,
      StableCoalitionSyntax.sourceOwner, TransposalPath.sourceOwner]
    cases TransposalPath.sourceOwner (fun {X _} _ => atlasOwner X) (interpreted first) <;> rfl

theorem sourceWitness_comp {M : Allocation} (second : Syntax M Y) (first : Syntax X M)
    (target : AtlasWitness) :
    sourceWitness (AtlasHom.composeAtlasHoms second first) target =
      sourceWitness first (sourceWitness second target) := by
  apply AtlasWitness.owner_injective
  change _ = atlasWitnessOwner (sourceWitness (.composite second first) target)
  rw [sourceWitness_owner, sourceWitness_owner, interpreted_comp,
    (StableCoalitionSyntax.normalized_owners (interpreted second) (interpreted first)).1]
  rfl

/-- Keep the actual native tree as evidence. Its optional owners and raw
operations cannot be read back from the semantic Hom alone. -/
theorem lower_projections (arrow : Syntax X Y)
    (tree : NativeTransposal.Syntax X.2.toAtlas Y.2.toAtlas)
    (lower : (toStable arrow).underlying.underlying.underlying = NativeTransposal.toTransposal tree)
    (owners : NativeTransposal.EndpointOwners tree) :
    let transversal := (toStable arrow).underlying
    let projected := transversal.underlying.underlying
    transversal.CoverageOwnedBy (atlasOwner X.2.toAtlas) ∧
      transversal.coveredTargetOwner (atlasOwner X.2.toAtlas) = atlasOwner Y.2.toAtlas ∧
      projected.hom = RawObject.hom (NativeTransposal.included tree) ∧
      Hom.SymbolicOwned (atlasWitness X.2.toAtlas) projected.hom ∧
      Hom.targetOwner (atlasWitness X.2.toAtlas) projected.hom = atlasOwner Y.2.toAtlas ∧
      ∀ target, (projected.preimage target).map TransposalElementData.ofElement =
        OwnedTransposalSyntax.preimage (NativeTransposal.actions tree)
          (TransposalElementData.ofElement target) := by
  obtain ⟨covered, target⟩ := Transversal.coverage_owned (toStable arrow).underlying
  refine ⟨covered, target, ?_⟩
  rw [lower]
  exact ⟨rfl, owners.included.1, owners.included.2, NativeTransposal.preimage_retains tree⟩

/-- The primitive retains the original transversal with its ordered and
coverage projections, even when the supplied lower action is identity. -/
theorem ofRawInverse_owners (transversal : Transversal X.2.toAtlas Y.2.toAtlas)
    (preserves : stableOriginPreserved transversal = true)
    (backward : RawCoalitionData Y.2 → Option (Source X))
    (leftInverse : ∀ source : Source X, backward
      (ofElement Y.2 (mapCoalitionElement transversal (canonicalEquiv X.2 source)).val) = some source) :
    let arrow : Syntax X Y := .primitive (ofRawInverse transversal preserves backward leftInverse)
    (toStable arrow).underlying = transversal ∧
      StableCoalitionSyntax.OwnersCompatible (interpreted arrow) ∧
      StableCoalitionSyntax.sourceOwner (interpreted arrow) = some (atlasOwner X.2.toAtlas) ∧
      StableCoalitionSyntax.targetOwner (interpreted arrow) = some (atlasOwner Y.2.toAtlas) ∧
      ∀ target, rawPreimage arrow target = (backward target).map Subtype.val :=
  ⟨rfl, trivial, rfl, rfl, ofRawInverse_lookup transversal preserves backward leftInverse⟩

end NativeCoalitionSyntax
end Datra.Executable.Atlas
