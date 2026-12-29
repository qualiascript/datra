import Executable.Atlas.DomanialInclusionNative
import Executable.Atlas.RankedDominionCoalition
import Executable.Atlas.ChainedDominionCoalition

namespace Datra.Executable.DomanialInclusion.Native
open CategoryTheory
open Atlas.RawCoalitionData

variable {A B Owner : Type}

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
  checked : ∀ value, witnessValid witness sameOwner (insertion.map value)
    (produced value).sourceInvariant.carrier = true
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

theorem range (input : PublicInsertion A target witness sameOwner) :
    input.insertion.HasRange Valid :=
  witnessRange witness sameOwner input.insertion input.sources input.checked

def syntax (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner) :
    Atlas.NativeCoalitionSyntax.Syntax ⟨Unit, owner.allocation⟩ ⟨Owner, target⟩ :=
  syntaxAtWitness owner target witness sameOwner input.insertion input.sources input.checked
    input.backward input.leftInverse

def arrow (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner) :
    Atlas.StableTransversal owner.atlas target.toAtlas :=
  Atlas.NativeCoalitionSyntax.toStable (syntax owner input)

theorem raw_preimage (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)
    (raw : Atlas.RawCoalitionData target) :
    Atlas.NativeCoalitionSyntax.rawPreimage (syntax owner input) raw =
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

end Datra.Executable.DomanialInclusion.Native
