import Executable.Atlas.CoveredAction
import Executable.Atlas.TransversalIndex

namespace Datra.Executable.Atlas.RawImageSyntax

variable {Index : Type*} {Owner : Index → Type}
  {allocation : ∀ i, AtlasAllocation (Owner i)} {S T : Index} {Result : Sort*}

/-- A raw consumer can call its argument even on admitted inputs for which
we lack cell ownership. Both actual allocations are fixed by its indices. -/
structure CoveredConsumer (allocation : ∀ i, AtlasAllocation (Owner i))
    (S T : Index) (Result : Sort*) where
  morphism : Operation allocation S T
  use : (forward : AdmittedCovered (allocation S) → AdmittedCovered (allocation T)) →
    (∀ input, (RawImageAction.normalization (allocation T)).apply (forward input).source =
      execute morphism input.source) → Result

namespace CoveredConsumer

theorem witness_agrees (witness : AtlasAllocation (Owner S)) (action : CoveredAction allocation S T)
    (owner : (allocation S).atlasDescription = witness.atlasDescription) :
    witness = action.witness :=
  (congrArg AtlasAllocation.mk owner.symm).trans action.witness_eq.symm

def useIdentity (consumer : CoveredConsumer allocation S S Result)
    (same : consumer.morphism = .identity) : Result :=
  consumer.use id (by intro input; rw [same, identity]; rfl)

def useMapped (consumer : CoveredConsumer allocation S T Result)
    (action : CoveredAction allocation S T)
    (same : TransversalIndex.identity consumer.morphism =
      TransversalIndex.identity action.arrow.materialize) : Result :=
  consumer.use action.forward (by
    intro input
    rw [TransversalIndex.identity_agrees _ _ same.symm]
    exact action.image input)

/-- Transport both indices together. The target-only case takes reflexive
source equality. No matching action is required to transport the callback. -/
theorem transport {S' T' : Index} (source : S = S') (target : T = T')
    (consumer : CoveredConsumer allocation S T Result) :
    let moved : CoveredConsumer allocation S' T' Result := source ▸ target ▸ consumer
    TransversalIndex.identity moved.morphism = TransversalIndex.identity consumer.morphism ∧
      HEq moved.use consumer.use := by
  cases source
  cases target
  exact ⟨rfl, HEq.rfl⟩

/-- An observation on genuine arguments can still inspect the complete
unhidden output, including a noncanonical occurrence and the chosen region. -/
def observe (op : Operation allocation S T)
    (use : ((allocation S).toAtlas.CertifiedCoveredElement → AdmittedCovered (allocation T)) → Result) :
    CoveredConsumer allocation S T Result :=
  ⟨op, fun forward _ => use (forward ∘ AdmittedCovered.ofCertified (allocation S))⟩

def observeCertified (op : Operation allocation S T)
    (use : ((allocation S).toAtlas.CertifiedCoveredElement → AdmittedCovered (allocation T)) → Result) :
    CoveredActionConsumer (allocation S).toAtlas (allocation T).toAtlas Result :=
  coveredActionConsumer (erase op)
    (fun forward _ => use (AdmittedCovered.ofCertified (allocation T) ∘ forward))

theorem identity_result (op : Operation allocation S S) (same : op = .identity)
    (use : ((allocation S).toAtlas.CertifiedCoveredElement → AdmittedCovered (allocation S)) → Result) :
    (observe op use).useIdentity same =
      useIdentityCoveredAction (observeCertified op use) (by cases same; rfl) := rfl

theorem mapped_result (op : Operation allocation S T) (action : CoveredAction allocation S T)
    (same : TransversalIndex.identity op = TransversalIndex.identity action.arrow.materialize)
    (regions : action.OwnsRegions)
    (use : ((allocation S).toAtlas.CertifiedCoveredElement → AdmittedCovered (allocation T)) → Result) :
    (observe op use).useMapped action same =
      useMappedCoveredAction (observeCertified op use) (action.certify regions)
        ((congrArg erase (TransversalIndex.identity_agrees _ _ same.symm)).trans
          (erase_materialize action.arrow)) := rfl

end CoveredConsumer
end Datra.Executable.Atlas.RawImageSyntax
