import Executable.Atlas.CoveredAction
import Executable.Atlas.ImageElimination

namespace Datra.Executable.Atlas.RawImageSyntax

variable {Index : Type*} {Owner : Index → Type}
  {allocation : ∀ i, AtlasAllocation (Owner i)} {S M T : Index}

/-- The primitive covers the exact output of the ordered operation.
Its choice of region must be genuine on genuine arguments for the
whole result to have an interpretation. -/
structure CoveredPrimitive (allocation : ∀ i, AtlasAllocation (Owner i)) (S T : Index) where
  ordered : OrderedTransposal (allocation S).toAtlas (allocation T).toAtlas
  arrow : Arrow allocation S T
  retains : hom arrow = ordered.underlying.hom
  select : (input : AdmittedCovered (allocation S)) →
    {output : AdmittedCovered (allocation T) //
      output.source = execute arrow.materialize input.source}
  region : ∀ input, input.Owned →
    (allocation T).toAtlas.pages.payloadMatches (select input).val.region.val.1

namespace CoveredPrimitive

def covered (p : CoveredPrimitive allocation S T) : CoveredAction allocation S T where
  witness := allocation S
  owner := rfl
  arrow := p.arrow
  forward input := (p.select input).val
  image input := by
    rw [(p.select input).property]
    exact (action p.arrow.materialize).normalized_output _

theorem exact_image (p : CoveredPrimitive allocation S T)
    (input : (allocation S).toAtlas.CertifiedCoveredElement) :
    ((p.covered.certify p.region).forward input).data = transversalImage p.ordered input := by
  apply transversalImageIdentity_agrees
  apply (transversalImageIdentity_raw (allocation T) _ _).mpr
  apply (rawTransversalImageIdentity_iff (allocation T) _ _).mpr
  exact (congrArg Subtype.val (p.select (AdmittedCovered.ofCertified _ input)).property).trans
    (coveredResult_image p.arrow p.ordered p.retains input)

/-- Recover the actual witness callback without searching for a region
or decoding its rank a second time. -/
def interpret (p : CoveredPrimitive allocation S T) :
    TransversalAction (allocation S).toAtlas (allocation T).toAtlas where
  ordered := p.ordered
  preserves input := by
    let output := (p.covered.certify p.region).forward input
    refine ⟨output.val.witness, output.property.1, ?_⟩
    rw [transversalImageCovered, ← p.exact_image input]
    exact output.property.2

theorem map_interpret (p : CoveredPrimitive allocation S T)
    (input : (allocation S).toAtlas.CertifiedCoveredElement) :
    mapTransversalAction p.interpret input = (p.covered.certify p.region).forward input := by
  apply Subtype.ext
  let out := (p.covered.certify p.region).forward input
  exact congrArg (fun pair : (allocation T).toAtlas.DataElement =>
    (⟨pair.1, pair.2, out.val.witness⟩ : (allocation T).toAtlas.CoveredPageElement))
      (p.exact_image input).symm

end CoveredPrimitive

abbrev CoveredPath (allocation : ∀ i, AtlasAllocation (Owner i)) :=
  AtlasHom (CoveredPrimitive allocation)

namespace CoveredPath

/-- Resolve an unchanged path using the caller's allocation. A path carrying
a primitive still runs its callback when the included Hom is identity. -/
def resolve {S T : Index} : CoveredPath allocation S T → CoveredAction allocation S T
  | .identity => ⟨allocation _, rfl, .identity, id, fun input => (identity input.source).symm⟩
  | .primitive p => p.covered
  | .composite second first => (resolve second).comp (resolve first)

def interpret {S T : Index} : CoveredPath allocation S T →
    Transversal (allocation S).toAtlas (allocation T).toAtlas
  | .identity => .identity
  | .primitive p => .primitive p.interpret
  | .composite second first => .composite (interpret second) (interpret first)

theorem owns (path : CoveredPath allocation S T) : (resolve path).OwnsRegions := by
  induction path with
  | identity => exact fun _ carrier => carrier.region
  | primitive p => exact p.region
  | composite second first ih₂ ih₁ => exact ih₂.comp ih₁

theorem included (path : CoveredPath allocation S T) :
    hom (resolve path).arrow = (interpret path).underlying.underlying.hom := by
  induction path with
  | identity => rfl
  | primitive p => exact p.retains
  | composite second first ih₂ ih₁ =>
    exact (CoveredAction.hom_comp (resolve second).arrow (resolve first).arrow).trans
      ((congrArg₂ AtlasHom.composeAtlasHoms ih₂ ih₁).trans
        (OrderedTransposal.comp_hom (interpret second).underlying (interpret first).underlying).symm)

theorem mapCovered (path : CoveredPath allocation S T)
    (input : (allocation S).toAtlas.CertifiedCoveredElement) :
    AdmittedCovered.ofCertified (allocation T) ((interpret path).mapCovered input) =
      (resolve path).forward (AdmittedCovered.ofCertified (allocation S) input) := by
  induction path with
  | identity => rfl
  | primitive p => exact congrArg (AdmittedCovered.ofCertified _) (p.map_interpret input)
  | composite second first ih₂ ih₁ =>
    rw [interpret, Transversal.mapCovered_composite, ih₂, ih₁]
    rfl

/-- The caller can inspect as many results of the same resolved map as
it needs. Equality concerns the entire callback, including region choices. -/
theorem eliminate {Result : Sort*} (path : CoveredPath allocation S T)
    (use : ((allocation S).toAtlas.CertifiedCoveredElement → AdmittedCovered (allocation T)) → Result) :
    withAtlasTransversalCoveredAction (interpret path)
      (fun forward => use (AdmittedCovered.ofCertified (allocation T) ∘ forward)) =
        use ((resolve path).forward ∘ AdmittedCovered.ofCertified (allocation S)) :=
  congrArg use (funext (mapCovered path))

/-- If no primitive contributed a coverage owner, the raw mapper accepts
even an unchecked record. This includes composites of identities. -/
theorem unchanged {Packet : Index → Type*}
    (forward : ∀ {i j}, CoveredPrimitive allocation i j → Packet i → Packet j)
    (path : CoveredPath allocation S T) (empty : (interpret path).coverageSourceOwner = none)
    (input : Packet S) : HEq (TransposalPath.mapObject @forward path input) input := by
  induction path with
  | identity => exact HEq.rfl
  | primitive p => contradiction
  | composite second first ih₂ ih₁ =>
    have left : (interpret first).coverageSourceOwner = none := by
      cases h : (interpret first).coverageSourceOwner with
      | none => rfl
      | some owner =>
        simp [interpret, Transversal.coverageSourceOwner, Transversal.coverageSyntax,
          TransposalPath.sourceOwner] at h empty
        rw [h] at empty
        contradiction
    have right : (interpret second).coverageSourceOwner = none := by
      unfold Transversal.coverageSourceOwner at left ⊢
      simpa only [interpret, Transversal.coverageSourceOwner, Transversal.coverageSyntax,
        TransposalPath.sourceOwner, left] using empty
    exact HEq.trans (ih₂ right (TransposalPath.mapObject @forward first input)) (ih₁ left input)

theorem resolve_arrow (path : CoveredPath allocation S T) :
    (resolve path).arrow = path.expandNormalized (fun p => p.arrow) := by
  induction path with
  | identity | primitive => rfl
  | composite second first ih₂ ih₁ => exact congrArg₂ AtlasHom.composeAtlasHoms ih₂ ih₁

/-- Identity elimination and reassociation preserve the returned packet
for every admitted argument, without requiring either cell to be genuine. -/
theorem resolve_comp (second : CoveredPath allocation M T) (first : CoveredPath allocation S M)
    (input : AdmittedCovered (allocation S)) :
    (resolve (AtlasHom.composeAtlasHoms second first)).forward input =
      (resolve second).forward ((resolve first).forward input) := by
  induction first generalizing T with
  | identity => rw [AtlasHom.composeAtlasHoms_right_identity]; rfl
  | primitive => cases second <;> rfl
  | composite middle initial ih _ =>
    cases second with
    | identity => rfl
    | primitive p => exact ih (.primitive p) ((resolve initial).forward input)
    | composite last next => exact ih (.composite last next) ((resolve initial).forward input)

theorem interpret_comp (second : CoveredPath allocation M T) (first : CoveredPath allocation S M) :
    interpret (AtlasHom.composeAtlasHoms second first) =
      Transversal.comp (interpret second) (interpret first) := by
  induction first generalizing T with
  | identity | primitive => cases second <;> rfl
  | composite middle initial ih _ =>
    cases second with
    | identity => rfl
    | primitive p =>
      exact congrArg (fun f => Transversal.composite f (interpret initial)) (ih (.primitive p))
    | composite last next =>
      exact congrArg (fun f => Transversal.composite f (interpret initial)) (ih (.composite last next))
end CoveredPath
end Datra.Executable.Atlas.RawImageSyntax
