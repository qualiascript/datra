import Executable.Atlas.OwnedTransposalElement

namespace Datra.Executable.Atlas.TransposalElementData

variable {X Y : Atlas}

/-- Erase only the nominal scope. The runtime equality instance compares page
and position, whereas the indexed contracts also retain the trace and cell. -/
def identity (x : TransposalElementData X) : PageElement () :=
  ⟨x.source.page, x.source.position, x.source.trace, x.source.cell⟩

theorem identity_injective : Function.Injective (identity (X := X)) := by
  rintro ⟨⟨p, i, t, c⟩⟩ ⟨⟨q, j, u, d⟩⟩ h
  simpa [identity] using h

def preimageIdentity (result : Option (TransposalElementData X)) : Option (PageElement ()) :=
  result.map identity

theorem preimageIdentity_injective : Function.Injective (preimageIdentity (X := X)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [preimageIdentity, identity_injective.eq_iff]

theorem indexedElementWitness_agrees (witness other : AtlasWitness)
    (same : atlasWitnessOwner other = atlasWitnessOwner witness) :
    indexedElementWitness witness = other :=
  AtlasWitness.owner_injective _ _ same.symm

/-- An index change transports the existing record. The reflexive case recovers
the raw indexing and unindexing operations on the owner-specific carrier. -/
def forIndex (e : X = Y) : TransposalElementData X ≃ TransposalElementData Y :=
  Equiv.cast (congrArg TransposalElementData e)

theorem forIndex_refl (x : TransposalElementData X) :
    forIndex rfl x = indexed x ∧ (forIndex rfl).symm x = unindexed x := ⟨rfl, rfl⟩

theorem forIndex_retains (e : X = Y) (x : TransposalElementData X) :
    identity (forIndex e x) = identity x ∧ (valid Y (forIndex e x) ↔ valid X x) := by
  cases e
  exact ⟨rfl, Iff.rfl⟩

theorem forIndex_preimage (e : X = Y) (result : Option (TransposalElementData X)) :
    preimageIdentity (result.map (forIndex e)) = preimageIdentity result := by
  cases result with
  | none => rfl
  | some x => exact congrArg some (forIndex_retains e x).1

end Datra.Executable.Atlas.TransposalElementData

namespace Datra.Executable.Atlas.OwnedTransposalElement

variable {X Y : Atlas}

/-- Changing the datum family at a fixed pagination keeps the entire native
occurrence. The owning certificate supplies the normalization premise. -/
-- ALIGN: ATLAS-TRANSPOSAL-OWNING-RELABEL.
theorem relabel_occurrence (pagination : X.pagination = Y.pagination)
    (element : OwnedTransposalElement X) :
    (relabel pagination element).raw.source =
      cast (congrArg (fun p : Pagination => PageElement p.pages) pagination) element.raw.source := by
  rw [relabel_raw]
  exact (TransposalElementData.relabel_valid pagination element.raw element.raw_valid).2

/-- Index and unindex the original owning element, including its folio evidence.
The inverse is the reverse transport even for owners with identical scalar data. -/
def forIndex (e : X = Y) : OwnedTransposalElement X ≃ OwnedTransposalElement Y :=
  Equiv.cast (congrArg OwnedTransposalElement e)

theorem forIndex_retains (e : X = Y) (x : OwnedTransposalElement X) :
    atlasOwner Y = atlasOwner X ∧ (forIndex e x).raw = TransposalElementData.forIndex e x.raw ∧
      (forIndex e x).raw.identity = x.raw.identity := by
  cases e
  exact ⟨rfl, rfl, rfl⟩

theorem unindex_retains (e : X = Y) (y : OwnedTransposalElement Y) :
    atlasOwner X = atlasOwner Y ∧ ((forIndex e).symm y).raw = (TransposalElementData.forIndex e).symm y.raw ∧
      ((forIndex e).symm y).raw.identity = y.raw.identity := by
  cases e
  exact forIndex_retains rfl y

/-- For genuine elements of one owner the implementation's scalar equality
recovers exactly the complete occurrence. This uses ownership on both sides. -/
theorem identity_iff_equal (x y : OwnedTransposalElement X) :
    x.raw.identity = y.raw.identity ↔ TransposalElement.equal x.toElement y.toElement = true := by
  rw [TransposalElement.equal_iff, TransposalElementData.identity_injective.eq_iff,
    raw_injective.eq_iff]
  exact (elementEquiv X).injective.eq_iff.symm

theorem forIndex_semantics (e : X = Y) (x : OwnedTransposalElement X) :
    (forIndex e x).toElement.toSemantics =
      cast (congrArg (fun owner : Atlas => owner.toSemantics.El) e) x.toElement.toSemantics := by
  cases e
  rfl

end Datra.Executable.Atlas.OwnedTransposalElement
