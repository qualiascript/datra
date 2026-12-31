import Executable.Atlas.Materialization
import Executable.Atlas.Order
import Executable.Atlas.OwnedTransposalElement

namespace Datra.Executable.Atlas

/-- Owning operations carry the actual source evidence and agree with the
original raw operations. Raw lookup remains observable on every input. -/
structure TransposalAction (X Y : Atlas) where
  map : TransposalElementData X → TransposalElementData Y
  preimage : TransposalElementData Y → Option (TransposalElementData X)
  map_valid : ∀ source, TransposalElementData.valid X source → TransposalElementData.valid Y (map source)
  preimage_valid : ∀ target source, TransposalElementData.valid Y target → preimage target = some source → TransposalElementData.valid X source
  mapOwned : OwnedTransposalElement X → OwnedTransposalElement Y
  preimageOwned : OwnedTransposalElement Y → Option (OwnedTransposalElement X)
  mapOwned_raw : ∀ source, (mapOwned source).raw = map source.raw
  preimageOwned_raw : ∀ target, (preimageOwned target).map OwnedTransposalElement.raw = preimage target.raw
  leftInverse : ∀ source : OwnedTransposalElement X, preimage (map source.raw) = some source.raw

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-ACTION.
def transposalAction {X Y : Atlas}
    (forward : TransposalElementData X → TransposalElementData Y)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (forwardValid : ∀ source, TransposalElementData.valid X source → TransposalElementData.valid Y (forward source))
    (backwardValid : ∀ target source, TransposalElementData.valid Y target → backward target = some source → TransposalElementData.valid X source)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ source, (owningForward source).raw = forward source.raw)
    (backwardRetains : ∀ target, (owningBackward target).map OwnedTransposalElement.raw = backward target.raw)
    (leftInverse : ∀ source : OwnedTransposalElement X, backward (forward source.raw) = some source.raw) : TransposalAction X Y :=
  ⟨forward, backward, forwardValid, backwardValid,
    owningForward, owningBackward, forwardRetains, backwardRetains, leftInverse⟩

namespace TransposalAction

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-PREIMAGE-CALLBACK.
def indexedPreimage {X Y : Atlas}
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (target : TransposalElementData Y) : Option (TransposalElementData X) :=
  (backward (TransposalElementData.unindexed target)).map TransposalElementData.indexed

theorem indexedPreimage_retains {X Y : Atlas}
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (target : TransposalElementData Y) : indexedPreimage backward target = backward target := by
  change (backward target).map TransposalElementData.indexed = backward target
  cases backward target <;> rfl

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-LEFT-INVERSE-CALLBACK.
theorem indexedLeftInverse {X Y : Atlas}
    (forward : TransposalElementData X → TransposalElementData Y)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (leftInverse : ∀ source : OwnedTransposalElement X, backward (forward source.raw) = some source.raw)
    (source : OwnedTransposalElement X) :
    indexedPreimage backward (forward source.raw) = some source.raw := by
  rw [indexedPreimage_retains]
  exact leftInverse source

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-CONSTRUCTION.
def indexedConstruction {X Y : Atlas} (hom : Hom X Y) (action : TransposalAction X Y) :
    Hom X Y × TransposalAction X Y :=
  (hom, transposalAction action.map (indexedPreimage action.preimage) action.map_valid
    (by intro target source valid found; exact action.preimage_valid target source valid
          (by simpa only [indexedPreimage_retains] using found))
    action.mapOwned action.preimageOwned action.mapOwned_raw
    (by intro target; rw [indexedPreimage_retains]; exact action.preimageOwned_raw target)
    (indexedLeftInverse action.map action.preimage action.leftInverse))

theorem indexedConstruction_retains {X Y : Atlas} (hom : Hom X Y) (action : TransposalAction X Y) :
    (indexedConstruction hom action).1 = hom ∧
      (indexedConstruction hom action).2.map = action.map ∧
      (indexedConstruction hom action).2.preimage = action.preimage := by
  refine ⟨rfl, rfl, ?_⟩
  funext target
  exact indexedPreimage_retains action.preimage target

/-- Genuine index adaptation preserves the entire action, including both owning
callbacks and every raw inverse result, not only its semantic forward map. -/
theorem indexedConstruction_eq {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) : indexedConstruction hom action = (hom, action) := by
  have backward : indexedPreimage action.preimage = action.preimage :=
    funext (indexedPreimage_retains action.preimage)
  unfold indexedConstruction
  simp only [backward]
  cases action
  rfl

/-- Index adaptation retains the complete owning forward result. -/
theorem indexedConstruction_owningMap {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (source : OwnedTransposalElement X) :
    (indexedConstruction hom action).2.mapOwned source = action.mapOwned source := rfl

/-- Index adaptation retains the complete optional owning inverse result. -/
theorem indexedConstruction_owningPreimage {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (target : OwnedTransposalElement Y) :
    (indexedConstruction hom action).2.preimageOwned target = action.preimageOwned target := rfl

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-LEFT-INVERSE.
theorem accepted_leftInverse {X Y : Atlas} (action : TransposalAction X Y)
    (source : OwnedTransposalElement X) :
    action.preimage (action.map source.raw) = some source.raw := action.leftInverse source

/-- The raw inverse equation determines the whole owning result because
the domain is fixed by the actual source Atlas. -/
theorem owning_leftInverse {X Y : Atlas} (action : TransposalAction X Y)
    (source : OwnedTransposalElement X) :
    action.preimageOwned (action.mapOwned source) = some source := by
  apply Option.map_injective OwnedTransposalElement.raw_injective
  rw [action.preimageOwned_raw, action.mapOwned_raw, action.leftInverse]
  rfl

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-IDENTITY.
def identity (X : Atlas) : TransposalAction X X where
  map := id
  preimage := some
  map_valid _ valid := valid
  preimage_valid _ _ valid found := by cases found; exact valid
  mapOwned := id
  preimageOwned := some
  mapOwned_raw _ := rfl
  preimageOwned_raw _ := rfl
  leftInverse _ := rfl

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-IDENTITY-CALLBACKS.
theorem identity_callbacks (X : Atlas) (source : TransposalElementData X) :
    (identity X).map source = source ∧ (identity X).preimage source = some source := ⟨rfl, rfl⟩

theorem identity_owning (X : Atlas) (source : OwnedTransposalElement X) :
    (identity X).mapOwned source = source ∧ (identity X).preimageOwned source = some source :=
  ⟨rfl, rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY-PREIMAGE-VALIDITY.
theorem identity_preimage_valid (X : Atlas) (target source : TransposalElementData X)
    (found : (identity X).preimage target = some source) :
    TransposalElementData.valid X target → TransposalElementData.valid X source := by
  cases found
  exact id

def comp {X Y Z : Atlas} (second : TransposalAction Y Z) (first : TransposalAction X Y) :
    TransposalAction X Z where
  map source := second.map (first.map source)
  preimage := DomanialInsertion.composePartialInverses first.preimage second.preimage
  map_valid source valid := second.map_valid _ (first.map_valid source valid)
  preimage_valid target source valid found := by
    cases middleFound : second.preimage target with
    | none => simp [DomanialInsertion.composePartialInverses, middleFound] at found
    | some middle =>
      exact first.preimage_valid middle source (second.preimage_valid _ _ valid middleFound)
        (by simpa [DomanialInsertion.composePartialInverses, middleFound] using found)
  mapOwned source := second.mapOwned (first.mapOwned source)
  preimageOwned target := (second.preimageOwned target).bind first.preimageOwned
  mapOwned_raw source := by rw [second.mapOwned_raw, first.mapOwned_raw]
  preimageOwned_raw target := by
    have retained := second.preimageOwned_raw target
    cases found : second.preimageOwned target with
    | none =>
        have rawNone : second.preimage target.raw = none := by simpa [found] using retained.symm
        simp [rawNone, DomanialInsertion.composePartialInverses]
    | some middle =>
        have rawSome : second.preimage target.raw = some middle.raw := by simpa [found] using retained.symm
        simpa [found, rawSome, DomanialInsertion.composePartialInverses] using first.preimageOwned_raw middle
  leftInverse source := by
    have secondInverse := second.leftInverse (first.mapOwned source)
    rw [first.mapOwned_raw] at secondInverse
    simp [DomanialInsertion.composePartialInverses, secondInverse, first.leftInverse source]

theorem comp_map {X Y Z : Atlas} (second : TransposalAction Y Z) (first : TransposalAction X Y)
    (source : TransposalElementData X) :
    (comp second first).map source = second.map (first.map source) := rfl

theorem comp_preimage {X Y Z : Atlas} (second : TransposalAction Y Z) (first : TransposalAction X Y)
    (target : TransposalElementData Z) :
    (comp second first).preimage target = (second.preimage target).bind first.preimage := rfl

/-- Equality of the complete middle owners suffices, independently of how the
hidden endpoint carriers were packaged. Both raw callbacks are transported. -/
-- ALIGN: ATLAS-TRANSPOSAL-OWNED-COMPOSITION.
def compAlongOwner {X Y₁ Y₂ Z : Atlas} (second : TransposalAction Y₂ Z)
    (first : TransposalAction X Y₁) (owners : atlasOwner Y₁ = atlasOwner Y₂) : TransposalAction X Z :=
  let sameOwner : Y₂ = Y₁ := (congrArg AtlasOwner.value owners).symm
  comp (sameOwner ▸ second) first

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-COMPOSITION-MAP.
theorem compAlongOwner_map {X Y₁ Y₂ Z : Atlas} (second : TransposalAction Y₂ Z)
    (first : TransposalAction X Y₁) (owners : atlasOwner Y₁ = atlasOwner Y₂)
    (source : TransposalElementData X) :
    let sameOwner : Y₁ = Y₂ := congrArg AtlasOwner.value owners
    (compAlongOwner second first owners).map source =
      second.map (sameOwner ▸ first.map source) := by
  have sameOwner : Y₁ = Y₂ := congrArg AtlasOwner.value owners
  cases sameOwner
  rfl

-- ALIGN: ATLAS-TRANSPOSAL-OWNED-COMPOSITION-PREIMAGE.
theorem compAlongOwner_preimage {X Y₁ Y₂ Z : Atlas} (second : TransposalAction Y₂ Z)
    (first : TransposalAction X Y₁) (owners : atlasOwner Y₁ = atlasOwner Y₂)
    (target : TransposalElementData Z) :
    let sameOwner : Y₂ = Y₁ := (congrArg AtlasOwner.value owners).symm
    (compAlongOwner second first owners).preimage target =
      (second.preimage target).bind (fun middle =>
        first.preimage (sameOwner ▸ middle)) := by
  have sameOwner : Y₁ = Y₂ := congrArg AtlasOwner.value owners
  cases sameOwner
  rfl

/-- The same equality of middle owners is used in both directions.
The inverse runs the second lookup before passing its result to the first. -/
theorem compAlongOwner_owning {X Y₁ Y₂ Z : Atlas} (second : TransposalAction Y₂ Z)
    (first : TransposalAction X Y₁) (owners : atlasOwner Y₁ = atlasOwner Y₂)
    (source : OwnedTransposalElement X) (target : OwnedTransposalElement Z) :
    let same : Y₁ = Y₂ := congrArg AtlasOwner.value owners
    (compAlongOwner second first owners).mapOwned source =
        second.mapOwned (same ▸ first.mapOwned source) ∧
      (compAlongOwner second first owners).preimageOwned target =
        (second.preimageOwned target).bind (fun middle => first.preimageOwned (same.symm ▸ middle)) := by
  have same : Y₁ = Y₂ := congrArg AtlasOwner.value owners
  cases same
  exact ⟨rfl, rfl⟩

theorem compAlongOwner_erase {X Y₁ Y₂ Z : Atlas} (second : TransposalAction Y₂ Z)
    (first : TransposalAction X Y₁) (owners : atlasOwner Y₁ = atlasOwner Y₂)
    (source : OwnedTransposalElement X) (target : OwnedTransposalElement Z) :
    let same : Y₁ = Y₂ := congrArg AtlasOwner.value owners
    let action := compAlongOwner second first owners
    (action.mapOwned source).raw = second.map (same ▸ first.map source.raw) ∧
      (action.preimageOwned target).map OwnedTransposalElement.raw =
        (second.preimage target.raw).bind (fun middle => first.preimage (same.symm ▸ middle)) :=
  ⟨((compAlongOwner second first owners).mapOwned_raw source).trans
      (compAlongOwner_map second first owners source.raw),
    ((compAlongOwner second first owners).preimageOwned_raw target).trans
      (compAlongOwner_preimage second first owners target.raw)⟩

end TransposalAction

end Datra.Executable.Atlas
