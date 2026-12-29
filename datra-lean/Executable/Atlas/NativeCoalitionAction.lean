import Executable.Atlas.NativeCoalitionSyntax

namespace Datra.Executable.Atlas.NativeCoalitionSyntax
open RawCoalitionData

variable {X Y : Allocation}

/-- The domain of a primitive is the actual source record with its validity
proof. The target of the stored insertion is unrestricted. -/
abbrev Source (X : Allocation) := {raw : RawCoalitionData X.2 // raw.Valid}

def rawInsertion (action : Action X Y) :
    DomanialInsertion (Source X) (RawCoalitionData Y.2) :=
  action.insertion.reindex (canonicalEquiv X.2).symm (Equiv.refl _)

theorem rawInsertion_map (action : Action X Y) (source : Source X) :
    (rawInsertion action).map source =
      ofElement Y.2 (mapCoalitionElement action.transversal (canonicalEquiv X.2 source)).val :=
  action.forward _

theorem rawInsertion_produced (action : Action X Y) (source : Source X) :
    Produced Y.2 ((rawInsertion action).map source) := by
  rw [rawInsertion_map]
  exact RawCoalitionData.map_produced _ _

theorem rawInsertion_preimage (action : Action X Y) (target : RawCoalitionData Y.2) :
    ((rawInsertion action).preimage target).map Subtype.val =
      rawPreimage (.primitive action) target := by
  simp only [rawPreimage_primitive, rawInsertion, DomanialInsertion.reindex, Option.map_map]
  rfl

section Constructor
variable (transversal : Transversal X.2.toAtlas Y.2.toAtlas)
  (preserves : stableOriginPreserved transversal = true)
  (backward : RawCoalitionData Y.2 → Option (Source X))
  (leftInverse : ∀ source : Source X, backward
    (ofElement Y.2 (mapCoalitionElement transversal (canonicalEquiv X.2 source)).val) = some source)

/-- Construct a stable primitive from the caller's own raw inverse.
Transport only the certified source through the carrier equivalence. -/
def ofRawInverse : Action X Y where
  transversal := transversal
  preserves := preserves
  insertion :=
    { map source := ofElement Y.2 (mapCoalitionElement transversal source).val
      preimage target := (backward target).map (canonicalEquiv X.2)
      leftInverse source := by
        have recover := leftInverse ((canonicalEquiv X.2).symm source)
        rw [Equiv.apply_symm_apply] at recover
        rw [recover, Option.map_some, Equiv.apply_symm_apply] }
  forward _ := rfl

/-- Equality of the entire insertion retains the chosen callback even on a
miss or a successful lookup away from the image. -/
theorem ofRawInverse_retains :
    rawInsertion (ofRawInverse transversal preserves backward leftInverse) =
      ⟨fun source => ofElement Y.2
          (mapCoalitionElement transversal (canonicalEquiv X.2 source)).val,
        backward, leftInverse⟩ := by
  apply DomanialInsertion.ext
  · rfl
  · funext target
    change ((backward target).map (canonicalEquiv X.2)).map (canonicalEquiv X.2).symm = backward target
    cases backward target <;> simp

theorem ofRawInverse_lookup (target : RawCoalitionData Y.2) :
    rawPreimage (.primitive (ofRawInverse transversal preserves backward leftInverse)) target =
      (backward target).map Subtype.val := by
  rw [← rawInsertion_preimage, ofRawInverse_retains]

end Constructor

/-- Both scalar functions use the raw stored insertion after decoding. An
undecodable candidate never selects an action. Decoder aliases keep the
canonical output code, independently of the input number. -/
theorem forwardCode_raw (action : Action X Y) (candidate : Nat) :
    action.toAction.forwardCode candidate =
      (coalitionUnrank X.2.toAtlas candidate).map (fun source =>
        ((rawInsertion action).map ((canonicalEquiv X.2).symm source)).code) := by
  unfold StableTransversalAction.forwardCode
  simp only [rawInsertion_map, Equiv.apply_symm_apply]
  rfl

theorem inverseCode_raw (action : Action X Y) (candidate : Nat) :
    action.toAction.inverseCode candidate =
      (decode Y.2 candidate).bind (fun target =>
        (rawPreimage (.primitive action) target).map RawCoalitionData.code) := by
  rw [StableTransversalAction.inverseCode, decode]
  cases coalitionUnrank Y.2.toAtlas candidate with
  | none => rfl
  | some target =>
    simp only [Option.map_some, Option.bind_some, rawPreimage_primitive, Option.map_map]
    rfl

/-- The public eliminator consumes the very same record as unrestricted
lookup at a certified target, with its original allocation in scope. -/
theorem withPreimage_raw {Result : Type*} (arrow : Syntax X Y) (target : Source Y)
    (use : RawCoalitionData X.2 → Result) :
    ((inverse arrow).apply (canonicalEquiv Y.2 target)).map
        (fun source => use (ofElement X.2 source.val)) =
      (rawPreimage arrow target.val).map use := by
  have same := Datra.Executable.CoalitionInverse.apply_raw (inverse arrow) (canonicalEquiv Y.2 target)
  change _ = rawPreimage arrow (ofElement Y.2 (canonicalEquiv Y.2 target).val) at same
  rw [show ofElement Y.2 (canonicalEquiv Y.2 target).val = target.val from
    congrArg Subtype.val ((canonicalEquiv Y.2).symm_apply_apply target)] at same
  rw [← same, Option.map_map]
  rfl

end Datra.Executable.Atlas.NativeCoalitionSyntax
