import Executable.Atlas.TransposalAction
import Executable.Atlas.Materialization
import Executable.Atlas.Order

namespace Datra.Executable.TransposalPath

universe u v w
variable {Object : Type u} {Primitive : Object → Object → Type v}
variable {Raw : Object → Type w}

def sourceOwner {Owner : Type*} (owner : ∀ {X Y}, Primitive X Y → Owner)
    {X Y} : AtlasHom Primitive X Y → Option Owner
  | .primitive operation => some (owner operation)
  | .identity => none
  | .composite second first =>
      match sourceOwner @owner first with
      | none => sourceOwner @owner second
      | some value => some value

def targetOwner {Owner : Type*} (owner : ∀ {X Y}, Primitive X Y → Owner)
    {X Y} : AtlasHom Primitive X Y → Option Owner
  | .primitive operation => some (owner operation)
  | .identity => none
  | .composite second first =>
      match targetOwner @owner second with
      | none => targetOwner @owner first
      | some value => some value

/-- Recover the actual target evidence stored in each primitive, carrying the
supplied evidence unchanged through symbolic identities. -/
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-TARGET-WITNESS.
theorem targetEvidence_owner {Evidence : Object → Type*} {Owner : Type*}
    (primitiveEvidence : ∀ {X Y}, Primitive X Y → Evidence Y)
    (owner : ∀ {X}, Evidence X → Owner) {X Y} (arrow : AtlasHom Primitive X Y) :
    ∀ source : Evidence X,
      owner (arrow.targetEvidence @primitiveEvidence source) =
        (targetOwner (fun operation => owner (primitiveEvidence operation)) arrow).getD (owner source) := by
  induction arrow with
  | primitive => intro source; rfl
  | identity => intro source; rfl
  | composite second first ih₂ ih₁ =>
      intro source
      simp only [AtlasHom.targetEvidence, ih₂, ih₁, targetOwner]
      cases targetOwner (fun operation => owner (primitiveEvidence operation)) second <;> rfl

/-- The native constructors use the shared primitive/identity/composite syntax.
These operations retain raw callbacks, independently of owner compatibility. -/
def mapObject (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    {X Y} : AtlasHom Primitive X Y → Raw X → Raw Y
  | .primitive operation, source => forward operation source
  | .identity, source => source
  | .composite second first, source => mapObject @forward second (mapObject @forward first source)

def preimage (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    {X Y} : AtlasHom Primitive X Y → Raw Y → Option (Raw X)
  | .primitive operation, target => backward operation target
  | .identity, target => some target
  | .composite second first, target => (preimage @backward second target).bind (preimage @backward first)

-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-IDENTITY-CALLBACKS.
theorem identity_callbacks
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    {X} (source : Raw X) :
    mapObject @forward (.identity : AtlasHom Primitive X X) source = source ∧
      preimage @backward (.identity : AtlasHom Primitive X X) source = some source := ⟨rfl, rfl⟩

def sourceValid (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    {X Y} : AtlasHom Primitive X Y → Raw X → Prop
  | .primitive operation, source => domain operation source
  | .identity, _ => True
  | .composite _ first, source => sourceValid @domain first source

def pathValid (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    {X Y} : AtlasHom Primitive X Y → Raw X → Prop
  | .primitive operation, source => domain operation source
  | .identity, _ => True
  | .composite second first, source =>
      pathValid @domain @forward first source ∧
        pathValid @domain @forward second (mapObject @forward first source)

-- ALIGN: ATLAS-TRANSPOSAL-PATH-SOURCE.
theorem pathValid_sourceValid
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    {X Y} (arrow : AtlasHom Primitive X Y) (source : Raw X)
    (valid : pathValid @domain @forward arrow source) : sourceValid @domain arrow source := by
  induction arrow with
  | primitive => exact valid
  | identity => trivial
  | composite _ _ _ ih => exact ih source valid.1

/-- Path acceptance supplies the primitive domains; witnessed membership is
also necessary for a tree containing only symbolic identities. -/
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-TARGET-VALID.
theorem targetEvidence_map_valid {Evidence : Object → Type*}
    (primitiveEvidence : ∀ {X Y}, Primitive X Y → Evidence Y)
    (accepted : ∀ {X}, Evidence X → Raw X → Prop)
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (primitiveValid : ∀ {X Y} (operation : Primitive X Y) (source : Raw X),
      domain operation source → accepted (primitiveEvidence operation) (forward operation source))
    {X Y} (arrow : AtlasHom Primitive X Y) :
    ∀ (witness : Evidence X) (source : Raw X), accepted witness source →
      pathValid @domain @forward arrow source →
      accepted (arrow.targetEvidence @primitiveEvidence witness) (mapObject @forward arrow source) := by
  induction arrow with
  | primitive operation => exact fun _ source _ valid => primitiveValid operation source valid
  | identity => exact fun _ _ valid _ => valid
  | composite second first ih₂ ih₁ =>
      intro witness source valid path
      exact ih₂ _ _ (ih₁ witness source valid path.1) path.2

-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-COMPOSITION-CALLBACKS.
theorem composite_callbacks
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    {X Y Z} (second : AtlasHom Primitive Y Z) (first : AtlasHom Primitive X Y)
    (source : Raw X) (target : Raw Z) :
    mapObject @forward (.composite second first) source =
      mapObject @forward second (mapObject @forward first source) ∧
    preimage @backward (.composite second first) target =
      (preimage @backward second target).bind (preimage @backward first) ∧
    (pathValid @domain @forward (.composite second first) source ↔
      pathValid @domain @forward first source ∧
        pathValid @domain @forward second (mapObject @forward first source)) := ⟨rfl, rfl, Iff.rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-LEFT-IDENTITY.
theorem left_identity {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    {X Y} (arrow : AtlasHom Primitive X Y) (source : Raw X) (target : Raw Y) :
    mapObject @forward (.composite .identity arrow) source = mapObject @forward arrow source ∧
      preimage @backward (.composite .identity arrow) target = preimage @backward arrow target ∧
      (pathValid @domain @forward (.composite .identity arrow) source ↔ pathValid @domain @forward arrow source) ∧
      sourceOwner @sourceOf (.composite .identity arrow) = sourceOwner @sourceOf arrow ∧
      targetOwner @targetOf (.composite .identity arrow) = targetOwner @targetOf arrow := by
  simp [mapObject, preimage, pathValid, sourceOwner, targetOwner]
  cases sourceOwner @sourceOf arrow <;> rfl

-- ALIGN: ATLAS-TRANSPOSAL-RIGHT-IDENTITY.
theorem right_identity {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    {X Y} (arrow : AtlasHom Primitive X Y) (source : Raw X) (target : Raw Y) :
    mapObject @forward (.composite arrow .identity) source = mapObject @forward arrow source ∧
      preimage @backward (.composite arrow .identity) target = preimage @backward arrow target ∧
      (pathValid @domain @forward (.composite arrow .identity) source ↔ pathValid @domain @forward arrow source) ∧
      sourceOwner @sourceOf (.composite arrow .identity) = sourceOwner @sourceOf arrow ∧
      targetOwner @targetOf (.composite arrow .identity) = targetOwner @targetOf arrow := by
  simp [mapObject, preimage, pathValid, sourceOwner, targetOwner]
  cases targetOwner @targetOf arrow <;> rfl

-- ALIGN: ATLAS-TRANSPOSAL-ASSOCIATIVITY.
theorem associativity {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    {W X Y Z} (third : AtlasHom Primitive Y Z) (second : AtlasHom Primitive X Y)
    (first : AtlasHom Primitive W X) (source : Raw W) (target : Raw Z) :
    let left := AtlasHom.composite third (.composite second first)
    let right := AtlasHom.composite (.composite third second) first
    mapObject @forward left source = mapObject @forward right source ∧
      preimage @backward left target = preimage @backward right target ∧
      (sourceValid @domain left source ↔ sourceValid @domain right source) ∧
      (pathValid @domain @forward left source ↔ pathValid @domain @forward right source) ∧
      sourceOwner @sourceOf left = sourceOwner @sourceOf right ∧
      targetOwner @targetOf left = targetOwner @targetOf right := by
  simp [mapObject, preimage, sourceValid, pathValid, sourceOwner, targetOwner, Option.bind_assoc, and_assoc]
  constructor
  · cases sourceOwner @sourceOf first <;> rfl
  · cases targetOwner @targetOf third <;> rfl

/-- This proves the native recursive inverse calculation. It does not replace
the source domain with an intersection or assert matching nominal indices imply
compatibility of the stored owner domains. -/
theorem leftInverse
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Primitive X Y → Raw Y → Option (Raw X))
    (primitiveLaw : ∀ {X Y} (operation : Primitive X Y) source,
      domain operation source → backward operation (forward operation source) = some source)
    {X Y} (transposal : AtlasHom Primitive X Y) (source : Raw X)
    (valid : pathValid @domain @forward transposal source) :
    preimage @backward transposal (mapObject @forward transposal source) = some source := by
  induction transposal with
  | primitive operation => exact primitiveLaw operation source valid
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      change (preimage @backward second
        (mapObject @forward second (mapObject @forward first source))).bind
          (preimage @backward first) = some source
      rw [ih₂ _ valid.2]
      exact ih₁ _ valid.1

/-- Complete-owner equality is required at every materialized join. Symbolic
identities have no stored endpoints and preserve the supplied owning witness. -/
def OwnersCompatible {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X Y} : AtlasHom Primitive X Y → Prop
  | .primitive _ => True
  | .identity => True
  | .composite second first =>
      OwnersCompatible @sourceOf @targetOf first ∧ OwnersCompatible @sourceOf @targetOf second ∧
        (targetOwner @targetOf first = none ∨ sourceOwner @sourceOf second = none ∨
          targetOwner @targetOf first = sourceOwner @sourceOf second)

theorem owners_empty {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X Y} (arrow : AtlasHom Primitive X Y) :
    sourceOwner @sourceOf arrow = none ↔ targetOwner @targetOf arrow = none := by
  induction arrow with
  | primitive => simp [sourceOwner, targetOwner]
  | identity => simp [sourceOwner, targetOwner]
  | composite second first ih₂ ih₁ =>
      cases hs : sourceOwner @sourceOf first <;>
        cases ht : targetOwner @targetOf second <;> simp_all [sourceOwner, targetOwner]

/-- Equality of endpoint owners and of the complete join certificate. -/
def SameOwners {Owner : Type*} (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X Y X' Y'} (first : AtlasHom Primitive X Y) (second : AtlasHom Primitive X' Y') : Prop :=
  sourceOwner @sourceOf first = sourceOwner @sourceOf second ∧
  targetOwner @targetOf first = targetOwner @targetOf second ∧
  (OwnersCompatible @sourceOf @targetOf first ↔ OwnersCompatible @sourceOf @targetOf second)

theorem SameOwners.trans {Owner : Type*} {sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner}
    {X Y M N U V} {first : AtlasHom Primitive X Y} {middle : AtlasHom Primitive M N} {last : AtlasHom Primitive U V}
    (a : SameOwners @sourceOf @targetOf first middle) (b : SameOwners @sourceOf @targetOf middle last) :
    SameOwners @sourceOf @targetOf first last :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩

theorem sameOwners_comp_left {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M Y} (first : AtlasHom Primitive X M) (second other : AtlasHom Primitive M Y)
    (same : SameOwners @sourceOf @targetOf second other) :
    SameOwners @sourceOf @targetOf (.composite second first) (.composite other first) := by
  rcases same with ⟨hs, ht, hc⟩
  simp [SameOwners, sourceOwner, targetOwner, OwnersCompatible, hs, ht, hc]

-- ALIGN: ATLAS-TRANSPOSAL-COMPOSITION-OWNERS.
theorem composition_owners {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M Y} (second : AtlasHom Primitive M Y) (first : AtlasHom Primitive X M) :
    sourceOwner @sourceOf (.composite second first) =
      (sourceOwner @sourceOf first).orElse (fun _ => sourceOwner @sourceOf second) ∧
    targetOwner @targetOf (.composite second first) =
      (targetOwner @targetOf second).orElse (fun _ => targetOwner @targetOf first) ∧
    (OwnersCompatible @sourceOf @targetOf (.composite second first) ↔
      OwnersCompatible @sourceOf @targetOf first ∧ OwnersCompatible @sourceOf @targetOf second ∧
      (targetOwner @targetOf first = none ∨ sourceOwner @sourceOf second = none ∨
        targetOwner @targetOf first = sourceOwner @sourceOf second)) := by
  constructor
  · cases hs : sourceOwner @sourceOf first <;> simp [sourceOwner, hs, Option.orElse]
  constructor
  · cases ht : targetOwner @targetOf second <;> simp [targetOwner, ht, Option.orElse]
  · rfl

-- ALIGN: ATLAS-TRANSPOSAL-OWNER-ASSOCIATIVITY.
theorem owners_associativity {Owner : Type*}
    (sourceOf targetOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M N Y} (third : AtlasHom Primitive N Y) (second : AtlasHom Primitive M N)
    (first : AtlasHom Primitive X M) :
    sourceOwner @sourceOf (.composite third (.composite second first)) =
      sourceOwner @sourceOf (.composite (.composite third second) first) ∧
    targetOwner @targetOf (.composite third (.composite second first)) =
      targetOwner @targetOf (.composite (.composite third second) first) ∧
    (OwnersCompatible @sourceOf @targetOf (.composite third (.composite second first)) ↔
      OwnersCompatible @sourceOf @targetOf (.composite (.composite third second) first)) := by
  constructor
  · cases hs : sourceOwner @sourceOf first <;> cases hm : sourceOwner @sourceOf second <;>
      simp [sourceOwner, hs, hm]
  constructor
  · cases ht : targetOwner @targetOf third <;> cases hm : targetOwner @targetOf second <;>
      simp [targetOwner, ht, hm]
  have empty := owners_empty @sourceOf @targetOf second
  cases hs : sourceOwner @sourceOf second <;> cases ht : targetOwner @targetOf second <;>
    simp_all [OwnersCompatible, sourceOwner, targetOwner, and_assoc, and_comm, and_left_comm]

/-- The existing syntax composition preserves owner evidence when its second
subtree is owned by the first subtree's recovered target witness. -/
-- ALIGN: ATLAS-TRANSPOSAL-OWNER-COMPATIBLE-COMPOSITION.
theorem ownerCompatible_comp {Evidence : Object → Type*} {Owner : Type*}
    (primitiveEvidence : ∀ {X Y}, Primitive X Y → Evidence Y)
    (owner : ∀ {X}, Evidence X → Owner)
    (sourceOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M Y} (first : AtlasHom Primitive X M) (second : AtlasHom Primitive M Y) (witness : Evidence X)
    (firstCompatible : OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation)) first)
    (secondCompatible : OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation)) second)
    (firstOwner : sourceOwner @sourceOf first = none ∨ sourceOwner @sourceOf first = some (owner witness))
    (secondOwner : sourceOwner @sourceOf second = none ∨ sourceOwner @sourceOf second =
      some (owner (first.targetEvidence @primitiveEvidence witness))) :
    OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation)) (.composite second first) ∧
      (sourceOwner @sourceOf (.composite second first) = none ∨
        sourceOwner @sourceOf (.composite second first) = some (owner witness)) := by
  have firstEmpty := owners_empty @sourceOf (fun operation => owner (primitiveEvidence operation)) first
  have recovered := targetEvidence_owner @primitiveEvidence @owner first witness
  cases hs : sourceOwner @sourceOf first <;>
    cases ht : targetOwner (fun operation => owner (primitiveEvidence operation)) first <;>
    cases hn : sourceOwner @sourceOf second <;> simp_all [OwnersCompatible, sourceOwner]

/-- Recover the two stage certificates at the actual intermediate witness. -/
theorem ownerCompatible_stages {Evidence : Object → Type*} {Owner : Type*}
    (primitiveEvidence : ∀ {X Y}, Primitive X Y → Evidence Y)
    (owner : ∀ {X}, Evidence X → Owner)
    (sourceOf : ∀ {X Y}, Primitive X Y → Owner)
    {X M Y} (first : AtlasHom Primitive X M) (second : AtlasHom Primitive M Y) (witness : Evidence X)
    (compatible : OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation))
      (.composite second first))
    (ownerMatches : sourceOwner @sourceOf (.composite second first) = none ∨
      sourceOwner @sourceOf (.composite second first) = some (owner witness)) :
    (sourceOwner @sourceOf first = none ∨ sourceOwner @sourceOf first = some (owner witness)) ∧
      (sourceOwner @sourceOf second = none ∨ sourceOwner @sourceOf second =
        some (owner (first.targetEvidence @primitiveEvidence witness))) := by
  have firstEmpty := owners_empty @sourceOf (fun operation => owner (primitiveEvidence operation)) first
  have recovered := targetEvidence_owner @primitiveEvidence @owner first witness
  have joins := compatible.2.2
  cases hs : sourceOwner @sourceOf first <;>
    cases ht : targetOwner (fun operation => owner (primitiveEvidence operation)) first <;>
    cases hn : sourceOwner @sourceOf second <;> simp_all [sourceOwner]

/-- Owner compatibility discharges every path-domain premise from membership
in the supplied source witness, without treating a symbolic identity's total
raw source predicate as owning membership. -/
-- ALIGN: ATLAS-TRANSPOSAL-OWNER-COMPATIBLE-PATH.
theorem ownerCompatible_pathValid {Evidence : Object → Type*} {Owner : Type*}
    (primitiveEvidence : ∀ {X Y}, Primitive X Y → Evidence Y)
    (owner : ∀ {X}, Evidence X → Owner)
    (sourceOf : ∀ {X Y}, Primitive X Y → Owner)
    (accepted : ∀ {X}, Evidence X → Raw X → Prop)
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (primitiveDomain : ∀ {X Y} (operation : Primitive X Y) (witness : Evidence X) (source : Raw X),
      sourceOf operation = owner witness → accepted witness source → domain operation source)
    (primitiveValid : ∀ {X Y} (operation : Primitive X Y) (source : Raw X),
      domain operation source → accepted (primitiveEvidence operation) (forward operation source))
    {X Y} (arrow : AtlasHom Primitive X Y) :
    ∀ (witness : Evidence X) (source : Raw X),
      OwnersCompatible @sourceOf (fun operation => owner (primitiveEvidence operation)) arrow →
      (sourceOwner @sourceOf arrow = none ∨ sourceOwner @sourceOf arrow = some (owner witness)) →
      accepted witness source → pathValid @domain @forward arrow source := by
  induction arrow with
  | primitive operation =>
      intro witness source _ ownerMatches valid
      apply primitiveDomain operation witness source _ valid
      simpa [sourceOwner] using ownerMatches
  | identity => intro _ _ _ _ _; trivial
  | composite second first ih₂ ih₁ =>
      intro witness source compatible ownerMatches valid
      have stages := ownerCompatible_stages @primitiveEvidence @owner @sourceOf
        first second witness compatible ownerMatches
      have firstPath := ih₁ witness source compatible.1 stages.1 valid
      have middleValid := targetEvidence_map_valid @primitiveEvidence @accepted @domain @forward
        @primitiveValid first witness source valid firstPath
      exact ⟨firstPath, ih₂ _ _ compatible.2.1 stages.2 middleValid⟩

end Datra.Executable.TransposalPath

namespace Datra.Executable.Atlas
open CategoryTheory



/-! With actual owners as indices, source membership propagates through every
stage, including symbolic identities. The native witness bridge must establish
this owner-indexed interpretation rather than infer it from scope equality. -/
namespace OwnedTransposalSyntax

abbrev Syntax := AtlasHom TransposalAction

def sourceOwner {X Y : Atlas} (arrow : Syntax X Y) : Option AtlasOwner :=
  TransposalPath.sourceOwner (fun {X _} _ => atlasOwner X) arrow

def targetOwner {X Y : Atlas} (arrow : Syntax X Y) : Option AtlasOwner :=
  TransposalPath.targetOwner (fun {_ Y} _ => atlasOwner Y) arrow

-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-OWNERS.
theorem primitive_retains {X Y : Atlas} (witness : AtlasWitness)
    (action : TransposalAction X Y) (ownerMatches : atlasOwner X = atlasWitnessOwner witness) :
    sourceOwner (.primitive action) = some (atlasWitnessOwner witness) ∧
      targetOwner (.primitive action) = some (atlasOwner Y) ∧
      TransposalPath.sourceValid (Primitive := TransposalAction) (fun {X _} _ source =>
        TransposalElementData.valid X source) (.primitive action) = TransposalElementData.valid X ∧
      TransposalPath.pathValid (Primitive := TransposalAction) (fun {X _} _ source =>
        TransposalElementData.valid X source) (fun operation => operation.map)
          (.primitive action) = TransposalElementData.valid X ∧
      TransposalPath.mapObject (Primitive := TransposalAction) (fun operation => operation.map) (.primitive action) = action.map ∧
      TransposalPath.preimage (Primitive := TransposalAction) (fun operation => operation.preimage) (.primitive action) = action.preimage :=
  ⟨congrArg some ownerMatches, rfl, rfl, rfl, rfl, rfl⟩

def mapObject {X Y : Atlas} (arrow : Syntax X Y) : TransposalElementData X → TransposalElementData Y :=
  TransposalPath.mapObject (fun action => action.map) arrow

def preimage {X Y : Atlas} (arrow : Syntax X Y) : TransposalElementData Y → Option (TransposalElementData X) :=
  TransposalPath.preimage (fun action => action.preimage) arrow

-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-PREIMAGE-VALIDITY.
theorem preimage_valid {X Y : Atlas} (arrow : Syntax X Y)
    (target : TransposalElementData Y) (source : TransposalElementData X)
    (valid : TransposalElementData.valid Y target) (found : preimage arrow target = some source) :
    TransposalElementData.valid X source := by
  induction arrow with
  | primitive action => exact action.preimage_valid target source valid found
  | identity => cases found; exact valid
  | composite second first ih₂ ih₁ =>
      change (preimage second target).bind (preimage first) = some source at found
      cases middleFound : preimage second target with
      | none => simp [middleFound] at found
      | some middle =>
          exact ih₁ middle source (ih₂ target middle valid middleFound)
            (by simpa [middleFound] using found)

/-- Every raw lookup is retained; only owning targets certify owning results. -/
-- ALIGN: ATLAS-TRANSPOSAL-OWNED-PREIMAGE.
def ownedPreimage {X Y : Atlas} (arrow : Syntax X Y) (target : TransposalElementData Y) :
    Option {source : TransposalElementData X //
      TransposalElementData.valid Y target → TransposalElementData.valid X source} :=
  match found : preimage arrow target with
  | none => none
  | some source => some ⟨source, fun valid => preimage_valid arrow target source valid found⟩

theorem ownedPreimage_raw {X Y : Atlas} (arrow : Syntax X Y) (target : TransposalElementData Y) :
    (ownedPreimage arrow target).map Subtype.val = preimage arrow target := by
  unfold ownedPreimage
  split <;> simp_all

def pathValid {X Y : Atlas} (arrow : Syntax X Y) (source : TransposalElementData X) : Prop :=
  TransposalPath.pathValid (fun {X _} _ source => TransposalElementData.valid X source)
    (fun action => action.map) arrow source

theorem map_valid {X Y : Atlas} (arrow : Syntax X Y) (source : TransposalElementData X)
    (valid : TransposalElementData.valid X source) :
    TransposalElementData.valid Y (mapObject arrow source) := by
  induction arrow with
  | primitive action => exact action.map_valid source valid
  | identity => exact valid
  | composite second first ih₂ ih₁ => exact ih₂ _ (ih₁ _ valid)

theorem path_valid {X Y : Atlas} (arrow : Syntax X Y) (source : TransposalElementData X)
    (valid : TransposalElementData.valid X source) : pathValid arrow source := by
  induction arrow with
  | primitive => exact valid
  | identity => trivial
  | composite second first ih₂ ih₁ => exact ⟨ih₁ _ valid, ih₂ _ (map_valid first source valid)⟩

def mapOwned {X Y : Atlas} (arrow : Syntax X Y) : OwnedTransposalElement X → OwnedTransposalElement Y :=
  match arrow with
  | .primitive action => action.mapOwned
  | .identity => id
  | .composite second first => mapOwned second ∘ mapOwned first

def preimageOwned {X Y : Atlas} (arrow : Syntax X Y) : OwnedTransposalElement Y → Option (OwnedTransposalElement X) :=
  match arrow with
  | .primitive action => action.preimageOwned
  | .identity => some
  | .composite second first => fun target => (preimageOwned second target).bind (preimageOwned first)

theorem mapOwned_raw {X Y : Atlas} (arrow : Syntax X Y) (source : OwnedTransposalElement X) :
    (mapOwned arrow source).raw = mapObject arrow source.raw := by
  induction arrow with
  | primitive action => exact action.mapOwned_raw source
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      change (mapOwned second (mapOwned first source)).raw = mapObject second (mapObject first source.raw)
      rw [ih₂, ih₁]

theorem preimageOwned_raw {X Y : Atlas} (arrow : Syntax X Y) (target : OwnedTransposalElement Y) :
    (preimageOwned arrow target).map OwnedTransposalElement.raw = preimage arrow target.raw := by
  induction arrow with
  | primitive action => exact action.preimageOwned_raw target
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      change ((preimageOwned second target).bind (preimageOwned first)).map OwnedTransposalElement.raw =
        (preimage second target.raw).bind (preimage first)
      rw [← ih₂]
      cases preimageOwned second target with
      | none => rfl
      | some middle => simpa using ih₁ middle

-- ALIGN: ATLAS-TRANSPOSAL-LEFT-INVERSE.
-- ALIGN: ATLAS-TRANSPOSAL-PATH-LEFT-INVERSE.
theorem leftInverse {X Y : Atlas} (arrow : Syntax X Y) (source : OwnedTransposalElement X) :
    preimage arrow (mapObject arrow source.raw) = some source.raw := by
  induction arrow with
  | primitive action => exact action.leftInverse source
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      change (preimage second (mapObject second (mapObject first source.raw))).bind (preimage first) = _
      rw [← mapOwned_raw first source, ih₂, Option.bind_some, mapOwned_raw]
      exact ih₁ source

/-- Executing both owning callbacks recovers the source at its original Atlas. -/
theorem preimageOwned_mapOwned {X Y : Atlas} (arrow : Syntax X Y) (source : OwnedTransposalElement X) :
    preimageOwned arrow (mapOwned arrow source) = some source := by
  apply Option.map_injective OwnedTransposalElement.raw_injective
  rw [preimageOwned_raw, mapOwned_raw, leftInverse]
  rfl

/-- The owning callbacks form an insertion at the actual endpoints of the syntax. -/
def owningInsertion {X Y : Atlas} (arrow : Syntax X Y) :
    DomanialInsertion (OwnedTransposalElement X) (OwnedTransposalElement Y) :=
  ⟨mapOwned arrow, preimageOwned arrow, preimageOwned_mapOwned arrow⟩

/-- Carrier-index transport retains every lookup, including off-domain results.
The syntax is indexed by its actual owners; establishing that interpretation
for an executable native arrow remains a separate premise. -/
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-PREIMAGE.
def indexedPreimage {X Y : Atlas} (arrow : Syntax X Y) (target : TransposalElementData Y) :
    Option (TransposalElementData X) :=
  (ownedPreimage arrow (TransposalElementData.indexed target)).map
    (fun source => TransposalElementData.unindexed source.val)

theorem indexedPreimage_retains {X Y : Atlas} (arrow : Syntax X Y) (target : TransposalElementData Y) :
    indexedPreimage arrow target = preimage arrow target :=
  ownedPreimage_raw arrow target

theorem indexedPreimage_valid {X Y : Atlas} (arrow : Syntax X Y)
    (target : TransposalElementData Y) (source : TransposalElementData X)
    (valid : TransposalElementData.valid Y target) (found : indexedPreimage arrow target = some source) :
    TransposalElementData.valid X source :=
  preimage_valid arrow target source valid (by simpa [indexedPreimage_retains] using found)

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-NATIVE-VALID.
theorem indexedObject_valid {X Y : Atlas} (arrow : Syntax X Y) (source : TransposalElementData X)
    (valid : TransposalElementData.valid X source) :
    TransposalElementData.valid Y (TransposalElementData.unindexed
      (mapObject arrow (TransposalElementData.indexed source))) := map_valid arrow source valid

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-LEFT-INVERSE.
theorem indexedObject_leftInverse {X Y : Atlas} (arrow : Syntax X Y) (source : OwnedTransposalElement X) :
    indexedPreimage arrow (TransposalElementData.unindexed
      (mapObject arrow (TransposalElementData.indexed source.raw))) = some source.raw := by
  rw [indexedPreimage_retains]
  exact leftInverse arrow source

end OwnedTransposalSyntax

def mapTransposalMorphismElement {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages)
    (source : TransposalElementData X) : TransposalElementData Y :=
  TransposalElementData.ofSource Y
    (object (source.source.normalize (X.pages.depth - 1) X.pages.depth))

-- ALIGN: ATLAS-TRANSPOSAL-MORPHISM-ELEMENT.
theorem mapTransposalMorphismElement_valid {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages)
    (preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (source : TransposalElementData X) (valid : TransposalElementData.valid X source) :
    TransposalElementData.valid Y (mapTransposalMorphismElement object source) :=
  (TransposalElementData.at_valid Y _ (preservesTrace _
    (X.pages.traceValid_normalize X.pagination.folio.valid _ valid.1))).1

-- ALIGN: ATLAS-TRANSPOSAL-MORPHISM-ELEMENT-SOURCE.
theorem mapTransposalMorphismElement_source {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages) (source : TransposalElementData X) :
    (mapTransposalMorphismElement object source).source =
      (object (source.source.normalize (X.pages.depth - 1) X.pages.depth)).normalize
        (Y.pages.depth - 1) Y.pages.depth := rfl

/-- Transport the actual object operation together with its complete input.
The resulting raw occurrence is unchanged across the genuine indices. -/
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-ACTION-IMAGE.
theorem indexedMorphismElementImage {X Y X' Y' : Atlas}
    (source : X = X') (target : Y = Y')
    (object : PageElement X.pages → PageElement Y.pages)
    (raw : TransposalElementData X) (indexed : TransposalElementData X')
    (same : HEq indexed raw) :
    HEq (mapTransposalMorphismElement (source ▸ target ▸ object) indexed)
      (mapTransposalMorphismElement object raw) := by
  cases source
  cases target
  cases eq_of_heq same
  rfl

theorem mapTransposalMorphismElement_materialized {X Y : Atlas} (hom : Hom X Y)
    (object : PageElement X.pages → PageElement Y.pages)
    (objectMatches : ∀ source : X.Element,
      object source.val = (hom.materialize.action.object source).val)
    (source : X.TransposalElement) :
    (mapTransposalMorphismElement object (TransposalElementData.ofElement source)).source =
      (hom.materialize.mapObject source.val).val := by
  change (object source.val.normalize.val).normalize (Y.pages.depth - 1) Y.pages.depth = _
  rw [objectMatches source.val.normalize]
  exact congrArg Subtype.val (hom.materialize.action_object source.val)

theorem mapTransposalMorphismElement_primitive {X Y : Atlas}
    (operation : PrimitiveAtlasMorphism X Y)
    (object : PageElement X.pages → PageElement Y.pages)
    (objectMatches : ∀ source : X.Element, object source.val = (operation.object source).val)
    (source : X.TransposalElement) :
    mapTransposalMorphismElement object (TransposalElementData.ofElement source) =
      TransposalElementData.ofElement
        (TransposalElement.mapHom (.primitive (.primitive operation)) source) := by
  change TransposalElementData.ofSource Y (object source.val.normalize.val) =
    TransposalElementData.ofSource Y (operation.object source.val.normalize).val
  rw [objectMatches source.val.normalize]

/-- Restrict the actual materialized object map using its supplied raw inverse. -/
def TransposalAction.fromMorphism {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages)
    (preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (backwardValid : ∀ target source, TransposalElementData.valid Y target →
      backward target = some source → TransposalElementData.valid X source)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ source, (owningForward source).raw = mapTransposalMorphismElement object source.raw)
    (backwardRetains : ∀ target, (owningBackward target).map OwnedTransposalElement.raw = backward target.raw)
    (leftInverse : ∀ source : OwnedTransposalElement X,
      backward (mapTransposalMorphismElement object source.raw) = some source.raw) : TransposalAction X Y :=
  transposalAction (mapTransposalMorphismElement object) backward
    (mapTransposalMorphismElement_valid object preservesTrace) backwardValid owningForward owningBackward forwardRetains backwardRetains leftInverse

namespace OwnedTransposalSyntax

variable {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages)
    (preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (backwardValid : ∀ target source, TransposalElementData.valid Y target →
      backward target = some source → TransposalElementData.valid X source)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ source, (owningForward source).raw = mapTransposalMorphismElement object source.raw)
    (backwardRetains : ∀ target, (owningBackward target).map OwnedTransposalElement.raw = backward target.raw)
    (leftInverse : ∀ source : OwnedTransposalElement X,
      backward (mapTransposalMorphismElement object source.raw) = some source.raw)

def fromMorphismAction : Syntax X Y :=
  .primitive (TransposalAction.fromMorphism object preservesTrace backward backwardValid owningForward owningBackward forwardRetains backwardRetains leftInverse)

theorem fromMorphismAction_retains :
    let arrow := fromMorphismAction object preservesTrace backward backwardValid owningForward owningBackward forwardRetains backwardRetains leftInverse
    sourceOwner arrow = some (atlasOwner X) ∧ targetOwner arrow = some (atlasOwner Y) ∧
      TransposalPath.OwnersCompatible (Primitive := TransposalAction)
        (fun {X _} _ => atlasOwner X) (fun {_ Y} _ => atlasOwner Y) arrow ∧
      TransposalPath.sourceValid (Primitive := TransposalAction)
        (fun {X _} _ source => TransposalElementData.valid X source) arrow = TransposalElementData.valid X ∧
      pathValid arrow = TransposalElementData.valid X ∧
      mapObject arrow = mapTransposalMorphismElement object ∧
      TransposalPath.preimage (fun action => action.preimage) arrow = backward :=
  ⟨rfl, rfl, trivial, rfl, rfl, rfl, rfl⟩

end OwnedTransposalSyntax

/-- Materialization hides dependent morphism indices while retaining its one
raw object function and the two owner domains used to certify that function. -/
structure TransposalObjects (X Y : Atlas) where
  map : TransposalElementData X → TransposalElementData Y
  map_valid : ∀ source, TransposalElementData.valid X source → TransposalElementData.valid Y (map source)
  element : PageElement X.pages → PageElement Y.pages
  element_eq : ∀ source, (map source).source = element source.source

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-ELEMENT.
theorem TransposalObjects.map_source {X Y : Atlas} (objects : TransposalObjects X Y)
    (source : TransposalElementData X) :
    (objects.map source).source = objects.element source.source := objects.element_eq source

-- ALIGN: ATLAS-TRANSPOSAL-MIDDLE-DOMAIN.
theorem transposalObjects_middle_valid {X M N Y : Atlas}
    (first : TransposalObjects X M) (_second : TransposalObjects N Y)
    (owners : atlasOwner M = atlasOwner N)
    (source : TransposalElementData X) (valid : TransposalElementData.valid X source) :
    let sameOwner : M = N := congrArg AtlasOwner.value owners
    TransposalElementData.valid N (sameOwner ▸ first.map source) :=
  (TransposalElementData.owners_agree M N owners (first.map source)).mp (first.map_valid source valid)

def transposalObjectsSourceOwner {X Y : Atlas} (_ : TransposalObjects X Y) : AtlasOwner :=
  atlasOwner X

def transposalObjectsTargetOwner {X Y : Atlas} (_ : TransposalObjects X Y) : AtlasOwner :=
  atlasOwner Y

def transposalObjectsTargetWitness {X Y : Atlas} (_ : TransposalObjects X Y) : AtlasWitness :=
  atlasWitness Y

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-TARGET-WITNESS.
theorem transposalObjectsTargetWitness_owner {X Y : Atlas} (objects : TransposalObjects X Y) :
    atlasWitnessOwner (transposalObjectsTargetWitness objects) = transposalObjectsTargetOwner objects := rfl

/-- Recover the structural target before evaluating a complete action. -/
def atlasHomTargetWitness {X Y : Atlas} (source : AtlasWitness) (hom : Hom X Y) : AtlasWitness :=
  Hom.targetWitness source hom

-- ALIGN: ATLAS-TRANSPOSAL-HOM-TARGET-WITNESS.
theorem atlasHomTargetWitness_owner {X Y : Atlas} (source : AtlasWitness) (hom : Hom X Y) :
    atlasWitnessOwner (atlasHomTargetWitness source hom) = Hom.targetOwner source hom :=
  Hom.targetWitness_owner hom source

-- ALIGN: ATLAS-TRANSPOSAL-DERIVED-MIDDLE-DOMAIN.
theorem transposalObjects_next_source_valid {X M N Y : Atlas}
    (first : TransposalObjects X M) (second : TransposalObjects N Y)
    (owners : atlasOwner N = atlasWitnessOwner (transposalObjectsTargetWitness first))
    (source : TransposalElementData X) (valid : TransposalElementData.valid X source) :
    let sameOwner : M = N := congrArg AtlasOwner.value owners.symm
    TransposalElementData.valid N (sameOwner ▸ first.map source) :=
  transposalObjects_middle_valid first second owners.symm source valid

def transposalObjects {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages)
    (preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (element : PageElement X.pages → PageElement Y.pages)
    (agrees : ∀ source, (object (source.normalize (X.pages.depth - 1) X.pages.depth)).normalize
      (Y.pages.depth - 1) Y.pages.depth = element source) : TransposalObjects X Y where
  map := mapTransposalMorphismElement object
  map_valid := mapTransposalMorphismElement_valid object preservesTrace
  element := element
  element_eq source := (mapTransposalMorphismElement_source object source).trans (agrees source.source)

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-OWNERS.
theorem transposalObjects_owners {X Y : Atlas}
    (object : PageElement X.pages → PageElement Y.pages)
    (preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (element : PageElement X.pages → PageElement Y.pages)
    (agrees : ∀ source, (object (source.normalize (X.pages.depth - 1) X.pages.depth)).normalize
      (Y.pages.depth - 1) Y.pages.depth = element source) :
    transposalObjectsSourceOwner (transposalObjects object preservesTrace element agrees) = atlasOwner X ∧
      transposalObjectsTargetOwner (transposalObjects object preservesTrace element agrees) = atlasOwner Y ∧
      (transposalObjects object preservesTrace element agrees).element = element :=
  ⟨rfl, rfl, rfl⟩

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-ELIMINATION.
def withTransposalObjects {X Y : Atlas} {Result : Sort*} (objects : TransposalObjects X Y)
    (useObjects : (sourceOwner targetOwner : Atlas) → sourceOwner = X → targetOwner = Y →
      (forward : TransposalElementData X → TransposalElementData Y) →
      (∀ source, TransposalElementData.valid X source → TransposalElementData.valid Y (forward source)) →
      (∀ source, forward source = objects.map source) → Result) : Result :=
  useObjects X Y rfl rfl objects.map objects.map_valid (fun _ => rfl)

/-- Runtime transposals retain their symbolic Atlas arrow and executable
object insertion. The agreement proof records their checked construction. -/
structure Transposal (X Y : Atlas) where
  hom : Hom X Y
  objectInsertion : DomanialInsertion X.TransposalElement Y.TransposalElement
  object_eq : ∀ x, objectInsertion.map x = TransposalElement.mapHom hom x

def transposal {X Y : Atlas} (hom : Hom X Y)
    (preimage : Y.TransposalElement → Option X.TransposalElement)
    (leftInverse : ∀ x, preimage (TransposalElement.mapHom hom x) = some x) : Transposal X Y :=
  ⟨hom, ⟨TransposalElement.mapHom hom, preimage, leftInverse⟩, fun _ => rfl⟩

namespace Transposal

def identity (X : Atlas) : Transposal X X where
  hom := .identity
  objectInsertion := DomanialInsertion.identity _
  object_eq x := (Subtype.ext x.property).symm

def comp {X Y Z : Atlas} (second : Transposal Y Z) (first : Transposal X Y) : Transposal X Z where
  hom := AtlasHom.composeAtlasHoms second.hom first.hom
  objectInsertion := first.objectInsertion.comp second.objectInsertion
  object_eq x := by
    change second.objectInsertion.map (first.objectInsertion.map x) = _
    rw [second.object_eq, first.object_eq, TransposalElement.mapHom_compose]

def mapObject {X Y : Atlas} (f : Transposal X Y) : X.TransposalElement → Y.TransposalElement :=
  f.objectInsertion.map

/-- Observe the same Hom evaluation at explicit carrier indices. -/
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-HOM-OBJECT.
def indexedHomObject {X Y : Atlas} (hom : Hom X Y) (source : X.TransposalElement) :
    Y.TransposalElement := TransposalElement.mapHom hom source

theorem indexedHomObject_source {X Y : Atlas} (hom : Hom X Y) (source : X.TransposalElement) :
    (TransposalElementData.ofElement (indexedHomObject hom source)).source =
      (hom.materialize.mapObject source.val).val := rfl

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-HOM-IDENTITY.
theorem indexedHomObject_identity {X Y : Atlas} (hom : Hom X Y)
    (raw indexed : X.TransposalElement) (same : indexed = raw) :
    indexedHomObject hom raw = TransposalElement.mapHom hom indexed := by
  cases same
  rfl

/-- The native adapter retains the original evaluator and its complete output. -/
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-NATIVE-OBJECT.
def indexedObject {X Y : Atlas} (arrow : Transposal X Y) (source : X.TransposalElement) :
    Y.TransposalElement := arrow.mapObject source

theorem indexedObject_source {X Y : Atlas} (arrow : Transposal X Y) (source : X.TransposalElement) :
    (TransposalElementData.ofElement (indexedObject arrow source)).source =
      (arrow.hom.materialize.mapObject source.val).val := by
  change (arrow.objectInsertion.map source).val.val = _
  rw [arrow.object_eq]
  rfl

def preimage {X Y : Atlas} (f : Transposal X Y) : Y.TransposalElement → Option X.TransposalElement :=
  f.objectInsertion.preimage

theorem leftInverse {X Y : Atlas} (f : Transposal X Y) (x : X.TransposalElement) :
    f.preimage (f.mapObject x) = some x := f.objectInsertion.leftInverse x

theorem mapObject_injective {X Y : Atlas} (f : Transposal X Y) : Function.Injective f.mapObject :=
  f.objectInsertion.injective

-- ALIGN: ATLAS-TRANSPOSAL-INJECTIVITY.
theorem mapObject_interpretation {X Y : Atlas} (f : Transposal X Y) (x : X.TransposalElement) :
    (f.mapObject x).toSemantics = f.hom.finiteSemantics.Pa.obj x.toSemantics := by
  rw [mapObject, f.object_eq]
  exact TransposalElement.mapHom_interpretation f.hom x

theorem semantic_injective {X Y : Atlas} (f : Transposal X Y) :
    Datra.Semantics.IsTransposal f.hom.finiteSemantics := by
  intro x y h
  have hm : (TransposalElement.mapHom f.hom (TransposalElement.fromSemantics X x)).toSemantics =
      (TransposalElement.mapHom f.hom (TransposalElement.fromSemantics X y)).toSemantics := by
    simpa only [TransposalElement.mapHom_interpretation,
      TransposalElement.toSemantics_fromSemantics] using h
  have he := (TransposalElement.semanticsEquiv Y).injective hm
  rw [← f.object_eq, ← f.object_eq] at he
  have hs := f.objectInsertion.injective he
  simpa only [TransposalElement.toSemantics_fromSemantics] using
    congrArg TransposalElement.toSemantics hs

noncomputable def toSemantics {X Y : Atlas} (f : Transposal X Y) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrap) ⟶
      (WideSubcategory.mk Y.toSemantics : Datra.Semantics.AtlTrap) :=
  ⟨f.hom.finiteSemantics, f.semantic_injective⟩

theorem toSemantics_identity (X : Atlas) :
    (identity X).toSemantics = 𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrap) := by
  apply Subtype.ext
  exact Hom.finiteSemantics_identity X

theorem toSemantics_comp {X Y Z : Atlas} (second : Transposal Y Z) (first : Transposal X Y) :
    (comp second first).toSemantics = first.toSemantics ≫ second.toSemantics := by
  apply Subtype.ext
  exact Hom.finiteSemantics_compose second.hom first.hom

/-- The data image uses the included Hom and retains its actual owning
allocations through the accepted insertion. -/
-- ALIGN: ATLAS-TRANSPOSAL-DATA-IMAGE.
def acceptedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Transposal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Morphism.AcceptedImage X Y source := f.hom.acceptedImage source

-- ALIGN: ATLAS-TRANSPOSAL-DATA-IMAGE-EXACT.
theorem acceptedImage_hom {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Transposal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    f.acceptedImage source = f.hom.acceptedImage source := rfl

theorem acceptedImage_action {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Transposal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Morphism.acceptedImage (.primitive f.hom.materialize.action.normalized) source =
      f.acceptedImage source := f.hom.materialize.accepted_normalized_action_image source

end Transposal

namespace TransposalAction

/-- The raw object function must agree with the supplied Hom on genuine owning
cells before its inverse certificate can justify the written transposal. -/
def Agrees {X Y : Atlas} (action : TransposalAction X Y) (hom : Hom X Y) : Prop :=
  ∀ source : X.TransposalElement,
    action.map (TransposalElementData.ofElement source) =
      TransposalElementData.ofElement (TransposalElement.mapHom hom source)

theorem indexedConstruction_agrees {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (agrees : action.Agrees hom) :
    (indexedConstruction hom action).2.Agrees (indexedConstruction hom action).1 :=
  agrees

/-- A primitive built from one materialized action uses the same normalized
object map in its raw and owning-cell interpretations. -/
theorem fromMorphism_agrees {X Y : Atlas} (operation : PrimitiveAtlasMorphism X Y)
    (object : PageElement X.pages → PageElement Y.pages)
    (objectMatches : ∀ source : X.Element, object source.val = (operation.object source).val)
    (preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (backwardValid : ∀ target source, TransposalElementData.valid Y target →
      backward target = some source → TransposalElementData.valid X source)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ source, (owningForward source).raw = mapTransposalMorphismElement object source.raw)
    (backwardRetains : ∀ target, (owningBackward target).map OwnedTransposalElement.raw = backward target.raw)
    (leftInverse : ∀ source : OwnedTransposalElement X,
      backward (mapTransposalMorphismElement object source.raw) = some source.raw) :
    (fromMorphism object preservesTrace backward backwardValid owningForward owningBackward forwardRetains backwardRetains leftInverse).Agrees
      (.primitive (.primitive operation)) := by
  intro source
  exact mapTransposalMorphismElement_primitive operation object objectMatches source

/-- Interpret both native callbacks on genuine elements of the supplied Hom. -/
def toTransposal {X Y : Atlas} (action : TransposalAction X Y) (hom : Hom X Y)
    (agrees : action.Agrees hom) : Transposal X Y where
  hom := hom
  objectInsertion := (OwnedTransposalSyntax.owningInsertion (.primitive action)).reindex
    (OwnedTransposalElement.elementEquiv X) (OwnedTransposalElement.elementEquiv Y)
  object_eq source := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg TransposalElementData.source
      ((action.mapOwned_raw (OwnedTransposalElement.ofElement source)).trans (agrees source))

theorem toTransposal_preimage_raw {X Y : Atlas} (action : TransposalAction X Y) (hom : Hom X Y)
    (agrees : action.Agrees hom) (target : Y.TransposalElement) :
    ((action.toTransposal hom agrees).preimage target).map TransposalElementData.ofElement =
      action.preimage (TransposalElementData.ofElement target) := by
  change ((action.preimageOwned (OwnedTransposalElement.ofElement target)).map
    OwnedTransposalElement.toElement).map TransposalElementData.ofElement = _
  rw [Option.map_map]
  exact action.preimageOwned_raw (OwnedTransposalElement.ofElement target)

theorem semantic_injective {X Y : Atlas} (action : TransposalAction X Y) (hom : Hom X Y)
    (agrees : action.Agrees hom) : Datra.Semantics.IsTransposal hom.finiteSemantics :=
  (action.toTransposal hom agrees).semantic_injective

noncomputable def toSemantics {X Y : Atlas} (action : TransposalAction X Y)
    (hom : Hom X Y) (agrees : action.Agrees hom) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrap) ⟶
      (WideSubcategory.mk Y.toSemantics : Datra.Semantics.AtlTrap) :=
  (action.toTransposal hom agrees).toSemantics

theorem indexedConstruction_interpretation {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (agrees : action.Agrees hom) :
    (indexedConstruction hom action).2.toSemantics (indexedConstruction hom action).1
        (indexedConstruction_agrees hom action agrees) = action.toSemantics hom agrees := rfl

/-- The executable interpretation retains the complete chosen insertion, even
where its inverse succeeds outside the forward image. -/
theorem indexedConstruction_toTransposal {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (agrees : action.Agrees hom) :
    (indexedConstruction hom action).2.toTransposal (indexedConstruction hom action).1
        (indexedConstruction_agrees hom action agrees) = action.toTransposal hom agrees := by
  simp only [indexedConstruction_eq]

-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY-AGREEMENT.
theorem identity_agrees (X : Atlas) : (identity X).Agrees .identity := by
  intro source
  exact congrArg TransposalElementData.ofElement ((Transposal.identity X).object_eq source)

theorem comp_agrees {X Y Z : Atlas} (second : TransposalAction Y Z) (first : TransposalAction X Y)
    (secondHom : Hom Y Z) (firstHom : Hom X Y)
    (secondAgrees : second.Agrees secondHom) (firstAgrees : first.Agrees firstHom) :
    (comp second first).Agrees (AtlasHom.composeAtlasHoms secondHom firstHom) := by
  intro source
  rw [comp_map, firstAgrees source, secondAgrees, TransposalElement.mapHom_compose]

theorem toTransposal_identity_insertion (X : Atlas) :
    ((identity X).toTransposal .identity (identity_agrees X)).objectInsertion =
      (Transposal.identity X).objectInsertion :=
  DomanialInsertion.reindex_identity (OwnedTransposalElement.elementEquiv X)

theorem toTransposal_comp_insertion {X Y Z : Atlas} (second : TransposalAction Y Z) (first : TransposalAction X Y)
    (secondHom : Hom Y Z) (firstHom : Hom X Y)
    (secondAgrees : second.Agrees secondHom) (firstAgrees : first.Agrees firstHom) :
    ((comp second first).toTransposal (AtlasHom.composeAtlasHoms secondHom firstHom)
      (comp_agrees second first secondHom firstHom secondAgrees firstAgrees)).objectInsertion =
      (Transposal.comp (second.toTransposal secondHom secondAgrees)
        (first.toTransposal firstHom firstAgrees)).objectInsertion :=
  DomanialInsertion.reindex_comp (OwnedTransposalSyntax.owningInsertion (.primitive first))
    (OwnedTransposalSyntax.owningInsertion (.primitive second))
    (OwnedTransposalElement.elementEquiv X) (OwnedTransposalElement.elementEquiv Y)
    (OwnedTransposalElement.elementEquiv Z)

theorem toSemantics_identity (X : Atlas) :
    (identity X).toSemantics .identity (identity_agrees X) =
      𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrap) := by
  apply Subtype.ext
  exact Hom.finiteSemantics_identity X

theorem toSemantics_comp {X Y Z : Atlas} (second : TransposalAction Y Z) (first : TransposalAction X Y)
    (secondHom : Hom Y Z) (firstHom : Hom X Y)
    (secondAgrees : second.Agrees secondHom) (firstAgrees : first.Agrees firstHom) :
    (comp second first).toSemantics (AtlasHom.composeAtlasHoms secondHom firstHom)
        (comp_agrees second first secondHom firstHom secondAgrees firstAgrees) =
      first.toSemantics firstHom firstAgrees ≫ second.toSemantics secondHom secondAgrees := by
  apply Subtype.ext
  exact Hom.finiteSemantics_compose secondHom firstHom

/-- Opening the same middle owner twice can give different indices.
Transport the second action and its Hom together. The interpreted composite
retains the entire optional inverse as well as the mathematical arrow. -/
theorem compAlongOwner_interpretation {X Y₁ Y₂ Z : Atlas}
    (second : TransposalAction Y₂ Z) (first : TransposalAction X Y₁)
    (owners : atlasOwner Y₁ = atlasOwner Y₂)
    (secondHom : Hom Y₂ Z) (firstHom : Hom X Y₁)
    (secondAgrees : second.Agrees secondHom) (firstAgrees : first.Agrees firstHom) :
    let same : Y₂ = Y₁ := (congrArg AtlasOwner.value owners).symm
    let next : TransposalAction Y₁ Z := same ▸ second
    let nextHom : Hom Y₁ Z := same ▸ secondHom
    let result := compAlongOwner second first owners
    let hom := AtlasHom.composeAtlasHoms nextHom firstHom
    ∃ (agrees : next.Agrees nextHom) (composed : result.Agrees hom),
      (result.toTransposal hom composed).objectInsertion =
        (Transposal.comp (next.toTransposal nextHom agrees)
          (first.toTransposal firstHom firstAgrees)).objectInsertion ∧
      result.toSemantics hom composed =
        first.toSemantics firstHom firstAgrees ≫ next.toSemantics nextHom agrees := by
  have same : Y₁ = Y₂ := congrArg AtlasOwner.value owners
  cases same
  exact ⟨secondAgrees, comp_agrees second first secondHom firstHom secondAgrees firstAgrees,
    toTransposal_comp_insertion second first secondHom firstHom secondAgrees firstAgrees,
    toSemantics_comp second first secondHom firstHom secondAgrees firstAgrees⟩

end TransposalAction
end Datra.Executable.Atlas

namespace Datra.Executable.TransposalPath

open Atlas

variable {Primitive : Atlas → Atlas → Type*}

/-- Inclusion preserves each stored primitive Hom and uses the public symbolic
composition operation for native composites. -/
def includeHom (primitiveHom : ∀ {X Y}, Primitive X Y → Atlas.Hom X Y)
    {X Y} : AtlasHom Primitive X Y → Atlas.Hom X Y
  | .primitive operation => primitiveHom operation
  | .identity => .identity
  | .composite second first =>
      AtlasHom.composeAtlasHoms (includeHom @primitiveHom second) (includeHom @primitiveHom first)

/-- Retained primitive agreement extends to the entire native tree. -/
theorem includeHom_objects
    (primitiveHom : ∀ {X Y}, Primitive X Y → Atlas.Hom X Y)
    (forward : ∀ {X Y}, Primitive X Y → TransposalElementData X → TransposalElementData Y)
    (primitiveAgrees : ∀ {X Y} (operation : Primitive X Y) (source : X.TransposalElement),
      forward operation (TransposalElementData.ofElement source) =
        TransposalElementData.ofElement (TransposalElement.mapHom (primitiveHom operation) source))
    {X Y} (arrow : AtlasHom Primitive X Y) :
    ∀ source : X.TransposalElement,
      mapObject @forward arrow (TransposalElementData.ofElement source) =
        TransposalElementData.ofElement (TransposalElement.mapHom (includeHom @primitiveHom arrow) source) := by
  induction arrow with
  | primitive operation => exact primitiveAgrees operation
  | identity =>
      intro source
      change TransposalElementData.ofElement source =
        TransposalElementData.ofElement (TransposalElement.mapHom .identity source)
      congr 1
      apply Subtype.ext
      exact source.property.symm
  | composite second first ihSecond ihFirst =>
      intro source
      change mapObject @forward second (mapObject @forward first (TransposalElementData.ofElement source)) =
        TransposalElementData.ofElement (TransposalElement.mapHom
          (AtlasHom.composeAtlasHoms (includeHom @primitiveHom second) (includeHom @primitiveHom first)) source)
      rw [ihFirst, ihSecond, TransposalElement.mapHom_compose]

theorem identity_includeHom_object
    (primitiveHom : ∀ {X Y}, Primitive X Y → Atlas.Hom X Y)
    (forward : ∀ {X Y}, Primitive X Y → TransposalElementData X → TransposalElementData Y)
    {X : Atlas} (source : X.TransposalElement) :
    (mapObject @forward (.identity : AtlasHom Primitive X X) (TransposalElementData.ofElement source)).source =
      ((includeHom @primitiveHom (.identity : AtlasHom Primitive X X)).materialize.mapObject source.val).val := by
  change source.val.val = source.val.normalize.val
  rw [source.property]

theorem includeHom_owned
    (primitiveHom : ∀ {X Y}, Primitive X Y → Atlas.Hom X Y)
    (primitiveTarget : ∀ {X Y}, Primitive X Y → AtlasWitness)
    (sourceOf : ∀ {X Y}, Primitive X Y → AtlasOwner)
    (primitiveOwners : ∀ {X Y} (operation : Primitive X Y),
      Hom.Owners (primitiveHom operation) (sourceOf operation) (atlasWitnessOwner (primitiveTarget operation)))
    {X Y} (arrow : AtlasHom Primitive X Y) :
    ∀ witness : AtlasWitness,
      OwnersCompatible @sourceOf (fun operation => atlasWitnessOwner (primitiveTarget operation)) arrow →
      (sourceOwner @sourceOf arrow = none ∨ sourceOwner @sourceOf arrow = some (atlasWitnessOwner witness)) →
      Hom.SymbolicOwned witness (includeHom @primitiveHom arrow) ∧
        Hom.targetOwner witness (includeHom @primitiveHom arrow) =
          atlasWitnessOwner (arrow.targetEvidence @primitiveTarget witness) := by
  have concrete : ∀ {X Y} (tree : AtlasHom Primitive X Y) (witness : AtlasWitness),
      OwnersCompatible @sourceOf (fun operation => atlasWitnessOwner (primitiveTarget operation)) tree →
      (sourceOwner @sourceOf tree = none ∨ sourceOwner @sourceOf tree = some (atlasWitnessOwner witness)) →
      Hom.Owners (includeHom @primitiveHom tree) (atlasWitnessOwner witness)
        (atlasWitnessOwner (tree.targetEvidence @primitiveTarget witness)) := by
    intro X Y tree
    induction tree with
    | primitive operation =>
        intro witness _ owns
        have hs : sourceOf operation = atlasWitnessOwner witness := by simpa [sourceOwner] using owns
        simpa only [includeHom, AtlasHom.targetEvidence, ← hs] using primitiveOwners operation
    | identity =>
        intro witness _ _
        simp [includeHom, Hom.Owners, Hom.symbolicSourceOwner, Hom.symbolicTargetOwner,
          Hom.symbolicCompatible, AtlasHom.targetEvidence]
    | composite second first ihSecond ihFirst =>
        intro witness compatible owns
        have stages := ownerCompatible_stages @primitiveTarget (fun witness => atlasWitnessOwner witness)
          @sourceOf first second witness compatible owns
        have firstOwners := ihFirst witness compatible.1 stages.1
        have secondOwners := ihSecond (first.targetEvidence @primitiveTarget witness) compatible.2.1 stages.2
        exact Hom.Owners.compose (includeHom @primitiveHom second) (includeHom @primitiveHom first)
          _ _ _ firstOwners secondOwners
  intro witness compatible owns
  have retained := concrete arrow witness compatible owns
  exact ⟨⟨retained.1, retained.2.1⟩,
    Hom.Owners.target (includeHom @primitiveHom arrow) witness _ retained⟩

end Datra.Executable.TransposalPath
