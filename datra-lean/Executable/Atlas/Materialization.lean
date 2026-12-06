import Executable.Atlas.Morphism

namespace Datra.Executable.Atlas

-- ALIGN: ATLAS-MORPHISM-SOURCE-OWNER.
def Morphism.sourceOwner {X Y : Atlas} : Morphism X Y → AtlasOwner
  | .primitive _ => atlasOwner X
  | .identity => atlasOwner X
  | .composite _ first => Morphism.sourceOwner first

-- ALIGN: ATLAS-MORPHISM-TARGET-OWNER.
def Morphism.targetOwner {X Y : Atlas} : Morphism X Y → AtlasOwner
  | .primitive _ => atlasOwner Y
  | .identity => atlasOwner Y
  | .composite second _ => Morphism.targetOwner second

-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-OWNERS.
theorem Morphism.identity_owners (X : Atlas) :
    Morphism.sourceOwner (AtlasMorphism.identity : Morphism X X) = atlasOwner X ∧
      Morphism.targetOwner (AtlasMorphism.identity : Morphism X X) = atlasOwner X := ⟨rfl, rfl⟩

-- ALIGN: ATLAS-MATERIALIZED-COMPOSITION-OWNERS.
theorem Morphism.composite_owners {X M Y : Atlas} (second : Morphism M Y) (first : Morphism X M) :
    Morphism.sourceOwner (AtlasMorphism.composite second first) = Morphism.sourceOwner first ∧
      Morphism.targetOwner (AtlasMorphism.composite second first) = Morphism.targetOwner second := ⟨rfl, rfl⟩

/-- The interpreted indices identify the actual owners; raw Haskell callers
must separately discharge these owner agreements before using this model. -/
theorem Morphism.owners {X Y : Atlas} (morphism : Morphism X Y) :
    Morphism.sourceOwner morphism = atlasOwner X ∧ Morphism.targetOwner morphism = atlasOwner Y := by
  induction morphism with
  | primitive => exact ⟨rfl, rfl⟩
  | identity => exact ⟨rfl, rfl⟩
  | composite second first ihSecond ihFirst => exact ⟨ihFirst.1, ihSecond.2⟩

/-- Each composition joins the actual endpoint owners of compatible subtrees. -/
def Morphism.ownersCompatible {X Y : Atlas} : Morphism X Y → Prop
  | .primitive _ => True
  | .identity => True
  | .composite second first =>
      Morphism.ownersCompatible first ∧ Morphism.ownersCompatible second ∧
        Morphism.targetOwner first = Morphism.sourceOwner second

/-- Interpreted morphisms carry owner agreement in their Atlas indices. -/
theorem Morphism.owners_compatible {X Y : Atlas} (morphism : Morphism X Y) :
    morphism.ownersCompatible := by
  induction morphism with
  | primitive => trivial
  | identity => trivial
  | composite second first ihSecond ihFirst =>
      exact ⟨ihFirst, ihSecond, (Morphism.owners first).2.trans (Morphism.owners second).1.symm⟩

-- ALIGN: ATLAS-COMPLETE-ACTION-OWNERS.
theorem Morphism.action_owners {X Y : Atlas} (morphism : Morphism X Y) :
    Morphism.sourceOwner (.primitive morphism.action) = morphism.sourceOwner ∧
      Morphism.targetOwner (.primitive morphism.action) = morphism.targetOwner :=
  ⟨morphism.owners.1.symm, morphism.owners.2.symm⟩

def Morphism.sourceWitness {X Y : Atlas} : Morphism X Y → AtlasWitness
  | .primitive _ => atlasWitness X
  | .identity => atlasWitness X
  | .composite _ first => Morphism.sourceWitness first

-- ALIGN: ATLAS-MORPHISM-SOURCE-WITNESS.
theorem Morphism.sourceWitness_owner {X Y : Atlas} (morphism : Morphism X Y) :
    atlasWitnessOwner (Morphism.sourceWitness morphism) = Morphism.sourceOwner morphism := by
  induction morphism with
  | primitive => rfl
  | identity => rfl
  | composite _ first _ ihFirst => exact ihFirst

/-- A witness of the same complete owner has exactly the materialized source domain. -/
-- ALIGN: ATLAS-MATERIALIZED-SOURCE-VALIDITY.
theorem Morphism.sourceWitness_valid {X Y : Atlas} (morphism : Morphism X Y)
    (witness : AtlasWitness) (sameOwner : atlasWitnessOwner witness = morphism.sourceOwner)
    (source : PageElement witness.owner.pages) :
    let owners : witness.owner = (Morphism.sourceWitness morphism).owner :=
      congrArg AtlasOwner.value (sameOwner.trans morphism.sourceWitness_owner.symm)
    witness.elementValid source = (Morphism.sourceWitness morphism).elementValid (owners ▸ source) := by
  have sameWitness : witness = Morphism.sourceWitness morphism :=
    AtlasWitness.owner_injective _ _ (sameOwner.trans morphism.sourceWitness_owner.symm)
  subst witness
  rfl

def Hom.sourceWitness {X Y : Atlas} (source : AtlasWitness) : Hom X Y → AtlasWitness
  | .primitive operation => Morphism.sourceWitness operation
  | .identity => source
  | .composite _ first => Hom.sourceWitness source first

def Morphism.targetWitness {X Y : Atlas} : Morphism X Y → AtlasWitness
  | .primitive _ => atlasWitness Y
  | .identity => atlasWitness Y
  | .composite second _ => Morphism.targetWitness second

-- ALIGN: ATLAS-MORPHISM-TARGET-WITNESS.
theorem Morphism.targetWitness_owner {X Y : Atlas} (morphism : Morphism X Y) :
    atlasWitnessOwner (Morphism.targetWitness morphism) = Morphism.targetOwner morphism := by
  induction morphism with
  | primitive => rfl
  | identity => rfl
  | composite second first ihSecond _ => exact ihSecond

theorem Morphism.targetWitness_eq {X Y : Atlas} (morphism : Morphism X Y) :
    Morphism.targetWitness morphism = atlasWitness Y := by
  induction morphism with
  | primitive => rfl
  | identity => rfl
  | composite second first ihSecond _ => exact ihSecond

/-- Symbolic identity retains the supplied witness. Primitive and composite
cases recover the actual targets stored by the materialized operations. -/
def Hom.targetWitness {X Y : Atlas} (source : AtlasWitness) : Hom X Y → AtlasWitness
  | .primitive operation => Morphism.targetWitness operation
  | .identity => source
  | .composite second first => Hom.targetWitness (Hom.targetWitness source first) second

-- ALIGN: ATLASHOM-SOURCE-OWNER.
def Hom.sourceOwner {X Y : Atlas} (source : AtlasWitness) : Hom X Y → AtlasOwner
  | .primitive operation => Morphism.sourceOwner operation
  | .identity => atlasWitnessOwner source
  | .composite _ first => Hom.sourceOwner source first

-- ALIGN: ATLASHOM-RETAINED-SOURCE-WITNESS.
theorem Hom.sourceWitness_owner {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness) :
    atlasWitnessOwner (Hom.sourceWitness source hom) = Hom.sourceOwner source hom := by
  induction hom with
  | primitive operation => exact Morphism.sourceWitness_owner operation
  | identity => rfl
  | composite _ first _ ihFirst => exact ihFirst

-- ALIGN: ATLASHOM-TARGET-OWNER.
def Hom.targetOwner {X Y : Atlas} (source : AtlasWitness) : Hom X Y → AtlasOwner
  | .primitive operation => Morphism.targetOwner operation
  | .identity => atlasWitnessOwner source
  | .composite second first => Hom.targetOwner (Hom.targetWitness source first) second

/-- Follow the second subtree after recovering the first subtree's witness;
no nominal index is used as a substitute for that retained owner. -/
-- ALIGN: ATLASHOM-RETAINED-TARGET-WITNESS.
theorem Hom.targetWitness_owner {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness) :
    atlasWitnessOwner (Hom.targetWitness source hom) = Hom.targetOwner source hom := by
  induction hom generalizing source with
  | primitive operation => exact Morphism.targetWitness_owner operation
  | identity => rfl
  | composite second first ihSecond _ => exact ihSecond (Hom.targetWitness source first)

theorem Hom.targetWitness_eq {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness)
    (owns : source.owner = X) : Hom.targetWitness source hom = atlasWitness Y := by
  induction hom generalizing source with
  | primitive operation => exact Morphism.targetWitness_eq operation
  | identity => cases source; cases owns; rfl
  | composite second first ihSecond ihFirst =>
    simp only [targetWitness, ihFirst source owns]
    exact ihSecond (atlasWitness _) rfl

theorem Hom.sourceOwner_eq {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness)
    (owns : source.owner = X) : Hom.sourceOwner source hom = atlasOwner X := by
  induction hom generalizing source with
  | primitive operation => exact (Morphism.owners operation).1
  | identity => exact congrArg atlasOwner owns
  | composite second first _ ihFirst => exact ihFirst source owns

/-- Induction recovers the actual intermediate witness. On the owner-consistent
interpretation, materialization preserves both complete endpoint observations. -/
-- ALIGN: ATLASHOM-MATERIALIZED-OWNERS.
theorem Hom.materialize_owners {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness)
    (owns : source.owner = X) :
    Morphism.sourceOwner (Hom.materialize hom) = Hom.sourceOwner source hom ∧
      Morphism.targetOwner (Hom.materialize hom) = Hom.targetOwner source hom := by
  refine ⟨(Morphism.owners (Hom.materialize hom)).1.trans (Hom.sourceOwner_eq hom source owns).symm, ?_⟩
  rw [← Hom.targetWitness_owner hom source, Hom.targetWitness_eq hom source owns]
  exact (Morphism.owners (Hom.materialize hom)).2

/-- A primitive Hom retains its complete materialized operation. -/
def Hom.primitiveMorphism {X Y : Atlas} : Hom X Y → Option (Morphism X Y)
  | .primitive morphism => some morphism
  | .identity => none
  | .composite _ _ => none

-- ALIGN: ATLASHOM-PRIMITIVE-MATERIALIZATION.
theorem Hom.materialize_primitive {X Y : Atlas} (hom : Hom X Y)
    (morphism : Morphism X Y) (stored : hom.primitiveMorphism = some morphism) :
    hom.materialize = morphism := by
  cases hom <;> simp_all [Hom.primitiveMorphism, Hom.materialize, AtlasHom.materialize]

def Hom.materializesIdentity {X Y : Atlas} : Hom X Y → Bool
  | .primitive morphism => morphism.isIdentity
  | .identity => true
  | .composite _ _ => false

-- ALIGN: ATLASHOM-MATERIALIZED-IDENTITY-CASE.
theorem Hom.materialize_identity_case {X Y : Atlas} (hom : Hom X Y) :
    hom.materialize.isIdentity = hom.materializesIdentity := by
  cases hom <;> rfl

/-- Identity carries no concrete owner; composition retains the first concrete
source and the last concrete target. -/
-- ALIGN: ATLASHOM-SYMBOLIC-SOURCE-OWNER.
def Hom.symbolicSourceOwner {X Y : Atlas} : Hom X Y → Option AtlasOwner
  | .primitive operation => some operation.sourceOwner
  | .identity => none
  | .composite second first =>
      match (Hom.symbolicSourceOwner first) with
      | none => (Hom.symbolicSourceOwner second)
      | some owner => some owner

-- ALIGN: ATLASHOM-SYMBOLIC-TARGET-OWNER.
def Hom.symbolicTargetOwner {X Y : Atlas} : Hom X Y → Option AtlasOwner
  | .primitive operation => some operation.targetOwner
  | .identity => none
  | .composite second first =>
      match (Hom.symbolicTargetOwner second) with
      | none => (Hom.symbolicTargetOwner first)
      | some owner => some owner

def Hom.symbolicCompatible {X Y : Atlas} : Hom X Y → Prop
  | .primitive operation => operation.ownersCompatible
  | .identity => True
  | .composite second first =>
      (Hom.symbolicCompatible first) ∧ (Hom.symbolicCompatible second) ∧
        ((Hom.symbolicTargetOwner first) = none ∨ (Hom.symbolicSourceOwner second) = none ∨
          (Hom.symbolicTargetOwner first) = (Hom.symbolicSourceOwner second))

def Hom.SymbolicOwned {X Y : Atlas} (source : AtlasWitness) (hom : Hom X Y) : Prop :=
  (Hom.symbolicCompatible hom) ∧
    ((Hom.symbolicSourceOwner hom) = none ∨ (Hom.symbolicSourceOwner hom) = some (atlasWitnessOwner source))

theorem Hom.symbolicOwners_empty {X Y : Atlas} (hom : Hom X Y) :
    (Hom.symbolicSourceOwner hom) = none ↔ (Hom.symbolicTargetOwner hom) = none := by
  induction hom with
  | primitive => simp [symbolicSourceOwner, symbolicTargetOwner]
  | identity => simp [symbolicSourceOwner, symbolicTargetOwner]
  | composite second first ihSecond ihFirst =>
      cases hs : (Hom.symbolicSourceOwner first) <;> cases ht : (Hom.symbolicTargetOwner second) <;>
        simp_all [symbolicSourceOwner, symbolicTargetOwner]

-- ALIGN: ATLASHOM-SYMBOLIC-TARGET-MATCHES.
theorem Hom.symbolicTarget_matches {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness) :
    ((Hom.symbolicTargetOwner hom) = none → (Hom.targetOwner source hom) = atlasWitnessOwner source) ∧
      ((Hom.symbolicTargetOwner hom) ≠ none → (Hom.symbolicTargetOwner hom) = some ((Hom.targetOwner source hom))) := by
  induction hom generalizing source with
  | primitive => simp [symbolicTargetOwner, targetOwner]
  | identity => simp [symbolicTargetOwner, targetOwner]
  | composite second first ihSecond ihFirst =>
      have hsecond := ihSecond ((Hom.targetWitness source first))
      have hfirst := ihFirst source
      have hw := (Hom.targetWitness_owner first source)
      cases ht : (Hom.symbolicTargetOwner second) <;>
        simp_all [symbolicTargetOwner, targetOwner]

-- ALIGN: ATLASHOM-SYMBOLIC-SOURCE-MATCHES.
theorem Hom.symbolicSource_matches {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness)
    (owns : (Hom.symbolicSourceOwner hom) = none ∨
      (Hom.symbolicSourceOwner hom) = some (atlasWitnessOwner source)) :
    (Hom.sourceOwner source hom) = atlasWitnessOwner source := by
  induction hom with
  | primitive => simpa [symbolicSourceOwner, sourceOwner] using owns
  | identity => rfl
  | composite second first ihSecond ihFirst =>
      apply ihFirst
      cases hs : (Hom.symbolicSourceOwner first) <;> simp_all [symbolicSourceOwner]

theorem Hom.symbolicComposition_owned {X M Y : Atlas} (second : Hom M Y)
    (first : Hom X M) (source : AtlasWitness) :
    Hom.SymbolicOwned source (AtlasHom.composite second first) ↔
      first.SymbolicOwned source ∧ second.SymbolicOwned (Hom.targetWitness source first) := by
  have hempty := (Hom.symbolicOwners_empty first)
  have htarget := (Hom.symbolicTarget_matches first source)
  have hw := (Hom.targetWitness_owner first source)
  cases hs : (Hom.symbolicSourceOwner first) <;> cases ht : (Hom.symbolicTargetOwner first) <;>
    simp_all [SymbolicOwned, symbolicCompatible, symbolicSourceOwner]
  all_goals simp only [eq_comm, and_assoc, and_comm]

-- ALIGN: ATLASHOM-SYMBOLIC-JOIN-MATCHES.
theorem Hom.symbolicJoin_matches {X M Y : Atlas} (second : Hom M Y)
    (first : Hom X M) (source : AtlasWitness)
    (owns : Hom.SymbolicOwned source (AtlasHom.composite second first)) :
    (Hom.targetOwner source first) = Hom.sourceOwner (Hom.targetWitness source first) second := by
  have hsecond := ((symbolicComposition_owned second first source).mp owns).2.2
  exact ((Hom.targetWitness_owner first source)).symm.trans
    (Hom.symbolicSource_matches second (Hom.targetWitness source first) hsecond).symm

theorem Hom.symbolicOwners_associative {W X Y Z : Atlas} (third : Hom Y Z)
    (second : Hom X Y) (first : Hom W X) :
    let left := AtlasHom.composite third (AtlasHom.composite second first)
    let right := AtlasHom.composite (AtlasHom.composite third second) first
    Hom.symbolicSourceOwner left = Hom.symbolicSourceOwner right ∧
      Hom.symbolicTargetOwner left = Hom.symbolicTargetOwner right ∧
      (Hom.symbolicCompatible left ↔ Hom.symbolicCompatible right) := by
  have hempty := Hom.symbolicOwners_empty second
  cases hs : Hom.symbolicSourceOwner first <;> cases ht : Hom.symbolicTargetOwner third <;>
    cases hms : Hom.symbolicSourceOwner second <;> cases hmt : Hom.symbolicTargetOwner second <;>
      simp_all [symbolicSourceOwner, symbolicTargetOwner, symbolicCompatible] <;> aesop

-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSITION-OWNERS.
theorem Hom.compose_symbolicOwners {X Y Z : Atlas} (second : Hom Y Z) (first : Hom X Y) :
    let result := AtlasHom.composeAtlasHoms second first
    let raw := AtlasHom.composite second first
    Hom.symbolicSourceOwner result = Hom.symbolicSourceOwner raw ∧
      Hom.symbolicTargetOwner result = Hom.symbolicTargetOwner raw ∧
      (Hom.symbolicCompatible result ↔ Hom.symbolicCompatible raw) := by
  have optionIdentity (owner : Option AtlasOwner) :
      (match owner with | none => none | some value => some value) = owner := by
    cases owner <;> rfl
  induction first generalizing Z with
  | identity =>
      cases second <;> simp [AtlasHom.composeAtlasHoms, symbolicSourceOwner,
        symbolicTargetOwner, symbolicCompatible, optionIdentity]
  | primitive operation =>
      cases second <;> simp [AtlasHom.composeAtlasHoms, symbolicSourceOwner,
        symbolicTargetOwner, symbolicCompatible]
  | composite middle first ihMiddle ihFirst =>
      have hassoc := Hom.symbolicOwners_associative second middle first
      have hmiddle := ihMiddle second
      have hstep :
          Hom.symbolicSourceOwner (AtlasHom.composite (AtlasHom.composeAtlasHoms second middle) first) =
            Hom.symbolicSourceOwner (AtlasHom.composite (AtlasHom.composite second middle) first) ∧
          Hom.symbolicTargetOwner (AtlasHom.composite (AtlasHom.composeAtlasHoms second middle) first) =
            Hom.symbolicTargetOwner (AtlasHom.composite (AtlasHom.composite second middle) first) ∧
          (Hom.symbolicCompatible (AtlasHom.composite (AtlasHom.composeAtlasHoms second middle) first) ↔
            Hom.symbolicCompatible (AtlasHom.composite (AtlasHom.composite second middle) first)) := by
        simp only [symbolicSourceOwner, symbolicTargetOwner, symbolicCompatible] at hmiddle ⊢
        rw [hmiddle.1, hmiddle.2.1, hmiddle.2.2]
        exact ⟨rfl, rfl, Iff.rfl⟩
      have hresult := And.intro (hstep.1.trans hassoc.1.symm)
        (And.intro (hstep.2.1.trans hassoc.2.1.symm) (hstep.2.2.trans hassoc.2.2.symm))
      cases second with
      | identity => simp [AtlasHom.composeAtlasHoms, symbolicSourceOwner, symbolicTargetOwner, symbolicCompatible, optionIdentity]
      | primitive operation => exact hresult
      | composite third second => exact hresult

/-- Symbolic simplification preserves the complete recovered target witness. -/
-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSE-TARGET.
theorem Hom.symbolicCompose_target {X M Y : Atlas} (second : Hom M Y)
    (first : Hom X M) (source : AtlasWitness) :
    Hom.targetWitness source (AtlasHom.composeAtlasHoms second first) =
      Hom.targetWitness (Hom.targetWitness source first) second := by
  apply AtlasWitness.owner_injective
  rw [Hom.targetWitness_owner, Hom.targetWitness_owner]
  have hcomposed := Hom.symbolicTarget_matches (AtlasHom.composeAtlasHoms second first) source
  have hfirst := Hom.symbolicTarget_matches first source
  have hsecond := Hom.symbolicTarget_matches second (Hom.targetWitness source first)
  have hnormalized := (Hom.compose_symbolicOwners second first).2.1
  have hmiddle := Hom.targetWitness_owner first source
  cases hs : Hom.symbolicTargetOwner second <;> cases hf : Hom.symbolicTargetOwner first <;>
    simp_all [Hom.symbolicTargetOwner]

/-- Compatibility of materialization at the supplied witness, including the
actual owners recovered at each composition boundary. -/
def Hom.ownersCompatible {X Y : Atlas} (source : AtlasWitness) : Hom X Y → Prop
  | .primitive operation => operation.ownersCompatible
  | .identity => True
  | .composite second first =>
      Hom.ownersCompatible source first ∧
        Hom.ownersCompatible (Hom.targetWitness source first) second ∧
        Hom.targetOwner source first = Hom.sourceOwner (Hom.targetWitness source first) second

-- ALIGN: ATLASHOM-SYMBOLIC-MATERIALIZATION-COMPATIBLE.
theorem Hom.symbolicOwned_compatible {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness) :
    Hom.SymbolicOwned source hom ↔ Hom.ownersCompatible source hom ∧
      Hom.sourceOwner source hom = atlasWitnessOwner source := by
  induction hom generalizing source with
  | primitive operation =>
      simp [SymbolicOwned, symbolicCompatible, symbolicSourceOwner, ownersCompatible, sourceOwner]
  | identity => simp [SymbolicOwned, symbolicCompatible, symbolicSourceOwner, ownersCompatible, sourceOwner]
  | composite second first ihSecond ihFirst =>
      rw [Hom.symbolicComposition_owned, ihFirst, ihSecond, Hom.targetWitness_owner]
      simp only [ownersCompatible, sourceOwner]
      aesop

-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSE-OWNED.
theorem Hom.symbolicCompose_owned {X M Y : Atlas} (second : Hom M Y)
    (first : Hom X M) (source : AtlasWitness)
    (hfirst : Hom.SymbolicOwned source first)
    (hsecond : Hom.SymbolicOwned (Hom.targetWitness source first) second) :
    Hom.SymbolicOwned source (AtlasHom.composeAtlasHoms second first) := by
  have hnormalized := Hom.compose_symbolicOwners second first
  unfold SymbolicOwned
  rw [hnormalized.1, hnormalized.2.2]
  exact (Hom.symbolicComposition_owned second first source).mpr ⟨hfirst, hsecond⟩

/-- In the interpreted model the Atlas indices retain the actual owners. -/
theorem Hom.indexed_owned {X Y : Atlas} (hom : Hom X Y) :
    Hom.SymbolicOwned (atlasWitness X) hom := by
  induction hom with
  | primitive operation =>
      exact (Hom.symbolicOwned_compatible (.primitive operation) (atlasWitness _)).mpr
        ⟨Morphism.owners_compatible operation, (Morphism.owners operation).1⟩
  | identity => simp [Hom.SymbolicOwned, Hom.symbolicCompatible, Hom.symbolicSourceOwner]
  | composite second first ihSecond ihFirst =>
      rw [Hom.symbolicComposition_owned, Hom.targetWitness_eq first (atlasWitness _) rfl]
      exact ⟨ihFirst, ihSecond⟩

/-- Concrete endpoints of a symbolic Hom. An identity-only tree retains equal
source and target owners despite carrying neither endpoint in its syntax. -/
def Hom.Owners {X Y : Atlas} (hom : Hom X Y) (source target : AtlasOwner) : Prop :=
  Hom.symbolicCompatible hom ∧
    (Hom.symbolicSourceOwner hom = none ∨ Hom.symbolicSourceOwner hom = some source) ∧
    ((Hom.symbolicTargetOwner hom = none ∧ source = target) ∨ Hom.symbolicTargetOwner hom = some target)

-- ALIGN: ATLASHOM-PRIMITIVE-INDEXED-OWNERS.
theorem Hom.primitive_symbolicOwners {X Y : Atlas} (morphism : Morphism X Y) :
    (Hom.symbolicCompatible (.primitive morphism) ↔ morphism.ownersCompatible) ∧
      Hom.symbolicSourceOwner (.primitive morphism) = some morphism.sourceOwner ∧
      Hom.symbolicTargetOwner (.primitive morphism) = some morphism.targetOwner := ⟨Iff.rfl, rfl, rfl⟩

/-- Explicit carrier indices preserve the complete primitive morphism. -/
-- ALIGN: ATLASHOM-INDEXED-PRIMITIVE.
def Hom.indexedPrimitive {X Y : Atlas} (_source : AtlasWitness) (morphism : Morphism X Y) : Hom X Y :=
  .primitive morphism

theorem Hom.indexedPrimitive_owners {X Y : Atlas} (source : AtlasWitness) (morphism : Morphism X Y) :
    ((Hom.indexedPrimitive source morphism).symbolicCompatible ↔ morphism.ownersCompatible) ∧
    (Hom.indexedPrimitive source morphism).symbolicSourceOwner = some morphism.sourceOwner ∧
    (Hom.indexedPrimitive source morphism).symbolicTargetOwner = some morphism.targetOwner :=
  Hom.primitive_symbolicOwners morphism

-- ALIGN: ATLASHOM-INDEXED-PRIMITIVE-MATERIALIZATION.
theorem Hom.indexedPrimitive_materialize {X Y : Atlas} (source : AtlasWitness) (morphism : Morphism X Y) :
    (Hom.indexedPrimitive source morphism).materialize = morphism := rfl

-- ALIGN: ATLASHOM-SYMBOLIC-CONCRETE-OWNERS.
theorem Hom.symbolicOwners {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness)
    (owns : Hom.SymbolicOwned source hom) :
    Hom.Owners hom (atlasWitnessOwner source) (Hom.targetOwner source hom) := by
  have htarget := Hom.symbolicTarget_matches hom source
  refine ⟨owns.1, owns.2, ?_⟩
  cases ht : Hom.symbolicTargetOwner hom <;> simp_all

theorem Hom.Owners.target {X Y : Atlas} (hom : Hom X Y) (source : AtlasWitness)
    (target : AtlasOwner) (owns : Hom.Owners hom (atlasWitnessOwner source) target) :
    Hom.targetOwner source hom = target := by
  have htarget := Hom.symbolicTarget_matches hom source
  cases ht : Hom.symbolicTargetOwner hom <;> simp_all [Hom.Owners]

theorem Hom.Owners.compose {X M Y : Atlas} (second : Hom M Y) (first : Hom X M)
    (source middle target : AtlasOwner)
    (hfirst : Hom.Owners first source middle) (hsecond : Hom.Owners second middle target) :
    Hom.Owners (AtlasHom.composeAtlasHoms second first) source target := by
  have hnormalized := Hom.compose_symbolicOwners second first
  have hempty := Hom.symbolicOwners_empty first
  unfold Hom.Owners
  rw [hnormalized.1, hnormalized.2.1, hnormalized.2.2]
  clear hnormalized
  cases hs : Hom.symbolicSourceOwner first <;> cases ht : Hom.symbolicTargetOwner first <;>
    cases hn : Hom.symbolicSourceOwner second <;> cases he : Hom.symbolicTargetOwner second <;>
      simp_all [Hom.Owners, Hom.symbolicSourceOwner, Hom.symbolicTargetOwner, Hom.symbolicCompatible]

end Datra.Executable.Atlas
