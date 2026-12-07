import Mathlib

/-! ## Executable correspondence

Indices replace Haskell's existential equality witnesses: eliminating `Refl`
leaves precisely these three constructors. The morphism module instantiates this shared syntax with checked primitive Atlas actions;
no semantic category laws are used to prove the syntax equations.
-/
namespace Datra.Executable

universe v w

/-- Runtime Atlas equality contains only a type-equality witness. Its logical
representation forgets the endpoints, but not any computational Atlas data. -/
structure AtlasEquality {Object : Type v} (source target : Object) where
  witness : source = target

def AtlasEquality.erase {Object : Type v} {source target : Object}
    (_ : AtlasEquality source target) : Unit := ()

-- ALIGN: ATLAS-EQUALITY-ERASURE-INJECTIVE.
theorem AtlasEquality.erase_injective {Object : Type v} {source target : Object} :
    Function.Injective (@AtlasEquality.erase Object source target) := by
  intro a b _
  cases a
  cases b
  rfl

-- ALIGN: ATLAS-EQUALITY-UNIQUE.
theorem AtlasEquality.erase_unique {Object : Type v} {a b c d : Object}
    (first : AtlasEquality a b) (second : AtlasEquality c d) :
    first.erase = second.erase := rfl

inductive AtlasHom {Object : Type v} (Primitive : Object → Object → Type w) :
    Object → Object → Type (max v w)
  | primitive {X Y} : Primitive X Y → AtlasHom Primitive X Y
  | identity {X} : AtlasHom Primitive X X
  | composite {X Y Z} : AtlasHom Primitive Y Z → AtlasHom Primitive X Y →
      AtlasHom Primitive X Z

namespace AtlasHom
variable {Object : Type v} {Primitive : Object → Object → Type w}
variable {W X Y Z : Object}

/-- Recover type-index evidence structurally, without interpreting owner data. -/
-- ALIGN: ATLASHOM-TARGET-OBJECT-EQUALITY.
def targetEvidence {Evidence : Object → Type*}
    (primitiveEvidence : ∀ {X Y}, Primitive X Y → Evidence Y)
    {X Y} (source : Evidence X) : AtlasHom Primitive X Y → Evidence Y
  | .primitive operation => primitiveEvidence operation
  | .identity => source
  | .composite second first =>
      targetEvidence @primitiveEvidence (targetEvidence @primitiveEvidence source first) second

/-- Replace each primitive by its underlying native syntax, retaining the
identity and composition nodes of the outer syntax. -/
-- ALIGN: ATLAS-ORDERED-NATIVE-PROJECTION.
def expandPrimitives {Underlying : Object → Object → Type*}
    (operation : ∀ {X Y}, Primitive X Y → AtlasHom Underlying X Y)
    {X Y} : AtlasHom Primitive X Y → AtlasHom Underlying X Y
  | .primitive value => operation value
  | .identity => .identity
  | .composite second first => .composite (expandPrimitives @operation second) (expandPrimitives @operation first)

def presheafIdentity : AtlasHom Primitive X X := .identity

/-- Eliminate the explicit Haskell equality wrapper into Lean's indexed
identity constructor. Equality-proof irrelevance makes this independent of
which witness was supplied. -/
-- ALIGN: ATLASHOM-IDENTITY-WITH-EQUALITY.
def identityWithEquality (equality : AtlasEquality X Y) : AtlasHom Primitive X Y :=
  equality.witness ▸ (.identity : AtlasHom Primitive X X)

-- ALIGN: ATLASHOM-SYNTAX-SIZE.
def syntaxSize {X Y : Object} : AtlasHom Primitive X Y → Nat
  | .identity => 1
  | .primitive _ => 1
  | .composite second first => 1 + second.syntaxSize + first.syntaxSize

theorem syntaxSize_positive (hom : AtlasHom Primitive X Y) : 0 < hom.syntaxSize := by
  cases hom <;> simp [syntaxSize]

/-- Expose the actual node and strictly smaller children without constructing
an unchecked arrow. The result may itself be a proposition about this node. -/
-- ALIGN: ATLASHOM-SYNTAX-ELIMINATION.
def withSyntax {Result : Sort*} (hom : AtlasHom Primitive X Y)
    (useIdentity : (equality : AtlasEquality X Y) → hom = identityWithEquality equality → Result)
    (usePrimitive : (operation : Primitive X Y) → hom = .primitive operation → Result)
    (useComposite : ∀ {M}, (second : AtlasHom Primitive M Y) → (first : AtlasHom Primitive X M) →
      second.syntaxSize < hom.syntaxSize → first.syntaxSize < hom.syntaxSize →
      hom = .composite second first → Result) : Result := by
  cases hom with
  | identity => exact useIdentity ⟨rfl⟩ rfl
  | primitive operation => exact usePrimitive operation rfl
  | composite second first =>
      apply useComposite second first
      · simp only [syntaxSize]; omega
      · simp only [syntaxSize]; omega
      · rfl

/-- The equations of DataTransformation.LiquidInternal.presheafCompose.
In particular a primitive right operand always produces a composite node. -/
def presheafCompose {X Y Z : Object} (second : AtlasHom Primitive Y Z) :
    AtlasHom Primitive X Y → AtlasHom Primitive X Z
  | .identity => second
  | .composite middle first => .composite (presheafCompose second middle) first
  | .primitive first => .composite second (.primitive first)

-- ALIGN: ATLASHOM-IDENTITY-WITNESS.
theorem presheafCompose_identityWithEquality (second : AtlasHom Primitive Y Z)
    (equality : AtlasEquality X Y) :
    presheafCompose second (identityWithEquality equality) =
      cast (congrArg (fun source => AtlasHom Primitive source Z) equality.witness.symm) second := by
  cases equality with
  | mk witness => cases witness; rfl

-- ALIGN: ATLASHOM-RIGHT-IDENTITY. Recipe: unfold the identity case.
@[simp] theorem presheafRightIdentity (arrow : AtlasHom Primitive X Y) :
    presheafCompose arrow presheafIdentity = arrow := rfl

-- ALIGN: ATLASHOM-ASSOC. Recipe: induct on first. Identity and primitive
-- reduce definitionally; composite uses the induction hypothesis for middle.
theorem presheafAssociativity (third : AtlasHom Primitive Y Z)
    (second : AtlasHom Primitive X Y) (first : AtlasHom Primitive W X) :
    presheafCompose third (presheafCompose second first) =
      presheafCompose (presheafCompose third second) first := by
  induction first with
  | identity => rfl
  | primitive _ => rfl
  | composite middle first ih _ =>
      simp only [presheafCompose, ih]

/-- The separate Control.Category composition, which also simplifies a left
identity. It must not be substituted for presheafCompose in structural proofs. -/
def composeAtlasHoms {X Y Z : Object} : AtlasHom Primitive Y Z → AtlasHom Primitive X Y →
    AtlasHom Primitive X Z
  | .identity, first => first
  | second, .identity => second
  | second, .composite middle first => .composite (composeAtlasHoms second middle) first
  | second, .primitive first => .composite second (.primitive first)

-- ALIGN: ATLASHOM-IDENTITY-LEFT-SYNTAX.
-- ALIGN: ATLASHOM-CANONICAL-IDENTITY-LEFT.
@[simp] theorem composeAtlasHoms_left_identity (arrow : AtlasHom Primitive X Y) :
    composeAtlasHoms .identity arrow = arrow := by cases arrow <;> rfl

-- ALIGN: ATLASHOM-CANONICAL-IDENTITY-RIGHT.
@[simp] theorem composeAtlasHoms_right_identity (arrow : AtlasHom Primitive X Y) :
    composeAtlasHoms arrow .identity = arrow := by cases arrow <;> rfl

-- ALIGN: ATLASHOM-IDENTITY-NODE.
def identityNode : AtlasHom Primitive X Y → Bool
  | .identity => true
  | .primitive _ => false
  | .composite _ _ => false

theorem composeAtlasHoms_reassociate {I : Object} (second : AtlasHom Primitive Y Z)
    (step : AtlasHom Primitive I Y) (start : AtlasHom Primitive X I)
    (notIdentity : second.identityNode = false) :
    composeAtlasHoms second (.composite step start) = .composite (composeAtlasHoms second step) start := by
  cases second <;> simp_all [identityNode, composeAtlasHoms]

-- ALIGN: ATLASHOM-IDENTITY-RIGHT-SYNTAX.
theorem composeAtlasHoms_right_equality (equality : AtlasEquality X X)
    (second : AtlasHom Primitive X Y) :
    composeAtlasHoms second (identityWithEquality equality) = second := by
  cases equality with
  | mk same => cases same; exact composeAtlasHoms_right_identity second

/-- The exposed cases follow the actual identity-removing, reassociating
normalizer, and retain the strict descent used by the image proof. -/
-- ALIGN: ATLASHOM-COMPOSITION-ELIMINATION.
def withComposition {Result : Sort*} (first : AtlasHom Primitive X Y) (second : AtlasHom Primitive Y Z)
    (useFirst : (equality : AtlasEquality X Y) → first = identityWithEquality equality →
      second.identityNode = false → Result)
    (useSecond : (equality : AtlasEquality Y Z) → second = identityWithEquality equality → Result)
    (usePlain : composeAtlasHoms second first = .composite second first → Result)
    (useComposite : ∀ {I}, (step : AtlasHom Primitive I Y) → (start : AtlasHom Primitive X I) →
      step.syntaxSize < first.syntaxSize → start.syntaxSize < first.syntaxSize →
      first = .composite step start →
      composeAtlasHoms second first = .composite (composeAtlasHoms second step) start → Result) : Result := by
  cases second with
  | identity => exact useSecond ⟨rfl⟩ rfl
  | primitive operation =>
      cases first with
      | identity => exact useFirst ⟨rfl⟩ rfl rfl
      | primitive _ => exact usePlain rfl
      | composite step start =>
          apply useComposite step start
          · simp only [syntaxSize]; omega
          · simp only [syntaxSize]; omega
          · rfl
          · rfl
  | composite later earlier =>
      cases first with
      | identity => exact useFirst ⟨rfl⟩ rfl rfl
      | primitive _ => exact usePlain rfl
      | composite step start =>
          apply useComposite step start
          · simp only [syntaxSize]; omega
          · simp only [syntaxSize]; omega
          · rfl
          · rfl

-- ALIGN: ATLASHOM-IDENTITY-TARGET-WITNESS.
theorem targetEvidence_identity {Evidence : Object → Type*}
    (primitiveEvidence : ∀ {A B}, Primitive A B → Evidence B)
    (source : Evidence X) (equality : AtlasEquality X X) :
    targetEvidence @primitiveEvidence source (identityWithEquality equality) = source := by
  cases equality with
  | mk same => cases same; rfl

-- ALIGN: ATLASHOM-COMPOSITE-TARGET-WITNESS.
theorem targetEvidence_composite {Evidence : Object → Type*}
    (primitiveEvidence : ∀ {A B}, Primitive A B → Evidence B)
    (source : Evidence X) (step : AtlasHom Primitive Y Z) (start : AtlasHom Primitive X Y) :
    targetEvidence @primitiveEvidence source (.composite step start) =
      targetEvidence @primitiveEvidence (targetEvidence @primitiveEvidence source start) step := rfl

-- ALIGN: ATLASHOM-SYMBOLIC-ASSOCIATIVITY.
theorem composeAtlasHoms_assoc (third : AtlasHom Primitive Y Z)
    (second : AtlasHom Primitive X Y) (first : AtlasHom Primitive W X) :
    composeAtlasHoms third (composeAtlasHoms second first) =
      composeAtlasHoms (composeAtlasHoms third second) first := by
  induction first with
  | identity => simp
  | primitive operation => cases second <;> cases third <;> rfl
  | composite middle first ihMiddle _ =>
      cases second <;> cases third <;> simp_all [composeAtlasHoms]

/-- Include a syntax layer using the same composition normalizer as the
executable wrappers at every composite node. -/
def expandNormalized {Underlying : Object → Object → Type*}
    (operation : ∀ {X Y}, Primitive X Y → AtlasHom Underlying X Y)
    {X Y} : AtlasHom Primitive X Y → AtlasHom Underlying X Y
  | .primitive value => operation value
  | .identity => .identity
  | .composite second first =>
      composeAtlasHoms (expandNormalized @operation second) (expandNormalized @operation first)

theorem expandNormalized_compose {Underlying : Object → Object → Type*}
    (operation : ∀ {X Y}, Primitive X Y → AtlasHom Underlying X Y)
    {X M Y} (first : AtlasHom Primitive X M) : ∀ second : AtlasHom Primitive M Y,
    (composeAtlasHoms second first).expandNormalized @operation =
      composeAtlasHoms (second.expandNormalized @operation) (first.expandNormalized @operation) := by
  induction first with
  | identity => intro second; cases second <;> simp [composeAtlasHoms, expandNormalized]
  | primitive value => intro second; cases second <;> simp [composeAtlasHoms, expandNormalized]
  | composite middle first ihMiddle _ =>
      intro second
      cases second <;> simp_all [composeAtlasHoms, expandNormalized, composeAtlasHoms_assoc]

end AtlasHom

end Datra.Executable
