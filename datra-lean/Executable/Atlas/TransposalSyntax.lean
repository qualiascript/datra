import Executable.Atlas.TransposalObjects

namespace Datra.Executable.Atlas.NativeTransposal

open CategoryTheory

/-- Each native primitive stores one symbolic Hom and one action. Agreement
is required on every normalized trace-valid input, including raw inputs
whose payload has no owning certificate. -/
structure Primitive (X Y : Atlas) where
  arrow : RawObject.Arrow X Y
  action : TransposalAction X Y
  agrees : ∀ x, TransposalElementData.valid X x → action.map x = (RawObject.objects arrow).map x

abbrev Syntax := AtlasHom Primitive

variable {X M Y : Atlas}

def actions (tree : Syntax X Y) : OwnedTransposalSyntax.Syntax X Y :=
  tree.expandPrimitives (fun p => .primitive p.action)

def included (tree : Syntax X Y) : RawObject.Arrow X Y :=
  tree.expandNormalized (fun p => p.arrow)

def primitiveOperation : RawObject.Arrow X Y → Option (RawObject.Operation X Y)
  | .primitive op => some op
  | .identity => none
  | .composite _ _ => none

/-- An action supplied by the materialized primitive agrees even off domain.
The operation comparison includes the retained raw extension. -/
theorem action_map (p : RawObject.Primitive X Y) (arrow : RawObject.Arrow X Y)
    (stored : primitiveOperation arrow = some (.primitive p)) (x : TransposalElementData X) :
    mapTransposalMorphismElement p.object x = (RawObject.objects arrow).map x := by
  cases arrow with
  | identity | composite => contradiction
  | primitive op =>
      have same : op = .primitive p := Option.some.inj stored
      subst op
      exact TransposalElementData.source_injective _ _
        (RawObject.map_source (.primitive (.primitive p)) x).1.symm

section Construction

variable (p : RawObject.Primitive X Y)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (backwardValid : ∀ y x, TransposalElementData.valid Y y →
      backward y = some x → TransposalElementData.valid X x)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ x, (owningForward x).raw = mapTransposalMorphismElement p.object x.raw)
    (backwardRetains : ∀ y, (owningBackward y).map OwnedTransposalElement.raw = backward y.raw)
    (leftInverse : ∀ x : OwnedTransposalElement X,
      backward (mapTransposalMorphismElement p.object x.raw) = some x.raw)

def fromAction : Primitive X Y where
  arrow := .primitive (.primitive p)
  action := TransposalAction.fromMorphism p.object p.trace backward backwardValid
    owningForward owningBackward forwardRetains backwardRetains leftInverse
  agrees x _ := action_map p _ rfl x

-- ALIGN: ATLAS-TRANSPOSAL-ACTION-CONSTRUCTION.
theorem fromAction_retains :
    let value := fromAction p backward backwardValid owningForward owningBackward
      forwardRetains backwardRetains leftInverse
    primitiveOperation value.arrow = some (.primitive p) ∧
      (RawObject.hom value.arrow).primitiveMorphism = some (.primitive p.operation) ∧
      value.action.map = mapTransposalMorphismElement p.object ∧
      value.action.preimage = backward ∧
      value.action.mapOwned = owningForward ∧ value.action.preimageOwned = owningBackward :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Construction

/-- The general constructor uses the exact function already stored by the
Hom package. The owner-indexed agreement is supplied by objects_agree. -/
def fromHom (arrow : RawObject.Arrow X Y)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (backwardValid : ∀ y x, TransposalElementData.valid Y y →
      backward y = some x → TransposalElementData.valid X x)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ x, (owningForward x).raw = (RawObject.objects arrow).map x.raw)
    (backwardRetains : ∀ y, (owningBackward y).map OwnedTransposalElement.raw = backward y.raw)
    (leftInverse : ∀ x : OwnedTransposalElement X,
      backward ((RawObject.objects arrow).map x.raw) = some x.raw) : Primitive X Y where
  arrow := arrow
  action := transposalAction (RawObject.objects arrow).map backward (RawObject.objects arrow).map_valid
    backwardValid owningForward owningBackward forwardRetains backwardRetains leftInverse
  agrees _ _ := rfl

-- ALIGN: ATLAS-TRANSPOSAL-INCLUDED-HOM.
theorem included_hom (tree : Syntax X Y) :
    RawObject.hom (included tree) =
      TransposalPath.includeHom (fun p => RawObject.hom p.arrow) tree := by
  induction tree with
  | identity => rfl
  | primitive => rfl
  | composite second first ih₂ ih₁ =>
      change RawObject.hom (AtlasHom.composeAtlasHoms (included second) (included first)) = _
      rw [RawObject.hom_compose, ih₂, ih₁]
      rfl

theorem primitive_owners (p : Primitive X Y) :
    Hom.Owners (RawObject.hom p.arrow) (atlasOwner X) (atlasOwner Y) := by
  have h := Hom.symbolicOwners (RawObject.hom p.arrow) (atlasWitness X) (Hom.indexed_owned _)
  rw [← Hom.targetWitness_owner, Hom.targetWitness_eq _ _ rfl] at h
  exact h

/-- Generic owner propagation applies to this particular syntax, with the
included Hom obtained by erasing the same stored primitive operations. -/
-- ALIGN: ATLAS-TRANSPOSAL-INCLUDED-HOM-OWNERS.
theorem included_owned (tree : Syntax X Y) (witness : AtlasWitness)
    (compatible : TransposalPath.OwnersCompatible (Primitive := Primitive)
      (fun {X _} _ => atlasOwner X) (fun {_ Y} _ => atlasOwner Y) tree)
    (source : TransposalPath.sourceOwner (Primitive := Primitive) (fun {X _} _ => atlasOwner X) tree = none ∨
      TransposalPath.sourceOwner (Primitive := Primitive) (fun {X _} _ => atlasOwner X) tree =
        some (atlasWitnessOwner witness)) :
    Hom.SymbolicOwned witness (RawObject.hom (included tree)) ∧
      Hom.targetOwner witness (RawObject.hom (included tree)) =
        atlasWitnessOwner (tree.targetEvidence (fun {_ Y} _ => atlasWitness Y) witness) := by
  rw [included_hom]
  exact TransposalPath.includeHom_owned (Primitive := Primitive)
    (fun p => RawObject.hom p.arrow) (fun {_ Y} _ => atlasWitness Y)
    (fun {X _} _ => atlasOwner X) (fun p => primitive_owners p) tree witness compatible source

-- ALIGN: ATLAS-TRANSPOSAL-PRIMITIVE-AGREEMENT.
theorem primitive_retains (p : Primitive X Y) :
    let tree : Syntax X Y := .primitive p
    TransposalPath.OwnersCompatible (Primitive := Primitive)
        (fun {X _} _ => atlasOwner X) (fun {_ Y} _ => atlasOwner Y) tree ∧
      included tree = p.arrow ∧
      Hom.Owners (RawObject.hom (included tree)) (atlasOwner X) (atlasOwner Y) ∧
      OwnedTransposalSyntax.sourceOwner (actions tree) = some (atlasOwner X) ∧
      OwnedTransposalSyntax.targetOwner (actions tree) = some (atlasOwner Y) ∧
      TransposalPath.sourceValid (Primitive := TransposalAction)
        (fun {X _} _ x => TransposalElementData.valid X x) (actions tree) =
          TransposalElementData.valid X ∧
      OwnedTransposalSyntax.pathValid (actions tree) = TransposalElementData.valid X ∧
      OwnedTransposalSyntax.mapObject (actions tree) = p.action.map ∧
      OwnedTransposalSyntax.preimage (actions tree) = p.action.preimage ∧
      OwnedTransposalSyntax.mapOwned (actions tree) = p.action.mapOwned ∧
      OwnedTransposalSyntax.preimageOwned (actions tree) = p.action.preimageOwned ∧
      ∀ x, TransposalElementData.valid X x →
        OwnedTransposalSyntax.mapObject (actions tree) x = (RawObject.objects (included tree)).map x :=
  ⟨trivial, rfl, primitive_owners p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, p.agrees⟩

-- ALIGN: ATLAS-TRANSPOSAL-ACTION-HOM-OBJECT.
theorem action_hom_object (tree : Syntax X Y) (p : RawObject.Primitive X Y)
    (forward : OwnedTransposalSyntax.mapObject (actions tree) = mapTransposalMorphismElement p.object)
    (stored : primitiveOperation (included tree) = some (.primitive p)) (x : TransposalElementData X) :
    OwnedTransposalSyntax.mapObject (actions tree) x = (RawObject.objects (included tree)).map x ∧
      (OwnedTransposalSyntax.mapObject (actions tree) x).source =
        ((RawObject.objects (included tree)).map x).source := by
  have agreement := (congrFun forward x).trans (action_map p _ stored x)
  exact ⟨agreement, congrArg TransposalElementData.source agreement⟩

-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY-HOM-OBJECT.
theorem identity_map (x : TransposalElementData X) (valid : TransposalElementData.valid X x) :
    x = (RawObject.objects (.identity : RawObject.Arrow X X)).map x :=
  TransposalElementData.source_injective _ _ (RawObject.identity .identity rfl x valid).symm

/-- Map validity supplies exactly the premise needed for the next stage.
The included Hom can simplify identities and reassociate its syntax. -/
theorem map_agrees (tree : Syntax X Y) (x : TransposalElementData X)
    (valid : TransposalElementData.valid X x) :
    OwnedTransposalSyntax.mapObject (actions tree) x = (RawObject.objects (included tree)).map x := by
  induction tree with
  | primitive p => exact p.agrees x valid
  | identity => exact identity_map x valid
  | composite second first ih₂ ih₁ =>
      change OwnedTransposalSyntax.mapObject (actions second)
        (OwnedTransposalSyntax.mapObject (actions first) x) =
        (RawObject.objects (AtlasHom.composeAtlasHoms (included second) (included first))).map x
      rw [ih₂ _ (OwnedTransposalSyntax.map_valid (actions first) x valid), ih₁ x valid, RawObject.compose]

theorem owning_agrees (tree : Syntax X Y) (x : X.TransposalElement) :
    OwnedTransposalSyntax.mapObject (actions tree) (TransposalElementData.ofElement x) =
      TransposalElementData.ofElement (TransposalElement.mapHom (RawObject.hom (included tree)) x) :=
  (map_agrees tree _ (TransposalElementData.ofElement_valid x)).trans (RawObject.owning _ x)

/-- Recover the package actually materialized from the consumer's witness.
The source equality is necessary for the all-identity case. -/
-- ALIGN: ATLAS-TRANSPOSAL-NATIVE-HOM-OBJECT.
theorem witnessed_map (tree : Syntax X Y) (witness : AtlasWitness)
    (owns : atlasWitnessOwner witness = atlasOwner X)
    (x : TransposalElementData X) (valid : TransposalElementData.valid X x) :
    ∃ compatible : Hom.ownersCompatible witness (RawObject.hom (included tree)),
      HEq (RawObject.homTransposalObjects (included tree) witness compatible)
          (RawObject.objects (included tree)) ∧
      OwnedTransposalSyntax.mapObject (actions tree) x =
        (RawObject.objects (included tree)).map x := by
  have eq := AtlasWitness.owner_injective witness (atlasWitness X) owns
  subst witness
  have h := (Hom.symbolicOwned_compatible _ _).mp (Hom.indexed_owned (RawObject.hom (included tree)))
  exact ⟨h.1, RawObject.objects_agree _ _ h.1 h.2, map_agrees tree x valid⟩

/-- Interpret the actual owning insertion, including its supplied partial
inverse. In particular the semantic injectivity proof needs no new decoder. -/
def toTransposal (tree : Syntax X Y) : Transposal X Y where
  hom := RawObject.hom (included tree)
  objectInsertion := (OwnedTransposalSyntax.owningInsertion (actions tree)).reindex
    (OwnedTransposalElement.elementEquiv X) (OwnedTransposalElement.elementEquiv Y)
  object_eq x := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg TransposalElementData.source
      ((OwnedTransposalSyntax.mapOwned_raw (actions tree) (OwnedTransposalElement.ofElement x)).trans
        (owning_agrees tree x))

theorem preimage_retains (tree : Syntax X Y) (y : Y.TransposalElement) :
    ((toTransposal tree).preimage y).map TransposalElementData.ofElement =
      OwnedTransposalSyntax.preimage (actions tree) (TransposalElementData.ofElement y) := by
  change ((OwnedTransposalSyntax.preimageOwned (actions tree) (OwnedTransposalElement.ofElement y)).map
    OwnedTransposalElement.toElement).map TransposalElementData.ofElement = _
  rw [Option.map_map]
  exact OwnedTransposalSyntax.preimageOwned_raw (actions tree) (OwnedTransposalElement.ofElement y)

-- ALIGN: ATLAS-TRANSPOSAL-IDENTITY.
theorem identity_interpretation (X : Atlas) :
    (toTransposal (.identity : Syntax X X)).objectInsertion = (Transposal.identity X).objectInsertion ∧
      (toTransposal (.identity : Syntax X X)).toSemantics =
        𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrap) :=
  ⟨DomanialInsertion.reindex_identity (OwnedTransposalElement.elementEquiv X),
    Transposal.toSemantics_identity X⟩

theorem composition_interpretation (second : Syntax M Y) (first : Syntax X M) :
    (toTransposal (.composite second first)).objectInsertion =
        (Transposal.comp (toTransposal second) (toTransposal first)).objectInsertion ∧
      (toTransposal (.composite second first)).toSemantics =
        (toTransposal first).toSemantics ≫ (toTransposal second).toSemantics := by
  refine ⟨DomanialInsertion.reindex_comp (OwnedTransposalSyntax.owningInsertion (actions first))
    (OwnedTransposalSyntax.owningInsertion (actions second)) (OwnedTransposalElement.elementEquiv X)
    (OwnedTransposalElement.elementEquiv M) (OwnedTransposalElement.elementEquiv Y), ?_⟩
  apply Subtype.ext
  change (RawObject.hom (AtlasHom.composeAtlasHoms (included second) (included first))).finiteSemantics = _
  rw [RawObject.hom_compose]
  exact Hom.finiteSemantics_compose _ _

/-- Erased middle indices can be joined only by transporting the whole
second tree, including its supplied inverse, along the owner equality. -/
-- ALIGN: ATLAS-TRANSPOSAL-COMPOSITION.
theorem composition_along_owner {N : Atlas} (second : Syntax N Y) (first : Syntax X M)
    (owners : atlasOwner M = atlasOwner N) :
    let same : N = M := (congrArg AtlasOwner.value owners).symm
    let next : Syntax M Y := same ▸ second
    let tree : Syntax X Y := .composite next first
    (∀ y, OwnedTransposalSyntax.preimage (actions tree) y =
      (OwnedTransposalSyntax.preimage (actions next) y).bind
        (OwnedTransposalSyntax.preimage (actions first))) ∧
      (toTransposal tree).objectInsertion =
        (Transposal.comp (toTransposal next) (toTransposal first)).objectInsertion ∧
      (toTransposal tree).toSemantics =
        (toTransposal first).toSemantics ≫ (toTransposal next).toSemantics := by
  have same : M = N := congrArg AtlasOwner.value owners
  cases same
  exact ⟨fun _ => rfl, composition_interpretation second first⟩

end Datra.Executable.Atlas.NativeTransposal
