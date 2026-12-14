import Executable.Atlas.Transposal

namespace Datra.Executable.TransposalPath

/-- Raw ordering certificates compose on the domain accepted by every stage. -/
-- ALIGN: ATLAS-ORDERED-PATH-PRESERVATION.
theorem preservesRelation {Object : Type*} {Primitive : Object → Object → Type*}
    {Raw : Object → Type*}
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (relation : ∀ {X}, Raw X → Raw X → Prop)
    (primitiveLaw : ∀ {X Y} (operation : Primitive X Y) (left right : Raw X),
      domain operation left → domain operation right → relation left right →
      relation (forward operation left) (forward operation right))
    {X Y} (arrow : AtlasHom Primitive X Y) (left right : Raw X)
    (leftValid : pathValid @domain @forward arrow left)
    (rightValid : pathValid @domain @forward arrow right)
    (related : relation left right) :
    relation (mapObject @forward arrow left) (mapObject @forward arrow right) := by
  induction arrow with
  | primitive operation => exact primitiveLaw operation left right leftValid rightValid related
  | identity => exact related
  | composite second first ih₂ ih₁ =>
      exact ih₂ _ _ leftValid.2 rightValid.2 (ih₁ left right leftValid.1 rightValid.1 related)

/-- The checked owning-domain implication supplies both path premises of an
order certificate for the same underlying native arrow. -/
-- ALIGN: ATLAS-ORDERED-OWNED-PRESERVATION.
theorem relation_of_owned_domain {Object : Type*} {Primitive : Object → Object → Type*}
    {Raw : Object → Type*}
    (domain : ∀ {X Y}, Primitive X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Primitive X Y → Raw X → Raw Y)
    (relation : ∀ {X}, Raw X → Raw X → Prop)
    {X Y} (arrow : AtlasHom Primitive X Y) (owned : Raw X → Prop)
    (ownerPath : ∀ source, owned source → pathValid @domain @forward arrow source)
    (orderLaw : ∀ left right, pathValid @domain @forward arrow left →
      pathValid @domain @forward arrow right → relation left right →
      relation (mapObject @forward arrow left) (mapObject @forward arrow right))
    (left right : Raw X) (leftValid : owned left) (rightValid : owned right)
    (related : relation left right) :
    relation (mapObject @forward arrow left) (mapObject @forward arrow right) :=
  orderLaw left right (ownerPath left leftValid) (ownerPath right rightValid) related

/-- Normalizing the outer composition preserves the owner certificate of
its expanded native syntax, even when a primitive expands to an identity tree. -/
-- ALIGN: ATLAS-ORDERED-NORMALIZED-OWNERS.
theorem normalized_expansion_owners {Object : Type*}
    {Outer Native : Object → Object → Type*} {Owner : Type*}
    (operation : ∀ {X Y}, Outer X Y → AtlasHom Native X Y)
    (sourceOf targetOf : ∀ {X Y}, Native X Y → Owner)
    {X M Y} (first : AtlasHom Outer X M) : ∀ second : AtlasHom Outer M Y,
    SameOwners @sourceOf @targetOf
      ((AtlasHom.composeAtlasHoms second first).expandPrimitives @operation)
      (.composite (second.expandPrimitives @operation) (first.expandPrimitives @operation)) := by
  have ownerEta (owner : Option Owner) :
      (match owner with | none => none | some value => some value) = owner := by
    cases owner <;> rfl
  induction first with
  | identity =>
      intro second
      cases second <;> simp [AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives,
        SameOwners, sourceOwner, targetOwner, OwnersCompatible]
      all_goals exact (ownerEta _).symm
  | primitive value =>
      intro second
      cases second <;> simp [AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives,
        SameOwners, sourceOwner, targetOwner, OwnersCompatible]
      all_goals exact (ownerEta _).symm
  | composite middle first ihMiddle _ =>
      intro second
      cases second with
      | identity =>
          simp [AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives,
            SameOwners, sourceOwner, targetOwner, OwnersCompatible]
          exact (ownerEta _).symm
      | primitive value =>
          have congruent := sameOwners_comp_left @sourceOf @targetOf (first.expandPrimitives @operation)
            _ _ (ihMiddle (.primitive value))
          have assoc := owners_associativity @sourceOf @targetOf (operation value)
            (middle.expandPrimitives @operation) (first.expandPrimitives @operation)
          exact congruent.trans ⟨assoc.1.symm, assoc.2.1.symm, assoc.2.2.symm⟩
      | composite second last =>
          have congruent := sameOwners_comp_left @sourceOf @targetOf (first.expandPrimitives @operation)
            _ _ (ihMiddle (.composite second last))
          have assoc := owners_associativity @sourceOf @targetOf
            ((AtlasHom.composite second last).expandPrimitives @operation)
            (middle.expandPrimitives @operation) (first.expandPrimitives @operation)
          exact congruent.trans ⟨assoc.1.symm, assoc.2.1.symm, assoc.2.2.symm⟩

/-- Normalizing ordered composition preserves every raw native callback,
including failed inverse lookups and rejected execution paths. -/
-- ALIGN: ATLAS-ORDERED-NORMALIZED-ACTION.
theorem normalized_expansion_actions {Object : Type*}
    {Outer Native : Object → Object → Type*} {Raw : Object → Type*}
    (operation : ∀ {X Y}, Outer X Y → AtlasHom Native X Y)
    (domain : ∀ {X Y}, Native X Y → Raw X → Prop)
    (forward : ∀ {X Y}, Native X Y → Raw X → Raw Y)
    (backward : ∀ {X Y}, Native X Y → Raw Y → Option (Raw X))
    {X M Y} (first : AtlasHom Outer X M) : ∀ second : AtlasHom Outer M Y,
    mapObject @forward ((AtlasHom.composeAtlasHoms second first).expandPrimitives @operation) =
      (fun source => mapObject @forward (second.expandPrimitives @operation)
        (mapObject @forward (first.expandPrimitives @operation) source)) ∧
    preimage @backward ((AtlasHom.composeAtlasHoms second first).expandPrimitives @operation) =
      (fun target => (preimage @backward (second.expandPrimitives @operation) target).bind
        (preimage @backward (first.expandPrimitives @operation))) ∧
    pathValid @domain @forward ((AtlasHom.composeAtlasHoms second first).expandPrimitives @operation) =
      (fun source => pathValid @domain @forward (first.expandPrimitives @operation) source ∧
        pathValid @domain @forward (second.expandPrimitives @operation)
          (mapObject @forward (first.expandPrimitives @operation) source)) := by
  induction first with
  | identity =>
      intro second
      cases second <;> simp [AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives,
        mapObject, preimage, pathValid]
  | primitive value =>
      intro second
      cases second <;> simp [AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives,
        mapObject, preimage, pathValid]
  | composite middle first ihMiddle _ =>
      intro second
      cases second <;> simp_all [AtlasHom.composeAtlasHoms, AtlasHom.expandPrimitives,
        mapObject, preimage, pathValid, Option.bind_assoc, and_assoc]

end Datra.Executable.TransposalPath

namespace Datra.Executable.Atlas
open CategoryTheory

/-- The three runtime constructors retain the primitive order witness and
derive the witnesses of identities and composites structurally. -/
inductive OrderedTransposal : Atlas → Atlas → Type 2
  | primitive {X Y} (transposal : Transposal X Y)
      (preserves : ∀ x y, TransposalElement.lt x y = true →
        TransposalElement.lt (transposal.mapObject x) (transposal.mapObject y) = true) :
      OrderedTransposal X Y
  | identity {X} : OrderedTransposal X X
  | composite {X Y Z} : OrderedTransposal Y Z → OrderedTransposal X Y → OrderedTransposal X Z

namespace OrderedTransposal

def underlying {X Y : Atlas} : OrderedTransposal X Y → Transposal X Y
  | .primitive transposal _ => transposal
  | .identity => Transposal.identity _
  | .composite second first => Transposal.comp second.underlying first.underlying

def mapObject {X Y : Atlas} (f : OrderedTransposal X Y) : X.TransposalElement → Y.TransposalElement :=
  f.underlying.mapObject

-- ALIGN: ATLAS-ORDERED-PRESERVATION.
theorem preservesOrder {X Y : Atlas} (f : OrderedTransposal X Y) (x y : X.TransposalElement)
    (h : TransposalElement.lt x y = true) : TransposalElement.lt (f.mapObject x) (f.mapObject y) = true := by
  induction f with
  | primitive f preserves => exact preserves x y h
  | identity => exact h
  | composite second first ih₂ ih₁ => exact ih₂ _ _ (ih₁ x y h)

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-ORDER.
theorem indexedOrder {X Y : Atlas} (f : OrderedTransposal X Y) (left right : X.TransposalElement)
    (ordered : TransposalElement.lt left right = true) :
    TransposalElement.lt (Transposal.indexedObject f.underlying left)
      (Transposal.indexedObject f.underlying right) = true :=
  f.preservesOrder left right ordered

def comp {X Y Z : Atlas} : OrderedTransposal Y Z → OrderedTransposal X Y → OrderedTransposal X Z
  | .identity, first => first
  | second, .identity => second
  | second, .composite middle first => .composite (comp second middle) first
  | second, first => .composite second first

/-- Ordered normalization preserves the exact included symbolic arrow, including
identity removal and reassociation, before interpreting its dependent data. -/
-- ALIGN: ATLAS-ORDERED-NORMALIZED-HOM.
theorem comp_hom {X Y Z : Atlas} (second : OrderedTransposal Y Z) (first : OrderedTransposal X Y) :
    (comp second first).underlying.hom =
      AtlasHom.composeAtlasHoms second.underlying.hom first.underlying.hom := by
  induction first with
  | identity => cases second <;> simp [comp, underlying, Transposal.identity]
  | primitive _ _ => cases second <;> simp [comp, underlying, Transposal.identity, Transposal.comp]
  | composite middle first ih _ =>
      cases second <;>
        simp_all [comp, underlying, Transposal.identity, Transposal.comp, AtlasHom.composeAtlasHoms_assoc]

-- ALIGN: ATLAS-ORDERED-INTERPRETATION.
theorem semantic_order {X Y : Atlas} (f : OrderedTransposal X Y) :
    Datra.Semantics.IsOrderedTransposal f.underlying.hom.finiteSemantics := by
  refine ⟨f.underlying.semantic_injective, ?_⟩
  intro x y h
  have hh := (TransposalElement.lt_fromSemantics X x y).mpr h
  have hm := f.preservesOrder _ _ hh
  have hs := (TransposalElement.lt_interpretation _ _).mp hm
  simpa only [mapObject, Transposal.mapObject_interpretation,
    TransposalElement.toSemantics_fromSemantics] using hs

noncomputable def toSemantics {X Y : Atlas} (f : OrderedTransposal X Y) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.OrdAtlTrap) ⟶
      (WideSubcategory.mk Y.toSemantics : Datra.Semantics.OrdAtlTrap) :=
  ⟨f.underlying.hom.finiteSemantics, f.semantic_order⟩

-- ALIGN: ATLAS-ORDERED-IDENTITY.
@[simp] theorem toSemantics_identity (X : Atlas) :
    (identity : OrderedTransposal X X).toSemantics =
      𝟙 (WideSubcategory.mk X.toSemantics : Datra.Semantics.OrdAtlTrap) := by
  apply Subtype.ext
  exact Hom.finiteSemantics_identity X

@[simp] theorem toSemantics_composite {X Y Z : Atlas}
    (second : OrderedTransposal Y Z) (first : OrderedTransposal X Y) :
    (composite second first).toSemantics = first.toSemantics ≫ second.toSemantics := by
  apply Subtype.ext
  exact Hom.finiteSemantics_compose second.underlying.hom first.underlying.hom

-- ALIGN: ATLAS-ORDERED-COMPOSITION.
theorem toSemantics_comp {X Y Z : Atlas} (second : OrderedTransposal Y Z) (first : OrderedTransposal X Y) :
    (comp second first).toSemantics = first.toSemantics ≫ second.toSemantics := by
  induction first with
  | identity => cases second <;> simp [comp]
  | primitive _ _ => cases second <;> simp [comp]
  | composite middle first ih _ => cases second <;> simp_all [comp, Category.assoc]

/-- The data image uses the included Hom and retains its actual owning
allocations through the accepted insertion. -/
-- ALIGN: ATLAS-ORDERED-DATA-IMAGE.
def acceptedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : OrderedTransposal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Morphism.AcceptedImage X Y source := f.underlying.acceptedImage source

-- ALIGN: ATLAS-ORDERED-DATA-IMAGE-EXACT.
theorem acceptedImage_underlying {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : OrderedTransposal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    f.acceptedImage source = f.underlying.acceptedImage source := rfl

-- ALIGN: ATLAS-ORDERED-PRIMITIVE-DATA-IMAGE.
theorem acceptedImage_primitive {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : OrderedTransposal X.toAtlas Y.toAtlas)
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (primitive : f.underlying.hom.materialize = .primitive action) (source : X.toAtlas.Element) :
    f.acceptedImage source = Morphism.actionAcceptedImage action source := by
  change f.underlying.hom.materialize.acceptedImage source = _
  rw [primitive]
  exact Morphism.primitive_acceptedImage action source

/-- Recover the complete owning component from the primitive retained by the
actual ordered arrow. The allocations and source occurrence remain indexed. -/
-- ALIGN: ATLAS-ORDERED-PRIMITIVE-COMPONENT.
def componentPacket {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (f : OrderedTransposal X.toAtlas Y.toAtlas)
    (_primitive : f.underlying.hom.materialize = .primitive action) (source : X.toAtlas.Element) :
    Morphism.AcceptedImage X Y source := Morphism.acceptedImage (.primitive action) source

theorem componentPacket_image {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (f : OrderedTransposal X.toAtlas Y.toAtlas)
    (primitive : f.underlying.hom.materialize = .primitive action) (source : X.toAtlas.Element) :
    componentPacket action f primitive source = f.acceptedImage source :=
  (Morphism.primitive_acceptedImage action source).trans
    (acceptedImage_primitive f action primitive source).symm

theorem componentPacket_insertion {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (f : OrderedTransposal X.toAtlas Y.toAtlas)
    (primitive : f.underlying.hom.materialize = .primitive action) (source : X.toAtlas.Element) :
    (componentPacket action f primitive source).insertion =
      (action.component source.normalize).reindex (X.acceptedCarrierEquiv source)
        (Y.acceptedCarrierEquiv (Morphism.mapObject (.primitive action) source)) := rfl

/-- The packet preserves failures and every successful component lookup,
including successes outside the forward image. -/
theorem componentPacket_preimage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (f : OrderedTransposal X.toAtlas Y.toAtlas)
    (primitive : f.underlying.hom.materialize = .primitive action) (source : X.toAtlas.Element)
    (datum : Y.AcceptedDatum (Morphism.mapObject (.primitive action) source).val) :
    ((componentPacket action f primitive source).insertion.preimage datum).map Subtype.val =
      ((action.component source.normalize).preimage
        ((Y.acceptedCarrierEquiv (Morphism.mapObject (.primitive action) source)).symm datum)).map
          Subtype.val :=
  Morphism.acceptImage_preimage (Morphism.image (.primitive action) source) datum

theorem acceptedImage_action {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : OrderedTransposal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Morphism.acceptedImage (.primitive f.underlying.hom.materialize.action.normalized) source =
      f.acceptedImage source := f.underlying.hom.materialize.accepted_normalized_action_image source

end OrderedTransposal

namespace TransposalAction

def PreservesOrder {X Y : Atlas} (action : TransposalAction X Y) : Prop :=
  ∀ left right, TransposalElementData.valid X left → TransposalElementData.valid X right →
    PageElement.elementLT left.source right.source = true →
    PageElement.elementLT (action.map left).source (action.map right).source = true

-- ALIGN: ATLAS-ORDERED-INDEXED-HOM-CALLBACK.
theorem indexedHomOrder {X Y : Atlas} (hom : Hom X Y) (action : TransposalAction X Y)
    (preserves : action.PreservesOrder) : (indexedConstruction hom action).2.PreservesOrder :=
  preserves

-- ALIGN: ATLAS-ORDERED-INDEXED-CONSTRUCTION.
def indexedOrderedConstruction {X Y : Atlas} (hom : Hom X Y) (action : TransposalAction X Y)
    (preserves : action.PreservesOrder) : Hom X Y × {stored : TransposalAction X Y // stored.PreservesOrder} :=
  (hom, ⟨(indexedConstruction hom action).2, indexedHomOrder hom action preserves⟩)

theorem indexedOrderedConstruction_retains {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (preserves : action.PreservesOrder) :
    (indexedOrderedConstruction hom action preserves).1 = hom ∧
      (indexedOrderedConstruction hom action preserves).2.val.map = action.map ∧
      (indexedOrderedConstruction hom action preserves).2.val.preimage = action.preimage :=
  indexedConstruction_retains hom action

theorem indexedOrderedConstruction_eq {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (preserves : action.PreservesOrder) :
    indexedOrderedConstruction hom action preserves = (hom, ⟨action, preserves⟩) := by
  unfold indexedOrderedConstruction
  simp only [indexedConstruction_eq]

/-- Retain the chosen insertion while adding the checked strict-order law. -/
def toOrderedTransposal {X Y : Atlas} (action : TransposalAction X Y) (hom : Hom X Y)
    (agrees : action.Agrees hom) (preserves : action.PreservesOrder) : OrderedTransposal X Y :=
  .primitive (action.toTransposal hom agrees) (by
    intro left right ordered
    have rawOrder := preserves (TransposalElementData.ofElement left)
      (TransposalElementData.ofElement right) (TransposalElementData.ofElement_valid left)
      (TransposalElementData.ofElement_valid right) ordered
    rw [agrees left, agrees right] at rawOrder
    change TransposalElement.lt
      ((action.toTransposal hom agrees).objectInsertion.map left)
      ((action.toTransposal hom agrees).objectInsertion.map right) = true
    rw [(action.toTransposal hom agrees).object_eq, (action.toTransposal hom agrees).object_eq]
    exact rawOrder)

theorem toOrderedTransposal_preimage_raw {X Y : Atlas} (action : TransposalAction X Y)
    (hom : Hom X Y) (agrees : action.Agrees hom) (preserves : action.PreservesOrder)
    (target : Y.TransposalElement) :
    ((action.toOrderedTransposal hom agrees preserves).underlying.preimage target).map
        TransposalElementData.ofElement = action.preimage (TransposalElementData.ofElement target) :=
  action.toTransposal_preimage_raw hom agrees target

/-- Adding the order certificate preserves the whole interpreted native arrow;
the order-only semantic predicate would forget its chosen inverse. -/
theorem indexedOrderedConstruction_toOrderedTransposal {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (agrees : action.Agrees hom)
    (preserves : action.PreservesOrder) :
    let built := indexedOrderedConstruction hom action preserves
    built.2.val.toOrderedTransposal built.1
        (indexedConstruction_agrees hom action agrees) built.2.property =
      action.toOrderedTransposal hom agrees preserves := by
  simp only [indexedOrderedConstruction_eq]

theorem semantic_order {X Y : Atlas} (action : TransposalAction X Y) (hom : Hom X Y)
    (agrees : action.Agrees hom) (preserves : action.PreservesOrder) :
    Datra.Semantics.IsOrderedTransposal hom.finiteSemantics :=
  (action.toOrderedTransposal hom agrees preserves).semantic_order

theorem indexedOrderedConstruction_interpretation {X Y : Atlas} (hom : Hom X Y)
    (action : TransposalAction X Y) (agrees : action.Agrees hom) (preserves : action.PreservesOrder) :
    Datra.Semantics.IsOrderedTransposal (indexedOrderedConstruction hom action preserves).1.finiteSemantics :=
  (indexedConstruction hom action).2.semantic_order hom
    (indexedConstruction_agrees hom action agrees) (indexedHomOrder hom action preserves)

end TransposalAction
end Datra.Executable.Atlas

namespace Datra.Executable.TransposalPath

open Atlas

/-- Expanded ordered syntax inherits native execution agreement. -/
-- ALIGN: ATLAS-ORDERED-INCLUDED-HOM-OBJECT.
theorem expanded_includeHom_objects {Outer Native : Atlas → Atlas → Type*}
    (operation : ∀ {X Y}, Outer X Y → AtlasHom Native X Y)
    (primitiveHom : ∀ {X Y}, Native X Y → Atlas.Hom X Y)
    (forward : ∀ {X Y}, Native X Y → TransposalElementData X → TransposalElementData Y)
    (primitiveAgrees : ∀ {X Y} (primitive : Native X Y) (source : X.TransposalElement),
      forward primitive (TransposalElementData.ofElement source) =
        TransposalElementData.ofElement (TransposalElement.mapHom (primitiveHom primitive) source))
    {X Y} (arrow : AtlasHom Outer X Y) (source : X.TransposalElement) :
    mapObject @forward (arrow.expandPrimitives @operation) (TransposalElementData.ofElement source) =
      TransposalElementData.ofElement (TransposalElement.mapHom
        (includeHom @primitiveHom (arrow.expandPrimitives @operation)) source) :=
  includeHom_objects @primitiveHom @forward @primitiveAgrees (arrow.expandPrimitives @operation) source

/-- Ordered inclusion consumes the retained owner certificate of its expanded
native syntax, through the same inclusion theorem as an ordinary transposal. -/
-- ALIGN: ATLAS-ORDERED-INCLUDED-HOM-OWNERS.
theorem expanded_includeHom_owned {Outer Native : Atlas → Atlas → Type*}
    (operation : ∀ {X Y}, Outer X Y → AtlasHom Native X Y)
    (primitiveHom : ∀ {X Y}, Native X Y → Atlas.Hom X Y)
    (primitiveTarget : ∀ {X Y}, Native X Y → AtlasWitness)
    (sourceOf : ∀ {X Y}, Native X Y → AtlasOwner)
    (primitiveOwners : ∀ {X Y} (primitive : Native X Y),
      Hom.Owners (primitiveHom primitive) (sourceOf primitive) (atlasWitnessOwner (primitiveTarget primitive)))
    {X Y} (arrow : AtlasHom Outer X Y) (witness : AtlasWitness)
    (compatible : OwnersCompatible @sourceOf (fun primitive => atlasWitnessOwner (primitiveTarget primitive))
      (arrow.expandPrimitives @operation))
    (owns : sourceOwner @sourceOf (arrow.expandPrimitives @operation) = none ∨
      sourceOwner @sourceOf (arrow.expandPrimitives @operation) = some (atlasWitnessOwner witness)) :
    Hom.SymbolicOwned witness (includeHom @primitiveHom (arrow.expandPrimitives @operation)) ∧
      Hom.targetOwner witness (includeHom @primitiveHom (arrow.expandPrimitives @operation)) =
        atlasWitnessOwner ((arrow.expandPrimitives @operation).targetEvidence @primitiveTarget witness) :=
  includeHom_owned @primitiveHom @primitiveTarget @sourceOf @primitiveOwners
    (arrow.expandPrimitives @operation) witness compatible owns

end Datra.Executable.TransposalPath
