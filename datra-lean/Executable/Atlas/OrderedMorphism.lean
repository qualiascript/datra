import Executable.Atlas.OrderedTransposal
import Executable.Atlas.MorphismIndex

namespace Datra.Executable.Atlas
open CategoryTheory

/-- The exact primitive morphism, raw object inverse, and order certificate
cross the native index boundary together. -/
structure OrderedMorphismAction (X Y : Atlas) where
  morphism : PrimitiveAtlasMorphism X Y
  object : PageElement X.pages → PageElement Y.pages
  objectMatches : ∀ source : X.Element, object source.val = (morphism.object source).val
  preservesTrace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true
  backward : TransposalElementData Y → Option (TransposalElementData X)
  backwardValid : ∀ target source, TransposalElementData.valid Y target →
    backward target = some source → TransposalElementData.valid X source
  owningForward : OwnedTransposalElement X → OwnedTransposalElement Y
  owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X)
  forwardRetains : ∀ source, (owningForward source).raw = mapTransposalMorphismElement object source.raw
  backwardRetains : ∀ target, (owningBackward target).map OwnedTransposalElement.raw = backward target.raw
  leftInverse : ∀ source : OwnedTransposalElement X,
    backward (mapTransposalMorphismElement object source.raw) = some source.raw
  preservesOrder : ∀ left right, TransposalElementData.valid X left → TransposalElementData.valid X right →
    PageElement.elementLT left.source right.source = true →
    PageElement.elementLT (mapTransposalMorphismElement object left).source
      (mapTransposalMorphismElement object right).source = true

-- ALIGN: ORDERED-MORPHISM-PACKET.
def orderedMorphismAction {X Y : Atlas} (morphism : PrimitiveAtlasMorphism X Y)
    (object : PageElement X.pages → PageElement Y.pages)
    (agreement : ∀ source : X.Element, object source.val = (morphism.object source).val)
    (trace : ∀ source, X.pages.traceValid source = true → Y.pages.traceValid (object source) = true)
    (backward : TransposalElementData Y → Option (TransposalElementData X))
    (valid : ∀ target source, TransposalElementData.valid Y target →
      backward target = some source → TransposalElementData.valid X source)
    (owningForward : OwnedTransposalElement X → OwnedTransposalElement Y)
    (owningBackward : OwnedTransposalElement Y → Option (OwnedTransposalElement X))
    (forwardRetains : ∀ source, (owningForward source).raw = mapTransposalMorphismElement object source.raw)
    (backwardRetains : ∀ target, (owningBackward target).map OwnedTransposalElement.raw = backward target.raw)
    (inverse : ∀ source : OwnedTransposalElement X,
      backward (mapTransposalMorphismElement object source.raw) = some source.raw)
    (order : ∀ left right, TransposalElementData.valid X left → TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (mapTransposalMorphismElement object left).source
        (mapTransposalMorphismElement object right).source = true) : OrderedMorphismAction X Y :=
  ⟨morphism, object, agreement, trace, backward, valid, owningForward, owningBackward, forwardRetains, backwardRetains, inverse, order⟩

namespace OrderedMorphismAction

def raw {X Y : Atlas} (action : OrderedMorphismAction X Y) : TransposalAction X Y :=
  TransposalAction.fromMorphism action.object action.preservesTrace action.backward
    action.backwardValid action.owningForward action.owningBackward action.forwardRetains action.backwardRetains action.leftInverse

def hom {X Y : Atlas} (action : OrderedMorphismAction X Y) : Hom X Y :=
  .primitive (.primitive action.morphism)

theorem raw_agrees {X Y : Atlas} (action : OrderedMorphismAction X Y) : action.raw.Agrees action.hom :=
  TransposalAction.fromMorphism_agrees action.morphism action.object action.objectMatches
    action.preservesTrace action.backward action.backwardValid action.owningForward action.owningBackward action.forwardRetains action.backwardRetains action.leftInverse

-- ALIGN: ORDERED-MORPHISM-INDEX.
def forIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : OrderedMorphismAction X Y) : OrderedMorphismAction X' Y' := source ▸ target ▸ action

-- ALIGN: ORDERED-MORPHISM-INDEX-PREIMAGE.
def preimageForIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : OrderedMorphismAction X Y) : TransposalElementData Y' → Option (TransposalElementData X') :=
  (action.forIndices source target).backward

theorem forIndices_retains {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : OrderedMorphismAction X Y) :
    (action.forIndices source target).morphism = action.morphism.forIndices source target ∧
      HEq (action.forIndices source target).backward action.backward := by
  cases source
  cases target
  exact ⟨rfl, HEq.rfl⟩

-- ALIGN: ORDERED-MORPHISM-NATIVE.
def native {X Y : Atlas} (action : OrderedMorphismAction X Y) : OwnedTransposalSyntax.Syntax X Y :=
  OwnedTransposalSyntax.fromMorphismAction action.object action.preservesTrace action.backward
    action.backwardValid action.owningForward action.owningBackward action.forwardRetains action.backwardRetains action.leftInverse

theorem native_retains {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    OwnedTransposalSyntax.sourceOwner action.native = some (atlasOwner X) ∧
    OwnedTransposalSyntax.targetOwner action.native = some (atlasOwner Y) ∧
    OwnedTransposalSyntax.mapObject action.native = mapTransposalMorphismElement action.object ∧
    TransposalPath.preimage (fun raw => raw.preimage) action.native = action.backward :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem semantic_order {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    Datra.Semantics.IsOrderedTransposal action.hom.finiteSemantics :=
  action.raw.semantic_order action.hom action.raw_agrees action.preservesOrder

-- ALIGN: ORDERED-MORPHISM-SEMANTICS.
noncomputable def toSemantics {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.OrdAtlTrap) ⟶
      (WideSubcategory.mk Y.toSemantics : Datra.Semantics.OrdAtlTrap) :=
  ⟨action.hom.finiteSemantics, action.semantic_order⟩

/-- A single primitive has just its source domain. Changing carrier indices
preserves the whole callback, including lookups outside that domain. -/
theorem native_atIndices {X Y X' Y' : Atlas} (source : X = X') (target : Y = Y')
    (action : OrderedMorphismAction X Y) :
    let indexed := action.forIndices source target
    let arrow := indexed.native
    TransposalPath.OwnersCompatible (Primitive := TransposalAction)
      (fun {A _} _ => atlasOwner A) (fun {_ B} _ => atlasOwner B) arrow ∧
    TransposalPath.sourceValid (Primitive := TransposalAction)
      (fun {A _} _ => TransposalElementData.valid A) arrow = TransposalElementData.valid X' ∧
    OwnedTransposalSyntax.pathValid arrow = TransposalElementData.valid X' ∧
    HEq (OwnedTransposalSyntax.mapObject arrow)
      (mapTransposalMorphismElement (X := X) (Y := Y) action.object) ∧
    OwnedTransposalSyntax.preimage arrow = action.preimageForIndices source target ∧
    HEq (OwnedTransposalSyntax.preimage arrow) action.backward := by
  cases source
  cases target
  obtain ⟨_, _, compatible, domain, path, forward, backward⟩ :=
    OwnedTransposalSyntax.fromMorphismAction_retains action.object action.preservesTrace
      action.backward action.backwardValid action.owningForward action.owningBackward
      action.forwardRetains action.backwardRetains action.leftInverse
  exact ⟨compatible, domain, path, heq_of_eq forward, backward, heq_of_eq backward⟩

/-- Interpret the stored order certificate on the same primitive and inverse. -/
def toOrderedTransposal {X Y : Atlas} (action : OrderedMorphismAction X Y) : OrderedTransposal X Y :=
  action.raw.toOrderedTransposal action.hom action.raw_agrees action.preservesOrder

theorem toOrderedTransposal_retains {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    let arrow := action.toOrderedTransposal
    arrow.underlying.hom = .primitive (.primitive action.morphism) ∧
    arrow.toSemantics = action.toSemantics ∧
    (∀ source, TransposalElementData.ofElement (arrow.mapObject source) =
      OwnedTransposalSyntax.mapObject action.native (TransposalElementData.ofElement source)) ∧
    (∀ target, (arrow.underlying.preimage target).map TransposalElementData.ofElement =
      OwnedTransposalSyntax.preimage action.native (TransposalElementData.ofElement target)) := by
  refine ⟨rfl, rfl, ?_, action.raw.toOrderedTransposal_preimage_raw
    action.hom action.raw_agrees action.preservesOrder⟩
  intro source
  change TransposalElementData.ofElement
    (action.toOrderedTransposal.underlying.objectInsertion.map source) = _
  rw [action.toOrderedTransposal.underlying.object_eq]
  exact (action.raw_agrees source).symm

end OrderedMorphismAction
end Datra.Executable.Atlas
