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
  leftInverse : ∀ source, TransposalElementData.valid X source →
    backward (mapTransposalMorphismElement object source) = some source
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
    (inverse : ∀ source, TransposalElementData.valid X source →
      backward (mapTransposalMorphismElement object source) = some source)
    (order : ∀ left right, TransposalElementData.valid X left → TransposalElementData.valid X right →
      PageElement.elementLT left.source right.source = true →
      PageElement.elementLT (mapTransposalMorphismElement object left).source
        (mapTransposalMorphismElement object right).source = true) : OrderedMorphismAction X Y :=
  ⟨morphism, object, agreement, trace, backward, valid, inverse, order⟩

namespace OrderedMorphismAction

def raw {X Y : Atlas} (action : OrderedMorphismAction X Y) : TransposalAction X Y :=
  TransposalAction.fromMorphism action.object action.preservesTrace action.backward
    action.backwardValid action.leftInverse

def hom {X Y : Atlas} (action : OrderedMorphismAction X Y) : Hom X Y :=
  .primitive (.primitive action.morphism)

theorem raw_agrees {X Y : Atlas} (action : OrderedMorphismAction X Y) : action.raw.Agrees action.hom :=
  TransposalAction.fromMorphism_agrees action.morphism action.object action.objectMatches
    action.preservesTrace action.backward action.backwardValid action.leftInverse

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
    action.backwardValid action.leftInverse

theorem native_retains {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    OwnedTransposalSyntax.sourceOwner action.native = some (atlasOwner X) ∧
    OwnedTransposalSyntax.targetOwner action.native = some (atlasOwner Y) ∧
    OwnedTransposalSyntax.mapObject action.native = mapTransposalMorphismElement action.object ∧
    TransposalPath.preimage (fun raw => raw.preimage) action.native = action.backward :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem semantic_order {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    Datra.Semantics.IsOrderedTransposal action.hom.finiteSemantics := by
  refine ⟨action.raw.semantic_injective action.hom action.raw_agrees, ?_⟩
  intro x y ordered
  let left := TransposalElement.fromSemantics X x
  let right := TransposalElement.fromSemantics X y
  have rawOrder := action.preservesOrder (TransposalElementData.ofElement left)
    (TransposalElementData.ofElement right) (TransposalElementData.ofElement_valid left)
    (TransposalElementData.ofElement_valid right) ((TransposalElement.lt_fromSemantics X x y).mpr ordered)
  change PageElement.elementLT
    (action.raw.map (TransposalElementData.ofElement left)).source
    (action.raw.map (TransposalElementData.ofElement right)).source = true at rawOrder
  rw [action.raw_agrees left, action.raw_agrees right] at rawOrder
  have interpreted := (TransposalElement.lt_interpretation
    (TransposalElement.mapHom action.hom left) (TransposalElement.mapHom action.hom right)).mp rawOrder
  simpa only [left, right, TransposalElement.mapHom_interpretation,
    TransposalElement.toSemantics_fromSemantics] using interpreted

-- ALIGN: ORDERED-MORPHISM-SEMANTICS.
noncomputable def toSemantics {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    (WideSubcategory.mk X.toSemantics : Datra.Semantics.OrdAtlTrap) ⟶
      (WideSubcategory.mk Y.toSemantics : Datra.Semantics.OrdAtlTrap) :=
  ⟨action.hom.finiteSemantics, action.semantic_order⟩

end OrderedMorphismAction
end Datra.Executable.Atlas
