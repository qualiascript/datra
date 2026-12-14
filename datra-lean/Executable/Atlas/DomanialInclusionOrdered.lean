import Executable.Atlas.DomanialInclusionOrder
import Executable.Atlas.OrderedTransposal

namespace Datra.Executable.DomanialInclusion

/-- Add order to the supplied native arrow at its actual one-page source. -/
def singletonOrderedTransposal {source target : Atlas}
    (onePage : source.pages.depth = 1) (arrow : Atlas.Transposal source target) :
    Atlas.OrderedTransposal source target :=
  .primitive arrow (by
    intro left right ordered
    have impossible := singletonObjectOrder source onePage
      (Atlas.TransposalElementData.ofElement left) (Atlas.TransposalElementData.ofElement right)
      (Atlas.TransposalElementData.ofElement_valid left) (Atlas.TransposalElementData.ofElement_valid right)
    change PageElement.elementLT left.val.val right.val.val = true at ordered
    change PageElement.elementLT left.val.val right.val.val = false at impossible
    rw [impossible] at ordered
    cases ordered)

/-- The constructor retains the complete insertion, including off-image inverse
results; no reconstructed inverse or new owner is introduced by the order law. -/
-- ALIGN: DOMINC-SINGLETON-ORDERED-CONSTRUCTION.
theorem singletonOrderedTransposal_retains {source target : Atlas}
    (onePage : source.pages.depth = 1) (arrow : Atlas.Transposal source target) :
    (singletonOrderedTransposal onePage arrow).underlying = arrow := rfl

end Datra.Executable.DomanialInclusion
