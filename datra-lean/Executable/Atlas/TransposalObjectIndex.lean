import Executable.Atlas.TransposalElementIndex
import Executable.Atlas.TransposalElementOrder
import Executable.Atlas.TransposalSyntax
import Executable.Atlas.OrderedTransposal

namespace Datra.Executable.Atlas
variable {X Y S T : Atlas}

/-- The comparison reads the two original traces even across hidden scopes. -/
theorem TransposalElementData.indexedOrder
    (x y : TransposalElementData X) (u v : TransposalElementData S)
    (left : x.identity = u.identity) (right : y.identity = v.identity) :
    PageElement.elementLT x.source y.source = PageElement.elementLT u.source v.source := by
  change PageElement.elementLT x.identity y.identity = PageElement.elementLT u.identity v.identity
  rw [left, right]

namespace RawObject
open TransposalElementData

/-- The explicit-carrier Hom adapter evaluates the same materialization on any
raw input. Validity is required only to identify it with a transposal action. -/
def indexedMap (arrow : Arrow X Y) (src : X = S) (dst : Y = T)
    (x : TransposalElementData S) : TransposalElementData T :=
  forIndex dst ((objects arrow).map ((forIndex src).symm x))

theorem indexedMap_retains (arrow : Arrow X Y) (src : X = S) (dst : Y = T)
    (raw : TransposalElementData S) (indexed : TransposalElementData X)
    (same : indexed.identity = raw.identity) :
    let result := indexedMap arrow src dst raw
    ((forIndex dst).symm result).source = object arrow.materialize indexed.source ∧
      result.identity = ((objects arrow).map indexed).identity := by
  cases src
  cases dst
  cases identity_injective same
  exact ⟨(map_source arrow _).1, rfl⟩

end RawObject

namespace NativeTransposal
open TransposalElementData

variable (tree : Syntax X Y) (src : X = S) (dst : Y = T)

/-- Restrict the included Hom observation to the exact raw domain where
the supplied action agrees with it. The returned occurrence is unchanged. -/
theorem indexedMap_agrees (x : TransposalElementData S) (valid : valid S x) :
    let result := RawObject.indexedMap (included tree) src dst x
    TransposalElementData.valid T result ∧
      result = forIndex dst (OwnedTransposalSyntax.mapObject (actions tree) ((forIndex src).symm x)) := by
  cases src
  cases dst
  exact ⟨(RawObject.map_source _ _).2 valid, (map_agrees tree x valid).symm⟩

/-- A raw target need not be in the image or even in the scalar domain. -/
def lookup (y : TransposalElementData T) : Option (TransposalElementData S) :=
  (OwnedTransposalSyntax.indexedPreimage (actions tree) ((forIndex dst).symm y)).map (forIndex src)

theorem lookup_retains (y : TransposalElementData T) :
    preimageIdentity (lookup tree src dst y) =
      preimageIdentity (OwnedTransposalSyntax.preimage (actions tree) ((forIndex dst).symm y)) := by
  rw [lookup, forIndex_preimage, OwnedTransposalSyntax.indexedPreimage_retains]

/-- The identity inverse returns even a malformed raw target unchanged. -/
theorem lookup_identity (x : TransposalElementData X) :
    lookup (.identity : Syntax X X) rfl rfl x = some x := by
  rw [lookup, OwnedTransposalSyntax.indexedPreimage_retains]
  rfl

/-- Comparing inverse results by the Haskell Eq instance alone would miss
this change of cell, even with a valid trace and matching coordinates. -/
theorem identity_scalar_counterexample (x : X.TransposalElement) :
    ∃ y : TransposalElementData X, valid X y ∧ equal (ofElement x) y = true ∧
      (ofElement x).source.trace = y.source.trace ∧ ¬ X.pages.payloadMatches y.source ∧
      preimageIdentity (lookup (.identity : Syntax X X) rfl rfl y) ≠ preimageIdentity (some (ofElement x)) := by
  obtain ⟨y, eq, trace, valid, different, malformed⟩ := equal_without_payload x
  refine ⟨y, valid, eq, trace, malformed, ?_⟩
  rw [lookup_identity]
  exact fun same => different (Option.some.inj (preimageIdentity_injective same))

theorem lookup_valid (y : TransposalElementData T) (x : TransposalElementData S)
    (valid : valid T y) (found : lookup tree src dst y = some x) :
    TransposalElementData.valid S x := by
  cases src
  cases dst
  apply OwnedTransposalSyntax.indexedPreimage_valid (actions tree) y x valid
  simpa [lookup, forIndex] using found

/-- Both owning adapters are projections of one reindexed insertion. -/
def owning (src : X = S) (dst : Y = T) :
    DomanialInsertion (OwnedTransposalElement S) (OwnedTransposalElement T) :=
  (OwnedTransposalSyntax.owningInsertion (actions tree)).reindex
    (OwnedTransposalElement.forIndex src) (OwnedTransposalElement.forIndex dst)

theorem owning_map (x : OwnedTransposalElement S) :
    ((owning tree src dst).map x).raw = RawObject.indexedMap (included tree) src dst x.raw := by
  cases src
  cases dst
  exact (OwnedTransposalSyntax.mapOwned_raw (actions tree) x).trans (map_agrees tree x.raw x.raw_valid)

theorem owning_lookup (y : OwnedTransposalElement T) :
    ((owning tree src dst).preimage y).map OwnedTransposalElement.raw = lookup tree src dst y.raw := by
  cases src
  cases dst
  simpa [owning, DomanialInsertion.reindex, OwnedTransposalElement.forIndex, forIndex, lookup,
    OwnedTransposalSyntax.indexedPreimage_retains, OwnedTransposalSyntax.owningInsertion] using
    OwnedTransposalSyntax.preimageOwned_raw (actions tree) y

theorem lookup_map (x : OwnedTransposalElement S) :
    lookup tree src dst (RawObject.indexedMap (included tree) src dst x.raw) = some x.raw := by
  rw [← owning_map, ← owning_lookup, DomanialInsertion.leftInverse]
  rfl

theorem owning_semantics (x : OwnedTransposalElement X) :
    ((owning tree rfl rfl).map x).toElement.toSemantics =
      (toTransposal tree).hom.finiteSemantics.Pa.obj x.toElement.toSemantics := by
  have eq : ((owning tree rfl rfl).map x).toElement =
      TransposalElement.mapHom (RawObject.hom (included tree)) x.toElement := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg TransposalElementData.source ((owning_map tree rfl rfl x).trans
      (RawObject.owning (included tree) x.toElement))
  rw [eq]
  exact TransposalElement.mapHom_interpretation _ _

/-- The contract supplied by orderedAtlasTransposalOwnedOrder is on the
native action, with both scalar domains and the strict comparison as inputs. -/
def Ordered : Prop :=
  ∀ x y, valid X x → valid X y → PageElement.elementLT x.source y.source = true →
    PageElement.elementLT (OwnedTransposalSyntax.mapObject (actions tree) x).source
      (OwnedTransposalSyntax.mapObject (actions tree) y).source = true

theorem indexedMap_order (ordered : Ordered tree)
    (x y : TransposalElementData S) (hx : valid S x) (hy : valid S y)
    (lt : PageElement.elementLT x.source y.source = true) :
    PageElement.elementLT (RawObject.indexedMap (included tree) src dst x).source
      (RawObject.indexedMap (included tree) src dst y).source = true := by
  cases src
  cases dst
  rw [(indexedMap_agrees tree rfl rfl x hx).2, (indexedMap_agrees tree rfl rfl y hy).2]
  exact ordered x y hx hy lt

/-- Restriction to genuine elements gives the ordered semantic arrow while
retaining the very same native insertion and its chosen inverse. -/
def toOrdered (ordered : Ordered tree) : OrderedTransposal X Y :=
  .primitive (toTransposal tree) (by
    intro x y lt
    have result := indexedMap_order tree rfl rfl ordered (ofElement x) (ofElement y)
      (ofElement_valid x) (ofElement_valid y) lt
    change PageElement.elementLT ((RawObject.objects (included tree)).map (ofElement x)).source
      ((RawObject.objects (included tree)).map (ofElement y)).source = true at result
    rw [RawObject.owning, RawObject.owning] at result
    simp only [Transposal.mapObject, (toTransposal tree).object_eq]
    exact result)

theorem ordered_semantics (ordered : Ordered tree) :
    Datra.Semantics.IsOrderedTransposal (toTransposal tree).hom.finiteSemantics :=
  (toOrdered tree ordered).semantic_order

end NativeTransposal
end Datra.Executable.Atlas
