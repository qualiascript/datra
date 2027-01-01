{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ qualif ConsolidationAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | LiquidHaskell-verified consolidation representation, operations, and
-- carrier transport.
module Consolidation.Core
  ( Consolidation (..)
  , consolidationMonotone
  , consolidation
  , restrictedConsolidation
  , identityConsolidation
  , identityConsolidationApply
  , identityMap
  , identityMonotone
  , identityPointSurjective
  , composeConsolidations
  , composeConsolidationsApply
  , composeFunctions
  , composeMonotone
  , composePointSurjective
  , Coconsolidation (..)
  , op
  , unop
  , composeCoconsolidations
  , coconsolidationIdentity
  , coconsolidationComposition
  , coconsolidationMonotone
  , ConsolidationTransport (..)
  , consolidationTransport
  , consolidationTransportIdentity
  , consolidationTransportComposition
  , transportCoconsolidation
  , transportCoconsolidationPreimage
  ) where

-- | A monotone, point-surjective map between chain carriers.
--
-- The abstract refinements @sourceLe@ and @targetLe@ stand for the orders of
-- the source and target chains. They have no runtime representation.
{-@
data Consolidation source target
      < sourceLe :: source -> source -> Bool
      , targetLe :: target -> target -> Bool >
  = Consolidation
  { applyConsolidation :: source -> target
  , consolidationPreimage :: target -> source
  , consolidationMonotoneProof :: left:source ->
      mappedLeft:{target | mappedLeft == applyConsolidation left} ->
      right:source<sourceLe left> ->
      { mappedRight:target<targetLe mappedLeft> |
          mappedRight == applyConsolidation right }
  , consolidationPointSurjective :: value:target ->
      { proof:() |
          applyConsolidation (consolidationPreimage value) == value }
  }
@-}
data Consolidation source target = Consolidation
  { applyConsolidation :: source -> target
  , consolidationPreimage :: target -> source
  , consolidationMonotoneProof :: source -> target -> source -> target
  , consolidationPointSurjective :: target -> ()
  }

-- | Apply the monotonicity witness. Its result is definitionally the mapped
-- right object; LiquidHaskell additionally tracks that it follows the mapped
-- left object in the target relation.
{-@ consolidationMonotone :: forall
       < sourceLe :: source -> source -> Bool
       , targetLe :: target -> target -> Bool >.
     value:Consolidation <sourceLe, targetLe> source target
     -> left:source -> right:source<sourceLe left>
     -> {result:target<targetLe (applyConsolidation value left)> |
          result == applyConsolidation value right} @-}
consolidationMonotone
  :: Consolidation source target
  -> source
  -> source
  -> target
consolidationMonotone (Consolidation forward _ monotone _) left right =
  monotone left (forward left) right

-- | Construct a consolidation from its map, chosen preimages, and proofs.
{-@
consolidation
  :: forall
       < sourceLe :: source -> source -> Bool
       , targetLe :: target -> target -> Bool >.
     forward:(source -> target)
  -> backward:(target -> source)
  -> (left:source ->
       mappedLeft:{target | mappedLeft == forward left} ->
       right:source<sourceLe left> ->
       { mappedRight:target<targetLe mappedLeft> |
           mappedRight == forward right })
  -> (value:target ->
       { proof:() | forward (backward value) == value })
  -> {result:Consolidation <sourceLe, targetLe> source target |
        applyConsolidation result == forward && consolidationPreimage result == backward}
@-}
consolidation
  :: (source -> target)
  -> (target -> source)
  -> (source -> target -> source -> target)
  -> (target -> ())
  -> Consolidation source target
consolidation = Consolidation

-- | Construct a consolidation while retaining both accepted carriers.
-- ALIGN: CONSOLIDATION-RESTRICTED.
{-@
restrictedConsolidation
  :: forall
       < sourceLe :: source -> source -> Bool
       , targetLe :: target -> target -> Bool >.
     sourceContains:(source -> Bool) -> targetContains:(target -> Bool)
  -> forward:({value:source | sourceContains value} -> {value:target | targetContains value})
  -> backward:({value:target | targetContains value} -> {value:source | sourceContains value})
  -> (left:{source | sourceContains left}
       -> mappedLeft:{target | targetContains mappedLeft && mappedLeft == forward left}
       -> right:{source<sourceLe left> | sourceContains right}
       -> {mappedRight:target<targetLe mappedLeft> |
             targetContains mappedRight && mappedRight == forward right})
  -> (value:{target | targetContains value} -> {forward (backward value) == value})
  -> {result:Consolidation <sourceLe, targetLe>
       {value:source | sourceContains value} {value:target | targetContains value} |
         applyConsolidation result == forward && consolidationPreimage result == backward} @-}
restrictedConsolidation
  :: (source -> Bool) -> (target -> Bool) -> (source -> target) -> (target -> source)
  -> (source -> target -> source -> target) -> (target -> ()) -> Consolidation source target
restrictedConsolidation _ _ forward backward monotone surjective =
  Consolidation forward backward monotone surjective

-- | The identity consolidation preserves every relation and is its own
-- chosen-preimage map.
--
-- The constructor is used directly so reflection can expose the carrier map
-- while LiquidHaskell checks the abstract order refinements.
-- ALIGN: CONSOLIDATION-IDENTITY-FUNCTIONS.
{-@
identityConsolidation
  :: forall <objectLe :: object -> object -> Bool>.
     {result:Consolidation <objectLe, objectLe> object object |
       applyConsolidation result == identityMap && consolidationPreimage result == identityMap}
@-}
{-@ reflect identityConsolidation @-}
identityConsolidation :: Consolidation object object
identityConsolidation =
  Consolidation
    identityMap
    identityMap
    identityMonotone
    identityPointSurjective

-- | The identity consolidation's carrier map is the identity function.
{-@
identityConsolidationApply
  :: value:object ->
     { proof:() | applyConsolidation identityConsolidation value == value }
@-}
identityConsolidationApply :: object -> ()
identityConsolidationApply _ = ()

{-@ reflect identityMap @-}
identityMap :: value -> value
identityMap value = value

{-@
identityMonotone
  :: forall <objectLe :: object -> object -> Bool>.
     left:object
  -> mappedLeft:{object | mappedLeft == identityMap left}
  -> right:object<objectLe left>
  -> { mappedRight:object<objectLe mappedLeft> |
       mappedRight == identityMap right }
@-}
{-@ reflect identityMonotone @-}
identityMonotone :: object -> object -> object -> object
identityMonotone _ _ right = right

{-@
identityPointSurjective
  :: value:object ->
     { proof:() | identityMap (identityMap value) == value }
@-}
{-@ reflect identityPointSurjective @-}
identityPointSurjective :: object -> ()
identityPointSurjective _ = ()

-- | Compose consolidations in categorical order.
{-@ reflect composeConsolidations @-}
{-@ composeConsolidations :: forall
       < sourceLe :: source -> source -> Bool
       , middleLe :: middle -> middle -> Bool
       , targetLe :: target -> target -> Bool >.
     second:Consolidation <middleLe, targetLe> middle target
     -> first:Consolidation <sourceLe, middleLe> source middle
     -> {result:Consolidation <sourceLe, targetLe> source target |
        applyConsolidation result == composeFunctions (applyConsolidation second) (applyConsolidation first)
        && consolidationPreimage result == composeFunctions (consolidationPreimage first) (consolidationPreimage second)}
@-}
-- ALIGN: CONSOLIDATION-LEFT-IDENTITY.
-- ALIGN: CONSOLIDATION-RIGHT-IDENTITY.
-- ALIGN: CONSOLIDATION-ASSOC.
-- ALIGN: CONSOLIDATION-COMP-FUNCTIONS.
-- ALIGN: CONSOLIDATION-COMP-INTERPRETATION.
composeConsolidations
  :: Consolidation middle target
  -> Consolidation source middle
  -> Consolidation source target
composeConsolidations
  (Consolidation secondMap secondPreimage secondMonotone secondSurjective)
  (Consolidation firstMap firstPreimage firstMonotone firstSurjective) =
  Consolidation
    (composeFunctions secondMap firstMap)
    (composeFunctions firstPreimage secondPreimage)
    (composeMonotone secondMap firstMap secondMonotone firstMonotone)
    (composePointSurjective
      secondMap
      firstMap
      secondPreimage
      firstPreimage
      secondSurjective
      firstSurjective)

-- | Consolidation composition composes the underlying carrier maps.
{-@
composeConsolidationsApply
  :: second:Consolidation middle target
  -> first:Consolidation source middle
  -> value:source
  -> { proof:() |
       applyConsolidation (composeConsolidations second first) value
         == applyConsolidation second (applyConsolidation first value) }
@-}
composeConsolidationsApply
  :: Consolidation middle target
  -> Consolidation source middle
  -> source
  -> ()
composeConsolidationsApply
  (Consolidation {})
  (Consolidation {})
  _ = ()

-- | The opposite category of consolidations (@CoCon@ in @datra.lean@).
-- Preserve the nested map's predicates during subtyping: changing either
-- relation requires new monotonicity evidence.
{-@ data variance Coconsolidation invariant invariant invariant invariant @-}
{-@
data Coconsolidation source target
      < sourceLe :: source -> source -> Bool
      , targetLe :: target -> target -> Bool > = Coconsolidation
  { getOppositeConsolidation :: Consolidation <targetLe, sourceLe> target source }
@-}
data Coconsolidation source target = Coconsolidation
  { getOppositeConsolidation :: Consolidation target source
  }

-- | Reverse the categorical direction of a consolidation.
{-@ reflect op @-}
{-@ op :: forall
       < sourceLe :: source -> source -> Bool
       , targetLe :: target -> target -> Bool >.
     Consolidation <sourceLe, targetLe> source target
     -> Coconsolidation <targetLe, sourceLe> target source @-}
-- ALIGN: COCONSOLIDATION-OP-UNOP.
op :: Consolidation source target -> Coconsolidation target source
op = Coconsolidation

-- | Recover the underlying consolidation.
{-@ reflect unop @-}
{-@ unop :: forall
       < sourceLe :: source -> source -> Bool
       , targetLe :: target -> target -> Bool >.
     Coconsolidation <targetLe, sourceLe> target source
     -> Consolidation <sourceLe, targetLe> source target @-}
-- ALIGN: COCONSOLIDATION-UNOP-OP.
unop :: Coconsolidation target source -> Consolidation source target
unop (Coconsolidation value) = value

-- | Compose coconsolidations in categorical order.
{-@ reflect composeCoconsolidations @-}
{-@ composeCoconsolidations :: forall
       < sourceLe :: source -> source -> Bool
       , middleLe :: middle -> middle -> Bool
       , targetLe :: target -> target -> Bool >.
     second:Coconsolidation <middleLe, targetLe> middle target
     -> first:Coconsolidation <sourceLe, middleLe> source middle
     -> {result:Coconsolidation <sourceLe, targetLe> source target |
          unop result == composeConsolidations (unop first) (unop second)} @-}
-- ALIGN: COCONSOLIDATION-COMP-FUNCTIONS.
-- ALIGN: COCONSOLIDATION-COMP-INTERPRETATION.
composeCoconsolidations
  :: Coconsolidation middle target
  -> Coconsolidation source middle
  -> Coconsolidation source target
composeCoconsolidations second first =
  op (composeConsolidations (unop first) (unop second))

-- | Opposite transport retains the supplied orders of both carriers.
-- ALIGN: COCONSOLIDATION-MONOTONE.
{-@ coconsolidationMonotone :: forall
       < sourceLe :: source -> source -> Bool
       , targetLe :: target -> target -> Bool >.
     transition:Coconsolidation <sourceLe, targetLe> source target
     -> left:target -> right:target<targetLe left>
     -> {result:source<sourceLe (applyConsolidation (unop transition) left)> |
          result == applyConsolidation (unop transition) right} @-}
coconsolidationMonotone :: Coconsolidation source target -> target -> target -> source
coconsolidationMonotone transition left right =
  consolidationMonotone (unop transition) left right

-- | The underlying map of the identity coconsolidation is identity.
{-@
coconsolidationIdentity
  :: value:object ->
     { proof:() |
       applyConsolidation (unop (op identityConsolidation)) value
         == value }
@-}
coconsolidationIdentity :: object -> ()
coconsolidationIdentity = identityConsolidationApply

-- | Coconsolidation composition coheres with reversed carrier-map
-- composition.
{-@
coconsolidationComposition
  :: second:Coconsolidation middle target
  -> first:Coconsolidation source middle
  -> value:target
  -> { proof:() |
       applyConsolidation
         (unop (composeCoconsolidations second first)) value
         == applyConsolidation (unop first)
              (applyConsolidation (unop second) value) }
@-}
coconsolidationComposition
  :: Coconsolidation middle target
  -> Coconsolidation source middle
  -> target
  -> ()
coconsolidationComposition second first =
  composeConsolidationsApply (unop first) (unop second)

-- | Monotone maps remain monotone under composition.
{-@
composeMonotone
  :: forall
       < sourceLe :: source -> source -> Bool
       , middleLe :: middle -> middle -> Bool
       , targetLe :: target -> target -> Bool >.
     secondMap:(middle -> target)
  -> firstMap:(source -> middle)
  -> secondMonotone:(left:middle ->
       mappedLeft:{target | mappedLeft == secondMap left} ->
       right:middle<middleLe left> ->
       { mappedRight:target<targetLe mappedLeft> |
         mappedRight == secondMap right })
  -> firstMonotone:(left:source ->
       mappedLeft:{middle | mappedLeft == firstMap left} ->
       right:source<sourceLe left> ->
       { mappedRight:middle<middleLe mappedLeft> |
         mappedRight == firstMap right })
  -> left:source
  -> mappedLeft:{target |
       mappedLeft == composeFunctions secondMap firstMap left}
  -> right:source<sourceLe left>
  -> { mappedRight:target<targetLe mappedLeft> |
       mappedRight == composeFunctions secondMap firstMap right }
@-}
{-@ reflect composeMonotone @-}
composeMonotone
  :: (middle -> target)
  -> (source -> middle)
  -> (middle -> target -> middle -> target)
  -> (source -> middle -> source -> middle)
  -> source
  -> target
  -> source
  -> target
composeMonotone secondMap firstMap secondMonotone firstMonotone
  left _ right =
    secondMonotone
      (firstMap left)
      (secondMap (firstMap left))
      (firstMonotone left (firstMap left) right)

-- | Chosen preimages remain right inverses under composition.
{-@
composePointSurjective
  :: secondMap:(middle -> target)
  -> firstMap:(source -> middle)
  -> secondPreimage:(target -> middle)
  -> firstPreimage:(middle -> source)
  -> (value:target ->
       { proof:() | secondMap (secondPreimage value) == value })
  -> (value:middle ->
       { proof:() | firstMap (firstPreimage value) == value })
  -> value:target
  -> { proof:() |
       composeFunctions secondMap firstMap
         (composeFunctions firstPreimage secondPreimage value) == value }
@-}
{-@ reflect composePointSurjective @-}
composePointSurjective
  :: (middle -> target)
  -> (source -> middle)
  -> (target -> middle)
  -> (middle -> source)
  -> (target -> ())
  -> (middle -> ())
  -> target
  -> ()
composePointSurjective _secondMap _firstMap secondPreimage _firstPreimage
  secondSurjective firstSurjective value =
    case secondSurjective value of
      () -> case firstSurjective (secondPreimage value) of
        () -> ()

{-@ reflect composeFunctions @-}
composeFunctions :: (middle -> target) -> (source -> middle) -> source -> target
composeFunctions second first value = second (first value)

-- | A morphism in the target of the consolidation-transport functor.
--
-- Haskell already represents the object part of @Tra : Con -> Type@ with the
-- carrier type parameters @source@ and @target@. This wrapper makes its
-- morphism part explicit without discarding those types.
{-@
data ConsolidationTransport source target = ConsolidationTransport
  { runConsolidationTransport :: source -> target }
@-}
data ConsolidationTransport source target = ConsolidationTransport
  { runConsolidationTransport :: source -> target
  }

-- | The morphism action of the consolidation-transport functor.
{-@ reflect consolidationTransport @-}
-- ALIGN: CONSOLIDATION-TRANSPORT.
consolidationTransport
  :: Consolidation source target
  -> ConsolidationTransport source target
consolidationTransport value = ConsolidationTransport (applyConsolidation value)

-- | Carrier transport follows the underlying map in the opposite direction.
{-@ reflect transportCoconsolidation @-}
-- ALIGN: COCONSOLIDATION-TRANSPORT-COMP.
transportCoconsolidation
  :: Coconsolidation source target -> ConsolidationTransport target source
transportCoconsolidation value = consolidationTransport (unop value)

{-@ transportCoconsolidationPreimage :: transition:Coconsolidation source target -> value:source
      -> {runConsolidationTransport (transportCoconsolidation transition)
            (consolidationPreimage (unop transition) value) == value} @-}
-- ALIGN: COCONSOLIDATION-TRANSPORT-PREIMAGE.
transportCoconsolidationPreimage :: Coconsolidation source target -> source -> ()
transportCoconsolidationPreimage transition value =
  consolidationPointSurjective (unop transition) value

-- | Consolidation transport preserves identity pointwise.
-- ALIGN: CONSOLIDATION-TRANSPORT-ID.
{-@
consolidationTransportIdentity
  :: value:object ->
     { proof:() |
       runConsolidationTransport (consolidationTransport identityConsolidation) value
         == value }
@-}
consolidationTransportIdentity :: object -> ()
consolidationTransportIdentity = identityConsolidationApply

-- | Consolidation transport preserves composition pointwise.
-- ALIGN: CONSOLIDATION-TRANSPORT-COMP.
{-@
consolidationTransportComposition
  :: second:Consolidation middle target
  -> first:Consolidation source middle
  -> value:source
  -> { proof:() |
       runConsolidationTransport
         (consolidationTransport (composeConsolidations second first)) value
         == runConsolidationTransport (consolidationTransport second)
              (runConsolidationTransport (consolidationTransport first) value) }
@-}
consolidationTransportComposition
  :: Consolidation middle target
  -> Consolidation source middle
  -> source
  -> ()
consolidationTransportComposition = composeConsolidationsApply
