{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ qualif InsertionAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}

-- | Checked domanial insertions and their rank-image operations.
module DomanialInsertion.Core
  ( DomanialInsertion (..)
  , domanialInsertion
  , applyInsertionRange
  , restrictInsertionRange
  , insertionOn
  , identityInsertion
  , identityInsertionApply
  , composeInsertions
  , composePartialInverses
  , composeInsertionsApply
  , composeInsertionsPreimageNothing
  , composeInsertionsPreimageJust
  , pullbackDominion
  , rankImageInsertion
  , rankImage
  , rankImagePreimage
  , rankImageRoundTrip
  , rankImagePreimageSound
  ) where

import Dominion (Dominion, dominion, rank, unrank, dominionCoherence)
import Numeric.Natural (Natural)

-- | An injective function between dominions. The executable left-inverse proof
-- establishes injectivity, exactly as Lean's `Function.Embedding` requires.
{-@
data DomanialInsertion a b <range :: b -> Bool> = DomanialInsertion
  { applyInsertion :: a -> b<range>
  , preimage :: b -> Maybe a
  , insertionLeftInverse :: x:a ->
      { proof:() |
          preimage (applyInsertion x) == Just x }
  }
@-}
data DomanialInsertion a b = DomanialInsertion
  { applyInsertion :: a -> b
  , preimage :: b -> Maybe a
  , insertionLeftInverse :: a -> ()
  }

-- | Opening the record retains the abstract range that the generated selector
-- does not expose. The result is exactly the original forward application.
-- ALIGN: INSERTION-RANGE-APPLY.
{-@ reflect applyInsertionRange @-}
{-@ applyInsertionRange :: forall <range :: b -> Bool>.
      insertion:DomanialInsertion <range> a b -> value:a
      -> {result:b<range> | result == applyInsertion insertion value} @-}
applyInsertionRange :: DomanialInsertion a b -> a -> b
applyInsertionRange (DomanialInsertion forward _ _) value = forward value

-- | Present the certified range as a codomain when composing with a consumer
-- of accepted values. The original record and all its callbacks are retained.
-- ALIGN: INSERTION-RANGE-RESTRICTION.
{-@ reflect restrictInsertionRange @-}
{-@ restrictInsertionRange :: accepts:(b -> Bool)
      -> insertion:DomanialInsertion <{\value -> accepts value}> a b
      -> {result:DomanialInsertion a ({value:b | accepts value}) | result == insertion} @-}
restrictInsertionRange :: (b -> Bool) -> DomanialInsertion a b -> DomanialInsertion a b
restrictInsertionRange _ (DomanialInsertion forward backward leftInverse) =
  DomanialInsertion forward backward leftInverse

-- | The range predicate constrains forward results independently of the raw
-- inverse domain. Neither callback nor its evaluation order is changed.
-- LiquidHaskell verifies the left-inverse proof.
{-@
domanialInsertion
  :: forall <range :: b -> Bool>. forward:(a -> b<range>)
  -> backward:(b -> Maybe a)
  -> (x:a -> { proof:() | backward (forward x) == Just x })
  -> {value:DomanialInsertion <range> a b | applyInsertion value == forward && preimage value == backward}
@-}
-- ALIGN: INSERTION-INJECTIVE.
-- ALIGN: INSERTION-CONSTRUCTOR-FUNCTIONS.
-- ALIGN: INSERTION-CONSTRUCTOR-RANGE.
domanialInsertion
  :: (a -> b)
  -> (b -> Maybe a)
  -> (a -> ())
  -> DomanialInsertion a b
domanialInsertion = DomanialInsertion

-- | Retain carrier predicates while packaging higher-kinded callbacks.
-- ALIGN: INSERTION-ACCEPTED-CONSTRUCTION.
{-@ insertionOn :: acceptsSource:(a -> Bool) -> acceptsTarget:(b -> Bool)
      -> forward:({x:a | acceptsSource x} -> {y:b | acceptsTarget y})
      -> backward:({y:b | acceptsTarget y} -> Maybe ({x:a | acceptsSource x}))
      -> (x:{a | acceptsSource x} -> {backward (forward x) == Just x})
      -> {mapping:DomanialInsertion ({x:a | acceptsSource x}) ({y:b | acceptsTarget y}) |
           applyInsertion mapping == forward && preimage mapping == backward} @-}
insertionOn :: (a -> Bool) -> (b -> Bool) -> (a -> b) -> (b -> Maybe a) -> (a -> ())
  -> DomanialInsertion a b
insertionOn _ _ forward backward leftInverse = DomanialInsertion forward backward leftInverse

{-@ reflect composeInsertionMap @-}
{-@ composeInsertionMap :: forall <range :: c -> Bool>.
      DomanialInsertion <range> b c -> DomanialInsertion a b -> a -> c<range> @-}
composeInsertionMap :: DomanialInsertion b c -> DomanialInsertion a b -> a -> c
composeInsertionMap second first value = applyInsertionRange second (applyInsertion first value)

-- | Partial inverses compose in reverse arrow order, preserving failure.
-- ALIGN: INSERTION-PARTIAL-INVERSE-COMPOSITION.
{-@ reflect composePartialInverses @-}
composePartialInverses :: (b -> Maybe a) -> (c -> Maybe b) -> c -> Maybe a
composePartialInverses first second value =
  case second value of
    Nothing -> Nothing
    Just middle -> first middle

{-@ reflect composeInsertionRoundTrip @-}
{-@
composeInsertionRoundTrip
  :: second:DomanialInsertion b c
  -> first:DomanialInsertion a b
  -> value:a
  -> {proof:() | composePartialInverses (preimage first) (preimage second)
       (composeInsertionMap second first value) == Just value}
@-}
-- ALIGN: INSERTION-COMPOSITION-ROUNDTRIP.
composeInsertionRoundTrip :: DomanialInsertion b c -> DomanialInsertion a b -> a -> ()
composeInsertionRoundTrip second first value =
  insertionLeftInverse second (applyInsertion first value) `seq` insertionLeftInverse first value

-- | Compose the maps and derive the certificate from both stored laws.
-- ALIGN: INSERTION-COMPOSITION.
-- ALIGN: INSERTION-COMPOSITION-INTERPRETATION.
-- ALIGN: INSERTION-COMPOSITION-RANGE.
{-@ reflect composeInsertions @-}
{-@ composeInsertions :: forall <range :: c -> Bool>.
      DomanialInsertion <range> b c -> DomanialInsertion a b
      -> DomanialInsertion <range> a c @-}
composeInsertions
  :: DomanialInsertion b c
  -> DomanialInsertion a b
  -> DomanialInsertion a c
composeInsertions second first =
  DomanialInsertion
    (composeInsertionMap second first)
    (composePartialInverses (preimage first) (preimage second))
    (composeInsertionRoundTrip second first)

-- | Observe composition through the exposed interface, including arbitrary
-- inverse lookups outside the forward image.
-- ALIGN: INSERTION-COMPOSITION-APPLY.
{-@ composeInsertionsApply :: second:DomanialInsertion b c
      -> first:DomanialInsertion a b -> value:a
      -> {applyInsertion (composeInsertions second first) value
           == applyInsertion second (applyInsertion first value)} @-}
composeInsertionsApply :: DomanialInsertion b c -> DomanialInsertion a b -> a -> ()
composeInsertionsApply _ _ _ = ()

-- ALIGN: INSERTION-COMPOSITION-PREIMAGE-NOTHING.
{-@ composeInsertionsPreimageNothing :: second:DomanialInsertion b c
      -> first:DomanialInsertion a b
      -> value:{c | preimage second value == Nothing}
      -> {preimage (composeInsertions second first) value == Nothing} @-}
composeInsertionsPreimageNothing :: DomanialInsertion b c -> DomanialInsertion a b -> c -> ()
composeInsertionsPreimageNothing _ _ _ = ()

-- ALIGN: INSERTION-COMPOSITION-PREIMAGE-JUST.
{-@ composeInsertionsPreimageJust :: second:DomanialInsertion b c
      -> first:DomanialInsertion a b -> value:c
      -> middle:{b | preimage second value == Just middle}
      -> {preimage (composeInsertions second first) value == preimage first middle} @-}
composeInsertionsPreimageJust :: DomanialInsertion b c -> DomanialInsertion a b -> c -> b -> ()
composeInsertionsPreimageJust _ _ _ _ = ()

{-@ reflect identityMap @-}
identityMap :: a -> a
identityMap value = value

{-@ reflect identityPreimage @-}
identityPreimage :: a -> Maybe a
identityPreimage value = Just value

{-@ reflect identityRoundTrip @-}
{-@ identityRoundTrip :: value:a ->
      {proof:() | identityPreimage (identityMap value) == Just value} @-}
-- ALIGN: INSERTION-IDENTITY-ROUNDTRIP.
identityRoundTrip :: a -> ()
identityRoundTrip _ = ()

-- ALIGN: INSERTION-IDENTITY.
{-@ reflect identityInsertion @-}
identityInsertion :: DomanialInsertion a a
identityInsertion = DomanialInsertion identityMap identityPreimage identityRoundTrip

-- | The public identity law does not require clients to unfold private helpers.
{-@ identityInsertionApply :: value:a -> {applyInsertion identityInsertion value == value} @-}
identityInsertionApply :: a -> ()
identityInsertionApply _ = ()

{-@ reflect pullbackUnrank @-}
-- ALIGN: INSERTION-PULLBACK-UNRANK.
pullbackUnrank :: Dominion b -> DomanialInsertion a b -> Natural -> Maybe a
pullbackUnrank target insertion valueRank =
  case unrank target valueRank of
    Nothing -> Nothing
    Just root -> preimage insertion root

{-@
pullbackRoundTrip
  :: target:Dominion b
  -> insertion:DomanialInsertion a b
  -> value:a
  -> {proof:() | pullbackUnrank target insertion
       (rankImage target insertion value) == Just value}
@-}
-- ALIGN: INSERTION-PULLBACK-ROUNDTRIP.
pullbackRoundTrip :: Dominion b -> DomanialInsertion a b -> a -> ()
pullbackRoundTrip target insertion value =
  dominionCoherence target (applyInsertion insertion value) `seq` insertionLeftInverse insertion value

-- | Induce a source ranking. Its unranking retains the arbitrary off-image
-- behavior permitted by Dominion's round-trip contract.
-- ALIGN: INSERTION-PULLBACK-DOMINION.
-- ALIGN: INSERTION-PULLBACK-INTERPRETATION.
pullbackDominion :: Dominion b -> DomanialInsertion a b -> Dominion a
pullbackDominion target insertion =
  dominion (rankImage target insertion) (pullbackUnrank target insertion)
    (pullbackRoundTrip target insertion)

-- | Encode an insertion's image using the target Dominion's ranks.
{-@ reflect rankImage @-}
-- ALIGN: INSERTION-RANK-IMAGE.
rankImage :: Dominion b -> DomanialInsertion a b -> a -> Natural
rankImage valueDominion insertion value =
  rank valueDominion (applyInsertion insertion value)

-- | Neither unranking nor a left inverse is required to reject values
-- outside its image. Check the resulting candidate against the requested rank.
{-@ reflect rankImagePreimage @-}
-- ALIGN: INSERTION-RANK-PREIMAGE.
rankImagePreimage :: Dominion b -> DomanialInsertion a b -> Natural -> Maybe a
rankImagePreimage valueDominion insertion valueRank =
  case unrank valueDominion valueRank of
    Nothing -> Nothing
    Just rootDatum -> case preimage insertion rootDatum of
      Nothing -> Nothing
      Just candidate ->
        if rankImage valueDominion insertion candidate == valueRank
          then Just candidate
          else Nothing

-- ALIGN: INSERTION-RANK-PACKAGE.
-- ALIGN: INSERTION-RANK-IMAGE-EQUIV.
-- ALIGN: INSERTION-RANK-IMAGE-EQUIV-RANK.
{-@ reflect rankImageInsertion @-}
{-@ rankImageInsertion :: valueDominion:Dominion b -> insertion:DomanialInsertion a b
      -> {result:DomanialInsertion a Natural |
           applyInsertion result == rankImage valueDominion insertion
           && preimage result == rankImagePreimage valueDominion insertion} @-}
rankImageInsertion :: Dominion b -> DomanialInsertion a b -> DomanialInsertion a Natural
rankImageInsertion valueDominion insertion =
  DomanialInsertion
    (rankImage valueDominion insertion)
    (rankImagePreimage valueDominion insertion)
    (rankImageRoundTrip valueDominion insertion)

-- ALIGN: INSERTION-RANK-ROUNDTRIP.
{-@ reflect rankImageRoundTrip @-}
{-@
rankImageRoundTrip
  :: valueDominion:Dominion b
  -> insertion:DomanialInsertion a b
  -> value:a
  -> {proof:() | rankImagePreimage valueDominion insertion
       (rankImage valueDominion insertion value) == Just value}
@-}
rankImageRoundTrip :: Dominion b -> DomanialInsertion a b -> a -> ()
rankImageRoundTrip valueDominion insertion value =
  dominionCoherence valueDominion (applyInsertion insertion value) `seq` insertionLeftInverse insertion value

-- ALIGN: INSERTION-RANK-SOUND.
{-@
rankImagePreimageSound
  :: valueDominion:Dominion b
  -> insertion:DomanialInsertion a b
  -> valueRank:Natural
  -> {value:a | rankImagePreimage valueDominion insertion valueRank == Just value}
  -> {proof:() | rankImage valueDominion insertion value == valueRank}
@-}
rankImagePreimageSound :: Dominion b -> DomanialInsertion a b -> Natural -> a -> ()
rankImagePreimageSound valueDominion insertion valueRank _ =
  case unrank valueDominion valueRank of
    Nothing -> ()
    Just rootDatum -> case preimage insertion rootDatum of
      Nothing -> ()
      Just _ -> ()
