{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

module Main (main) where

import Atlas.Witness (atlasWitnessData, withAtlasWitnessData)
import Atlas
import qualified Atlas.Ownership as AtlasOwnership
import Atlas.Materialization (atlasHomSize)
import Atlas.Morphism (composeAtlasMorphismActions, identityAtlasMorphismAction)
import Atlas.Presheaf (presheafCompose)
import qualified Atlas.Morphism.Complete as MorphismComplete
import qualified Atlas.Morphism.Data as MorphismData
import AtlasExtent
import AtlasConfederation
import AtlasFederation
import AtlasMapFederation
import qualified EllipsisNatural
import NaturalEncoding (encodeNaturalList, pairNatural)
import NaturalRange (upwards)
import qualified ValuedNaturalRange as Valued
import qualified RangeFederation as RangeFamily
import AtlasHorizontalSum
import EmptyAtlas
import AtlasCoveredPageElement
import AtlasMap
import AtlasMerge
import qualified AtlasMerge.Data as Merge (AtlasMergeDatum (..))
import AtlasSequence
import qualified AtlasSequence.Data as SequenceData
import qualified MapOperators.ConcatOperator as ConcatOperator
import AtlasTransposal
import qualified AtlasTransposal.Action as TransposalAction
import qualified AtlasTransposal.Element as TransposalElement
import qualified AtlasTransposal.Element.Reindex as TransposalReindex
import qualified AtlasTransposal.Element.Ownership as OwnedTransposal
import qualified AtlasTransposal.Objects.Index as IndexedObject
import qualified AtlasTransposal.Objects.Order as IndexedOrder
import qualified AtlasTransposal.Objects.Preimage as IndexedInverse
import qualified DomanialInclusion.Preimage as DomanialPreimage
import AtlasTransversal
import qualified AtlasTransversal.Image as TransversalImage
import qualified AtlasTransversal.Image.Payload as TransversalPayload
import qualified AtlasTransversal.Image.Materialized as MaterializedImage
import qualified AtlasTransversal.Image.Symbolic as SymbolicImage
import AtlasTransversalMap
import AtlasTerritory
import Chain
import ChainedDominionAtlas
import qualified ChainedDominionAtlas.Coverage as ChainedCoverage
import qualified ChainedDominionAtlas.Coalition as ChainedCoalition
import qualified ChainedDominionAtlas.Data as ChainedData
import Control.Monad (forM_)
import Charter
import qualified Charter.Map.Insertion as CharterMapInsertion
import qualified Charter.Unit.Ordered as CharterUnit
import qualified Charter.Unit.Transversal as CharterUnitTransversal
import Coalition
import qualified Coalition.Element as CoalitionElement
import qualified Consolidation.Ordered as Ordered
import Consolidation
import qualified Control.Category as Category
import qualified Control.Exception as Exception
import Data.Kind (Type)
import DataTransformation
import DataTransformationMap
import DataTransversal
import DatraOrdinal
import DomanialInclusion
import DomanialInclusion.ComponentInverse (withDomanialComponentInverse)
import DomanialInclusion.Components (dominionComponentInverse)
import DomanialInsertion
import Dominion
import Expedition
import Folio
import HorizontalSum
import HorizontalSum.Syntax
import Navigation
import PageElements
import qualified PageElements.Ownership as OwnedPageElement
import qualified PageElements.Structure as RawPageElement
import qualified PageElements.TraceChain as TraceChain
import Pagination
import Numeric.Natural (Natural)
import qualified OrdinalEnumeration as Enumeration
import qualified OrdinalSequence as Sequence
import OrderedAtlasTransposal
import RankedDominionAtlas
import StableAtlasTransversal
import StableConfederalData
import StableConfederalDataKleisli
import qualified StableConfederalDataKleisli.Syntax as Kleisli
import StableConfederalDataMonoidal
import StableDataTransversal
import TotalAtlasMap

import Data.Maybe (isJust, isNothing)
import Data.Coerce (coerce)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Void (Void, absurd)
import Hedgehog qualified as H
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import System.Timeout (timeout)
import Test.Tasty (TestTree, defaultMain, testGroup)
import Test.Tasty.Hedgehog (testProperty)
import Test.Tasty.HUnit (assertBool, testCase)

main :: IO ()
main = defaultMain testTree

testTree :: TestTree
testTree =
  testGroup "Datra core"
    [ testGroup "examples"
        [ testCase "identity insertion" testIdentityInsertion
        , testCase "ordinal enumeration" testDatraOrdinalEnumeration
        , testCase "chained dominion atlas" testChainedDominionAtlas
        , testCase "canonical chained dominion atlas" testCanonicalChainedAtlas
        , testCase "ranked dominion atlas" testRankedDominionAtlas
        , testCase "ranked dominion rejects off-image decoding" testRankedDominionOffImage
        , testCase "spine" testSpine
        , testCase "chain sum" testChainSum
        , testCase "consolidation" testConsolidation
        , testCase "consolidation sum" testConsolidationSum
        , testCase "consolidation transport" testConsolidationTransport
        , testCase "folio" testFolio
        , testCase "stored folio occurrences and cardinality" testStoredFolioConvention
        , testCase "native trace consolidation" testNativeTraceConsolidation
        , testCase "page elements" testPageElements
        , testCase "owned page elements" testOwnedPageElements
        , testCase "atlas owned elements" testAtlasOwnedElements
        , testCase "owning transposal elements" testOwnedTransposalElements
        , testCase "page lookup owning folio" testPageLookupOwner
        , testCase "pagination" testPagination
        , testCase "atlas" testAtlas
        , testCase "empty atlas" testEmptyAtlas
        , testCase "atlas cell membership" testAtlasMembership
        , testCase "atlas merge" testAtlasMerge
        , testCase "atlas merge origin ranks" testAtlasMergeOriginRanks
        , testCase "atlas merge unequal depths" testAtlasMergeUnequalDepths
        , testCase "atlas merge common-page order" testAtlasMergeCommonPage
        , testCase "atlas merge normalized naturality" testAtlasMergeNaturality
        , testCase "atlas merge raw arrows cannot cross member boundaries" testAtlasMergeRawArrows
        , testCase "atlas merge rejects off-image unranking" testAtlasMergeOffImageUnrank
        , testCase "atlas merge transfinite pages" testAtlasMergeTransfinitePages
        , testCase "atlas merge chosen preimages" testAtlasMergeChosenPreimages
        , testCase "atlas sequence merge origin ranks" testAtlasSequenceOriginRanks
        , testCase "atlas sequence selects the owning decoder" testAtlasSequenceSelection
        , testCase "atlas sequence transfinite pages" testAtlasSequenceTransfinitePages
        , testCase "atlas sequence raw arrows cannot cross member boundaries" testAtlasSequenceRawArrows
        , testCase "atlas sequence compares at the common page" testAtlasSequenceCommonPage
        , testCase "atlas sequence unequal member depths" testAtlasSequenceUnequalDepths
        , testCase "concatenation owning transposal" testConcatOwningTransposal
        , testCase "atlas confederation" testAtlasConfederation
        , testCase "atlas confederation finite realization" testAtlasConfederationRealization
        , testCase "atlas federation" testAtlasFederation
        , testCase "atlas federation range tags and stored operand" testRangeAtlasOperand
        , testCase "atlas map" testAtlasMap
        , testCase "total atlas map accepted final region" testTotalAtlasMap
        , testCase "navigation and expedition" testNavigationAndExpedition
        , testCase "data transformation map" testDataTransformationMap
        , testCase "restricted data transformations" testRestrictedDataTransformations
        , testCase "horizontal sum survey lookups" testSurveyLookups
        , testCase "forget stable confederal data" testForgetStableConfederalData
        , testCase "stable confederal Fubini" testStableConfederalFubini
        , testCase "stable confederal Kleisli syntax" testStableConfederalKleisliSyntax
        , testCase "charter" testCharter
        , testCase "charter canonicalizes duplicate decoder codes" testCharterCanonicalCodes
        , testCase "charter rejects false inverse candidates" testCharterPartialInverse
        , testCase "charter counit rejects uncovered inverse" testCharterCounitUncoveredInverse
        , testCase "charter counit preserves occurrence order" testCharterCounitOrder
        , testCase "charter map rejects uncovered source inverse" testCharterMapUncoveredInverse
        , testCase "ordered atlas transposal" testOrderedAtlasTransposal
        , testCase "transposal action composition across witness eliminations" testTransposalActionWitnessComposition
        , testCase "transposal target witness through nested syntax" testTransposalTargetWitness
        , testCase "atlas transversal" testAtlasTransversal
        , testCase "stable atlas transversal" testStableAtlasTransversal
        , testCase "coalition" testCoalition
        , testCase "coalition canonicalizes duplicate decoder codes" testCoalitionCanonicalCodes
        , testCase "domanial inclusion" testDomanialInclusion
        , testCase "domanial inclusion retains the raw decoder" testDomanialDecoder
        , testCase "domanial inclusion rejects uncovered inverse" testDomanialInclusionUncoveredInverse
        ]
    , testGroup "properties"
        [ testProperty "finite ordinals round-trip naturals" propFiniteOrdinalRoundTrip
        , testProperty "ordinal construction is canonical" propOrdinalCanonical
        , testProperty "ordinal ranks round-trip" propOrdinalRankRoundTrip
        , testProperty "finite-tail splitting reconstructs ordinals" propSplitFiniteTail
        , testProperty "spine positions round-trip" propSpineRoundTrip
        , testProperty "identity insertions round-trip" propIdentityInsertion
        ]
    ]

checkedIdentity :: DomanialInsertion Bool Bool
checkedIdentity = domanialInsertion id Just (const ())

assert :: String -> Bool -> IO ()
assert = assertBool

propFiniteOrdinalRoundTrip :: H.Property
propFiniteOrdinalRoundTrip = H.property $ do
  value <- H.forAll (Gen.integral (Range.linear 0 1000000))
  naturalAtOrdinal (finiteOrdinal value) H.=== Just value

propOrdinalCanonical :: H.Property
propOrdinalCanonical = H.property $ do
  coefficients <- H.forAll
    (Gen.list (Range.linear 0 8) (Gen.integral (Range.linear 0 1000)))
  ordinalCoefficients (ordinal coefficients)
    H.=== dropWhile (== 0) coefficients

propOrdinalRankRoundTrip :: H.Property
propOrdinalRankRoundTrip = H.property $ do
  width <- H.forAll (Gen.integral (Range.linear 1 6))
  code <- H.forAll (Gen.integral (Range.linear 0 100000))
  (ordinalAtNaturalRank width code >>= naturalRankOfOrdinal width)
    H.=== Just code

propSplitFiniteTail :: H.Property
propSplitFiniteTail = H.property $ do
  coefficients <- H.forAll
    (Gen.list (Range.linear 0 8) (Gen.integral (Range.linear 0 1000)))
  let value = ordinal coefficients
      (prefix, finiteTail) = splitFiniteTail value
  addOrdinals prefix (finiteOrdinal finiteTail) H.=== value

propSpineRoundTrip :: H.Property
propSpineRoundTrip = H.property $ do
  value <- H.forAll (Gen.integral (Range.linear 0 1000000))
  chainObjectAt (chainIndexOf spine value) H.=== value

propIdentityInsertion :: H.Property
propIdentityInsertion = H.property $ do
  value <- H.forAll (Gen.integral (Range.linear 0 1000000))
  let insertion = identityInsertion :: DomanialInsertion Natural Natural
  applyInsertion insertion value H.=== value
  preimage insertion value H.=== Just value

testDatraOrdinalEnumeration :: IO ()
testDatraOrdinalEnumeration = do
  let codes = [0 .. 100]
      roundTrips width code =
        (ordinalAtNaturalRank width code
          >>= naturalRankOfOrdinal width) == Just code
  assert "bounded ordinal enumeration round-trips natural ranks"
    (and [roundTrips width code | width <- [1 .. 4], code <- codes])
  assert "width zero admits exactly code zero and the zero ordinal"
    ( ordinalAtNaturalRank 0 0 == Just (finiteOrdinal 0)
      && ordinalAtNaturalRank 0 1 == Nothing
      && naturalRankOfOrdinal 0 (finiteOrdinal 0) == Just 0
    )
  assert "fixed-width enumeration rejects its first excluded ordinal"
    (all (\width -> isNothing (naturalRankOfOrdinal width (omegaPower width))) [0 .. 4])
  let increasing = zip [0 :: Int ..] [[], [1], [1000], [1, 0], [1, 1], [1, 10], [2, 0], [1, 0, 0]]
  assert "Ord and strict comparison use canonical width before lexicographic order"
    (and [ compare left right == compare i j && ordinalLT left right == (i < j)
         | (i, xs) <- increasing, (j, ys) <- increasing
         , let left = ordinal (0 : xs), let right = ordinal ys ])
  assert "omegaPower constructs the expected finite hierarchy"
    ( omegaPower 0 == finiteOrdinal 1
      && omegaPower 1 == omega
      && omegaPower 2 == ordinal [1, 0, 0]
    )
  let omegaPlusOne = addOrdinals omega (finiteOrdinal 1)
  assert "finite-tail splitting preserves the transfinite base"
    (splitFiniteTail (ordinal [2, 3]) == (ordinal [2, 0], 3))
  assert "ordinal addition is ordered"
    ( addOrdinals omegaPlusOne omega == ordinal [2, 0]
      && addOrdinals omega omegaPlusOne == ordinal [2, 1]
    )
  assert "ordinal multiplication is ordered"
    ( multiplyOrdinals omegaPlusOne omega == ordinal [1, 0, 0]
      && multiplyOrdinals omega omegaPlusOne == ordinal [1, 1, 0]
    )
  assert "finite ordinal exponentiation uses ordinal multiplication"
    ( powerOrdinal omegaPlusOne 0 == finiteOrdinal 1
      && powerOrdinal omegaPlusOne 2 == ordinal [1, 1, 1]
    )
  assert "ordinal comparison helpers agree with strict ordering"
    ( ordinalLT (finiteOrdinal 2) omega
      && ordinalLTE (finiteOrdinal 2) omega
      && ordinalGT omega (finiteOrdinal 2)
      && ordinalGTE omega (finiteOrdinal 2)
      && ordinalLTE omega omega
      && ordinalGTE omega omega
    )

testEmptyAtlas :: IO ()
testEmptyAtlas =
  emptyAtlas $ \valueAtlas ->
    assert "the empty Atlas has one empty page"
      (atlasCardinality valueAtlas == 1)

testIdentityInsertion :: IO ()
testIdentityInsertion = do
  let insertion = identityInsertion :: DomanialInsertion Natural Natural
  assert "identity insertion applies forward"
    (map (applyInsertion insertion) [0, 1, 2] == [0, 1, 2])
  assert "identity insertion computes preimages"
    (map (preimage insertion) [0, 1, 2]
      == map Just [0, 1, 2])
  assert "checked smart constructor applies forward"
    (applyInsertion checkedIdentity True)

  let naturals = dominion id Just (const ())
      boolInsertion =
        domanialInsertion
          (\value -> if value then 4 else 2)
          (\value ->
            case value of
              2 -> Just False
              4 -> Just True
              _ -> Nothing)
          (const ())
      bools = pullbackDominion naturals boolInsertion
  assert "an insertion pulls its target dominion back to its source"
    ( rank bools False == 2
      && rank bools True == 4
      && unrank bools 2 == Just False
      && unrank bools 4 == Just True
      && isNothing (unrank bools 3)
    )

-- With the two natural ranks below, a raw record can have the input
-- datum and the other rank. The public stable map and its hom projection
-- must agree on which field is used, including a failed lookup.
checkDominionTraversal
  :: Atlas a s d o f
  -> AtlasMap (AtlasObject a s d)
  -> (forall src. DominionAtlas src () -> DomanialInsertion () Natural
        -> StableAtlasTransversal (DominionAtlasObject src ()) (AtlasObject a s d))
  -> (CoalitionElement.CoalitionData a s d -> Natural)
  -> Natural -> Natural -> IO ()
checkDominionTraversal target targetMap assemble select input other =
  withDominionAtlas unitDominion $ \source ->
  OwnedPageElement.withOriginPageElement (atlasPageElements target) $ \owned -> do
    let origin = OwnedPageElement.ownedPageElement owned
        values = atlasDataAt target origin
        sourceAtlas = dominionAtlas source
        witness = atlasWitness target
        exact n = if n == input then Just () else Nothing
    case (unrank values input, unrank values other) of
      (Just datum, Just offDatum) -> do
        let offWitness = atlasMapCoversDatum targetMap origin offDatum
            off = CoalitionElement.coalitionElement target owned offDatum offWitness
            mismatched = CoalitionElement.coalitionElement target owned datum offWitness
            datumRank element = withCoalitionElement element $ \cell value ->
              rank (atlasDataAt target cell) value
        assert "the raw traversal target has different stored and cached ranks"
          (datumRank mismatched == input && coalitionElementRank mismatched == other
            && not (CoalitionElement.coalitionElementValid target mismatched)
            && CoalitionElement.coalitionElementValid target off)
        forM_ [exact, const (Just ())] $ \decode -> do
          let arrow = assemble source (domanialInsertion (const input) decode (const ()))
              viaHom = domIncToCoa source witness arrow
              image = applyInsertion viaHom ()
              recover element = do
                let expected = decode (select element)
                    raw = stableCoalitionRawPreimage arrow element
                assert "the stable inverse and hom inverse preserve the original lookup"
                  (preimage viaHom element == expected
                    && fmap (CoalitionElement.coalitionElementValid sourceAtlas) raw ==
                         fmap (const True) expected)
          assert "the assembled traversal retains the input datum at the target origin"
            (CoalitionElement.coalitionElementValid target image
              && datumRank image == input && coalitionElementRank image == input
              && withCoalitionElement image (\cell _ -> sameOccurrenceObservations cell origin))
          mapM_ recover [image, off, mismatched]
          withPageElement (atlasOriginCell sourceAtlas) $ \sourceCell ->
            withDomanialComponentInverse
              (dominionComponentInverse source witness arrow (RawPageElement.SomePageElement sourceCell)) $
              \from to accepts backward _ -> do
                assert "the component keeps both owning origins"
                  (sameOccurrenceObservations sourceCell from && sameOccurrenceObservations origin to)
                forM_ [input, other] $ \n ->
                  case unrank (atlasDataAt target to) n of
                    Just value -> assert "the component preserves the supplied datum inverse"
                      (accepts value && fmap dominionCellDataValue (backward value) == decode n)
                    Nothing -> fail "missing traversal component datum"
      _ -> fail "missing traversal origin datum"

unitDominion :: Dominion ()
unitDominion = dominion (const 0) (\n -> if n == 0 then Just () else Nothing) (const ())

testRankedDominionAtlas :: IO ()
testRankedDominionAtlas =
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  withDominionAtlas (dominion id Just (const ())) $ \sourceOwner -> do
  let valueAtlas = rankedDominionAtlas ranked
      selectedRanks :: [Natural]
      selectedRanks = [0, 1, 7, 1000]
      regionAt valueRank = do
        index <- pageElementIndex
          (atlasPageElements valueAtlas) 1 (finiteOrdinal valueRank)
        pure $ withPageElement (pageElement index) $ \region ->
          let regionDominion = atlasDataAt valueAtlas region
          in isJust (unrank regionDominion 0)
              && isNothing (unrank regionDominion 1)
  assert "a ranked dominion Atlas has an extent and a final rank page"
    (atlasCardinality valueAtlas == 2)
  assert "every natural rank selects one singleton final region"
    (map regionAt selectedRanks
      == map (const (Just True)) selectedRanks)
  withPageElement (atlasOriginCell valueAtlas) $ \origin ->
    withPageElement (lastPageElement (atlasPageElements valueAtlas) (chainIndexOf spine 1)) $ \region ->
      case (unrank (atlasDataAt valueAtlas origin) 1, unrank (atlasDataAt valueAtlas region) 0) of
        (Just extentDatum, Just regionDatum) -> do
          assert "ranked extent membership rejects region-tagged data"
            (atlasAcceptsDatum valueAtlas origin extentDatum
              && not (atlasAcceptsDatum valueAtlas origin (coerce regionDatum)))
          assert "ranked region membership rejects extent-tagged data"
            (atlasAcceptsDatum valueAtlas region regionDatum
              && not (atlasAcceptsDatum valueAtlas region (coerce extentDatum)))
          withPageElement (lastPageElement (atlasPageElements valueAtlas) (chainIndexOf spine 2)) $ \other ->
            assert "ranked region membership rejects data at another rank"
              (not (atlasAcceptsDatum valueAtlas other (coerce regionDatum)))
        _ -> fail "Ranked Dominion lost a populated cell"
  checkDominionTraversal valueAtlas (rankedDominionAtlasMap ranked)
    (\source -> rankedDominionInsertionTraversal source ranked) coalitionElementRank 0 1
  assert "ranked dominion coalition elements retain target ranks"
    (coalitionElementRank
      (rankedDominionCoalitionElement ranked 37) == 37)
  let included = dominionAtlas sourceOwner
      traversal = rankedDominionInsertionTraversal sourceOwner ranked identityInsertion
      coalitionMap = stableCoalitionMap
        included valueAtlas traversal
      sourceElement = dominionCoalitionElement sourceOwner 7
  assert "coalition inverses recover images across different folio depths"
    (preimage coalitionMap (applyInsertion coalitionMap sourceElement) == Just sourceElement)
  let double = domanialInsertion (* 2)
        (\value -> if even value then Just (value `div` 2) else Nothing)
        (const ())
      composed = composeStableAtlasTransversals traversal
        (dominionMap sourceOwner sourceOwner double)
      composedMap = stableCoalitionMap
        included valueAtlas composed
      targetElement = applyInsertion composedMap sourceElement
  assert "composed coalition maps preserve their supplied inverses"
    (coalitionElementRank targetElement == 14
      && preimage composedMap targetElement == Just sourceElement)
  -- Coalition equality observes only the cached origin rank. Compare the
  -- dependent pair and both caches at the actual owner of the covered image.
  let underlying = stableAtlasTransversalTransversal composed
      -- Canonicality searches earlier witness codes. The first nonzero
      -- source distinguishes doubling from identity at minimal cost.
      sample = dominionCoalitionElement sourceOwner 1
  CoalitionElement.withMappedCoalitionCoveredImage included underlying sample $ \owner covered -> do
    let observe image = withCoalitionElement image $ \occurrence datum ->
          ( CoalitionElement.coalitionElementValid owner image
          , pageElementPage occurrence
          , pageElementPosition occurrence
          , rank (atlasDataAt owner occurrence) datum
          , CoalitionElement.coalitionElementCode image
          , coalitionElementRank image
          )
        expectedCode = CoalitionElement.coalitionElementCode (rankedDominionCoalitionElement ranked 2)
        expected = (True, 0, finiteOrdinal 0, 2, expectedCode, 2)
        viaHom = applyInsertion (domIncToCoa sourceOwner (atlasWitness valueAtlas) composed) 1
        images = [ CoalitionElement.coalitionFromCovered owner covered
                 , CoalitionElement.mapCoalitionElement included underlying sample
                 , applyInsertion composedMap sample, viaHom ]
    assert "covered, raw, stable and hom actions retain the complete ranked coalition"
      (coveredPageElementValid owner covered
        && coverageWitnessOriginRank (atlasCoveredPageElementWitness covered) == 2
        && all ((== expected) . observe) images)
  assert "composed coalition inverses reject values outside the image"
    (isNothing (preimage composedMap (rankedDominionCoalitionElement ranked 3)))
  let roundingDouble = domanialInsertion (* 2) (Just . (`div` 2)) (const ())
      roundingComposed = composeStableAtlasTransversals traversal
        (dominionMap sourceOwner sourceOwner roundingDouble)
      roundingMap = stableCoalitionMap
        included valueAtlas roundingComposed
  assert "composed coalition inverses retain supplied successful off-image lookups"
    (preimage roundingMap (rankedDominionCoalitionElement ranked 3)
      == Just (dominionCoalitionElement sourceOwner 1))
  let coalitionSamples = [0, 1, 3]
  CoalitionElement.withMappedCoalitionAction included underlying $ \owner forward -> do
      assert "the complete coalition operation retains the final owner's folio"
        (atlasCardinality owner == 2)
      mapM_ (\value -> do
        let image = forward (dominionCoalitionElement sourceOwner value)
        assert "one coalition operation certifies distinct inputs for the same target"
          (CoalitionElement.coalitionElementValid owner image
            && coalitionElementRank image == 2 * value)) coalitionSamples
  CoalitionElement.withMappedCoalitionAction included identityAtlasTransversal $ \owner forward ->
    mapM_ (\value -> do
      let source = dominionCoalitionElement sourceOwner value
          image = forward source
      assert "the identity coalition operation retains its source owner and canonical code"
        (atlasCardinality owner == 1
          && CoalitionElement.coalitionElementValid owner image
          && CoalitionElement.coalitionElementCode image == CoalitionElement.coalitionElementCode source
          && coalitionElementRank image == value)) coalitionSamples
  let observePreimage :: Atlas a s d o f -> CoalitionElement.CoalitionData a s d
        -> (Bool, Natural, Bool)
      observePreimage owner recovered =
        ( CoalitionElement.coalitionElementValid owner recovered
        , coalitionElementRank recovered
        , withCoalitionElement recovered $ \source _ ->
            withPageElement (atlasOriginCell owner) $ \origin ->
              pageElementPage source == pageElementPage origin
                && pageElementPosition source == pageElementPosition origin
        )
  assert "the identity coalition inverse retains its caller's owner"
    (withStableAtlasTransversalCoalitionPreimage included identityStableAtlasTransversal
      sourceElement observePreimage == Just (True, 7, True))
  assert "a primitive coalition inverse retains its source owner across folio depths"
    (withStableAtlasTransversalCoalitionPreimage valueAtlas traversal
      (applyInsertion coalitionMap sourceElement) observePreimage == Just (True, 7, True))
  assert "a composed coalition inverse retains the recovered canonical source"
    (withStableAtlasTransversalCoalitionPreimage valueAtlas composed
      targetElement observePreimage == Just (True, 7, True))
  assert "the owned coalition inverse retains composed lookup failure"
    (isNothing (withStableAtlasTransversalCoalitionPreimage valueAtlas composed
      (rankedDominionCoalitionElement ranked 3) observePreimage))

testRankedDominionOffImage :: IO ()
testRankedDominionOffImage =
  withRankedDominionAtlas sparse $ \ranked -> do
    let valueAtlas = rankedDominionAtlas ranked
        occupied position = do
          index <- pageElementIndex (atlasPageElements valueAtlas) 1 (finiteOrdinal position)
          pure $ withPageElement (pageElement index) $ \region ->
            isJust (unrank (atlasDataAt valueAtlas region) 0)
    assert "enumeration preserves decoder aliases while checked lookup rejects them"
      (map (elementAt (embed sparse)) [2, 3] == [Just 1, Just 1]
        && map (lookupRank sparse) [2, 3] == [Just 1, Nothing])
    assert "enumeration and checked lookup preserve missing candidates"
      (isNothing (elementAt (embed strict) 3) && isNothing (lookupRank strict 3))
    assert "a ranked region accepts only a candidate at its forward rank"
      (map occupied [0, 1, 2, 3, 4] == map Just [True, False, True, False, True])
    assert "ranked coverage keeps the source ranking after decoder validation"
      (coalitionElementRank (rankedDominionCoalitionElement ranked 7) == 14)
  where
    sparse :: Dominion Natural
    sparse = dominion (* 2) (Just . (`div` 2)) (const ())
    strict :: Dominion Natural
    strict = dominion (* 2) (\n -> if even n then Just (n `div` 2) else Nothing) (const ())

-- Rank and chain order deliberately disagree. The fixed recipe must preserve both.
data ChainedSample = FirstInChain | FirstInDominion deriving Eq

instance CanonicalChainedDominion ChainedSample where
  canonicalChainedDominion _ =
    (FirstInChain, reindexChain (const True) boolChain atPosition (== FirstInDominion)
       (const ()) (const ()), dominion sampleRank byRank (const ()))
    where
      atPosition False = FirstInChain
      atPosition True = FirstInDominion
      sampleRank FirstInDominion = 0
      sampleRank FirstInChain = 1
      byRank 0 = Just FirstInDominion
      byRank 1 = Just FirstInChain
      byRank _ = Nothing

testCanonicalChainedAtlas :: IO ()
testCanonicalChainedAtlas = do
  let owner = canonicalChainedDominionAtlas @ChainedSample
      final = lastChain (atlasFolio (chainedDominionAtlas owner))
  assert "the canonical final page follows the supplied chain"
    (map (chainLookup final . finiteOrdinal) [0, 1, 2] ==
      [Just FirstInChain, Just FirstInDominion, Nothing])
  withAtlasMapExtent (chainedDominionAtlasMap owner) $ \_ _ extent covers ->
    assert "the canonical map covers each datum in Dominion rank order"
      (map (fmap (\datum -> covers datum `seq` ChainedData.cellValue datum) . unrank extent) [0, 1, 2] ==
        [Just FirstInDominion, Just FirstInChain, Nothing])

testChainedDominionAtlas :: IO ()
testChainedDominionAtlas = do
  let selectedDominion =
        dominion
          id
          (\valueRank ->
            if valueRank == 3 || valueRank == 4
              then Just valueRank
              else Nothing)
          (const ())
      selectedChain =
        chain
          (finiteOrdinal 2)
          (finiteOrdinal . subtract 3)
          (\position -> do
            offset <- naturalAtOrdinal position
            if offset < 2 then Just (3 + offset) else Nothing)
          (const ())
          (\_ _ -> ())
          (const ())
  withChainedDominionAtlas 3 selectedChain selectedDominion $ \owner -> do
    let valueAtlas = chainedDominionAtlas owner
        finalContains position =
          case pageElementIndex
            (atlasPageElements valueAtlas) 1 (finiteOrdinal position) of
              Just _ -> True
              Nothing -> False
    checkDominionTraversal valueAtlas (chainedDominionAtlasMap owner)
      (\source i -> chainedDominionInsertionTraversal owner i source)
      ChainedCoalition.chainedCoalitionValue 3 4
    assert "a chained dominion Atlas uses the supplied finite order type"
      ( atlasCardinality valueAtlas == 2
        && finalContains 0
        && finalContains 1
        && not (finalContains 2)
      )
    withPageElement (atlasOriginCell valueAtlas) $ \origin -> do
      assert "the chained extent rejects region-tagged data"
        (atlasAcceptsDatum valueAtlas origin (ChainedData.ChainedDominionExtentDatum 3)
          && not (atlasAcceptsDatum valueAtlas origin (ChainedData.ChainedDominionRegionDatum 3)))
      mapM_ (\selected -> do
        let element = chainedDominionCoalitionElement owner selected
            rebuilt = chainedDominionCoalitionElement owner (ChainedCoalition.chainedCoalitionValue element)
        assert "chained coalition construction retains its value and canonical origin"
          (ChainedCoalition.chainedCoalitionValue element == selected
            && CoalitionElement.coalitionElementValid valueAtlas element
            && withPageElement (CoalitionElement.coalitionElementSource element)
              (\source -> pageElementPage source == 0 && cellTraceValid valueAtlas source))
        assert "chained coalition reconstruction retains both canonical caches"
          (CoalitionElement.coalitionElementCode rebuilt == CoalitionElement.coalitionElementCode element
            && coalitionElementRank rebuilt == coalitionElementRank element)) [3, 4]
      let selectedInsertion = domanialInsertion (const 3)
            (\value -> if value == 3 then Just () else Nothing) (const ())
          coalitionInsertion = ChainedCoalition.chainedCoalitionInsertion owner selectedInsertion
          permissiveInsertion = domanialInsertion (const 3) (const (Just ())) (const ())
          permissiveCoalition = ChainedCoalition.chainedCoalitionInsertion owner permissiveInsertion
          offImage = chainedDominionCoalitionElement owner 4
      assert "chained coalition insertion preserves successful and failed inverse lookups"
        (ChainedCoalition.chainedCoalitionValue (applyInsertion coalitionInsertion ()) == 3
          && preimage coalitionInsertion (chainedDominionCoalitionElement owner 3) == Just ()
          && isNothing (preimage coalitionInsertion offImage))
      assert "equal forward maps can carry different off-image inverses"
        (ChainedCoalition.chainedCoalitionValue (applyInsertion permissiveCoalition ()) == 3
          && preimage permissiveCoalition offImage == Just ())
      mapM_ (\(page, position, selected, other) ->
        case pageElementIndex (atlasPageElements valueAtlas) page (finiteOrdinal position) of
          Nothing -> assert "the selected chained occurrence exists" False
          Just index -> withPageElement (pageElement index) $ \region -> do
            let accepted = ChainedData.ChainedDominionRegionDatum selected
                wrongValue = ChainedData.ChainedDominionRegionDatum other
                wrongTag = ChainedData.ChainedDominionExtentDatum selected
                regionData = atlasDataAt valueAtlas region
                toOrigin = mapAtlasData valueAtlas (pageElementArrow region origin)
            assert "a chained region accepts exactly its selected tagged value"
              (atlasAcceptsDatum valueAtlas region accepted
                && not (atlasAcceptsDatum valueAtlas region wrongValue)
                && not (atlasAcceptsDatum valueAtlas region wrongTag))
            let coverage = ChainedCoverage.chainedDominionCoverage owner region accepted
            assert "chained coverage retains its exact datum on genuine and padded regions"
              (coverageWitnessCovers valueAtlas region accepted coverage
                && not (coverageWitnessCovers valueAtlas region wrongValue coverage)
                && not (coverageWitnessCovers valueAtlas region wrongTag coverage))
            assert "accepted chained region data round-trip through their Dominion"
              (unrank regionData (rank regionData accepted) == Just accepted)
            assert "the chained region insertion retains its accepted carrier"
              (preimage toOrigin (applyInsertion toOrigin accepted) == Just accepted
                && isNothing (preimage toOrigin (ChainedData.ChainedDominionExtentDatum other))
                && isNothing (preimage toOrigin (ChainedData.ChainedDominionRegionDatum selected)))
            let identityAction = mapAtlasData valueAtlas (identityPageElementArrow region)
            assert "the chained action preserves identity in both directions"
              (applyInsertion identityAction accepted == accepted
                && preimage identityAction accepted == Just accepted)
            case pageElementIndex (atlasPageElements valueAtlas) 1 (finiteOrdinal position) of
              Nothing -> assert "the final representative exists" False
              Just finalIndex -> withPageElement (pageElement finalIndex) $ \finalRegion -> do
                let toFinal = mapAtlasData valueAtlas (pageElementArrow region finalRegion)
                    finalToOrigin = mapAtlasData valueAtlas (pageElementArrow finalRegion origin)
                    composed = composeInsertions finalToOrigin toFinal
                assert "chained normalization and composition retain forward and inverse actions"
                  (applyInsertion composed accepted == applyInsertion toOrigin accepted
                    && all (\candidate -> preimage composed candidate == preimage toOrigin candidate)
                      [ChainedData.ChainedDominionExtentDatum selected,
                       ChainedData.ChainedDominionExtentDatum other]))
        [(1, 0, 3, 4), (1, 1, 4, 3), (7, 0, 3, 4), (7, 1, 4, 3)]
    withAtlasMapExtent
      (chainedDominionAtlasMap owner) $
        \_ _ extent coversExtent ->
          assert "a chained dominion Atlas covers every selected value"
            ( all
                (\valueRank ->
                  case unrank extent valueRank of
                    Just datum -> coversExtent datum `seq` True
                    Nothing -> False)
                [3, 4]
              && isNothing (unrank extent 2)
            )

testSpine :: IO ()
testSpine = do
  let values = [0 .. 8]
  assert "spine positions are below omega"
    (all (\value -> ordinalLT (chainPosition spine value) omega) values)
  assert "spine lookup inverts positions"
    (all
      (\value ->
        chainObjectAt (chainIndexOf spine value) == value)
      values)
  assert "spine rejects an index at its order type"
    (isNothing (chainIndex spine omega))
  assert "ordinal construction removes leading zero coefficients"
    (ordinal [0, 0, 1, 2] == ordinal [1, 2])

testChainSum :: IO ()
testChainSum = do
  let doubledSpine = sumChains spine spine
      leftValues = map Left [0 .. 4]
      rightValues = map Right [0 .. 4]
      roundTrips value =
        fmap chainObjectAt
          (chainIndex doubledSpine (chainPosition doubledSpine value))
          == Just value
  assert "ordinal sum has the summed order type"
    (chainOrderType doubledSpine == addOrdinals omega omega)
  assert "ordinal sum lookup inverts both summands"
    (all roundTrips (leftValues <> rightValues))
  assert "ordinal sum rejects its upper bound"
    (isNothing (chainIndex doubledSpine (chainOrderType doubledSpine)))
  let order = chainOrderType doubledSpine
      enumeration = Enumeration.ordinalEnumeration order
      firstFour = take 4 (Enumeration.ordinalEnumerationPositions enumeration)
      erased = Sequence.OrdinalSequence (chainOrderType spine) (fmap chainObjectAt . chainIndex spine)
      tagged = fmap Left erased <> fmap Right erased
      probes = firstFour <> [order, addOrdinals order (finiteOrdinal 1)]
  assert "fair ranks interleave the two spines without changing their ordinal positions"
    (firstFour == [finiteOrdinal 0, omega, finiteOrdinal 1, addOrdinals omega (finiteOrdinal 1)]
      && map (Enumeration.enumerationRankOfOrdinal enumeration) firstFour
        == map (Just . Enumeration.enumerationRank) [0 .. 3])
  assert "tagging and appending the erased spines preserves checked sum lookup"
    (Sequence.ordinalSequenceOrderType tagged == order
      && all (\p -> Sequence.ordinalSequenceValueAt tagged p ==
        fmap chainObjectAt (chainIndex doubledSpine p)) probes)
  let zero = finiteOrdinal 0
      alias = Sequence.OrdinalSequence zero (const (Just 42)) :: Sequence.OrdinalSequence Natural
      prefix = Sequence.singletonOrdinalSequence 7
      observe s = (Sequence.ordinalSequenceOrderType s, map (Sequence.ordinalSequenceValueAt s) probes)
  assert "right identity on raw callbacks requires out-of-range failure"
    (observe (erased <> mempty) == observe erased
      && Sequence.ordinalSequenceValueAt alias zero == Just 42
      && Sequence.ordinalSequenceValueAt (alias <> mempty) zero == Nothing)
  assert "reassociation retains the final callback even beyond the transfinite boundary"
    (observe ((prefix <> erased) <> alias) == observe (prefix <> (erased <> alias))
      && Sequence.ordinalSequenceValueAt (prefix <> (erased <> alias)) omega == Just 42)

halve :: Consolidation Natural Natural
halve =
  consolidation
    (`div` 2)
    (* 2)
    (\_ _ right -> right `div` 2)
    (const ())

testConsolidation :: IO ()
testConsolidation = do
  let values = [0 .. 8]
      doubledHalve = composeConsolidations halve halve
      identity = identityConsolidation :: Consolidation Natural Natural
  assert "consolidation applies its object map"
    (map (applyConsolidation halve) values
      == [0, 0, 1, 1, 2, 2, 3, 3, 4])
  assert "consolidation object map is monotone on the spine"
    (all
      (\(left, right) ->
        not (hasArrow spine left right)
          || hasArrow spine
            (applyConsolidation halve left)
            (applyConsolidation halve right))
      [(left, right) | left <- values, right <- values])
  assert "consolidation chosen preimages witness point-surjectivity"
    (all
      (\value ->
        applyConsolidation halve (consolidationPreimage halve value)
          == value)
      values)
  assert "consolidation composition follows categorical order"
    (map (applyConsolidation doubledHalve) values
      == [0, 0, 0, 0, 1, 1, 1, 1, 2])
  assert "identity consolidation preserves objects"
    (map (applyConsolidation identity) values == values)
  assert "coconsolidation retains the underlying map"
    (map
      (applyConsolidation (Consolidation.unop (Consolidation.op halve)))
      values
      == map (applyConsolidation halve) values)
  assert "coconsolidation composition follows opposite categorical order"
    (map
      (applyConsolidation
        (Consolidation.unop
          (Consolidation.composeCoconsolidations
            (Consolidation.op halve)
            (Consolidation.op halve))))
      values
      == map (applyConsolidation doubledHalve) values)
  let direct = composeConsolidations nonzero halve
      alternate = composeConsolidations chooseSeven halve
      opposite = Consolidation.composeCoconsolidations (Consolidation.op halve) (Consolidation.op chooseSeven)
      reverseOrder = Consolidation.op halve Category.. Consolidation.op chooseSeven
      carrier = consolidationTransport chooseSeven Category.. consolidationTransport halve
      observe f = (map (applyConsolidation f) values, map (consolidationPreimage f) [False, True])
  assert "the same forward map can retain two different composite sections"
    (map (applyConsolidation direct) values == map (applyConsolidation alternate) values
      && consolidationPreimage direct True == 2
      && consolidationPreimage alternate True == 14)
  assert "opposite composition reverses the arrows and preserves the selected section"
    (observe (Consolidation.unop opposite) == observe alternate
      && observe (Consolidation.unop reverseOrder) == observe alternate
      && observe (chooseSeven Category.. halve) == observe alternate)
  assert "opposite transport follows the underlying forward map"
    (map (runConsolidationTransport carrier) values == map (> 1) values
      && map (runConsolidationTransport (transportCoconsolidation reverseOrder)) values == map (> 1) values)
  assert "the three Category identities retain their observable functions"
    (observe (Category.id Category.. alternate) == observe alternate
      && observe (Consolidation.unop (reverseOrder Category.. Category.id)) == observe alternate
      && map (runConsolidationTransport (Category.id Category.. carrier)) values == map (> 1) values)

testConsolidationSum :: IO ()
testConsolidationSum = do
  let summed = sumConsolidations
        (Ordered.orderedConsolidation spine spine halve)
        (Ordered.orderedConsolidation spine spine halve)
      targets = map Left [0 .. 4] <> map Right [0 .. 4]
  assert "sum consolidation maps within each summand"
    (map (Ordered.orderedApply summed)
      [Left 3, Left 4, Right 5, Right 6]
      == [Left 1, Left 2, Right 2, Right 3])
  assert "sum consolidation is point-surjective in both summands"
    (all
      (\value ->
        Ordered.orderedApply summed (Ordered.orderedPreimage summed value)
          == value)
      targets)
  let heterogeneous = sumConsolidations
        (Ordered.orderedConsolidation spine boolChain chooseSeven)
        (Ordered.orderedConsolidation spine spine halve)
      source = Ordered.orderedSource heterogeneous
      target = Ordered.orderedTarget heterogeneous
      values = map Left [0 .. 8] <> map Right [0 .. 8]
  assert "sum consolidation retains the components' chosen preimages"
    (map (Ordered.orderedPreimage heterogeneous) [Left False, Left True, Right 3]
      == [Left 0, Left 7, Right 6])
  assert "sum consolidation uses the actual source and target ordinal offsets"
    (chainPosition source (Right 0) == omega
      && chainPosition target (Right 0) == finiteOrdinal 2)
  assert "sum consolidation preserves order within and across heterogeneous summands"
    (and [not (hasArrow source first second)
           || hasArrow target (Ordered.orderedApply heterogeneous first)
                (Ordered.orderedApply heterogeneous second)
         | first <- values, second <- values])

unitChain :: Chain ()
unitChain =
  chain
    (finiteOrdinal 1)
    (const (finiteOrdinal 0))
    (\position ->
      if position == finiteOrdinal 0 then Just () else Nothing)
    (const ())
    (\_ _ -> ())
    (const ())

boolChain :: Chain Bool
boolChain =
  chain
    (finiteOrdinal 2)
    (\value -> finiteOrdinal (if value then 1 else 0))
    (\position ->
      if position == finiteOrdinal 0
        then Just False
        else if position == finiteOrdinal 1 then Just True else Nothing)
    (const ())
    (\_ _ -> ())
    (const ())

collapseBool :: Consolidation Bool ()
collapseBool =
  consolidation
    (const ())
    (const False)
    (\_ _ _ -> ())
    (const ())

nonzero :: Consolidation Natural Bool
nonzero =
  consolidation
    (> 0)
    (\value -> if value then 1 else 0)
    (\_ _ right -> right > 0)
    (const ())

threePageFolio :: Folio () Natural
threePageFolio =
  appendPage
    (appendPage
      (singletonFolio unitChain)
      boolChain
      (Consolidation.op collapseBool))
    spine
    (Consolidation.op nonzero)

testConsolidationTransport :: IO ()
testConsolidationTransport = do
  let values = [0 .. 8]
      transported = runConsolidationTransport (consolidationTransport halve)
      transportedTwice =
        runConsolidationTransport
          (consolidationTransport (composeConsolidations halve halve))
      identity =
        runConsolidationTransport
          (consolidationTransport
            (identityConsolidation :: Consolidation Natural Natural))
  consolidationTransportIdentity (0 :: Natural) `seq`
    consolidationTransportComposition halve halve 7 `seq` pure ()
  assert "consolidation transport exposes a consolidation's carrier map"
    (map transported values == map (applyConsolidation halve) values)
  assert "consolidation transport preserves identity"
    (map identity values == values)
  assert "consolidation transport preserves composition"
    (map transportedTwice values
      == map (transported . transported) values)

testFolio :: IO ()
testFolio =
  case (pageOrder 1 2, pageOrder 0 2, pageOrder 1 100) of
    (Just oneToTwo, Just zeroToTwo, Just oneToHundred) -> do
      originUnique threePageFolio () `seq`
        folioMapIdentity False `seq`
          folioMapComposition
            (Consolidation.op nonzero)
            (Consolidation.op collapseBool)
            7 `seq` pure ()
      assert "folio counts its genuine pages"
        (folioLength threePageFolio == 3)
      assert "folio padded indices repeat the final page"
        (map (paddedIndex threePageFolio) [0, 1, 2, 3, 100]
          == [0, 1, 2, 2, 2])
      assert "folio retrieves each heterogeneous page"
        (withPageAt threePageFolio 1 chainOrderType
          == finiteOrdinal 2)
      assert "folio page lookup pads beyond its finite presentation"
        (withPageAt threePageFolio 100 chainOrderType == omega)
      assert "folio map order retains its certified endpoints"
        ( pageOrderSource oneToTwo == 1
          && pageOrderTarget oneToTwo == 2
        )
      assert "folio composes adjacent maps coherently"
        (withFolioMap threePageFolio oneToTwo
          (\sourcePage targetPage pageMap -> do
            index <- chainIndex targetPage (finiteOrdinal 2)
            let value = chainObjectAt index
            let transported =
                  Ordered.orderedApply pageMap value
            pure (chainPosition sourcePage transported == finiteOrdinal 1))
          == Just True)
      assert "folio transports from a later page to its origin"
        (withFolioMap threePageFolio zeroToTwo
          (\sourcePage targetPage pageMap -> do
            index <- chainIndex targetPage (finiteOrdinal 5)
            let value = chainObjectAt index
            let transported =
                  Ordered.orderedApply pageMap value
            pure (chainPosition sourcePage transported == finiteOrdinal 0))
          == Just True)
      assert "folio pads maps along the full spine"
        (withFolioMap threePageFolio oneToHundred
          (\sourcePage targetPage pageMap -> do
            index <- chainIndex targetPage (finiteOrdinal 8)
            let value = chainObjectAt index
            let transported =
                  Ordered.orderedApply pageMap value
            pure (chainPosition sourcePage transported == finiteOrdinal 1))
          == Just True)
      let (_, alternative) = chosenPreimageFolios
          choices = [threePageFolio, alternative]
          fromOrigin pages =
            consolidationPreimage (Consolidation.unop (folioOriginToFinal pages)) ()
          selected pages interval position =
            withFolioMap pages interval $ \source target transition -> do
              index <- chainIndex source (finiteOrdinal position)
              let value = chainObjectAt index
                  chosen = Ordered.orderedPreimage transition value
                  returned = Ordered.orderedApply transition chosen
              pure (chainPosition target chosen, chainPosition source returned)
          positions x y = Just (finiteOrdinal x, finiteOrdinal y)
      assert "origin transport retains the whole sequence of chosen preimages"
        (map fromOrigin choices == [0, 7]
          && map (\pages -> selected pages zeroToTwo 0) choices == [positions 0 0, positions 7 0])
      assert "padded targets preserve the stored choice for the same forward map"
        (map (\pages -> selected pages oneToHundred 1) choices == [positions 1 1, positions 7 1])
      assert "intervals beyond the last page use identity in both directions"
        ((pageOrder 100 101 >>= \interval -> selected alternative interval 5) == positions 5 5)
      assert "folio rejects an interval against the spine order"
        (isNothing (pageOrder 2 1))
    _ -> fail "test setup failed: valid page order was rejected"

testPageElements :: IO ()
testPageElements =
  pageElements threePageFolio $ \elements ->
    let at page position =
          pageElement
            <$> pageElementIndex elements page (finiteOrdinal position)
    in case (at 0 0, at 1 0, at 1 1, at 2 5, at 100 5) of
      ( Just someOrigin
        , Just someFalseCell
        , Just someTrueCell
        , Just someFive
        , Just somePaddedFive
        ) ->
        withPageElement someOrigin $ \origin ->
          withPageElement someFalseCell $ \falseCell ->
            withPageElement someTrueCell $ \trueCell ->
              withPageElement someFive $ \five ->
                withPageElement somePaddedFive $ \paddedFive -> do
                  assert "cell occurrence rejects a position outside its page"
                    (isNothing (at 1 2))
                  assert "cell occurrence exposes its page and position"
                    ( pageElementPage five == 2
                      && pageElementPosition five == finiteOrdinal 5
                    )
                  assert "the final ChainIndex and native lookup select the same occurrence"
                    (withPageElement (lastPageElement elements (chainIndexOf (lastChain threePageFolio) 5))
                      (sameOccurrenceObservations five))
                  assert "cell occurrence eliminates its hidden carrier safely"
                    (withPageElementValue trueCell
                      chainPosition
                      == finiteOrdinal 1)
                  assert "page element traces encode exact folio transport"
                    ( pageElementTransported five trueCell
                      && not (pageElementTransported five falseCell)
                      && pageElementTransported trueCell origin
                    )
                  assert "page elements retain their infinite-spine page"
                    ( pageElementPage paddedFive == 100
                      && pageElementPosition paddedFive == finiteOrdinal 5
                      && pageElementTransported paddedFive five
                    )
                  let fiveToTrue = pageElementArrow five trueCell
                      trueToOrigin = pageElementArrow trueCell origin
                      fiveToOrigin =
                        composePageElementArrows trueToOrigin fiveToTrue
                      directFiveToOrigin = pageElementArrow five origin
                  pageElementArrowEndpoints five trueCell `seq`
                    pageElementArrowThin fiveToOrigin directFiveToOrigin `seq`
                      pageElementArrowLeftIdentity fiveToTrue `seq`
                        pageElementArrowRightIdentity fiveToTrue `seq`
                          pageElementArrowAssociativity
                            (identityPageElementArrow origin)
                            trueToOrigin
                            fiveToTrue `seq` pure ()
                  assert "page element arrows retain their typed endpoints"
                    ( arrowSource fiveToTrue == five
                      && arrowTarget fiveToTrue == trueCell
                    )
                  assert "page element identities retain their object"
                    ( arrowSource (identityPageElementArrow five) == five
                      && arrowTarget (identityPageElementArrow five) == five
                    )
                  assert
                    "page element arrows compose totally through a typed boundary"
                    (fiveToOrigin == directFiveToOrigin)
      _ -> fail "test setup failed: expected cell occurrences"

-- Raw equality ignores the existential payload, so observe its chain and value.
testPageElementPayload :: IO ()
testPageElementPayload = do
  let zero = finiteOrdinal 0
      build cell = RawPageElement.pageElementAt 2 [zero, zero] cell :: PageElement () ()
      narrow = build (RawPageElement.PageElementCell unitChain ())
      wide = build (RawPageElement.PageElementCell spine 0)
      normalize = RawPageElement.normalizePageElementAt 0 1
      atOrigin = normalize narrow
      packed = RawPageElement.somePageElementArrow
        (RawPageElement.somePageElement wide) (RawPageElement.somePageElement atOrigin)
  assert "scalar equality cannot distinguish chains at the same position"
    (narrow == wide && cellObservation narrow == (finiteOrdinal 1, zero)
      && cellObservation wide == (omega, zero))
  assert "normalization trims traces while retaining the stored cell"
    (all (\x -> cellObservation (normalize x) == cellObservation x
      && RawPageElement.pageElementTrace (normalize x) == [zero]
      && null (RawPageElement.pageElementTrace (RawPageElement.normalizePageElementAt 0 (-1) x)))
      [narrow, wide])
  RawPageElement.withPageElementArrow packed $ \edge -> do
    let reduced = RawPageElement.normalizePageElementArrowAt 0 1 edge
    assert "the hidden arrow retains both original payloads after normalization"
      (cellObservation (arrowSource reduced) == cellObservation wide
        && cellObservation (arrowTarget reduced) == cellObservation narrow)

testStoredFolioConvention :: IO ()
testStoredFolioConvention = do
  testPageElementPayload
  let onePage = singletonFolio unitChain
      twoPages = appendPage onePage unitChain
        (Consolidation.op (identityConsolidation :: Consolidation () ()))
      normalizedAt pages page = pageElements pages $ \category ->
        OwnedPageElement.withIndexedPageElement category page (finiteOrdinal 0) $
          \_ owned ->
            let source = OwnedPageElement.ownedPageElement
                  (OwnedPageElement.normalizeOwnedPageElement owned)
            in (pageElementPage source, pageElementPosition source,
                cellObservation source)
      cellAt page = Just (page, finiteOrdinal 0, (finiteOrdinal 1, finiteOrdinal 0))
  pageElements onePage $ \elements ->
    withPageElement (originPageElement elements) $ \origin ->
      assert "the final singleton value is the original cell"
        (withPageElement (lastPageElement elements (chainIndexOf unitChain ()))
          (sameOccurrenceObservations origin))
  assert "a singleton folio stores one page"
    (folioLength onePage == 1)
  assert "an identity transition adds a stored page"
    (folioLength twoPages == 2)
  assert "appending an identity page retains the constant full-spine chain"
    (all (\page -> withPageAt onePage page chainOrderType == finiteOrdinal 1
      && withPageAt twoPages page chainOrderType == finiteOrdinal 1) [0, 1, 100])
  assert "one-page full-spine observations normalize to the same owning cell"
    (map (normalizedAt onePage) [0, 1, 100] == replicate 3 (cellAt 0))
  assert "equal stored cells at different pages remain distinct occurrences"
    (map (normalizedAt twoPages) [0, 1, 100] == [cellAt 0, cellAt 1, cellAt 1])

testOwnedPageElements :: IO ()
testOwnedPageElements = do
  pageElements threePageFolio $ \category -> do
    let inspect owned =
          let source = OwnedPageElement.ownedPageElement owned
          in (pageElementPage source, pageElementPosition source,
              cellObservation source,
              pageElementDomainContains (OwnedPageElement.ownedPageElementDomain owned) source)
        at page position =
          OwnedPageElement.withIndexedPageElement category page (finiteOrdinal position) $
            \_ owned ->
              (inspect owned, inspect (OwnedPageElement.normalizeOwnedPageElement owned))
    assert "owned lookup rejects an ordinal outside the selected page"
      (isNothing (at 1 2))
    assert "owned lookup retains the actual intermediate page carrier"
      (at 1 1 == Just
        ((1, finiteOrdinal 1, (chainOrderType boolChain, finiteOrdinal 1), True),
         (1, finiteOrdinal 1, (chainOrderType boolChain, finiteOrdinal 1), True)))
    assert "owned normalization preserves the padded cell's actual chain and value"
      (at 100 5 == Just
        ((100, finiteOrdinal 5, (chainOrderType spine, finiteOrdinal 5), True),
         (2, finiteOrdinal 5, (chainOrderType spine, finiteOrdinal 5), True)))
    let reindex pages owned =
          let raw = OwnedPageElement.ownedPageElement owned
              lookupResult = OwnedPageElement.pageElementLookupResult
                (pageElementIndex pages (pageElementPage raw) (pageElementPosition raw))
          in OwnedPageElement.ownedPageElementLookup pages owned `seq`
               maybe False (\occurrence -> withPageElement occurrence (sameOccurrenceObservations raw)) lookupResult
    mapM_ (\(page, position) -> assert "native reindex preserves each trace and cell before and after normalization"
      (OwnedPageElement.withIndexedPageElement category page (finiteOrdinal position)
        (\_ owned -> reindex category owned && reindex category (OwnedPageElement.normalizeOwnedPageElement owned)) == Just True))
      [(0, 0), (1, 1), (2, 5), (100, 5)]
    assert "native reindex preserves the actual origin" (OwnedPageElement.withOriginPageElement category (reindex category))
    assert "owned origin is the actual singleton cell"
      (OwnedPageElement.withOriginPageElement category inspect ==
        (0, finiteOrdinal 0, (chainOrderType unitChain, finiteOrdinal 0), True))
  pageElements (singletonFolio unitChain) $ \category -> do
    let inspect source =
          (pageElementPage source, pageElementPosition source,
           cellObservation source)
        at page = OwnedPageElement.withIndexedPageElement category page (finiteOrdinal 0) $
          \_ owned -> OwnedPageElement.ownedPageElementSingleton owned `seq`
            let normalized = OwnedPageElement.ownedPageElement (OwnedPageElement.normalizeOwnedPageElement owned)
            in (inspect normalized,
                withPageElement (pageElementDomainOrigin (OwnedPageElement.ownedPageElementDomain owned)) inspect)
        origin = (0, finiteOrdinal 0, (chainOrderType unitChain, finiteOrdinal 0))
    mapM_ (\page -> assert "one-page native ownership retains the complete origin through padding"
      (at page == Just (origin, origin))) [0, 1, 100]

atlasLookupRecovers :: Atlas a s d o f -> OwnedPageElement.OwnedPageElement s object -> Bool
atlasLookupRecovers owner owned =
  let elements = atlasPageElements owner
      raw = AtlasOwnership.atlasOwnedElement owner owned
  in OwnedPageElement.ownedPageElementLookup elements owned `seq`
    case pageElementIndex elements (pageElementPage raw) (pageElementPosition raw) of
      Nothing -> False
      Just index -> withPageElement (atlasPageCell owner index) (sameOccurrenceObservations raw)

testAtlasOwnedElements :: IO ()
testAtlasOwnedElements =
  pagination threePageFolio $ \pages ->
    atlas pages (atlasDataAction (paginationPageElements pages) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \owner -> do
        let inspect source =
              (pageElementPage source, pageElementPosition source,
               cellObservation source)
            at page position =
              OwnedPageElement.withIndexedPageElement (atlasPageElements owner) page (finiteOrdinal position) $
                \_ owned ->
                  let original = AtlasOwnership.atlasOwnedElement owner owned
                      normalized = AtlasOwnership.normalizeAtlasOwnedElement owner owned
                      result = AtlasOwnership.atlasOwnedElement owner normalized
                  in (inspect original, inspect result,
                      pageElementTraceValid (atlasPageElements owner) result,
                      pageElementDomainContains (OwnedPageElement.ownedPageElementDomain normalized) result)
        assert "Atlas ownership preserves the intermediate carrier and value"
          (at 1 1 == Just
            ((1, finiteOrdinal 1, (chainOrderType boolChain, finiteOrdinal 1)),
             (1, finiteOrdinal 1, (chainOrderType boolChain, finiteOrdinal 1)), True, True))
        assert "Atlas ownership normalizes padding while retaining the actual final cell"
          (at 100 5 == Just
            ((100, finiteOrdinal 5, (chainOrderType spine, finiteOrdinal 5)),
             (2, finiteOrdinal 5, (chainOrderType spine, finiteOrdinal 5)), True, True))
        assert "Atlas ownership retains the original singleton origin"
          (OwnedPageElement.withOriginPageElement (atlasPageElements owner)
            (\owned -> inspect (AtlasOwnership.atlasOwnedElement owner
              (AtlasOwnership.normalizeAtlasOwnedElement owner owned))) ==
            (0, finiteOrdinal 0, (chainOrderType unitChain, finiteOrdinal 0)))

        let elements = atlasPageElements owner
        assert "Atlas lookup recovers the complete padded and normalized cells"
          (OwnedPageElement.withIndexedPageElement elements 100 (finiteOrdinal 5)
            (\_ owned -> atlasLookupRecovers owner owned
              && atlasLookupRecovers owner (AtlasOwnership.normalizeAtlasOwnedElement owner owned)) == Just True)
        assert "Atlas origin lookup and construction select the same complete cell"
          (OwnedPageElement.withOriginPageElement elements $ \owned ->
            atlasLookupRecovers owner owned && withPageElement (atlasOriginCell owner)
              (sameOccurrenceObservations (AtlasOwnership.atlasOwnedElement owner owned)))
        assert "Atlas page selection keeps the intermediate chain before padding"
          (map (\n -> withAtlasPageChain owner n chainOrderType) [0, 1, 2, 100]
            == [chainOrderType unitChain, chainOrderType boolChain, chainOrderType spine, chainOrderType spine])
        case (pageElementIndex elements 100 (finiteOrdinal 5),
              pageElementIndex elements 2 (finiteOrdinal 4),
              pageElementIndex elements 1 (finiteOrdinal 1)) of
          (Just high, Just lower, Just low) ->
            withPageElement (pageElement high) $ \padded ->
            withPageElement (pageElement lower) $ \earlier ->
            withPageElement (pageElement low) $ \intermediate -> do
              let witness = atlasWitness owner
                  morphism = identityAtlasMorphism owner
                  edge = pageElementArrow padded intermediate
                  normalized = normalizeAtlasElement owner padded
                  agrees packed = withPageElementArrow packed $ \mapped ->
                    sameOccurrenceObservations (arrowSource mapped) normalized
                      && sameOccurrenceObservations (arrowTarget mapped) intermediate
              let absent = padded { RawPageElement.pageElementTrace = [] }
              assert "Atlas order uses the common page and requires both trace positions"
                ( atlasElementLT owner earlier padded
                  && not (atlasElementLT owner padded earlier)
                  && not (atlasElementLT owner intermediate padded)
                  && not (atlasElementLT owner padded intermediate)
                  && not (atlasElementLT owner earlier absent)
                  && not (atlasElementLT owner absent earlier)
                )
              let replacement = padded { RawPageElement.pageElementCell = RawPageElement.pageElementCell intermediate }
              assert "an unchanged padded trace cannot certify a different payload"
                (pageElementTraceValid elements replacement
                  && withPageElement (atlasPageCell owner high) (\selected ->
                       sameOccurrenceObservations selected padded
                         && not (sameOccurrenceObservations selected replacement))
                  && withAtlasCellTrace owner 100 (RawPageElement.pageElementTrace replacement)
                       (\selected -> sameOccurrenceObservations selected padded
                         && not (sameOccurrenceObservations selected replacement)) == Just True)
              assert "Atlas identity evaluates a padded arrow on the full spine"
                ( agrees (mapAtlasMorphismArrow morphism edge)
                  && agrees (mapPaginationArrow (atlasMorphismPagination morphism) edge)
                )
              assert "symbolic identity evaluates both endpoints at the witnessed owner"
                ( agrees (mapAtlasHomArrow witness Category.id edge)
                  && agrees (mapPaginationArrow (atlasHomPagination witness Category.id) edge)
                )
          _ -> fail "expected a padded occurrence over the intermediate Boolean page"

testOwnedTransposalElements :: IO ()
testOwnedTransposalElements = do
  let inspect source =
        (pageElementPage source, pageElementPosition source,
         cellObservation source)
      inspectInput element = OwnedTransposal.withOwnedTransposalElement element $ \owner source ->
        let raw = OwnedTransposal.ownedTransposalElementRaw element
        in (inspect (OwnedPageElement.ownedPageElement source),
            TransposalElement.withTransposalElementOf owner raw inspect,
            pageElementDomainContains (OwnedTransposal.ownedTransposalElementDomain element)
              (OwnedPageElement.ownedPageElement source),
            TransposalElement.transposalElementValid owner raw)
  pagination threePageFolio $ \pages ->
    atlas pages (atlasDataAction (paginationPageElements pages) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \owner -> do
        let at page position =
              OwnedPageElement.withIndexedPageElement (atlasPageElements owner) page (finiteOrdinal position) $
                \_ source -> inspectInput (OwnedTransposal.ownedTransposalElementAt owner source)
            intermediate = (1, finiteOrdinal 1, (chainOrderType boolChain, finiteOrdinal 1))
            final = (2, finiteOrdinal 5, (chainOrderType spine, finiteOrdinal 5))
            lookupAt page position = OwnedTransposal.indexedOwnedTransposal owner page (finiteOrdinal position)
            rawAt page position = OwnedTransposal.ownedTransposalPreimageRaw (lookupAt page position)
        assert "owning transposal lookup rejects the first position outside the intermediate page"
          (isNothing (lookupAt 1 2))
        mapM_ (\(page, position) -> case lookupAt page position of
          Nothing -> fail "missing indexed transposal element"
          Just owned -> OwnedTransposal.ownedTransposalLookup owner owned `seq`
            assert "native transposal lookup agrees with direct construction on each carrier"
              (Just (inspectInput owned) == at page position)) [(0, 0), (1, 1), (2, 5), (100, 5)]
        assert "owning transposal retains the original intermediate chain and value"
          (at 1 1 == Just (intermediate, intermediate, True, True))
        assert "owning transposal normalizes padding and retains the actual final cell"
          (at 100 5 == Just (final, final, True, True))
        case (rawAt 2 5, rawAt 100 5, rawAt 2 4, rawAt 1 1, rawAt 2 1) of
          (Just x, Just padded, Just otherPosition, Just middle, Just lastPage) -> do
            assert "transposal equality uses both normalized page and position"
              (x == padded && x /= otherPosition && middle /= lastPage)
            assert "transposal rendering uses the same normalized coordinates"
              (show padded == "AtlasTransposalElement " <> show (2 :: Natural, finiteOrdinal 5))
          _ -> fail "expected owning transposal samples"
  pagination (singletonFolio unitChain) $ \pages ->
    atlas pages (atlasDataAction (paginationPageElements pages) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \owner -> do
        let at page = OwnedPageElement.withIndexedPageElement (atlasPageElements owner) page (finiteOrdinal 0) $
              \_ source ->
                let element = OwnedTransposal.ownedTransposalElementAt owner source
                in OwnedTransposal.ownedTransposalElementSingleton element `seq`
                  (inspectInput element,
                   withPageElement (pageElementDomainOrigin (OwnedTransposal.ownedTransposalElementDomain element)) inspect)
            origin = (0, finiteOrdinal 0, (chainOrderType unitChain, finiteOrdinal 0))
        mapM_ (\page -> assert "owning transposal one-page source is the actual origin after padding"
          (at page == Just ((origin, origin, True, True), origin))) [0, 1, 100]

testPageLookupOwner :: IO ()
testPageLookupOwner = do
  let atLeastTwo = consolidation (>= 2) (\value -> if value then 2 else 0)
        (\_ _ right -> right >= 2) (const ())
      alternate = appendPage
        (appendPage (singletonFolio unitChain) boolChain (Consolidation.op collapseBool))
        spine (Consolidation.op atLeastTwo)
      flags pages page = pageElements pages $ \category ->
        case (pageElementIndex category page (finiteOrdinal 1),
              pageElementIndex category 1 (finiteOrdinal 1),
              pageElementIndex category 0 (finiteOrdinal 0)) of
          (Just sourceIndex, Just targetIndex, Just originIndex) ->
            withPageElement (pageElement sourceIndex) $ \source ->
              withPageElement (pageElement targetIndex) $ \target ->
                withPageElement (pageElement originIndex) $ \origin ->
                  pure (pageElementTransported source target, pageElementTransported source origin)
          _ -> fail "test setup failed: expected page lookup indices"
  assert "owner fixtures have the same number of pages"
    (folioLength threePageFolio == folioLength alternate)
  mapM_ (\page -> do
    original <- flags threePageFolio page
    changed <- flags alternate page
    assert "same coordinates and origin retain different owning-folio transports"
      (original == (True, True) && changed == (False, True))) [2, 3, 100]

testPagination :: IO ()
testPagination =
  pagination threePageFolio $ \sourcePagination ->
    pagination threePageFolio $ \targetPagination ->
      let sourceElements = paginationPageElements sourcePagination
          targetElements = paginationPageElements targetPagination
      in case
        ( pageElement <$> pageElementIndex sourceElements 2 (finiteOrdinal 5)
        , pageElement <$> pageElementIndex sourceElements 1 (finiteOrdinal 1)
        , pageElement <$> pageElementIndex sourceElements 100 (finiteOrdinal 5)
        , pageElement <$> pageElementIndex targetElements 0 (finiteOrdinal 0)
        ) of
          ( Just someFive
            , Just someTrueCell
            , Just somePaddedFive
            , Just targetOrigin
            ) ->
            withPageElement someFive $ \five ->
              withPageElement someTrueCell $ \trueCell ->
                withPageElement somePaddedFive $ \paddedFive -> do
                assert "pagination retains its source folio"
                  (folioLength (paginationFolio sourcePagination) == 3)
                assert "pagination exposes its genuine cardinality"
                  (paginationCardinality sourcePagination == 3)
                let normalizedFive =
                      normalizePaginationElement sourcePagination paddedFive
                paginationCoherenceIdempotent
                  sourcePagination paddedFive `seq` pure ()
                assert "pagination normalization collapses padded pages"
                  ( pageElementPage normalizedFive == 2
                    && pageElementPosition normalizedFive == finiteOrdinal 5
                  )
                assert "pagination normalization fixes genuine pages"
                  ( normalizePaginationElement sourcePagination five == five
                  )
                assert "pagination normalization is idempotent"
                  ( normalizePaginationElement
                      sourcePagination normalizedFive == normalizedFive
                  )
                let paddedToFinal = pageElementArrow paddedFive five
                    normalizedArrow =
                      normalizePaginationArrow
                        sourcePagination paddedToFinal
                assert "pagination normalization preserves arrows"
                  ( pageElementPage (arrowSource normalizedArrow) == 2
                    && pageElementPage (arrowTarget normalizedArrow) == 2
                    && pageElementPosition (arrowSource normalizedArrow)
                      == finiteOrdinal 5
                    && pageElementPosition (arrowTarget normalizedArrow)
                      == finiteOrdinal 5
                  )
                withPageElement
                  (mapPaginationElement
                    (paginationCoherence sourcePagination)
                    paddedFive) $ \coherentFive -> do
                    assert "pagination coherence acts by normalization"
                      ( pageElementPage coherentFive == 2
                        && pageElementPosition coherentFive == finiteOrdinal 5
                      )
                    withPageElement
                      (mapPaginationElement
                        (paginationCoherence sourcePagination)
                        coherentFive) $ \coherentTwice ->
                          assert "pagination coherence is operationally idempotent"
                            ( pageElementPage coherentTwice
                                == pageElementPage coherentFive
                              && pageElementPosition coherentTwice
                                == pageElementPosition coherentFive
                            )
                withPageElementArrow
                  (mapPaginationArrow
                    (paginationCoherence sourcePagination)
                    paddedToFinal) $ \coherentArrow ->
                      assert "pagination coherence normalizes arrow endpoints"
                        ( pageElementPage (arrowSource coherentArrow) == 2
                          && pageElementPage (arrowTarget coherentArrow) == 2
                        )
                let constantMorphism =
                      paginationMorphism
                        (const targetOrigin)
                        (\_ _ ->
                          somePageElementTransportedReflexive targetOrigin)
                    sourceArrow = pageElementArrow five trueCell
                withPageElement
                  (mapPaginationElement constantMorphism five) $ \mapped ->
                    assert "pagination morphisms map page elements"
                      ( pageElementPage mapped == 0
                        && pageElementPosition mapped == finiteOrdinal 0
                      )
                withPageElementArrow
                  (mapPaginationArrow constantMorphism sourceArrow) $
                    \mappedArrow ->
                      assert
                        "pagination morphisms map arrows between mapped endpoints"
                        ( pageElementPage (arrowSource mappedArrow) == 0
                          && pageElementPage (arrowTarget mappedArrow) == 0
                        )
                withPageElement
                  (mapPaginationElement identityPaginationMorphism five) $
                    \mapped ->
                      assert "the identity pagination morphism fixes objects"
                        ( pageElementPage mapped == pageElementPage five
                          && pageElementPosition mapped == pageElementPosition five
                        )
                withPageElementArrow
                  (mapPaginationArrow Category.id paddedToFinal) $ \mapped ->
                    assert "category identity keeps both pagination occurrences"
                      ( sameOccurrenceObservations (arrowSource mapped) paddedFive
                        && sameOccurrenceObservations (arrowTarget mapped) five
                      )
                let keepPadding =
                      paginationMorphism
                        (const somePaddedFive)
                        (\_ _ -> somePageElementTransportedReflexive somePaddedFive)
                    coherence = paginationCoherence sourcePagination
                    reduced = coherence Category.. keepPadding
                    delayed = keepPadding Category.. coherence
                withPageElement (mapPaginationObject reduced someFive) $ \actual ->
                  assert "coherence after padding returns the genuine occurrence"
                    (sameOccurrenceObservations actual five)
                withPageElement (mapPaginationObject delayed someFive) $ \actual ->
                  assert "padding after coherence retains the padded occurrence"
                    (sameOccurrenceObservations actual paddedFive)
                withPageElementArrow (mapPaginationArrow reduced paddedToFinal) $ \mapped ->
                  assert "category composition maps both pagination endpoints in order"
                    ( sameOccurrenceObservations (arrowSource mapped) five
                      && sameOccurrenceObservations (arrowTarget mapped) five
                    )
                let composed =
                      composePaginationMorphisms
                        identityPaginationMorphism
                        constantMorphism
                withPageElement
                  (mapPaginationElement composed five) $ \mapped ->
                    assert "pagination morphisms compose in categorical order"
                      ( pageElementPage mapped == 0
                        && pageElementPosition mapped == finiteOrdinal 0
                      )
          _ -> fail "test setup failed: expected pagination elements"

newtype TestCellData object = TestCellData Natural
  deriving (Eq, Show)

newtype TestDataTransformationValue atlas =
  TestDataTransformationValue Natural
  deriving (Eq, Show)

testDataTransformation
  :: DataTransformation TestDataTransformationValue
testDataTransformation =
  dataTransformation
    (\_ (TestDataTransformationValue value) ->
      TestDataTransformationValue value)
    (const ())
    (\_ _ _ -> ())

testPresheafEndomorphism
  :: (Natural -> Natural)
  -> DataTransformationHom TestDataTransformationValue TestDataTransformationValue
testPresheafEndomorphism change =
  dataTransformationHom
    testDataTransformation
    testDataTransformation
    (\(TestDataTransformationValue value) -> TestDataTransformationValue (change value))
    (\_ _ -> ())

incrementDataTransformation
  :: DataTransformationHom TestDataTransformationValue TestDataTransformationValue
incrementDataTransformation = testPresheafEndomorphism (+ 1)

-- The initial presheaf has no navigations: evaluating a purported navigation
-- on the represented Atlas's identity would produce a 'Void'. Consequently
-- it satisfies Lean's IsDaTraMap property vacuously.
newtype EmptyDataTransformationValue atlas =
  EmptyDataTransformationValue Void

emptyDataTransformation
  :: DataTransformation EmptyDataTransformationValue
emptyDataTransformation =
  dataTransformation
    (\_ (EmptyDataTransformationValue impossible) -> absurd impossible)
    (\(EmptyDataTransformationValue impossible) -> absurd impossible)
    (\_ _ (EmptyDataTransformationValue impossible) -> absurd impossible)

emptyDataTransformationMap
  :: DataTransformationMap EmptyDataTransformationValue
emptyDataTransformationMap =
  dataTransformationMap emptyDataTransformation $ \valueNavigation ->
    case mapNavigation valueNavigation (Yoneda Category.id) of
      EmptyDataTransformationValue impossible -> absurd impossible

newtype TestRestrictedDataValue atlas =
  TestRestrictedDataValue Natural
  deriving (Eq, Show)

data TestRestrictedDataValues

type instance
  DataTransversalValue TestRestrictedDataValues atlas =
    TestRestrictedDataValue atlas

type instance
  StableDataTransversalValue TestRestrictedDataValues atlas =
    TestRestrictedDataValue atlas

type instance
  StableConfederalDataValue
    TestRestrictedDataValues confederation =
      TestRestrictedDataValue confederation

testDataTransversal :: DataTransversal TestRestrictedDataValues
testDataTransversal =
  dataTransversal
    (\_ (TestRestrictedDataValue value) ->
      TestRestrictedDataValue value)
    (const ())
    (\_ _ _ -> ())

testTransversalEndomorphism
  :: (Natural -> Natural)
  -> DataTransversalHom TestRestrictedDataValues TestRestrictedDataValues
testTransversalEndomorphism change =
  dataTransversalHom
    testDataTransversal
    testDataTransversal
    (\(TestRestrictedDataValue value) ->
      TestRestrictedDataValue (change value))
    (\_ _ -> ())

testStableDataTransversal
  :: StableDataTransversal TestRestrictedDataValues
testStableDataTransversal =
  stableDataTransversal
    (\_ (TestRestrictedDataValue value) ->
      TestRestrictedDataValue value)
    (const ())
    (\_ _ _ -> ())

incrementStableDataTransversal
  :: StableDataTransversalHom
       TestRestrictedDataValues TestRestrictedDataValues
incrementStableDataTransversal =
  stableDataTransversalHom
    testStableDataTransversal
    testStableDataTransversal
    (\(TestRestrictedDataValue value) ->
      TestRestrictedDataValue (value + 1))
    (\_ _ -> ())

testStableConfederalData
  :: StableConfederalData TestRestrictedDataValues
testStableConfederalData =
  stableConfederalData
    (\_ (TestRestrictedDataValue value) ->
      TestRestrictedDataValue value)
    (const ())
    (\_ _ _ -> ())

testConfederalEndomorphism
  :: (Natural -> Natural)
  -> StableConfederalDataHom TestRestrictedDataValues TestRestrictedDataValues
testConfederalEndomorphism change =
  stableConfederalDataHom
    testStableConfederalData
    testStableConfederalData
    (\(TestRestrictedDataValue value) -> TestRestrictedDataValue (change value))
    (\_ _ -> ())

incrementStableConfederalData, doubleStableConfederalData
  :: StableConfederalDataHom TestRestrictedDataValues TestRestrictedDataValues
incrementStableConfederalData = testConfederalEndomorphism (+ 1)
doubleStableConfederalData = testConfederalEndomorphism (* 2)

horizontalSumComponents
  :: HorizontalSumValue
       TestRestrictedDataValues TestRestrictedDataValues object
  -> (Natural, Natural)
horizontalSumComponents value =
  withHorizontalSumValue value $
    horizontalSumObserver testStableConfederalData testStableConfederalData
      (\(HorizontalSumGenerator (Survey _ _ _ (TestRestrictedDataValue x) (TestRestrictedDataValue y))) -> (x, y))
      (const ())

data IdentityStableConfederalValues values

newtype IdentityStableConfederalValue values object =
  IdentityStableConfederalValue
    (StableConfederalDataValue values object)

type instance
  StableConfederalDataValue
    (IdentityStableConfederalValues values) object =
      IdentityStableConfederalValue values object

identityStableConfederalObject
  :: StableConfederalData values
  -> StableConfederalData
       (IdentityStableConfederalValues values)
identityStableConfederalObject source =
  stableConfederalData
    (\arrow (IdentityStableConfederalValue value) ->
      IdentityStableConfederalValue
        (mapStableConfederalData source arrow value))
    (\(IdentityStableConfederalValue value) ->
      stableConfederalDataIdentity source value)
    (\second first (IdentityStableConfederalValue value) ->
      stableConfederalDataComposition
        source second first value)

identityStableConfederalArrow
  :: StableConfederalData source
  -> StableConfederalData target
  -> StableConfederalDataHom source target
  -> StableConfederalDataHom
       (IdentityStableConfederalValues source)
       (IdentityStableConfederalValues target)
identityStableConfederalArrow source target arrow =
  stableConfederalDataHom
    (identityStableConfederalObject source)
    (identityStableConfederalObject target)
    (\(IdentityStableConfederalValue value) ->
      IdentityStableConfederalValue
        (mapStableConfederalDataHom arrow value))
    (\confederationArrow (IdentityStableConfederalValue value) ->
      stableConfederalDataHomNaturality
        arrow confederationArrow value)

identityStableConfederalEndofunctor
  :: StableConfederalDataEndofunctor
       IdentityStableConfederalValues
identityStableConfederalEndofunctor =
  stableConfederalDataEndofunctor
    identityStableConfederalObject
    identityStableConfederalArrow
    (\_ (IdentityStableConfederalValue _) -> ())
    (\_ _ _ second first (IdentityStableConfederalValue value) ->
      stableConfederalDataHomComposition second first value)

identityStableConfederalUnit
  :: StableConfederalData values
  -> StableConfederalDataHom
       values (IdentityStableConfederalValues values)
identityStableConfederalUnit source =
  stableConfederalDataHom
    source
    (identityStableConfederalObject source)
    IdentityStableConfederalValue
    (\_ _ -> ())

identityStableConfederalMultiplication
  :: StableConfederalData values
  -> StableConfederalDataHom
       (IdentityStableConfederalValues
         (IdentityStableConfederalValues values))
       (IdentityStableConfederalValues values)
identityStableConfederalMultiplication source =
  stableConfederalDataHom
    (identityStableConfederalObject
      (identityStableConfederalObject source))
    (identityStableConfederalObject source)
    (\(IdentityStableConfederalValue
        (IdentityStableConfederalValue value)) ->
          IdentityStableConfederalValue value)
    (\_ _ -> ())

identityStableConfederalFubini
  :: StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalDataHom
       (HorizontalSumValues
         (IdentityStableConfederalValues left)
         (IdentityStableConfederalValues right))
       (IdentityStableConfederalValues
         (HorizontalSumValues left right))
identityStableConfederalFubini left right =
  composeStableConfederalDataHoms
    (identityStableConfederalUnit (left |+| right))
    (horizontalSumHom
      (identityStableConfederalObject left) (identityStableConfederalObject right)
      left right (unwrap left) (unwrap right))
  where
    unwrap :: StableConfederalData v -> StableConfederalDataHom (IdentityStableConfederalValues v) v
    unwrap action =
      stableConfederalDataHom (identityStableConfederalObject action) action
        (\(IdentityStableConfederalValue value) -> value) (\_ _ -> ())

identityStableConfederalMonad
  :: CommutativeStableConfederalDataMonad
       IdentityStableConfederalValues
identityStableConfederalMonad =
  commutativeStableConfederalDataMonad
    (stableConfederalDataMonad
      identityStableConfederalEndofunctor
      identityStableConfederalUnit
      identityStableConfederalMultiplication
      (\_ _ _ _ -> ())
      (\_ _ _ (IdentityStableConfederalValue (IdentityStableConfederalValue _)) -> ())
      (\_ (IdentityStableConfederalValue _) -> ())
      (\_ (IdentityStableConfederalValue _) -> ())
      (\_ (IdentityStableConfederalValue (IdentityStableConfederalValue (IdentityStableConfederalValue _))) -> ()))
    identityStableConfederalFubini
    (\_ _ _ _ _ _ _ (IdentityStableConfederalValue _) _ (IdentityStableConfederalValue _) -> ())
    (\_ _ _ _ _ _ -> ())
    (\_ _ _ (IdentityStableConfederalValue (IdentityStableConfederalValue _))
           _ (IdentityStableConfederalValue (IdentityStableConfederalValue _)) -> ())
    (\_ _ _ _ agree i (IdentityStableConfederalValue x) -> agree i x)
    (\_ _ _ _ agree i (IdentityStableConfederalValue x) -> agree i x)
    (\_ _ _ _ _ _ agree i (IdentityStableConfederalValue x) j (IdentityStableConfederalValue y)
                      k (IdentityStableConfederalValue z) -> agree i x j y k z)
    (\_ _ _ _ _ agree i (IdentityStableConfederalValue x) j (IdentityStableConfederalValue y) ->
      agree i x j y)

incrementIdentityStableConfederalKleisli
  :: StableConfederalDataKleisliHom
       IdentityStableConfederalValues
       TestRestrictedDataValues
       TestRestrictedDataValues
incrementIdentityStableConfederalKleisli =
  stableConfederalKleisliHom
    (stableConfederalDataHom
      testStableConfederalData
      (identityStableConfederalObject
        testStableConfederalData)
      (\(TestRestrictedDataValue value) ->
        IdentityStableConfederalValue
          (TestRestrictedDataValue (value + 1)))
      (\_ _ -> ()))

identityStableConfederalNatural
  :: IdentityStableConfederalValue TestRestrictedDataValues object
  -> Natural
identityStableConfederalNatural
  (IdentityStableConfederalValue (TestRestrictedDataValue value)) = value

identityHorizontalSumComponents
  :: IdentityStableConfederalValue
       (HorizontalSumValues
         TestRestrictedDataValues TestRestrictedDataValues)
       object
  -> (Natural, Natural)
identityHorizontalSumComponents
  (IdentityStableConfederalValue value) = horizontalSumComponents value

-- Read two constant reports through the public, lookup-invariant eliminator.
observeTestPair
  :: StableConfederalData a -> StableConfederalData b
  -> (forall x y. StableConfederalDataValue a x -> StableConfederalDataValue b y -> Natural)
  -> StableConfederalDataHom (HorizontalSumValues a b) TestRestrictedDataValues
observeTestPair l r readPair =
  stableConfederalDataHom (horizontalSum l r) testStableConfederalData
    (\p -> withHorizontalSumValue p $
      horizontalSumObserver l r
        (\(HorizontalSumGenerator (Survey _ _ _ x y)) -> TestRestrictedDataValue (readPair x y))
        (const ()))
    (\_ _ -> ())

testStableConfederalFubini :: IO ()
testStableConfederalFubini = do
  let k = identityStableConfederalMonad
      a = testStableConfederalData
      office = emptyAtlasConfederation
      two = atlasHorizontalSum office office
      ab = horizontalSum a a
      ta = mapMonadObject k a
      x = TestRestrictedDataValue 11
      y = TestRestrictedDataValue 17
      unit = stableConfederalReturn k a
      p = mapStableConfederalDataHom unit x
      q = mapStableConfederalDataHom unit y
      z = mapStableConfederalDataHom unit (TestRestrictedDataValue 23)
      pair = horizontalSumValueAt office office p q
      comparison = stableConfederalFubini k a a
      xy = mapStableConfederalDataHom comparison pair
      yx = mapStableConfederalDataHom comparison (horizontalSumValueAt office office q p)
      yz = mapStableConfederalDataHom comparison (horizontalSumValueAt office office q z)
      pp = mapStableConfederalDataHom (stableConfederalReturn k ta) p
      qq = mapStableConfederalDataHom (stableConfederalReturn k ta) q
      leftUnit = observeTestPair emptyMap a (\_ (TestRestrictedDataValue n) -> n)
      rightUnit = observeTestPair a emptyMap (\(TestRestrictedDataValue n) _ -> n)
      packLeft = observeTestPair ab a (\v (TestRestrictedDataValue c) ->
        let (i, j) = horizontalSumComponents v in 10000 * i + 100 * j + c)
      packRight = observeTestPair a ab (\(TestRestrictedDataValue i) v ->
        let (j, c) = horizontalSumComponents v in 10000 * i + 100 * j + c)
      forward = observeTestPair a a (\(TestRestrictedDataValue i) (TestRestrictedDataValue j) -> 100 * i + j)
      backward = observeTestPair a a (\(TestRestrictedDataValue j) (TestRestrictedDataValue i) -> 100 * i + j)
      empty = mapStableConfederalDataHom (stableConfederalReturn k emptyMap) emptyMapPoint
      leftValue = mapStableConfederalDataHom (stableConfederalFubini k emptyMap a)
        (horizontalSumValueAt office office empty p)
      rightValue = mapStableConfederalDataHom (stableConfederalFubini k a emptyMap)
        (horizontalSumValueAt office office p empty)
      xyzLeft = mapStableConfederalDataHom (stableConfederalFubini k ab a)
        (horizontalSumValueAt two office xy z)
      xyzRight = mapStableConfederalDataHom (stableConfederalFubini k a ab)
        (horizontalSumValueAt office two p yz)
      observe source arrow = mapStableConfederalDataHom (stableConfederalFmap k source a arrow)
      thenLeft = composeStableConfederalDataHoms unit incrementStableConfederalData
      thenRight = composeStableConfederalDataHoms unit doubleStableConfederalData
      together = composeStableConfederalDataHoms comparison (horizontalSumHom a a ta ta thenLeft thenRight)
      result = mapStableConfederalDataHom (stableConfederalBind k ab ab comparison together) pair
      separate = mapStableConfederalDataHom comparison
        (horizontalSumValueAt office office
          (mapStableConfederalDataHom (stableConfederalBind k a a unit thenLeft) x)
          (mapStableConfederalDataHom (stableConfederalBind k a a unit thenRight) y))
  stableConfederalFubiniNatural k a a a a incrementStableConfederalData doubleStableConfederalData
    office p office q `seq` stableConfederalFubiniPure k a a office x office y `seq`
    stableConfederalFubiniJoin k a a office pp office qq `seq` pure ()
  stableConfederalFubiniLeftUnit k a a leftUnit identityStableConfederalDataHom
    (\_ _ -> ()) office p `seq`
    stableConfederalFubiniRightUnit k a a rightUnit identityStableConfederalDataHom
      (\_ _ -> ()) office p `seq` pure ()
  stableConfederalFubiniAssoc k a a a a packLeft packRight (\_ _ _ _ _ _ -> ())
    office p office q office z `seq`
    stableConfederalMonadCommutativity k a a a forward backward (\_ _ _ _ -> ())
      office p office q `seq` pure ()
  stableConfederalInterchange k a a a a unit unit thenLeft thenRight office x office y `seq` pure ()
  assert "return and join preserve both reports"
    (identityHorizontalSumComponents xy == (11, 17)
      && identityHorizontalSumComponents
        (mapStableConfederalDataHom (stableConfederalReturn k ab) (horizontalSumValueAt office office x y))
          == (11, 17)
      && identityHorizontalSumComponents
        (mapStableConfederalDataHom (stableConfederalJoin k ab)
          (mapStableConfederalDataHom (stableConfederalFmap k (horizontalSum ta ta) (mapMonadObject k ab) comparison)
            (mapStableConfederalDataHom (stableConfederalFubini k ta ta)
              (horizontalSumValueAt office office pp qq)))) == (11, 17))
  assert "the empty report is a unit on either side"
    (identityStableConfederalNatural (observe (horizontalSum emptyMap a) leftUnit leftValue) == 11
      && identityStableConfederalNatural (observe (horizontalSum a emptyMap) rightUnit rightValue) == 11
      && identityStableConfederalNatural (mapStableConfederalData ta (atlasLeftUnitorHom office) p) == 11
      && identityStableConfederalNatural (mapStableConfederalData ta (atlasRightUnitorHom office) p) == 11)
  assert "association retains all three reports in order"
    (identityStableConfederalNatural (observe (horizontalSum ab a) packLeft xyzLeft) == 111723
      && identityStableConfederalNatural (mapStableConfederalData ta (atlasAssociatorHom office office office)
        (observe (horizontalSum a ab) packRight xyzRight)) == 111723)
  assert "exchange reverses the slots before the reverse observation"
    (identityStableConfederalNatural (observe ab forward xy) == 1117
      && identityStableConfederalNatural (observe ab forward yx) == 1711
      && identityStableConfederalNatural (mapStableConfederalData ta (atlasBraiderHom office office)
        (observe ab backward yx)) == 1117)
  assert "joint bind and the two independent binds agree"
    (identityHorizontalSumComponents result == (12, 34)
      && identityHorizontalSumComponents separate == (12, 34))

testStableConfederalKleisliSyntax :: IO ()
testStableConfederalKleisliSyntax = do
  let object = testStableConfederalData
      identityProgram = Kleisli.return object
      stepProgram =
        Kleisli.step object incrementIdentityStableConfederalKleisli
      liftedProgram =
        Kleisli.lift object doubleStableConfederalData
      qualifiedDoProgram = Kleisli.do
        identityProgram
        stepProgram
        liftedProgram
      wrapped = identityStableConfederalObject object
      throughWrapper = Kleisli.do
        stepProgram
        Kleisli.lift wrapped (identityStableConfederalUnit object)
        Kleisli.lift wrapped (identityStableConfederalArrow object object doubleStableConfederalData)
        Kleisli.step object (stableConfederalKleisliHom Category.id)
      forwardComposition =
        identityProgram Kleisli.>=> stepProgram Kleisli.>=> liftedProgram
      reverseComposition =
        liftedProgram Kleisli.<=< stepProgram Kleisli.<=< identityProgram
      leftAssociated =
        (identityProgram Kleisli.>=> stepProgram)
          Kleisli.>=> liftedProgram
      rightAssociated =
        identityProgram
          Kleisli.>=> (stepProgram Kleisli.>=> liftedProgram)
      evaluate
        :: Kleisli.Program
             IdentityStableConfederalValues
             TestRestrictedDataValues
             TestRestrictedDataValues
        -> Natural
      evaluate program =
        identityStableConfederalNatural
          (mapStableConfederalKleisliHom
            (Kleisli.run identityStableConfederalMonad program)
            (TestRestrictedDataValue 29 :: TestRestrictedDataValue ()))
  let effect = identityStableConfederalMonad
      sample = TestRestrictedDataValue 29 :: TestRestrictedDataValue ()
      incrementK = incrementIdentityStableConfederalKleisli
      doubleK = stableConfederalKleisliHom
        (composeStableConfederalDataHoms (stableConfederalReturn effect object) doubleStableConfederalData)
      wrapK = stableConfederalKleisliHom
        (composeStableConfederalDataHoms (stableConfederalReturn effect wrapped) (identityStableConfederalUnit object))
      finishK = stableConfederalKleisliHom (identityStableConfederalArrow object object doubleStableConfederalData)
      runArrow h = identityStableConfederalNatural (mapStableConfederalKleisliHom h sample)
      leftPath = composeStableConfederalKleisliHoms effect wrapped object finishK
        (composeStableConfederalKleisliHoms effect object wrapped wrapK incrementK)
      rightPath = composeStableConfederalKleisliHoms effect object object
        (composeStableConfederalKleisliHoms effect wrapped object finishK wrapK) incrementK
  stableConfederalKleisliEvaluateReturn effect object sample `seq`
    stableConfederalKleisliEvaluateCompose effect object object doubleK incrementK sample `seq`
    stableConfederalKleisliBetween effect object object wrapped wrapK incrementK `seq` pure ()
  stableConfederalKleisliLeftIdentity effect object incrementK sample `seq`
    stableConfederalKleisliRightIdentity effect object object incrementK sample `seq`
    stableConfederalKleisliAssociativity effect object wrapped object finishK wrapK incrementK sample `seq` pure ()
  assert "Kleisli composition preserves its intermediate action and evaluation order"
    (runArrow leftPath == 60 && runArrow rightPath == 60
      && runArrow (stableConfederalKleisliBind effect object object doubleK incrementK) == 59
      && runArrow (stableConfederalKleisliHom (stableConfederalKleisliArrow incrementK)) == 30)
  Kleisli.runStep effect object incrementK `seq`
    Kleisli.runReturn effect object `seq`
    Kleisli.runLift effect object doubleStableConfederalData `seq`
    Kleisli.runSequence effect stepProgram liftedProgram `seq`
    Kleisli.returnFirst effect object stepProgram sample `seq`
    Kleisli.returnLast effect stepProgram sample `seq`
    Kleisli.liftCompose effect object object doubleStableConfederalData doubleStableConfederalData sample `seq`
    Kleisli.sequenceAssoc effect stepProgram (Kleisli.step wrapped wrapK) (Kleisli.step object finishK) sample `seq`
    assert "Kleisli syntax lifts a composite at the stored target"
      (evaluate (liftedProgram Kleisli.>=> liftedProgram) == 116
        && evaluate (Kleisli.lift object (composeStableConfederalDataHoms doubleStableConfederalData doubleStableConfederalData)) == 116)
  assert "Kleisli syntax return is the identity"
    (evaluate identityProgram == 29)
  assert "Kleisli syntax introduces an existing Kleisli arrow"
    (evaluate stepProgram == 30)
  assert "Kleisli syntax lifts a base-category arrow"
    (evaluate liftedProgram == 58)
  assert "qualified do sequences Kleisli arrows from left to right"
    (evaluate qualifiedDoProgram == 60
      && evaluate (liftedProgram Kleisli.>=> stepProgram) == 59)
  assert "Kleisli sequencing retains a distinct intermediate carrier"
    (evaluate throughWrapper == 60)
  assert "forward Kleisli composition agrees with qualified do"
    (evaluate forwardComposition == evaluate qualifiedDoProgram)
  assert "reverse Kleisli composition agrees with qualified do"
    (evaluate reverseComposition == evaluate qualifiedDoProgram)
  assert "Kleisli syntax composition is associative"
    (evaluate leftAssociated == evaluate rightAssociated)

testAtlasMembership :: IO ()
testAtlasMembership =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    let accepts _ (TestCellData value) = even value
        dataAt _ = dominion
          (\(TestCellData value) -> value)
          (\value -> if even value then Just (TestCellData value) else Nothing)
          (const ())
        mapData _ = domanialInsertion
          (\(TestCellData value) -> TestCellData value)
          (\(TestCellData value) -> Just (TestCellData value))
          (const ())
        cells = paginationPageElements valuePagination
        action = atlasPredicateDataAction cells accepts dataAt mapData
        presentation = atlasPresentationForPredicate valuePagination accepts action
          testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw
    in do
      atlas valuePagination (atlasRestrictedDataAction cells (atlasMembership accepts) dataAt mapData)
        testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw check
      atlasForPredicate valuePagination accepts action
        testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw check
      withAtlasPresentation presentation check
  where
    check :: Atlas a s TestCellData o f -> IO ()
    check valueAtlas = do
        mapM_ (\page ->
          case pageElementIndex (atlasPageElements valueAtlas) page (finiteOrdinal 0) of
            Nothing -> fail "missing restricted Atlas cell"
            Just index -> withPageElement (pageElement index) $ \cell -> do
              assert "Atlas construction retains accepted data"
                (atlasAcceptsDatum valueAtlas cell (TestCellData 2))
              assert "Atlas construction retains rejected data under padding"
                (not (atlasAcceptsDatum valueAtlas cell (TestCellData 3)))
              assert "restricted data lookup retains its membership filter"
                (unrank (atlasDataAt valueAtlas cell) 2 == Just (TestCellData 2)
                  && isNothing (unrank (atlasDataAt valueAtlas cell) 3))
              assert "coherence preserves accepted data"
                (normalizeAtlasDatum valueAtlas cell (TestCellData 2) == TestCellData 2)
              let normalization = atlasNormalizationArrow valueAtlas cell
                  normalized = normalizePageElement (atlasPageElements valueAtlas) cell
                  packed = atlasCellDominion valueAtlas cell
              assert "the normalization arrow keeps the input and targets the normalized cell"
                (sameOccurrenceObservations (arrowSource normalization) cell
                  && sameOccurrenceObservations (arrowTarget normalization) normalized)
              assert "normalization retains transport and its chosen inverse"
                (applyInsertion (mapAtlasData valueAtlas normalization) (TestCellData 2) == TestCellData 2
                  && preimage (mapAtlasData valueAtlas (normalizeAtlasArrow valueAtlas normalization))
                       (TestCellData 2) == Just (TestCellData 2))
              atlasCellDominionObservation valueAtlas cell
                (\selected carrier -> sameOccurrenceObservations selected cell
                  && dominionMembership carrier (TestCellData 2)) `seq` pure ()
              withPageElement (atlasCellDominionElement packed) $ \selected ->
                assert "cell projection preserves the complete padded occurrence"
                  (sameOccurrenceObservations selected cell)
              withAtlasCellDominion packed $ \selected carrier ->
                assert "cell elimination preserves its occurrence, predicate and decoder"
                  ( sameOccurrenceObservations selected cell
                    && dominionMembership carrier (TestCellData 2)
                    && not (dominionMembership carrier (TestCellData 3))
                    && unrank (memberDominion carrier) 2 == Just (TestCellData 2)
                    && isNothing (unrank (memberDominion carrier) 3)
                  )
              let trace = RawPageElement.pageElementTrace cell
                  observed = withAtlasCellTrace valueAtlas page trace $ \selected ->
                    sameOccurrenceObservations selected cell
                      && applyInsertion (atlasCellOriginRankInsertion valueAtlas selected) (TestCellData 2) == 2
                      && cellContainsRank valueAtlas selected 2
                      && not (cellContainsRank valueAtlas selected 3)
              assert "trace lookup retains the chosen origin inverse" (observed == Just True)
              checkRestrictedCoverage valueAtlas cell
          ) [0, 1, 7]
        withPageElement (originPageElement (atlasPageElements valueAtlas)) $ \origin ->
          atlasExtentObservation valueAtlas origin (\selected _ -> sameOccurrenceObservations selected origin) `seq`
          withAtlasCellDominion (atlasExtent valueAtlas) (\selected extent ->
            assert "extent retains its original occurrence, membership and decoder"
              (sameOccurrenceObservations selected origin
                && dominionMembership extent (TestCellData 2)
                && not (dominionMembership extent (TestCellData 3))
                && unrank (memberDominion extent) 2 == Just (TestCellData 2)
                && isNothing (unrank (memberDominion extent) 3)
                && extentContainsRank valueAtlas 2 && not (extentContainsRank valueAtlas 3)))

-- The source may be padded. The certified region of this one-cell Atlas
-- always lives on page zero, so interchanging the two is observable.
checkRestrictedCoverage :: Atlas a s TestCellData o f -> PageElement s x -> IO ()
checkRestrictedCoverage owner source = do
  let position = encodeNaturalList (ordinalCoefficients (finiteOrdinal 0))
      hit = pairNatural position 2
      miss = pairNatural position 3
      normalized = normalizeAtlasElement owner source
  assert "covered lookup keeps a hole in the regional decoder"
    (isNothing (atlasCoverageAt owner source miss) && isNothing (atlasCoveredAt owner source miss))
  case (atlasCoverageAt owner source hit, atlasCoveredAt owner source hit) of
    (Just (datum, witness), Just packed) -> do
      atlasCoveredAtResult owner source hit datum witness `seq`
        coverageWitnessNormalized owner source datum witness `seq`
        coverageRankNormalized owner source datum hit `seq` pure ()
      assert "the decoded region supplies the same canonical rank before and after normalization"
        (datum == TestCellData 2 && coveredPageElementValid owner packed
          && coverageWitnessCovers owner source datum witness
          && coverageWitnessCovers owner normalized datum witness
          && atlasCoverageRank owner source datum witness == hit
          && atlasCoverageRank owner normalized datum witness == hit)
      withAtlasCoveredPageElementOf owner packed $ \selected value evidence -> do
        assert "covered lookup retains the padded source and dependent datum"
          (sameOccurrenceObservations selected source && value == TestCellData 2
            && coverageWitnessCovers owner selected value evidence)
        withAtlasCoverageWitness owner witness $ \region regional ->
          withAtlasCoverageWitness owner evidence $ \actual stored ->
            assert "covered lookup retains the final region, datum and cached rank"
              (sameOccurrenceObservations actual region && sameOccurrenceObservations actual normalized
                && regional == TestCellData 2 && stored == TestCellData 2
                && coverageWitnessOriginRank witness == 2 && coverageWitnessOriginRank evidence == 2)
    _ -> fail "missing covered datum at a populated region rank"

-- The page offset makes it observable whether 'atlasDataAt' normalized its
-- input before consulting the canonical data assignment.
testAtlasDataAt
  :: PageElement scope object
  -> Dominion (TestCellData object)
testAtlasDataAt occurrence =
  dominion
    (\(TestCellData value) -> pageElementPage occurrence + value)
    (\value ->
      if value < pageElementPage occurrence
        then Nothing
        else Just
          (TestCellData (value - pageElementPage occurrence)))
    (const ())

-- Likewise, this action would visibly shift a value if it were ever called on
-- an unnormalized padded arrow.  On the one-page test atlas every canonical
-- arrow is an identity, so the documented functor and disjointness laws hold.
testAtlasMapData
  :: PageElementArrow scope source target
  -> DomanialInsertion
       (TestCellData source)
       (TestCellData target)
testAtlasMapData pageArrow =
  domanialInsertion
    (\(TestCellData value) ->
      TestCellData (pageElementPage (arrowSource pageArrow) + value))
    (\(TestCellData value) ->
      if value < pageElementPage (arrowSource pageArrow)
        then Nothing
        else Just
          (TestCellData
            (value - pageElementPage (arrowSource pageArrow))))
    (const ())

doubleTestCellData
  :: DomanialInsertion
       (TestCellData source)
       (TestCellData target)
doubleTestCellData = doubleWithOddPreimage Nothing

doubleWithOddPreimage
  :: Maybe Natural
  -> DomanialInsertion (TestCellData source) (TestCellData target)
doubleWithOddPreimage oddPreimage =
  domanialInsertion
    (\(TestCellData value) -> TestCellData (value * 2))
    (\(TestCellData value) ->
      if even value
        then Just (TestCellData (value `div` 2))
        else TestCellData <$> oddPreimage)
    (const ())

testAtlasIdentityLaw
  :: PageElement scope object
  -> TestCellData object
  -> ()
testAtlasIdentityLaw _ _ = ()

testAtlasCompositionLaw
  :: PageElementArrow scope middle target
  -> PageElementArrow scope source middle
  -> ()
  -> TestCellData source
  -> ()
testAtlasCompositionLaw _ _ _ _ = ()

testAtlasCoherenceLaw
  :: PageElement scope object
  -> PageElementArrow scope object object
  -> ()
  -> TestCellData object
  -> ()
testAtlasCoherenceLaw _ _ _ _ = ()

testAtlasDisjointLaw
  :: PageElement scope leftObject
  -> PageElement scope rightObject
  -> PageElementArrow scope leftObject originObject
  -> PageElementArrow scope rightObject originObject
  -> ()
  -> TestCellData leftObject
  -> TestCellData rightObject
  -> ()
testAtlasDisjointLaw _ _ _ _ _ _ _ = ()

-- Compare the complete dependent image on a padded occurrence while also
-- exercising the production symbolic data evaluator and its partial inverse.
checkSymbolicImageComposition
  :: Atlas sa ss TestCellData so sf -> Atlas ma ms TestCellData mo mf
  -> Atlas ta ts TestCellData to tf
  -> AtlasHom (AtlasObject sa ss TestCellData) (AtlasObject ma ms TestCellData)
  -> AtlasHom (AtlasObject ma ms TestCellData) (AtlasObject ta ts TestCellData)
  -> PageElement ss cell -> Natural -> IO ()
checkSymbolicImageComposition owner middle target first second source expected = do
  let witness = atlasWitness owner
      input = TransversalPayload.TransversalImage source (TestCellData 17)
      combined = composeAtlasHoms second first
      actual = MaterializedImage.mapMaterializedTransversalImage owner target
        (materializeAtlasHom witness combined) input
      intermediate = MaterializedImage.mapMaterializedTransversalImage owner middle
        (materializeAtlasHom witness first) input
      sequential = MaterializedImage.mapMaterializedTransversalImage middle target
        (materializeAtlasHom (atlasWitness middle) second) intermediate
  SymbolicImage.symbolicCompositeTransversalImage first second witness owner middle target input `seq` pure ()
  assert "symbolic composition retains valid intermediate and final images"
    ( TransversalPayload.transversalImageValid middle intermediate
      && TransversalPayload.transversalImageValid target actual
      && TransversalPayload.transversalImageValid target sequential
    )
  case (actual, sequential) of
    (TransversalPayload.TransversalImage actualCell (TestCellData actualDatum),
      TransversalPayload.TransversalImage sequentialCell (TestCellData sequentialDatum)) ->
        assert "symbolic normalization preserves the complete occurrence and datum"
          ( pageElementPage actualCell == 0
            && pageElementPage sequentialCell == 0
            && pageElementPosition actualCell == pageElementPosition sequentialCell
            && RawPageElement.pageElementTrace actualCell == RawPageElement.pageElementTrace sequentialCell
            && actualDatum == expected && sequentialDatum == expected
          )
  withAtlasMorphismImage (mapAtlasHomData witness combined source) $ \stored ->
    assert "symbolic production evaluation retains the data action and inverse"
      ( pageElementPage (ownedInsertionTarget stored) == 0
        && applyInsertion (ownedInsertionMapping stored) (TestCellData 17) == TestCellData expected
        && preimage (ownedInsertionMapping stored) (TestCellData expected) == Just (TestCellData 17)
      )

testAtlas :: IO ()
testAtlas =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    let dataAction = atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData
    in atlas
      valuePagination
      dataAction
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        let elements = atlasPageElements valueAtlas
        in case
          ( pageElement <$> pageElementIndex elements 0 (finiteOrdinal 0)
          , pageElement <$> pageElementIndex elements 100 (finiteOrdinal 0)
          ) of
            (Just someOrigin, Just somePadded) ->
              withPageElement someOrigin $ \origin ->
                withPageElement somePadded $ \padded -> do
                  assert "atlas retains its pagination and cardinality"
                    ( atlasCardinality valueAtlas == 1
                      && folioLength (atlasFolio valueAtlas) == 1
                      && paginationCardinality
                        (atlasPagination valueAtlas) == 1
                    )
                  let normalized = normalizeAtlasElement valueAtlas padded
                  assert "atlas element observation uses the padded spine"
                    ( pageElementPage padded == 100
                      && pageElementPage normalized == 0
                    )
                  assert "atlas data lookup uses the canonical representative"
                    (rank
                      (atlasDataAt valueAtlas padded)
                      (TestCellData 7) == 7)
                  let paddedToOrigin = pageElementArrow padded origin
                      normalizedArrow =
                        normalizeAtlasArrow valueAtlas paddedToOrigin
                      mappedDatum =
                        applyInsertion
                          (mapAtlasData valueAtlas paddedToOrigin)
                          (TestCellData 11)
                  let suppliedData = atlasActionDataAt dataAction padded
                      suppliedMap = atlasActionMap dataAction paddedToOrigin
                  assert "unrestricted Atlas callbacks retain the padded occurrence and both misses"
                    ( atlasMembershipAccepts (atlasActionMembership dataAction) padded (TestCellData 3)
                      && rank suppliedData (TestCellData 3) == 103
                      && applyInsertion suppliedMap (TestCellData 3) == TestCellData 103
                      && unrank suppliedData 103 == Just (TestCellData 3)
                      && preimage suppliedMap (TestCellData 103) == Just (TestCellData 3)
                      && isNothing (unrank suppliedData 99)
                      && isNothing (preimage suppliedMap (TestCellData 99))
                    )
                  assert "atlas arrow action uses canonical endpoints"
                    ( pageElementPage (arrowSource normalizedArrow) == 0
                      && pageElementPage (arrowTarget normalizedArrow) == 0
                      && mappedDatum == TestCellData 11
                    )
                  let coherence = atlasNormalizationArrow valueAtlas padded
                      coherenceMap = mapAtlasData valueAtlas coherence
                      datum = TestCellData 13
                  atlasCoherenceWitness valueAtlas padded coherence datum `seq`
                    assert "the stored normalization arrow and coherence agree in both directions"
                      ( normalizeAtlasDatum valueAtlas padded datum == datum
                        && applyInsertion coherenceMap datum == datum
                        && preimage coherenceMap datum == Just datum
                        && preimage (atlasDataCoherence valueAtlas padded) datum == Just datum
                      )
                  withAtlasPageChain valueAtlas 100 $ \pageChain ->
                    assert "atlas pages expose the padded final chain"
                      (chainOrderType pageChain == chainOrderType unitChain)
                  case pageElementIndex elements 100 (finiteOrdinal 0) of
                    Nothing ->
                      fail "test setup failed: expected an atlas cell index"
                    Just paddedCellIndex ->
                      withPageElement
                        (atlasPageCell valueAtlas paddedCellIndex) $ \cell ->
                        assert "atlas page cells retain their spine page"
                          (pageElementPage cell == 100)
                  withPageElement (atlasOriginCell valueAtlas) $ \originCell ->
                    assert "atlas origin cell is on page zero"
                      ( pageElementPage originCell == 0
                        && pageElementPosition originCell == finiteOrdinal 0
                      )
                  withAtlasCellDominion (atlasExtent valueAtlas) $
                    \extentCell extentDominion ->
                      assert "atlas extent is the origin dominion"
                        ( pageElementPage extentCell == 0
                          && rank (memberDominion extentDominion) (TestCellData 5) == 5
                        )
                  case chainIndex
                    (atlasTerritoryChain valueAtlas)
                    (finiteOrdinal 0) of
                    Nothing ->
                      fail "test setup failed: expected a territory index"
                    Just territoryIndex -> do
                      withAtlasCellDominion
                        (atlasTerritory valueAtlas territoryIndex) $
                          \territoryCell territoryDominion ->
                            assert "atlas territory uses the final genuine page"
                              ( pageElementPage territoryCell == 0
                                && rank (memberDominion territoryDominion) (TestCellData 5) == 5
                              )
                      withAtlasCellDominion
                        (atlasRegion valueAtlas territoryIndex) $
                          \regionCell regionDominion ->
                            assert "atlas regions are territory members"
                              ( pageElementPage regionCell == 0
                                && rank (memberDominion regionDominion) (TestCellData 5) == 5
                              )
                  assert "atlas element ordering compares canonical cells"
                    (not (atlasElementLT valueAtlas padded origin))
                  atlasCoherenceIdempotent valueAtlas padded `seq`
                    assert "atlas coherence is pointwise idempotent"
                      ( normalizeAtlasElement valueAtlas
                          (normalizeAtlasElement valueAtlas padded)
                        == normalizeAtlasElement valueAtlas padded
                      )
                  withPageElement
                    (mapPaginationElement (atlasCoherence valueAtlas) padded) $
                      \coherent ->
                        assert "atlas exposes pagination coherence"
                          (pageElementPage coherent == 0)
                  let coherentIdentity = identityAtlasMorphism valueAtlas
                  withPageElement
                    (mapAtlasMorphismElement coherentIdentity padded) $
                      \coherent ->
                        assert "atlas identity is its coherence map"
                          (pageElementPage coherent == 0)
                  withPageElement
                    (mapAtlasHomElement
                      (atlasWitness valueAtlas)
                      Category.id
                      padded) $ \coherent ->
                        assert
                          "Control.Category identity materializes as Atlas coherence"
                          (pageElementPage coherent == 0)
                  atlas
                    valuePagination
                    dataAction
                    testAtlasIdentityLaw
                    testAtlasCompositionLaw
                    testAtlasCoherenceLaw
                    testAtlasDisjointLaw $ \targetAtlas -> do
                      let valueMorphism =
                            atlasMorphism
                              (atlasMorphismAction
                                identityAtlasObjectMap
                                valueAtlas
                                targetAtlas
                                id
                                (const identityInsertion)
                                (\_ _ -> ())
                                (\_ _ -> ()))
                          valueHom = atlasHomFor AtlasObjectEquality AtlasObjectEquality valueMorphism
                          valueWitness = atlasWitness valueAtlas
                          valueTransposal =
                            atlasTransposal
                              valueWitness
                              valueHom
                              (\targetElement ->
                                withAtlasTransposalElement targetElement $
                                  \targetOccurrence ->
                                    Just
                                      (atlasTransposalElement
                                        valueWitness
                                        targetOccurrence))
                              (TransposalReindex.relabelOwnedTransposalElement valueAtlas targetAtlas)
                              (Just . TransposalReindex.relabelOwnedTransposalElement targetAtlas valueAtlas)
                              (const ())
                          includedIdentityTransposal =
                            Category.id Category.. valueTransposal
                          leftHom = Category.id Category.. valueHom
                          rightHom = valueHom Category.. Category.id
                          associatedLeftHom =
                            Category.id Category.. rightHom
                          associatedRightHom =
                            leftHom Category.. Category.id
                          incrementedTwice =
                            incrementDataTransformation
                              Category.. incrementDataTransformation
                      withPageElement
                        (mapAtlasMorphismElement valueMorphism padded) $
                          \mapped ->
                            assert
                              "atlas morphisms normalize their page action"
                              (pageElementPage mapped == 0)
                      let sourceElement =
                            atlasTransposalElement valueWitness padded
                          mappedElement =
                            mapAtlasTransposalObject
                              includedIdentityTransposal
                              sourceElement
                      OwnedPageElement.withOriginPageElement (atlasPageElements valueAtlas) $ \owned ->
                        atlasTransposalLeftInverse includedIdentityTransposal
                          (OwnedTransposal.ownedTransposalElementAt valueAtlas owned) `seq` pure ()
                      assert
                        "atlas transposals retain a left inverse under identity"
                        ( atlasTransposalPreimage
                            includedIdentityTransposal
                            mappedElement
                            == Just sourceElement
                        )
                      withAtlasTransposalElement mappedElement $ \mapped ->
                        assert
                          "atlas transposals act on genuine Atlas elements"
                          (pageElementPage mapped == 0)
                      withPageElement
                        (mapAtlasTransposalElement
                          valueWitness
                          includedIdentityTransposal
                          padded) $ \mapped ->
                            assert
                              "the transposal inclusion retains the Atlas action"
                              (pageElementPage mapped == 0)
                      withAtlasMorphismImage
                        (mapAtlasMorphismData valueMorphism padded) $
                          \image ->
                            assert
                              "atlas morphisms retain dependent data targets"
                              ( ownedInsertionSource image == padded
                                && pageElementPage (ownedInsertionTarget image) == 0
                                && atlasAcceptsDatum (ownedInsertionSourceOwner image)
                                  (ownedInsertionSource image) (TestCellData 17)
                                && atlasAcceptsDatum (ownedInsertionTargetOwner image)
                                  (ownedInsertionTarget image) (TestCellData 17)
                                && applyInsertion (ownedInsertionMapping image) (TestCellData 17)
                                  == TestCellData 17
                                && preimage (ownedInsertionMapping image) (TestCellData 17)
                                  == Just (TestCellData 17)
                              )
                      withPageElementArrow
                        (mapAtlasMorphismArrow
                          valueMorphism paddedToOrigin) $ \mappedArrow ->
                            assert "atlas morphisms map page arrows"
                              ( pageElementPage (arrowSource mappedArrow) == 0
                                && pageElementPage (arrowTarget mappedArrow) == 0
                              )
                      let doubling = atlasMorphism
                            (atlasMorphismAction identityAtlasObjectMap valueAtlas targetAtlas id
                              (const doubleTestCellData)
                              (\_ _ -> ()) (\_ _ -> ()))
                          shifting = atlasMorphism
                            (atlasMorphismAction identityAtlasObjectMap targetAtlas targetAtlas id
                              (const (domanialInsertion
                                (\(TestCellData input) -> TestCellData (input + 1))
                                (\(TestCellData output) ->
                                  if output > 0 then Just (TestCellData (output - 1)) else Nothing)
                                (const ())))
                              (\_ _ -> ()) (\_ _ -> ()))
                          composite = composeAtlasMorphisms shifting doubling
                          checkCompleteImage image = withAtlasMorphismImage image $ \stored ->
                            assert "complete action retains both stages of the dependent insertion"
                              ( ownedInsertionSource stored == padded
                                && pageElementPage (ownedInsertionTarget stored) == 0
                                && applyInsertion (ownedInsertionMapping stored) (TestCellData 17) == TestCellData 35
                                && preimage (ownedInsertionMapping stored) (TestCellData 35) == Just (TestCellData 17)
                                && isNothing (preimage (ownedInsertionMapping stored) (TestCellData 34))
                                && isNothing (preimage (ownedInsertionMapping stored) (TestCellData 0))
                              )
                      let doublingHom = atlasHomFor AtlasObjectEquality AtlasObjectEquality doubling
                          shiftingHom = atlasHomFor AtlasObjectEquality AtlasObjectEquality shifting
                      checkSymbolicImageComposition valueAtlas valueAtlas targetAtlas
                        identityAtlasHom doublingHom padded 34
                      checkSymbolicImageComposition valueAtlas targetAtlas targetAtlas
                        doublingHom identityAtlasHom padded 34
                      checkSymbolicImageComposition valueAtlas valueAtlas valueAtlas
                        identityAtlasHom identityAtlasHom padded 17
                      checkSymbolicImageComposition valueAtlas targetAtlas targetAtlas
                        (composeAtlasHoms shiftingHom doublingHom) shiftingHom padded 36
                      checkCompleteImage (mapAtlasMorphismData composite padded)
                      MorphismData.withAtlasMorphismDataAction composite $ \action _ _ ->
                        checkCompleteImage (MorphismData.mapAtlasMorphismActionData action padded)
                      MorphismData.withCompositeAtlasMorphismDataActions shifting doubling $ \second first _ _ _ ->
                        checkCompleteImage
                          (MorphismData.mapAtlasMorphismActionData (composeAtlasMorphismActions second first) padded)
                      -- Both stages double. Only their chosen inverses distinguish
                      -- the actions. The outer decoder sends 53 to 19, then the
                      -- inner decoder sends 19 to 7. Reversing them gives 19.
                      let aliasDouble oddResult = atlasMorphism
                            (atlasMorphismAction identityAtlasObjectMap valueAtlas valueAtlas id
                              (const (doubleWithOddPreimage (Just oddResult)))
                              (\_ _ -> ()) (\_ _ -> ()))
                          aliasComposite = composeAtlasMorphisms (aliasDouble 19) (aliasDouble 7)
                          packet = MorphismComplete.completeAtlasMorphismAction aliasComposite
                      forM_ [ ("normalized composition", aliasComposite)
                            , ("complete primitive", MorphismComplete.completeMorphismPrimitive packet)
                            , ("selected action", withAtlasMorphismAction aliasComposite (\action _ -> atlasMorphism action))
                            ] $ \(route, morphism) ->
                        withAtlasMorphismImage (mapAtlasMorphismData morphism padded) $ \stored ->
                          let component = ownedInsertionMapping stored in
                          assert (route ++ " retains successful off-image preimages in reverse order")
                            ( pageElementPage (ownedInsertionTarget stored) == 0
                              && applyInsertion component (TestCellData 13) == TestCellData 52
                              && preimage component (TestCellData 52) == Just (TestCellData 13)
                              && preimage component (TestCellData 53) == Just (TestCellData 7)
                            )
                      let inputImage = TransversalPayload.TransversalImage padded (TestCellData 17)
                          firstImage = MaterializedImage.mapMaterializedTransversalImage
                            valueAtlas targetAtlas doubling inputImage
                          sequentialImage = MaterializedImage.mapMaterializedTransversalImage
                            targetAtlas targetAtlas shifting firstImage
                          compositeImage = MaterializedImage.mapMaterializedTransversalImage
                            valueAtlas targetAtlas composite inputImage
                      assert "materialized composition retains valid intermediate and final images"
                        ( TransversalPayload.transversalImageValid targetAtlas firstImage
                          && TransversalPayload.transversalImageValid targetAtlas sequentialImage
                          && TransversalPayload.transversalImageValid targetAtlas compositeImage
                        )
                      case (compositeImage, sequentialImage) of
                        (TransversalPayload.TransversalImage compositeCell (TestCellData compositeDatum),
                          TransversalPayload.TransversalImage sequentialCell (TestCellData sequentialDatum)) ->
                            assert "materialized composite and sequential evaluation retain the same occurrence and datum"
                              ( pageElementPage compositeCell == 0
                                && pageElementPage sequentialCell == 0
                                && pageElementPosition compositeCell == pageElementPosition sequentialCell
                                && RawPageElement.pageElementTrace compositeCell == RawPageElement.pageElementTrace sequentialCell
                                && compositeDatum == 35 && sequentialDatum == 35
                              )
                      MorphismData.withAtlasMorphismDataAction (identityAtlasMorphism valueAtlas) $ \action _ _ ->
                        withAtlasMorphismImage (MorphismData.mapAtlasMorphismActionData action padded) $ \stored ->
                          assert "complete identity action retains its normalized insertion"
                            ( pageElementPage (ownedInsertionTarget stored) == 0
                              && applyInsertion (ownedInsertionMapping stored) (TestCellData 17) == TestCellData 17
                              && preimage (ownedInsertionMapping stored) (TestCellData 17) == Just (TestCellData 17)
                            )
                      MorphismData.withIdentityAtlasMorphismDataAction coherentIdentity $ \storedOwner _ ->
                        withAtlasMorphismImage
                          (MorphismData.mapAtlasMorphismActionData (identityAtlasMorphismAction storedOwner) padded) $ \stored ->
                            assert "identity elimination retains the owning source and complete insertion"
                              ( ownedInsertionSource stored == padded
                                && pageElementPage (ownedInsertionTarget stored) == 0
                                && applyInsertion (ownedInsertionMapping stored) (TestCellData 17) == TestCellData 17
                                && preimage (ownedInsertionMapping stored) (TestCellData 17) == Just (TestCellData 17)
                              )
                      let identityImage = MaterializedImage.mapMaterializedTransversalImage
                            valueAtlas valueAtlas coherentIdentity inputImage
                          normalizedImage = TransversalPayload.normalizeTransversalImage valueAtlas inputImage
                      assert "materialized identity retains a valid dependent image"
                        (TransversalPayload.transversalImageValid valueAtlas identityImage)
                      case (identityImage, normalizedImage) of
                        (TransversalPayload.TransversalImage identityCell (TestCellData identityDatum),
                          TransversalPayload.TransversalImage normalizedCell (TestCellData normalizedDatum)) ->
                            assert "materialized identity normalizes the padded occurrence and preserves its datum"
                              ( pageElementPage identityCell == 0
                                && pageElementPage normalizedCell == 0
                                && pageElementPosition identityCell == pageElementPosition normalizedCell
                                && RawPageElement.pageElementTrace identityCell == RawPageElement.pageElementTrace normalizedCell
                                && identityDatum == 17 && normalizedDatum == 17
                              )
                      withPageElement
                        (mapAtlasHomElement
                          (atlasWitness valueAtlas)
                          leftHom
                          padded) $ \mapped ->
                            assert
                              "Control.Category AtlasHom left identity"
                              (pageElementPage mapped == 0)
                      withPageElement
                        (mapAtlasHomElement
                          (atlasWitness valueAtlas)
                          rightHom
                          padded) $ \mapped ->
                            assert
                              "Control.Category AtlasHom right identity"
                              (pageElementPage mapped == 0)
                      withAtlasMorphismImage
                        (mapAtlasHomData
                          (atlasWitness valueAtlas)
                          associatedLeftHom
                          padded) $ \leftImage ->
                            withAtlasMorphismImage
                              (mapAtlasHomData
                                (atlasWitness valueAtlas)
                                associatedRightHom
                                padded) $ \rightImage ->
                                  case
                                    ( applyInsertion (ownedInsertionMapping leftImage)
                                        (TestCellData 23)
                                    , applyInsertion (ownedInsertionMapping rightImage)
                                        (TestCellData 23)
                                    ) of
                                    (TestCellData left, TestCellData right) ->
                                      assert
                                        "Control.Category AtlasHom associativity"
                                        (left == right)
                      assert "DaTra presheaves act contravariantly on AtlasHom"
                        ( mapDataTransformation
                            testDataTransformation
                            valueHom
                            (TestDataTransformationValue 29)
                          == TestDataTransformationValue 29
                        )
                      dataTransformationIdentity
                        testDataTransformation
                        (TestDataTransformationValue 29) `seq`
                          dataTransformationComposition
                            testDataTransformation
                            Category.id
                            valueHom
                            (TestDataTransformationValue 29) `seq`
                              dataTransformationHomNaturality
                                incrementDataTransformation
                                valueHom
                                (TestDataTransformationValue 29) `seq`
                                  pure ()
                      assert
                        "DaTra natural transformations compose pointwise"
                        ( mapDataTransformationHom
                            incrementedTwice
                            (TestDataTransformationValue 29)
                          == TestDataTransformationValue 31
                        )
                      case mapDataTransformation
                        yoneda
                        valueHom
                        (Yoneda Category.id) of
                          Yoneda representedArrow ->
                            withPageElement
                              (mapAtlasHomElement
                                (atlasWitness valueAtlas)
                                representedArrow
                                padded) $ \mapped ->
                                  assert
                                    "Yoneda acts by presheaf precomposition"
                                    (pageElementPage mapped == 0)
                      yonedaMapComponent valueHom Category.id `seq` pure ()
                      case mapDataTransformationHom
                        (yonedaMap valueHom)
                        (Yoneda Category.id) of
                          Yoneda representedArrow ->
                            withPageElement
                              (mapAtlasHomElement
                                (atlasWitness valueAtlas)
                                representedArrow
                                padded) $ \mapped ->
                                  assert
                                    "Yoneda embeds AtlasHom by postcomposition"
                                    (pageElementPage mapped == 0)
            _ -> fail "test setup failed: expected atlas elements"

-- Check the raw-arrow precondition used by the verified extent helper,
-- including for occurrences on the padded spine.
checkAtlasOriginArrow
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> IO ()
checkAtlasOriginArrow valueAtlas source =
  withPageElement (atlasOriginCell valueAtlas) $ \origin ->
    assert "a checked cell has an arrow to its Atlas origin"
      (pageElementPage origin <= pageElementPage source
        && pageElementTransported source origin)

-- The source cell ranks its data locally, while a merge stores their ranks
-- after transport to the origin. Its inverse deliberately returns candidates
-- outside its image, so membership must check the candidate's forward image.
checkMergeOriginRanks
  :: Atlas sourceAtlasScope sourceScope TestCellData () Bool
  -> Atlas targetAtlasScope targetScope targetData targetOrigin targetFinal
  -> OrderedAtlasTransposal
       (AtlasObject sourceAtlasScope sourceScope TestCellData)
       (AtlasObject targetAtlasScope targetScope targetData)
  -> (Natural -> Natural)
  -> IO ()
checkMergeOriginRanks sourceAtlas targetAtlas inclusion encodeRank =
  mapM_ check [(1, 6), (2, 12), (5, 12)]
  where
    check (pageNumber, expectedRank) =
      case pageElementIndex (atlasPageElements sourceAtlas) pageNumber (finiteOrdinal 0) of
        Nothing -> fail "missing source cell"
        Just sourceIndex -> withPageElement (pageElement sourceIndex) $ \source ->
          withAtlasMorphismImage
            (mapOrderedAtlasTransposalData (atlasWitness sourceAtlas) inclusion source) $
              \imagePacket -> do
                let target = ownedInsertionTarget imagePacket
                    component = ownedInsertionMapping imagePacket
                checkAtlasOriginArrow sourceAtlas source
                checkAtlasOriginArrow targetAtlas target
                let targetDominion = atlasDataAt targetAtlas target
                    sourceDatum = TestCellData 3
                    image = applyInsertion component sourceDatum
                assert "merge inclusion stores the transported origin rank"
                  (rank targetDominion image == encodeRank expectedRank)
                assert "merge and sequence retain membership at assembly"
                  (atlasAcceptsDatum targetAtlas target image)
                assert "merge inclusion recovers data from their origin ranks"
                  (preimage component image == Just sourceDatum)
                assert "merge membership rejects a false inverse candidate"
                  (isNothing (unrank targetDominion (encodeRank 1)))
                withPageElement (atlasOriginCell sourceAtlas) $ \sourceOrigin ->
                  withAtlasMorphismImage
                    (mapOrderedAtlasTransposalData (atlasWitness sourceAtlas) inclusion sourceOrigin) $
                      \originImage -> do
                        let targetOrigin = ownedInsertionTarget originImage
                            originComponent = ownedInsertionMapping originImage
                        let sourceTransport = mapAtlasData sourceAtlas (pageElementArrow source sourceOrigin)
                            targetTransport = mapAtlasData targetAtlas (pageElementArrow target targetOrigin)
                            targetOriginDominion = atlasDataAt targetAtlas targetOrigin
                        assert "merge inclusion commutes with transport to the extent"
                          (rank targetOriginDominion (applyInsertion targetTransport image)
                            == rank targetOriginDominion
                              (applyInsertion originComponent (applyInsertion sourceTransport sourceDatum)))

-- A page can be padded on the left while the right member still has a
-- genuine cell there. Its offset uses the repeated width of the left page.
testAtlasMergeUnequalDepths :: IO ()
testAtlasMergeUnequalDepths = withPartialCoverageAtlas $ \deep ->
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked -> do
    let shallow = rankedDominionAtlas ranked
    atlasMerge deep shallow $ \merged ->
      checkMergeOriginRanks deep merged (atlasMergeLeftOrderedTransposal deep shallow merged) (2 *)
    atlasMerge shallow deep $ \merged -> do
      let right = atlasMergeRightOrderedTransposal shallow deep merged
      checkMergeOriginRanks deep merged right (\n -> 2 * n + 1)
      forM_ [2, 5] $ \page -> do
        target <- checkOwningInclusionAt deep right page (finiteOrdinal 1)
        let expected = OwnedTransposal.indexedOwnedTransposal merged (page + 1)
                         (addOrdinals omega (finiteOrdinal 1))
        assert "right inclusion retains the selected cell after the repeated left page"
          (maybe False (sameTransposalOccurrence (OwnedTransposal.ownedTransposalElementRaw target)
            . OwnedTransposal.ownedTransposalElementRaw) expected)

-- On the zero branch the final-to-middle map doubles the datum. On
-- the other branch it preserves the datum and the origin rank is odd.
testAtlasMergeNaturality :: IO ()
testAtlasMergeNaturality = withPartialCoverageAtlas $ \input ->
  atlasMerge input input $ \merged -> do
    let at page pos = pageElement <$> pageElementIndex (atlasPageElements input) page (finiteOrdinal pos)
        left = atlasMergeLeftOrderedTransposal input input merged
        right = atlasMergeRightOrderedTransposal input input merged
    forM_ [(0, 6, 12), (1, 3, 7)] $ \(pos, intermediate, originRank) ->
      case (at 5 pos, at 1 pos) of
        (Just padded, Just middle) ->
          withPageElement padded $ \x -> withPageElement middle $ \y -> do
            let original = TestCellData 3
                mapped = applyInsertion (mapAtlasData input (pageElementArrow x y)) original
            assert "the selected branch uses its own intermediate map" (mapped == TestCellData intermediate)
            forM_ [(left, AtlasMergeLeft), (right, AtlasMergeRight)] $
              \(inclusion, side) ->
                withAtlasMorphismImage (mapOrderedAtlasTransposalData (atlasWitness input) inclusion x) $ \first ->
                withAtlasMorphismImage (mapOrderedAtlasTransposalData (atlasWitness input) inclusion y) $ \second -> do
                  let lifted = pageElementArrow (ownedInsertionTarget first) (ownedInsertionTarget second)
                      firstImage = applyInsertion (ownedInsertionMapping first) original
                      after = applyInsertion (ownedInsertionMapping second) mapped
                      before = applyInsertion (mapAtlasData merged lifted) firstImage
                      expected = case side of
                        AtlasMergeLeft -> Merge.AtlasMergeLeftDatum originRank
                        AtlasMergeRight -> Merge.AtlasMergeRightDatum originRank
                  assert "both merge paths retain the original tag and rank"
                    (before == after && after == expected)
        _ -> fail "missing intermediate merge cells"

testAtlasMergeOriginRanks :: IO ()
testAtlasMergeOriginRanks = withPartialCoverageAtlas $ \input ->
  atlasMerge input input $ \merged -> do
    let left = atlasMergeLeftOrderedTransposal input input merged
        right = atlasMergeRightOrderedTransposal input input merged
    checkMergeOriginRanks input merged left (2 *)
    checkMergeOriginRanks input merged right (\n -> 2 * n + 1)
    -- The two members are the same Atlas. Every matching rank must still
    -- be rejected by the other inclusion, even when the datum is identical.
    case pageElementIndex (atlasPageElements input) 1 (finiteOrdinal 0) of
      Nothing -> fail "missing merge source cell"
      Just index -> withPageElement (pageElement index) $ \source -> do
        let original = atlasCellOriginRankInsertion input source
        forM_ [(AtlasMergeLeft, left), (AtlasMergeRight, right)] $ \(side, inclusion) ->
          withAtlasMorphismImage
            (mapOrderedAtlasTransposalData (atlasWitness input) inclusion source) $ \packet ->
              forM_ [0 .. 8] $ \n -> do
                let (same, other) = case side of
                      AtlasMergeLeft -> (Merge.AtlasMergeLeftDatum n, Merge.AtlasMergeRightDatum n)
                      AtlasMergeRight -> (Merge.AtlasMergeRightDatum n, Merge.AtlasMergeLeftDatum n)
                    inverse = preimage (ownedInsertionMapping packet)
                assert "a merge inclusion keeps the source lookup on its own side"
                  (inverse same == preimage original n)
                assert "a merge inclusion rejects ranks from the other occurrence"
                  (isNothing (inverse other))

testAtlasSequenceOriginRanks :: IO ()
testAtlasSequenceOriginRanks = withPartialCoverageAtlas $ \input ->
  let member = atlasSequenceMember input
  in case pageElementIndex (atlasPageElements input) 1 (finiteOrdinal 0) of
      Nothing -> fail "missing sequence inclusion source cell"
      Just index -> withPageElement (pageElement index) $ \source -> do
        let original = atlasCellOriginRankInsertion input source
        forM_ [1, 2, 3, 5] $ \count -> do
          let members = member :| replicate (fromIntegral count - 1) member
          atlasSequence members $ \merged ->
            forM_ [0 .. count - 1] $ \memberIndex -> do
              let inclusion = atlasSequenceMemberOrderedTransposal members memberIndex input merged
              checkMergeOriginRanks input merged inclusion (\n -> count * n + memberIndex)
              withAtlasMorphismImage
                (mapOrderedAtlasTransposalData (atlasWitness input) inclusion source) $ \packet ->
                  forM_ [0 .. 8] $ \n -> do
                    let inverse tag = preimage (ownedInsertionMapping packet) (SequenceData.AtlasSequenceDatum tag n)
                    assert "a sequence inclusion preserves the source decoder including misses"
                      (inverse memberIndex == preimage original n)
                    assert "identical owners at other indices and out-of-range tags have no preimage"
                      (all (isNothing . inverse) (filter (/= memberIndex) [0 .. count]))

-- Both members have a single cell. Only the second member accepts odd
-- ranks, so a lookup using the first member for every tag is observable.
testAtlasSequenceSelection :: IO ()
testAtlasSequenceSelection =
  withDominionAtlas evenRanks $ \first ->
  withDominionAtlas (dominion id Just (const ())) $ \second ->
  let members = atlasSequenceMember (dominionAtlas first) :| [atlasSequenceMember (dominionAtlas second)]
  in atlasSequence members $ \owner ->
    withPageElement (originPageElement (atlasPageElements owner)) $ \origin -> do
      let accepts tag code = atlasAcceptsDatum owner origin (SequenceData.AtlasSequenceDatum tag code)
          decoder = atlasDataAt owner origin
      assert "the fresh origin checks each tag against its own extent"
        (accepts 0 2 && not (accepts 0 3) && accepts 1 3 && not (accepts 2 2))
      assert "the origin decoder preserves a hole in only the selected member"
        (isNothing (unrank decoder 6) && unrank decoder 7 == Just (SequenceData.AtlasSequenceDatum 1 3))
      forM_ [1, 7] $ \page -> forM_ [0, 1] $ \tag ->
        case pageElementIndex (atlasPageElements owner) page (finiteOrdinal tag) of
          Nothing -> fail "missing sequence member occurrence"
          Just index -> withPageElement (pageElement index) $ \occurrence -> do
            let acceptsHere i n = atlasAcceptsDatum owner occurrence (SequenceData.AtlasSequenceDatum i n)
                cell = atlasDataAt owner occurrence
                value = SequenceData.AtlasSequenceDatum tag 2
                intoOrigin = mapAtlasData owner (pageElementArrow occurrence origin)
                image = applyInsertion intoOrigin value
                other = SequenceData.AtlasSequenceDatum (1 - tag) 2
            assert "a component checks both the requested tag and that cell's rank"
              (acceptsHere tag 2 && not (acceptsHere (1 - tag) 2) && not (acceptsHere 2 2)
                && acceptsHere tag 3 == (tag == 1))
            dominionCoherence cell value `seq`
              assert "the sequence action retains the rank and rejects the other member's image"
                (rank cell value == 4 + tag && unrank cell (4 + tag) == Just value
                  && rank decoder image == 4 + tag && preimage intoOrigin image == Just value
                  && atlasAcceptsDatum owner origin other && isNothing (preimage intoOrigin other))
  where
    evenRanks :: Dominion Natural
    evenRanks = dominion (* 2) (\n -> if even n then Just (n `div` 2) else Nothing) (const ())

testAtlasSequenceTransfinitePages :: IO ()
testAtlasSequenceTransfinitePages =
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  let input = rankedDominionAtlas ranked
      member = atlasSequenceMember input
      members = member :| [member, member]
      starts = [finiteOrdinal 0, omega, addOrdinals omega omega]
  in atlasSequence members $ \sequenceAtlas ->
    mapM_ (\page -> do
      mapM_ (\(memberIndex, start) ->
        mapM_ (\valueRank ->
          let position = addOrdinals start (finiteOrdinal valueRank)
              expectedRank = 3 * valueRank + memberIndex
          in case pageElementIndex (atlasPageElements sequenceAtlas) page position of
            Nothing -> fail "missing transfinite sequence cell"
            Just index -> withPageElement (pageElement index) $ \cell -> do
              let valueDominion = atlasDataAt sequenceAtlas cell
              assert "sequence lookup retains its full-spine position"
                (pageElementPage cell == page && pageElementPosition cell == position)
              assert "sequence cell decodes exactly its member's origin rank"
                (fmap (rank valueDominion) (unrank valueDominion expectedRank) == Just expectedRank
                  && isNothing (unrank valueDominion (expectedRank + 3)))
              case pageElementIndex (atlasPageElements input) (page - 1) (finiteOrdinal valueRank) of
                Nothing -> fail "missing sequence inclusion source"
                Just sourceIndex -> withPageElement (pageElement sourceIndex) $ \source -> do
                  checkAtlasOriginArrow input source
                  checkAtlasOriginArrow sequenceAtlas cell
                  let sourceObject = atlasTransposalElement (atlasWitness input) source
                      targetObject = atlasTransposalElement (atlasWitness sequenceAtlas) cell
                      inclusion = atlasSequenceMemberOrderedTransposal members memberIndex input sequenceAtlas
                  assert "sequence inclusion agrees with transfinite page lookup"
                    (mapOrderedAtlasTransposalObject inclusion sourceObject == targetObject)
                  assert "sequence inclusion inverse recovers normalized padding objects"
                    (orderedAtlasTransposalPreimage inclusion targetObject == Just sourceObject)
                  mapM_ (\otherMember ->
                    if otherMember == memberIndex then pure () else
                      assert "sequence inclusion inverse rejects another member"
                        (isNothing (orderedAtlasTransposalPreimage
                          (atlasSequenceMemberOrderedTransposal members otherMember input sequenceAtlas)
                          targetObject))) [0, 1, 2]
                  case pageElementIndex (atlasPageElements input) (page - 1) (finiteOrdinal (valueRank + 1)) of
                    Nothing -> fail "missing sequence inclusion order comparison"
                    Just nextIndex -> withPageElement (pageElement nextIndex) $ \next ->
                      assert "sequence inclusion preserves order within a transfinite member block"
                        (atlasTransposalElementLT targetObject
                          (mapOrderedAtlasTransposalObject inclusion
                            (atlasTransposalElement (atlasWitness input) next)))) [0, 7])
        (zip [0 ..] starts)
      assert "sequence lookup rejects the complete ordinal-sum upper bound"
        (isNothing (pageElementIndex (atlasPageElements sequenceAtlas) page
          (addOrdinals (addOrdinals omega omega) omega)))) [2, 5]

testAtlasSequenceCommonPage :: IO ()
testAtlasSequenceCommonPage =
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  let input = rankedDominionAtlas ranked
      member = atlasSequenceMember input
      members = member :| [member]
      pages = atlasPageElements input
  in atlasSequence members $ \target -> do
    let inclusion = atlasSequenceMemberOrderedTransposal members 1 input target
        image = mapOrderedAtlasTransposalObject inclusion
        at page position = case pageElementIndex pages page (finiteOrdinal position) of
          Nothing -> fail "missing common-page comparison fixture"
          Just index -> withPageElement (pageElement index) (pure . atlasTransposalElement (atlasWitness input))
    origin <- at 0 0
    lower <- at 1 4
    upper <- at 4 7
    forM_ [(origin, upper, False), (upper, origin, False),
           (lower, upper, True), (upper, lower, False), (upper, upper, False)] $ \(x, y, expected) -> do
      assert "source order reads the earlier page" (atlasTransposalElementLT x y == expected)
      assert "the second member reflects ties and strict comparisons"
        (atlasTransposalElementLT (image x) (image y) == expected)

testAtlasSequenceRawArrows :: IO ()
testAtlasSequenceRawArrows =
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  let input = rankedDominionAtlas ranked
      member = atlasSequenceMember input
      members = member :| [member]
  in atlasSequence members $ \target ->
    checkRawInclusion input target (atlasSequenceMemberOrderedTransposal members 0 input target)
      (finiteOrdinal 7) (finiteOrdinal 0)

testAtlasMergeRawArrows :: IO ()
testAtlasMergeRawArrows =
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  let input = rankedDominionAtlas ranked
  in atlasMerge input input $ \target -> do
    checkRawInclusion input target (atlasMergeLeftOrderedTransposal input input target)
      (finiteOrdinal 7) (finiteOrdinal 0)
    checkRawInclusion input target (atlasMergeRightOrderedTransposal input input target)
      (addOrdinals omega (finiteOrdinal 7)) (finiteOrdinal 1)

-- A raw position of one in the left member's singleton origin would
-- select the right origin if shifted unchecked. The trace is still a
-- suffix of the genuine source, so the mapped endpoints must form an arrow.
checkRawInclusion
  :: Atlas a s d o f -> Atlas b t e r g
  -> OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t e)
  -> Ordinal -> Ordinal -> IO ()
checkRawInclusion input target inclusion expectedPosition expectedOrigin =
  let pages = atlasPageElements input
      zero = finiteOrdinal 0
      seven = finiteOrdinal 7
  in
    case (pageElementIndex pages 1 seven, pageElementIndex pages 0 zero,
          pageElementIndex (atlasPageElements target) 2 expectedPosition) of
      (Just high, Just low, Just expected) ->
        withPageElement (pageElement high) $ \source ->
        withPageElement (pageElement low) $ \origin ->
        withPageElement (pageElement expected) $ \indexed -> do
          let malformed = RawPageElement.PageElement 0 (finiteOrdinal 1) [zero]
                (RawPageElement.pageElementCell origin)
              raw = atlasTransposalElement (atlasWitness input) malformed
              lifted = mapOrderedAtlasTransposalObject inclusion raw
              genuine = mapOrderedAtlasTransposalObject inclusion (atlasTransposalElement (atlasWitness input) source)
          assert "a raw suffix need not identify a member cell"
            (RawPageElement.pageElementPrecedes source malformed
              && RawPageElement.pageElementTransported source malformed
              && not (atlasTransposalElementValid (atlasWitness input) raw))
          assert "an invalid member position cannot name the neighbouring origin"
            (not (atlasTransposalElementValid (atlasWitness target) lifted))
          withAtlasTransposalElement genuine $ \first ->
            withAtlasTransposalElement lifted $ \second -> do
              assert "neither inclusion can unmap an invalid endpoint"
                (isNothing (orderedAtlasTransposalPreimage inclusion lifted))
              assert "the valid endpoint keeps its native trace and dependent payload"
                (sameOccurrenceObservations first indexed)
              assert "the raw arrow retains page order and trace transport"
                (RawPageElement.pageElementPrecedes first second
                  && RawPageElement.pageElementTransported first second
                  && RawPageElement.pageElementTrace second == [expectedOrigin, zero]
                  && pageElementPosition second == finiteOrdinal 2)
      _ -> fail "missing raw inclusion arrow fixture"

-- A shallow member is already padded on a genuine page of the deeper sequence.
-- Its data insertion must retain membership there, not confuse that page with
-- the source's distinct final cell or another member's cell.
checkOwningInclusionAt
  :: Atlas a s d o f -> OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t e)
  -> Natural -> Ordinal -> IO (OwnedTransposal.OwnedTransposalElement b t e)
checkOwningInclusionAt owner inclusion page position =
  case OwnedTransposal.indexedOwnedTransposal owner page position of
    Nothing -> fail "missing owning member occurrence"
    Just source -> do
      let native = orderedAtlasTransposalTransposal inclusion
          raw = OwnedTransposal.ownedTransposalElementRaw source
          target = mapOwnedAtlasTransposalObject native source
          image = mapOrderedAtlasTransposalObject inclusion raw
      assert "owning member forward retains the complete mapped occurrence"
        (sameTransposalOccurrence (OwnedTransposal.ownedTransposalElementRaw target) image)
      assert "owning member inverse retains the original normalized cell"
        (maybe False (sameTransposalOccurrence raw . OwnedTransposal.ownedTransposalElementRaw)
          (ownedAtlasTransposalPreimage native target))
      assert "raw member inverse agrees on the entire recovered occurrence"
        (maybe False (sameTransposalOccurrence raw) (orderedAtlasTransposalPreimage inclusion image))
      pure target

testAtlasSequenceUnequalDepths :: IO ()
testAtlasSequenceUnequalDepths = withPartialCoverageAtlas $ \deep ->
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  let shallow = rankedDominionAtlas ranked
      members = atlasSequenceMember shallow :| [atlasSequenceMember deep, atlasSequenceMember shallow]
  in atlasSequence members $ \sequenceAtlas -> do
    let middle = atlasSequenceMemberOrderedTransposal members 1 deep sequenceAtlas
        native = orderedAtlasTransposalTransposal middle
    checkMergeOriginRanks deep sequenceAtlas middle (\n -> 3 * n + 1)
    forM_ [(0, 0), (1, 0), (2, 1), (6, 1)] $ \(page, position) ->
      checkOwningInclusionAt deep middle page (finiteOrdinal position)
    OwnedPageElement.withOriginPageElement (atlasPageElements sequenceAtlas) $ \origin ->
      assert "the common sequence origin has no member preimage"
        (isNothing (ownedAtlasTransposalPreimage native
          (OwnedTransposal.ownedTransposalElementAt sequenceAtlas origin)))
    forM_ [3, 6] $ \page ->
      forM_ [(finiteOrdinal 7, Nothing), (omega, Just 0),
             (addOrdinals omega (finiteOrdinal 1), Just 1),
             (addOrdinals omega (finiteOrdinal 2), Nothing)] $ \(position, expected) ->
        case pageElementIndex (atlasPageElements sequenceAtlas) page position of
          Nothing -> fail "missing sequence interval boundary"
          Just index -> withPageElement (pageElement index) $ \target -> do
            let found = orderedAtlasTransposalPreimage middle (atlasTransposalElement (atlasWitness sequenceAtlas) target)
            case expected of
              Nothing -> assert "member inverse excludes both adjacent blocks" (isNothing found)
              Just local ->
                case pageElementIndex (atlasPageElements deep) (page - 1) (finiteOrdinal local) of
                  Nothing -> fail "missing member interval source"
                  Just localIndex -> withPageElement (pageElement localIndex) $ \source ->
                    assert "member inverse includes both cells in the finite block after omega"
                      (found == Just (atlasTransposalElement (atlasWitness deep) source))
    mapM_ (\(tag, start) -> do
      let inclusion = atlasSequenceMemberOrderedTransposal members tag shallow sequenceAtlas
          position = addOrdinals start (finiteOrdinal 7)
          expectedRank = 21 + tag
      mapM_ (\page ->
        case (pageElementIndex (atlasPageElements shallow) (page - 1) (finiteOrdinal 7),
              pageElementIndex (atlasPageElements sequenceAtlas) page position) of
          (Just sourceIndex, Just targetIndex) ->
            withPageElement (pageElement sourceIndex) $ \source ->
              withPageElement (pageElement targetIndex) $ \target -> do
                let targetDominion = atlasDataAt sequenceAtlas target
                    sourceObject = atlasTransposalElement (atlasWitness shallow) source
                    included = mapOrderedAtlasTransposalObject inclusion sourceObject
                case (unrank targetDominion expectedRank,
                      pageElementIndex (atlasPageElements sequenceAtlas) 1 (finiteOrdinal tag)) of
                  (Just value, Just memberIndex) ->
                    withPageElement (pageElement memberIndex) $ \memberOrigin ->
                    withPageElement (originPageElement (atlasPageElements sequenceAtlas)) $ \origin -> do
                      let intoMember = mapAtlasData sequenceAtlas (pageElementArrow target memberOrigin)
                          fromMember = mapAtlasData sequenceAtlas (pageElementArrow memberOrigin origin)
                          intoOrigin = mapAtlasData sequenceAtlas (pageElementArrow target origin)
                          identity = mapAtlasData sequenceAtlas (pageElementArrow target target)
                          mapped = applyInsertion intoMember value
                          outside = SequenceData.AtlasSequenceDatum tag 8
                      assert "sequence padding retains the shallow member's rank and identity"
                        (rank targetDominion value == expectedRank && applyInsertion identity value == value)
                      assert "padded transport to the member origin preserves the rank and exact image"
                        (atlasAcceptsDatum sequenceAtlas memberOrigin mapped
                          && rank (atlasDataAt sequenceAtlas memberOrigin) mapped == expectedRank
                          && preimage intoMember mapped == Just value
                          && atlasAcceptsDatum sequenceAtlas memberOrigin outside
                          && isNothing (preimage intoMember outside))
                      assert "padded transport composes through the member origin"
                        (applyInsertion fromMember mapped == applyInsertion intoOrigin value)
                  _ -> fail "missing padded datum or member origin"
                assert "sequence inclusion inverse handles unequal member depths"
                  (orderedAtlasTransposalPreimage inclusion included == Just sourceObject)
                withAtlasMorphismImage
                  (mapOrderedAtlasTransposalData (atlasWitness shallow) inclusion source) $
                    \imagePacket ->
                      let imageCell = ownedInsertionTarget imagePacket
                          component = ownedInsertionMapping imagePacket
                      in
                      case unrank (atlasDataAt shallow source) 0 of
                        Nothing -> fail "missing ranked source datum"
                        Just datum -> do
                          let image = applyInsertion component datum
                          assert "sequence padded inclusion retains rank and data inverse"
                            (atlasAcceptsDatum sequenceAtlas imageCell image
                              && rank (atlasDataAt sequenceAtlas imageCell) image == expectedRank
                              && preimage component image == Just datum
                              && isNothing (preimage component (SequenceData.AtlasSequenceDatum 1 7))
                              && isNothing (preimage component (SequenceData.AtlasSequenceDatum tag 8)))
                          withPageElement (atlasOriginCell shallow) $ \sourceOrigin ->
                            withAtlasMorphismImage
                              (mapOrderedAtlasTransposalData (atlasWitness shallow) inclusion sourceOrigin) $
                                \originPacket -> do
                                  let memberOrigin = ownedInsertionTarget originPacket
                                      sourceMap = mapAtlasData shallow (pageElementArrow source sourceOrigin)
                                      targetMap = mapAtlasData sequenceAtlas (pageElementArrow imageCell memberOrigin)
                                      atOrigin = applyInsertion (ownedInsertionMapping originPacket)
                                        (applyInsertion sourceMap datum)
                                  assert "the normalized member square agrees on tag and rank"
                                    (atlasAcceptsDatum sequenceAtlas memberOrigin atOrigin
                                      && applyInsertion targetMap image == atOrigin)
          _ -> fail "missing mixed-depth sequence cell") [3, 6])
      [(0, finiteOrdinal 0), (2, addOrdinals omega (finiteOrdinal 2))]

-- This Dominion obeys its round trip but also decodes odd ranks. Both the
-- merged extent and the included cells must reject those off-image decodings.
testAtlasMergeOffImageUnrank :: IO ()
testAtlasMergeOffImageUnrank =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    let dataAt _ = dominion
          (\(TestCellData value) -> 2 * value)
          (\valueRank -> Just (TestCellData (valueRank `div` 2)))
          (const ())
    in atlas valuePagination (atlasDataAction (paginationPageElements valuePagination) dataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \input -> do
        atlasMerge input input checkMerged
        let member = atlasSequenceMember input
        atlasSequence (member :| [member]) checkMerged
  where
    checkMerged
      :: Atlas atlasScope scope cellData origin final
      -> IO ()
    checkMerged merged = do
      withPageElement (atlasOriginCell merged) $ \origin -> do
        let valueDominion = atlasDataAt merged origin
        assert "merged extent rejects off-image ranks from either member"
          (all (isNothing . unrank valueDominion) [2, 3])
        assert "merged extent retains genuine ranks from either member"
          (all (isJust . unrank valueDominion) [0, 1, 4, 5])
      mapM_ (checkCell merged) [(0, 2, 4), (1, 3, 5)]

    checkCell
      :: Atlas atlasScope scope cellData origin final
      -> (Natural, Natural, Natural)
      -> IO ()
    checkCell merged (position, rejectedRank, retainedRank) =
      case pageElementIndex (atlasPageElements merged) 1 (finiteOrdinal position) of
        Nothing -> fail "missing merged member cell"
        Just index -> withPageElement (pageElement index) $ \cell -> do
          let valueDominion = atlasDataAt merged cell
          assert "merged cell rejects off-image unranking"
            (isNothing (unrank valueDominion rejectedRank))
          assert "merged cell retains an in-image rank"
            (isJust (unrank valueDominion retainedRank))

testAtlasMerge :: IO ()
testAtlasMerge = do
  testSingletonAtlasMerge
  testDeepAtlasMerge

chosenPreimageFolios :: (Folio () Bool, Folio () Natural)
chosenPreimageFolios =
  let chooseTrue = consolidation (const ()) (const True) (\_ _ _ -> ()) (const ())
      shortPages = appendPage (singletonFolio unitChain) boolChain (Consolidation.op chooseTrue)
      longPages = appendPage shortPages spine (Consolidation.op chooseSeven)
  in (shortPages, longPages)

chooseSeven :: Consolidation Natural Bool
chooseSeven = consolidation (> 0) (\value -> if value then 7 else 0)
  (\_ _ right -> right > 0) (const ())

testNativeTraceConsolidation :: IO ()
testNativeTraceConsolidation =
  let (_, pages) = chosenPreimageFolios
      check (page, targetPosition, expectedPreimage) =
        let source = TraceChain.pageTraceChain pages (page + 1)
            target = TraceChain.pageTraceChain pages page
            mapping = TraceChain.pageTraceTransition pages page source target
        in case chainIndex target (finiteOrdinal targetPosition) of
          Nothing -> fail "test setup failed: missing native trace"
          Just index -> do
            let trace = chainObjectAt index
                chosen = Ordered.orderedPreimage mapping trace
            assert "native consolidation retains its exact chosen preimage"
              (chainPosition source chosen == finiteOrdinal expectedPreimage)
            assert "native consolidation's preimage belongs to the next page"
              (TraceChain.pageTraceContains pages (page + 1) chosen)
            assert "native consolidation returns to the original trace"
              (Ordered.orderedApply mapping chosen == trace)
            let samples = [chainObjectAt selected | number <- [0 .. 8],
                           Just selected <- [chainIndex source (finiteOrdinal number)]]
                mapped = map (Ordered.orderedApply mapping) samples
            assert "native consolidation preserves page order"
              (and (zipWith TraceChain.tracePrecedes mapped (drop 1 mapped)))
      checkLookup page position = do
        let expected = folioTraceLookup pages page position
            traceChain = TraceChain.pageTraceChain pages page
        assert "trace lookup and the stored chain agree with native hits and misses"
          (TraceChain.pageTraceLookup pages page position == expected
            && chainLookup traceChain position == expected
            && chainOrderType traceChain == folioPageOrderType pages page)
  in do
    mapM_ check [(0, 0, 1), (1, 0, 0), (1, 1, 7), (2, 7, 7), (8, 7, 7)]
    forM_ [0, 1, 2, 9] $ \page ->
      mapM_ (checkLookup page) [finiteOrdinal 0, finiteOrdinal 1, finiteOrdinal 7, omega]

testAtlasMergeChosenPreimages :: IO ()
testAtlasMergeChosenPreimages =
  let (shortPages, longPages) = chosenPreimageFolios
  in pagination longPages $ \leftPagination ->
    atlas leftPagination
      (atlasDataAction (paginationPageElements leftPagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \left ->
      pagination shortPages $ \rightPagination ->
        atlas rightPagination
          (atlasDataAction (paginationPageElements rightPagination) testAtlasDataAt testAtlasMapData)
          testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \right ->
          let pages = atlasMergeFolio left right
              check (sourcePage, targetPage, sourcePosition, expectedPosition) =
                case pageOrder sourcePage targetPage of
                  Nothing -> fail "test setup failed: reversed preimage interval"
                  Just interval -> withFolioMap pages interval $ \sourceChain targetChain transition ->
                    case chainIndex sourceChain sourcePosition of
                      Nothing -> fail "test setup failed: missing preimage source"
                      Just index -> do
                        let source = chainObjectAt index
                            chosen = Ordered.orderedPreimage transition source
                            returned = Ordered.orderedApply transition chosen
                        assert "merge retains the component's chosen preimage"
                          (chainPosition targetChain chosen == expectedPosition)
                        assert "merge chosen preimage returns to the original cell"
                          (chainPosition sourceChain returned == sourcePosition)
                        let positions = map finiteOrdinal [0 .. 8]
                              <> map (addOrdinals omega . finiteOrdinal) [0 .. 2]
                            samples = [chainObjectAt selected | position <- positions,
                                       Just selected <- [chainIndex targetChain position]]
                        assert "merge transition preserves the actual component and cross-component orders"
                          (and [not (hasArrow targetChain first second)
                                 || hasArrow sourceChain (Ordered.orderedApply transition first)
                                      (Ordered.orderedApply transition second)
                               | first <- samples, second <- samples])
          in mapM_ check
            [ (1, 2, finiteOrdinal 0, finiteOrdinal 1)
            , (1, 2, finiteOrdinal 1, finiteOrdinal 3)
            , (2, 3, finiteOrdinal 1, finiteOrdinal 7)
            , (2, 3, finiteOrdinal 3, addOrdinals omega (finiteOrdinal 1))
            , (1, 3, finiteOrdinal 0, finiteOrdinal 7)
            , (3, 4, addOrdinals omega (finiteOrdinal 1), addOrdinals omega (finiteOrdinal 1))
            ]

testAtlasMergeTransfinitePages :: IO ()
testAtlasMergeTransfinitePages =
  withRankedDominionAtlas (dominion id Just (const ())) $ \ranked ->
  let input = rankedDominionAtlas ranked
  in atlasMerge input input $ \merged -> do
    let left = atlasMergeLeftOrderedTransposal input input merged
        right = atlasMergeRightOrderedTransposal input input merged
    case OwnedTransposal.indexedOwnedTransposal merged 0 (finiteOrdinal 0) of
      Nothing -> fail "missing common merge root"
      Just root -> forM_ [left, right] $ \inclusion ->
        assert "the common root belongs to neither source"
          (isNothing (ownedAtlasTransposalPreimage (orderedAtlasTransposalTransposal inclusion) root)
            && isNothing (orderedAtlasTransposalPreimage inclusion (OwnedTransposal.ownedTransposalElementRaw root)))
    mapM_ (\page -> do
      forM_ [0, 7] $ \n ->
        forM_ [(left, right, finiteOrdinal n), (right, left, addOrdinals omega (finiteOrdinal n))] $
          \(inclusion, opposite, expected) -> do
            target <- checkOwningInclusionAt input inclusion (page - 1) (finiteOrdinal n)
            let raw = OwnedTransposal.ownedTransposalElementRaw target
            assert "merge inclusion selects the normalized cell in the correct ordinal interval"
              (maybe False (sameTransposalOccurrence raw . OwnedTransposal.ownedTransposalElementRaw)
                (OwnedTransposal.indexedOwnedTransposal merged page expected))
            assert "the other inclusion rejects the same cell in both inverses"
              (isNothing (ownedAtlasTransposalPreimage (orderedAtlasTransposalTransposal opposite) target)
                && isNothing (orderedAtlasTransposalPreimage opposite raw))
      mapM_ (\(position, expectedRank) ->
        case pageElementIndex (atlasPageElements merged) page position of
          Nothing -> fail "missing transfinite merge cell"
          Just index -> withPageElement (pageElement index) $ \cell -> do
            let valueDominion = atlasDataAt merged cell
            assert "merge lookup retains the requested full-spine position"
              (pageElementPage cell == page && pageElementPosition cell == position)
            assert "transfinite merge cell contains exactly its tagged origin rank"
              ( fmap (rank valueDominion) (unrank valueDominion expectedRank) == Just expectedRank
                && isNothing (unrank valueDominion (expectedRank + 2))
              ))
        [(finiteOrdinal 7, 14), (addOrdinals omega (finiteOrdinal 7), 15)]
      assert "merge lookup rejects the ordinal-sum upper bound"
        (isNothing (pageElementIndex (atlasPageElements merged) page (addOrdinals omega omega))))
      [2, 5]

testSingletonAtlasMerge :: IO ()
testSingletonAtlasMerge =
  pagination (singletonFolio unitChain) $ \leftPagination ->
    atlas
      leftPagination
      (atlasDataAction (paginationPageElements leftPagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \leftAtlas ->
        pagination (singletonFolio unitChain) $ \rightPagination ->
          atlas
            rightPagination
            (atlasDataAction (paginationPageElements rightPagination) testAtlasDataAt testAtlasMapData)
            testAtlasIdentityLaw
            testAtlasCompositionLaw
            testAtlasCoherenceLaw
            testAtlasDisjointLaw $ \rightAtlas ->
              atlasMerge leftAtlas rightAtlas $ \mergedAtlas -> do
                let elements = atlasPageElements mergedAtlas
                    at pageNumber position =
                      pageElement <$>
                        pageElementIndex
                          elements pageNumber (finiteOrdinal position)
                    leftInclusion =
                      atlasMergeLeftOrderedTransposal
                        leftAtlas rightAtlas mergedAtlas
                    rightInclusion =
                      atlasMergeRightOrderedTransposal
                        leftAtlas rightAtlas mergedAtlas
                assert "Atlas merge adds one page to the greatest input depth"
                  ( atlasMergeLength leftAtlas rightAtlas == 2
                    && atlasCardinality mergedAtlas == 2
                  )
                withPageElement (atlasOriginCell leftAtlas) $ \leftExtent ->
                  withPageElement (atlasOriginCell rightAtlas) $ \rightExtent ->
                    let leftSource =
                          atlasTransposalElement
                            (atlasWitness leftAtlas) leftExtent
                        rightSource =
                          atlasTransposalElement
                            (atlasWitness rightAtlas) rightExtent
                        leftTarget =
                          mapOrderedAtlasTransposalObject
                            leftInclusion leftSource
                        rightTarget =
                          mapOrderedAtlasTransposalObject
                            rightInclusion rightSource
                        atExpectedPosition expected target =
                          withAtlasTransposalElement target $ \occurrence ->
                            pageElementPage occurrence == 1
                              && pageElementPosition occurrence
                                == finiteOrdinal expected
                    in assert
                      "ordered merge inclusions select the two extent cells"
                      ( atExpectedPosition 0 leftTarget
                        && atExpectedPosition 1 rightTarget
                        && orderedAtlasTransposalPreimage
                          leftInclusion leftTarget == Just leftSource
                        && orderedAtlasTransposalPreimage
                          rightInclusion rightTarget == Just rightSource
                        && isNothing
                          (orderedAtlasTransposalPreimage
                            leftInclusion rightTarget)
                        && isNothing
                          (orderedAtlasTransposalPreimage
                            rightInclusion leftTarget)
                      )
                    >> withAtlasMorphismImage
                      (mapOrderedAtlasTransposalData
                        (atlasWitness leftAtlas)
                        leftInclusion
                        leftExtent) (\leftImage ->
                          let leftTargetCell = ownedInsertionTarget leftImage
                              leftComponent = ownedInsertionMapping leftImage
                          in
                          withAtlasMorphismImage
                            (mapOrderedAtlasTransposalData
                              (atlasWitness rightAtlas)
                              rightInclusion
                              rightExtent) (\rightImage ->
                                let rightTargetCell = ownedInsertionTarget rightImage
                                    rightComponent = ownedInsertionMapping rightImage
                                in
                                let leftExtentData =
                                      atlasDataAt leftAtlas leftExtent
                                    rightExtentData =
                                      atlasDataAt rightAtlas rightExtent
                                    leftTargetData =
                                      atlasDataAt mergedAtlas leftTargetCell
                                    rightTargetData =
                                      atlasDataAt mergedAtlas rightTargetCell
                                    componentIsomorphism
                                      expectedRank
                                      sourceData
                                      targetData
                                      component =
                                        case unrank sourceData 0 of
                                          Nothing -> False
                                          Just sourceDatum ->
                                            let targetDatum =
                                                  applyInsertion
                                                    component sourceDatum
                                            in rank targetData targetDatum
                                                == expectedRank
                                              && fmap (rank sourceData)
                                                (preimage component targetDatum)
                                                == Just 0
                                in assert
                                  "merge page-1 cells are extent-isomorphic"
                                  ( componentIsomorphism
                                      0
                                      leftExtentData
                                      leftTargetData
                                      leftComponent
                                    && componentIsomorphism
                                      1
                                      rightExtentData
                                      rightTargetData
                                      rightComponent
                                  )))
                case (at 0 0, at 1 0, at 1 1, at 50 0) of
                  (Just someOrigin, Just someLeft, Just someRight, Just padded) ->
                    withPageElement someOrigin $ \origin ->
                      withPageElement someLeft $ \leftCell ->
                        withPageElement someRight $ \rightCell ->
                          withPageElement padded $ \paddedLeft -> do
                            let originDominion = atlasDataAt mergedAtlas origin
                                leftDominion = atlasDataAt mergedAtlas leftCell
                                rightDominion = atlasDataAt mergedAtlas rightCell
                                paddedDominion =
                                  atlasDataAt mergedAtlas paddedLeft
                            assert "Atlas merge interleaves its extent ranks"
                              ( case (unrank originDominion 0,
                                      unrank originDominion 1) of
                                  (Just leftDatum, Just rightDatum) ->
                                    atlasMergeDatumSide leftDatum
                                      == AtlasMergeLeft
                                      && atlasMergeDatumRank leftDatum == 0
                                      && atlasMergeDatumSide rightDatum
                                        == AtlasMergeRight
                                      && atlasMergeDatumRank rightDatum == 1
                                  _ -> False
                              )
                            assert "Atlas merge cells retain their tagged image"
                              ( isJust (unrank leftDominion 0)
                                && isNothing (unrank leftDominion 1)
                                && isNothing (unrank rightDominion 0)
                                && isJust (unrank rightDominion 1)
                              )
                            assert "Atlas merge is stable on the padded spine"
                              ( isJust (unrank paddedDominion 0)
                                && isNothing (unrank paddedDominion 1)
                              )
                  _ -> fail "test setup failed: expected Atlas merge cells"

withThreePageAtlas
  :: (forall a s. Atlas a s TestCellData () Natural -> result) -> result
withThreePageAtlas useAtlas =
  pagination threePageFolio $ \pages ->
    atlas pages (atlasDataAction (paginationPageElements pages) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw useAtlas

-- The left width is two at page 1 and omega at page 2. Comparing raw
-- positions at those different widths would turn the tie into a strict pair.
testAtlasMergeCommonPage :: IO ()
testAtlasMergeCommonPage = withThreePageAtlas $ \input ->
  atlasMerge input input $ \merged -> do
    let at page position = case pageElementIndex (atlasPageElements input) page (finiteOrdinal position) of
          Nothing -> fail "missing common-page comparison fixture"
          Just index -> withPageElement (pageElement index) (pure . atlasTransposalElement (atlasWitness input))
    lower <- at 1 0
    upper <- at 1 1
    later <- at 2 7
    padded <- at 5 7
    forM_ [atlasMergeLeftOrderedTransposal input input merged,
           atlasMergeRightOrderedTransposal input input merged] $ \inclusion -> do
      let image = mapOrderedAtlasTransposalObject inclusion
      forM_ [(lower, later, True), (later, lower, False), (upper, later, False),
             (later, upper, False), (later, later, False), (lower, padded, True)] $ \(x, y, expected) -> do
        assert "merge input order uses the earlier page" (atlasTransposalElementLT x y == expected)
        orderedAtlasTransposalPreservesOrder inclusion x y `seq` pure ()
        assert "merge inclusion reflects the common-page comparison"
          (atlasTransposalElementLT (image x) (image y) == expected)

testDeepAtlasMerge :: IO ()
testDeepAtlasMerge =
  withThreePageAtlas $ \leftAtlas ->
        pagination (singletonFolio unitChain) $ \rightPagination ->
          atlas
            rightPagination
            (atlasDataAction (paginationPageElements rightPagination) testAtlasDataAt testAtlasMapData)
            testAtlasIdentityLaw
            testAtlasCompositionLaw
            testAtlasCoherenceLaw
            testAtlasDisjointLaw $ \rightAtlas ->
              atlasMerge leftAtlas rightAtlas $ \mergedAtlas -> do
                let elements = atlasPageElements mergedAtlas
                    at pageNumber position =
                      pageElement <$>
                        pageElementIndex
                          elements pageNumber (finiteOrdinal position)
                assert "Atlas merge follows the deeper input folio"
                  (atlasCardinality mergedAtlas == 4)
                case (at 2 2, at 3 5, at 50 5, at 100 5) of
                  (Just someRight, Just someLeft, Just somePaddedMiddle, Just somePaddedLeft) ->
                    withPageElement someRight $ \rightCell ->
                      withPageElement someLeft $ \leftCell ->
                        withPageElement somePaddedMiddle $ \paddedMiddle ->
                          withPageElement somePaddedLeft $ \paddedLeft -> do
                            assert "Atlas merge pads the shallower input"
                              ( isJust
                                  (unrank (atlasDataAt mergedAtlas rightCell) 1)
                                && isNothing
                                  (unrank (atlasDataAt mergedAtlas rightCell) 0)
                              )
                            assert "Atlas merge transports deeper component data"
                              ( isJust
                                  (unrank (atlasDataAt mergedAtlas leftCell) 4)
                                && isJust
                                  (unrank (atlasDataAt mergedAtlas paddedLeft) 4)
                              )
                            let sourceData = atlasDataAt mergedAtlas paddedLeft
                                middleData = atlasDataAt mergedAtlas paddedMiddle
                                targetData = atlasDataAt mergedAtlas leftCell
                                first = mapAtlasData mergedAtlas (pageElementArrow paddedLeft paddedMiddle)
                                second = mapAtlasData mergedAtlas (pageElementArrow paddedMiddle leftCell)
                                direct = mapAtlasData mergedAtlas (pageElementArrow paddedLeft leftCell)
                            case unrank sourceData 4 of
                              Nothing -> fail "test setup failed: missing padded merge datum"
                              Just datum -> do
                                let middle = applyInsertion first datum
                                    target = applyInsertion second middle
                                assert "merge data action preserves ranks through padded targets and genuine pages"
                                  ( rank middleData middle == 4
                                    && rank targetData target == rank targetData (applyInsertion direct datum)
                                    && fmap (rank sourceData) (preimage first middle) == Just 4
                                    && fmap (rank middleData) (preimage second target) == Just 4
                                  )
                  _ -> fail "test setup failed: expected deep Atlas merge cells"

componentPrimitiveCount :: AtlasConfederationComponentHom -> Natural
componentPrimitiveCount = foldAtlasConfederationComponentHom (const 0) (\_ _ _ -> 1) (+)

testAtlasConfederation :: IO ()
testAtlasConfederation =
  pagination (singletonFolio unitChain) $ \leftPagination ->
    atlas
      leftPagination
      (atlasDataAction (paginationPageElements leftPagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \leftAtlas ->
        pagination (singletonFolio unitChain) $ \rightPagination ->
          atlas
            rightPagination
            (atlasDataAction (paginationPageElements rightPagination) testAtlasDataAt testAtlasMapData)
            testAtlasIdentityLaw
            testAtlasCompositionLaw
            testAtlasCoherenceLaw
            testAtlasDisjointLaw $ \rightAtlas ->
              let leftAtom = singletonAtlasConfederation leftAtlas
                  rightAtom = singletonAtlasConfederation rightAtlas
              in do
                  let originRanks :: Atlas a s d o f -> [Maybe Natural]
                      originRanks result =
                        withPageElement (atlasOriginCell result) $ \origin ->
                          let values = atlasDataAt result origin
                          in map (fmap (rank values) . unrank values) [0 .. 5]
                      onLeft = atlasHorizontalSum leftAtom emptyAtlasConfederation
                      onRight = atlasHorizontalSum emptyAtlasConfederation leftAtom
                      leftTree = atlasConfederationPresentation onLeft
                      retagged =
                        reindexAtlasMergePresentation
                          (either Right Left) (either Right Left)
                          (either absurd (const ())) (either (const ()) absurd)
                          leftTree
                      evenRanks = [Just 0, Nothing, Just 2, Nothing, Just 4, Nothing]
                      oddRanks = [Nothing, Just 1, Nothing, Just 3, Nothing, Just 5]
                  assert "retagging preserves the occupied ranks while swapping children exchanges them"
                    ( withAtlasConfederationResultingAtlas onLeft originRanks == evenRanks
                      && withAtlasMergePresentationAtlas retagged originRanks == evenRanks
                      && forgetAtlasConfederationTags onRight originRanks == oddRanks
                    )
                  let leftWitness = atlasConfederationWitness leftAtom
                      identityHom = Category.id
                      primitiveHom =
                        singletonAtlasConfederationHom
                          leftAtlas leftAtlas identityStableAtlasTransversal
                      rightPrimitiveHom =
                        singletonAtlasConfederationHom
                          rightAtlas rightAtlas identityStableAtlasTransversal
                      composedHom = primitiveHom Category.. primitiveHom
                      componentCount =
                        componentPrimitiveCount (mapAtlasConfederationComponent leftWitness composedHom ())
                  assert "Atlas-confederation identity preserves tags"
                    (mapAtlasConfederationIndex leftWitness identityHom () == ())
                  atlasConfederationComponentHomStable
                    (mapAtlasConfederationComponent
                      leftWitness composedHom ()) `seq` pure ()
                  assert "Atlas-confederation component maps compose"
                    (componentCount == 2)
                  let compose = composeAtlasConfederationHoms
                      pathSize path = componentPrimitiveCount (mapAtlasConfederationComponent leftWitness path ())
                      checkTriple h g f = do
                        atlasConfederationHomAssociativity h g f `seq` pure ()
                        assert "family composition reassociates without changing the selected path"
                          (map pathSize [compose h (compose g f), compose (compose h g) f]
                            == replicate 2 (sum (map pathSize [h, g, f])))
                  atlasConfederationHomLeftIdentity composedHom `seq`
                    atlasConfederationHomRightIdentity composedHom `seq`
                    atlasConfederationHomRightIdentity identityHom `seq` pure ()
                  checkTriple primitiveHom primitiveHom composedHom
                  checkTriple identityHom primitiveHom composedHom
                  checkTriple primitiveHom identityHom composedHom
                  checkTriple primitiveHom composedHom identityHom
                  let step = mapAtlasConfederationComponent leftWitness primitiveHom ()
                      same = mapAtlasConfederationComponent leftWitness identityHom ()
                  assert "either identity preserves a wrapped primitive"
                    ( all ((== 1) . componentPrimitiveCount)
                        [ composeAtlasConfederationComponentHoms step same
                        , composeAtlasConfederationComponentHoms same step
                        ]
                    )
                  -- Two occurrences of the same Atlas have indistinguishable owners.
                  -- The inner tag and path length must still follow the chosen branch.
                  let twice = mergeAtlasConfederations leftAtom leftAtom
                      twiceWitness = atlasConfederationWitness twice
                      includeLeft = leftAtlasConfederationInclusion leftAtom leftAtom
                      includeRight = rightAtlasConfederationInclusion leftAtom leftAtom
                      paired = mergeAtlasConfederationHoms leftAtom leftAtom twice twice
                        (includeRight Category.. composedHom) includeLeft
                      observe tag =
                        ( mapAtlasConfederationIndex twiceWitness paired tag
                        , componentPrimitiveCount
                            (mapAtlasConfederationComponent twiceWitness paired tag)
                        )
                  assert "paired arrows preserve nested tags and paths for repeated Atlas values"
                    ( observe (Left ()) == (Left (Right ()), 2)
                      && observe (Right ()) == (Right (Left ()), 0)
                    )
                  let merged = atlasHorizontalSum leftAtom rightAtom
                      lemmaResult = horizontalLemma leftAtom rightAtom
                  do
                    let indices = atlasConfederationIndexDominion merged
                        presentation = atlasConfederationPresentation merged
                        mergedWitness = atlasConfederationWitness merged
                        mergedHom = atlasHorizontalSumHom
                          leftAtom rightAtom leftAtom rightAtom
                          primitiveHom rightPrimitiveHom
                    assert "Atlas-confederation merge retains disjoint tags"
                      ( unrank indices 0 == Just (Left ())
                        && unrank indices 1 == Just (Right ())
                      )
                    assert "Atlas-confederation merge retains its presentation"
                      (atlasMergePresentationSize presentation == 2)
                    assert "the horizontal lemma creates horizontal sum"
                      ( atlasMergePresentationSize
                          (atlasConfederationPresentation lemmaResult) == 2
                      )
                    assert "merged Atlas-confederation morphisms map both tags"
                      ( mapAtlasConfederationIndex
                          mergedWitness mergedHom (Left ()) == Left ()
                        && mapAtlasConfederationIndex
                          mergedWitness mergedHom (Right ()) == Right ()
                      )
                    let braided = atlasHorizontalSum rightAtom leftAtom
                        braidedWitness = atlasConfederationWitness braided
                        (braiderHom, braiderInv) =
                          atlasBraider leftAtom rightAtom
                    assert "the Atlas braider swaps tags in both directions"
                      ( mapAtlasConfederationIndex
                          mergedWitness braiderHom (Left ()) == Right ()
                        && mapAtlasConfederationIndex
                          braidedWitness braiderInv (Right ()) == Left ()
                      )
                    let associatedLeft =
                          atlasHorizontalSum
                            (atlasHorizontalSum leftAtom rightAtom)
                            leftAtom
                        associatedRight =
                          atlasHorizontalSum
                            leftAtom
                            (atlasHorizontalSum rightAtom leftAtom)
                        associatedLeftWitness =
                          atlasConfederationWitness associatedLeft
                        associatedRightWitness =
                          atlasConfederationWitness associatedRight
                        (associatorHom, associatorInv) =
                          atlasAssociator leftAtom rightAtom leftAtom
                        leftRanks = atlasConfederationIndexDominion associatedLeft
                        rightRanks = atlasConfederationIndexDominion associatedRight
                        leftTags = [Left (Left ()), Left (Right ()), Right ()]
                        rightTags = [Left (), Right (Left ()), Right (Right ())]
                    assert "the associator preserves leaf occurrences across sparse ranks"
                      ( map (mapAtlasConfederationIndex associatedLeftWitness associatorHom) leftTags == rightTags
                        && map (mapAtlasConfederationIndex associatedRightWitness associatorInv) rightTags == leftTags
                        && map (rank leftRanks) leftTags == [0, 2, 1]
                        && map (rank rightRanks) rightTags == [0, 1, 3]
                        && map (lookupRank rightRanks) [0, 1, 3] == map Just rightTags
                        && lookupRank rightRanks 2 == Nothing
                      )
                    let deep = atlasHorizontalSum associatedLeft rightAtom
                        balanced = atlasHorizontalSum merged merged
                    assert "equal leaf counts retain different merge depths"
                      ( atlasMergePresentationSize (atlasConfederationPresentation deep) == 4
                        && atlasMergePresentationSize (atlasConfederationPresentation balanced) == 4
                        && withAtlasConfederationResultingAtlas deep atlasCardinality == 4
                        && forgetAtlasConfederationTags balanced atlasCardinality == 3
                      )
                    let duplicateCodes = dominion (const 0) (const (Just ())) (const ())
                    atlasConfederation duplicateCodes
                      (atlasConfederationPresentation leftAtom) $ \aliased -> do
                        let codes = atlasConfederationIndexDominion (atlasHorizontalSum aliased rightAtom)
                        assert "checked merge lookup rejects a child decoder's off-image alias"
                          ( unrank codes 2 == Just (Left ())
                            && lookupRank codes 2 == Nothing
                            && lookupRank codes 0 == Just (Left ())
                          )
                    let leftUnitSource =
                          atlasHorizontalSum emptyAtlasConfederation leftAtom
                        rightUnitSource =
                          atlasHorizontalSum leftAtom emptyAtlasConfederation
                        leftUnitSourceWitness =
                          atlasConfederationWitness leftUnitSource
                        rightUnitSourceWitness =
                          atlasConfederationWitness rightUnitSource
                        (leftUnitorHom, leftUnitorInv) =
                          atlasLeftUnitor leftAtom
                        (rightUnitorHom, rightUnitorInv) =
                          atlasRightUnitor leftAtom
                    assert "the Atlas unitors delete and restore empty tags"
                      ( mapAtlasConfederationIndex
                          leftUnitSourceWitness leftUnitorHom (Right ()) == ()
                        && mapAtlasConfederationIndex
                          leftWitness leftUnitorInv () == Right ()
                        && mapAtlasConfederationIndex
                          rightUnitSourceWitness rightUnitorHom (Left ()) == ()
                        && mapAtlasConfederationIndex
                          leftWitness rightUnitorInv () == Left ()
                      )
                    withAtlasConfederationResultingAtlas merged $ \result ->
                      assert "Atlas-confederation presentation evaluates"
                        (atlasCardinality result == 2)
                  let empty = emptyAtlasConfederation
                  do
                    assert "the empty Atlas confederation has no tags"
                      (isNothing
                        (unrank (atlasConfederationIndexDominion empty) 0))
                    forgetAtlasConfederationTags empty $ \result ->
                        assert "the empty presentation evaluates to an Atlas"
                          (atlasCardinality result == 1)
                    let doubled = atlasHorizontalSum empty empty
                    assert "merging two empty families retains a second page despite having no tags"
                      (atlasMergePresentationSize (atlasConfederationPresentation doubled) == 0
                        && forgetAtlasConfederationTags doubled atlasCardinality == 2)

-- Realize the paper's occupied blocks A / BD / CEF / G. Reusing the same
-- atom at every occurrence makes a lost or exchanged tag observable by rank.
testAtlasConfederationRealization :: IO ()
testAtlasConfederationRealization =
  emptyAtlas $ \owner -> do
    let atom = singletonAtlasConfederation owner
        pair = atlasHorizontalSum atom atom
        triple = atlasHorizontalSum atom pair
        family = atlasHorizontalSum atom
                   (atlasHorizontalSum pair (atlasHorizontalSum triple atom))
        indices = atlasConfederationIndexDominion family
        tags = [ Left ()
               , Right (Left (Left ())), Right (Left (Right ()))
               , Right (Right (Left (Left ())))
               , Right (Right (Left (Right (Left ()))))
               , Right (Right (Left (Right (Right ()))))
               , Right (Right (Right ()))
               ]
        codes = [0, 1, 5, 3, 11, 27, 7]
    assert "an atom carrying the empty Atlas still contributes one tag"
      (lookupRank (atlasConfederationIndexDominion atom) 0 == Just ()
        && forgetAtlasConfederationTags atom atlasCardinality == 1)
    assert "the seven leaf occurrences survive both levels of grouping"
      (atlasMergePresentationSize (atlasConfederationPresentation family) == 7
        && map (rank indices) tags == codes
        && map (lookupRank indices) codes == map Just tags)
    withAtlasConfederationResultingAtlas family $ \result ->
      assert "right association preserves singleton blocks and pads the shorter side"
        (atlasCardinality result == 6
          && map (folioPageOrderType (atlasFolio result)) [0, 1, 2, 3, 4, 5, 8]
             == map finiteOrdinal [1, 2, 3, 5, 6, 7, 7])

-- The Kan move can change the component path, but cannot change its tag.
data TestReportTags (index :: Type)
newtype TestReportTag index atlas = TestReportTag index
type instance StableDataTransversalValue (TestReportTags index) atlas = TestReportTag index atlas

testTagAction :: StableDataTransversal (TestReportTags index)
testTagAction = stableDataTransversal (\_ (TestReportTag i) -> TestReportTag i)
  (\_ -> ()) (\_ _ _ -> ())

forgottenTag :: forall scope index atlas. AtlasFederation scope index -> ForgottenAtlasFederation scope index atlas -> index
forgottenTag federation value =
  let report = restrictStableConfederalDataToStableAtlases (embedAtlasFederation federation) (testTagAction @index)
        (\restricted -> withRestrictedStableConfederalDataValue restricted $ \witness entry ->
          withAtlasWitness witness $ \AtlasObjectEquality owner ->
            withEmbeddedAtlasFederationValue entry $ \arrow ->
              TestReportTag (mapAtlasConfederationIndex
                (atlasConfederationWitness (singletonAtlasConfederation owner)) arrow ()))
        (\_ _ _ -> ())
  in withForgottenStableConfederalDataValue value report $
       kanObserver (observedStableAction report) (\_ _ (TestReportTag i) -> i) (\_ _ _ _ _ -> ())

checkForgottenTag :: AtlasFederation scope Bool -> Bool -> IO ()
checkForgottenTag federation tag =
  withAtlasConfederationComponent (atlasFederationComponent federation tag) $ \witness ->
    withAtlasWitness witness $ \AtlasObjectEquality owner -> do
      let source = singletonAtlasConfederation owner
          route = atlasConfederationHom source (atlasFederationConfederation federation)
            (const tag) (\() -> identityAtlasConfederationComponentHom
              (atlasConfederationComponent source ()))
          report = restrictedStableConfederalDataValue witness (embeddedAtlasFederationValue route)
          original = forgottenStableConfederalDataValue Category.id report
          moved = forgottenStableConfederalDataValue Category.id
            (singletonStep (embedAtlasFederation federation) witness identityStableAtlasTransversal report)
          action = forgetAtlasFederationToDataTransformation federation
          pulled = mapDataTransformation action Category.id original
          primitive = atlasHomFor AtlasObjectEquality AtlasObjectEquality (identityAtlasMorphism owner)
          path = composeAtlasHoms primitive primitive
          reindexed = presheafCompose identityAtlasHom path
          symbolicValue = forgottenStableConfederalDataValue path report
          reindexedValue = mapDataTransformation action path original
      assert "the forgotten report keeps its actual tag through singleton and Atlas lookup"
        (all ((== tag) . forgottenTag federation) [original, moved, pulled])
      assert "a leading symbolic identity changes the path but preserves the observed tag"
        (atlasHomSize path == 3 && atlasHomSize reindexed == 5
          && all ((== tag) . forgottenTag federation) [symbolicValue, reindexedValue])

testAtlasFederation :: IO ()
testAtlasFederation = do
  let emptyFederation =
        atlasFederation
          emptyAtlasConfederation
          (\impossible _ -> absurd impossible)
      -- A navigation would send the represented identity to a report
      -- carrying a tag of the empty family.
      emptyMapFamily = atlasMapFederation emptyFederation $ \n ->
        absurd (forgottenTag emptyFederation (mapNavigation n (Yoneda Category.id)))
      retained = atlasMapFederationAtlasFederation emptyMapFamily
      action = dataTransformationMapDataTransformation (atlasMapFederationForgottenMap emptyMapFamily)
  action `seq` assert "the forgotten map of the empty family retains its federation"
    (isNothing (unrank (atlasFederationIndexDominion retained) 0))
  assert "the empty Atlas federation has no tags"
    (isNothing (unrank (atlasFederationIndexDominion emptyFederation) 0))
  forgetAtlasFederationTags emptyFederation $ \result ->
    assert "forgetting empty federation tags produces the empty Atlas"
      (atlasCardinality result == 1)
  emptyAtlas $ \valueAtlas ->
    let atom = atlasMergeAtom (atlasWitness valueAtlas)
        correspondingPosition = finiteOrdinal 0
        twoTagDominion =
          dominion
            (\tag -> if tag then 1 else 0)
            (\tagRank -> case tagRank of
              0 -> Just False
              1 -> Just True
              _ -> Nothing)
            (const ())
        -- Deliberately reverse the coding order relative to the tree.
        twoTags right =
          reindexAtlasMergePresentation
            (\tag -> if tag then Left () else Right ())
            (either (const True) (const False))
            (\tag -> case tag of False -> (); True -> ())
            (\path -> case path of Left () -> (); Right () -> ())
            (mergeAtlasPresentations atom right)
    in do
        atlasMerge valueAtlas valueAtlas $ \merged ->
          atlasConfederation twoTagDominion (twoTags (atlasMergeAtom (atlasWitness merged))) $ \family -> do
            let component = componentPageCount . atlasConfederationComponent family
            assert "the selected component follows the supplied tag bijection"
              (component False == 2 && component True == 1)
            let different = atlasFederation family $ \left _ ->
                  if left then differentPageOrderTypes valueAtlas merged 1
                          else differentPageOrderTypes merged valueAtlas 1
                orderAt tag page =
                  withAtlasConfederationComponent (atlasFederationComponent different tag) $ \owner ->
                    withAtlasWitness owner $ \_ value -> folioPageOrderType (atlasFolio value) page
                checkOrders i j = case atlasFederationEvidence different i j of
                  Nothing -> False
                  Just proof -> withAtlasSeparation proof
                    (\l r n -> n == 1 && folioPageOrderType (atlasFolio l) n == orderAt i n
                                      && folioPageOrderType (atlasFolio r) n == orderAt j n)
                    (\_ _ _ _ _ -> False)
            mapM_ (checkForgottenTag different) [False, True]
            assert "the federation separates the actual owners on the first unequal page"
              ( orderAt False 0 == orderAt True 0
                && orderAt False 1 == finiteOrdinal 2 && orderAt True 1 == finiteOrdinal 1
                && checkOrders False True && checkOrders True False
                && atlasFederationSeparation different False True == Just (DifferentPageOrderTypes 1)
                && atlasFederationSeparation different True False == Just (DifferentPageOrderTypes 1)
                && withAtlasFederationResultingAtlas different atlasCardinality == 3
              )
            let singleton = singletonAtlasConfederation valueAtlas
                include = leftAtlasConfederationInclusion family singleton
                swap = atlasBraiderHom family singleton
                endpoints = observeFamilyRoute family (swap Category.. include)
            assert "braiding after inclusion retains the selected leaf at both ends"
              (endpoints False == (Right False, 2, 2, 0)
                && endpoints True == (Right True, 1, 1, 0))
            let primitive = singletonAtlasConfederationHom
                  valueAtlas valueAtlas identityStableAtlasTransversal
                pair = atlasHorizontalSum family singleton
                twins = atlasHorizontalSum singleton singleton
                source = atlasHorizontalSum pair singleton
                summed = atlasHorizontalSumHom family singleton family singleton Category.id primitive
                onTwins = atlasHorizontalSumHom singleton singleton singleton singleton primitive Category.id
                before = atlasHorizontalSumHom pair singleton pair singleton summed Category.id
                after = atlasHorizontalSumHom family twins family twins Category.id onTwins
                (forward, backward) = atlasAssociator family singleton singleton
                tags = [Left (Left False), Left (Left True), Left (Right ()), Right ()]
                observe route = map (observeFamilyRoute source route) tags
                expected = [(Left False, 2, 2, 0), (Left True, 1, 1, 0),
                            (Right (Left ()), 1, 1, 1), (Right (Right ()), 1, 1, 0)]
            assert "reassociation preserves both endpoints and the primitive on just one repeated leaf"
              (observe (forward Category.. before) == expected
                && observe (after Category.. forward) == expected)
            assert "inverse reassociation restores every tag and the original paths"
              (all (\tag -> observeFamilyRoute source (backward Category.. after Category.. forward) tag
                             == observeFamilyRoute source before tag) tags)
            assert "retagging preserves the exact presentation and its depth"
              (atlasMergePresentationSize (atlasConfederationPresentation family) == 2
                && forgetAtlasConfederationTags family atlasCardinality == 3)
        atlasConfederation twoTagDominion (twoTags atom) $ \confederation -> do
          let separateAt page =
                OwnedPageElement.withIndexedPageElement (atlasPageElements valueAtlas) page
                  correspondingPosition $ \_ cell ->
                    separatedCorrespondingPageElements valueAtlas valueAtlas cell cell
                      (\datum _ -> absurdEmptyDatum datum)
              sameTag = atlasFederation (singletonAtlasConfederation valueAtlas) undefined
              checkPair federation i j page = do
                proof <- atlasFederationEvidence federation i j
                hint <- atlasFederationSeparation federation i j
                let selected :: Atlas a s d o f -> OwnedPageElement.OwnedPageElement s x -> Bool
                    selected owner cell =
                      let raw = OwnedPageElement.ownedPageElement cell
                          category = atlasPageElements owner
                      in pageElementPage raw == page && pageElementPosition raw == correspondingPosition
                         && atlasLookupRecovers owner cell
                         && isNothing (pageElementIndex category page (finiteOrdinal 1))
                pure (hint == SeparatedCorrespondingPageElements page correspondingPosition
                   && separationHint proof == hint
                   && withAtlasSeparation proof (\_ _ _ -> False)
                        (\l r u v _ -> selected l u && selected r v))
              both = do
                forward <- separateAt 0
                backward <- separateAt 7
                let federation = atlasFederation confederation $ \left _ ->
                      if left then backward else forward
                first <- checkPair federation False True 0
                second <- checkPair federation True False 7
                pure (first && second && all (\tag -> isNothing (atlasFederationSeparation federation tag tag))
                                      [False, True])
          assert "a federation does not separate a tag from itself"
            (isNothing (atlasFederationSeparation sameTag () ())
              && isNothing (atlasFederationEvidence sameTag () ()))
          assert "repeated empty leaves retain the chosen genuine or padded page in each direction"
            (both == Just True)

observeFamilyRoute
  :: AtlasConfederation s i
  -> AtlasConfederationHom (AtlasConfederationObject s i) (AtlasConfederationObject t j)
  -> i -> (j, Natural, Natural, Natural)
observeFamilyRoute family route tag =
  let witness = atlasConfederationWitness family
      path = mapAtlasConfederationComponent witness route tag
  in ( mapAtlasConfederationIndex witness route tag
     , componentPageCount (atlasConfederationComponentSource path)
     , componentPageCount (atlasConfederationComponentTarget path)
     , componentPrimitiveCount path
     )

componentPageCount :: AtlasConfederationComponent -> Natural
componentPageCount component = withAtlasConfederationComponent component $ \witness ->
  withAtlasWitness witness $ \_ owner -> atlasCardinality owner

-- The range is one operand even when it has multiple singleton members.
testRangeAtlasOperand :: IO ()
testRangeAtlasOperand =
  EllipsisNatural.ellipsisNaturalTotal 0 $ \zero ->
    EllipsisNatural.ellipsisNaturalTotal 1 $ \one -> do
      case Valued.valuedNaturalRange zero one snapshot of
        Nothing -> fail "could not construct the inclusive range from zero to one"
        Just (tags, pages) -> do
          assert "both tags select their own singleton Atlas"
            (tags == [Just (0, 2), Just (1, 2), Nothing])
          assert "the range keeps the two pages of its original Atlas" (pages == 2)
      case Valued.valuedNaturalRange zero upwards snapshot of
        Nothing -> fail "could not construct the unbounded range from zero"
        Just (tags, pages) ->
          assert "the unbounded operand has a finite presentation without enumerating tags"
            (tags == [Just (0, 2), Just (1, 2), Just (2, 2)] && pages == 2)
  where
    snapshot valueRange =
      let family = Valued.valuedNaturalRangeFederation valueRange
          indices = RangeFamily.rangeFederationIndexDominion family
          inspect tag = (Valued.valuedNaturalValue tag, componentPageCount (RangeFamily.rangeFederationComponent family tag))
      in (map (fmap inspect . lookupRank indices) [0, 1, 2],
          RangeFamily.withRangeFederationAtlas family atlasCardinality)

testTotalAtlasMap :: IO ()
testTotalAtlasMap =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    let membership = atlasMembership (\_ (TestCellData value) -> value == 7)
        dataAt _ = dominion
          (\(TestCellData value) -> value)
          (\value -> if value == 7 then Just (TestCellData value) else Nothing)
          (const ())
        mapData _ = domanialInsertion
          (\(TestCellData value) -> TestCellData value)
          (\(TestCellData value) -> if value == 7 then Just (TestCellData value) else Nothing)
          (const ())
    in atlas valuePagination
      (atlasRestrictedDataAction (paginationPageElements valuePagination) membership dataAt mapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \owner ->
        let valueMap = atlasMap owner $ \extent datum ->
              atlasCoverageWitness owner extent datum extent datum ()
            certificate _ = singletonDominion (TestCellData 7) (const ())
            total = totalAtlasMap valueMap certificate
            rebuilt = withTotalAtlasMap total totalAtlasMap
        in withTotalAtlasMap total $ \stored singleton -> do
          withAtlasMapExtent stored $ \_ extent _ _ -> do
            assert "the single genuine page supplies a final region"
              (atlasMapRegionValid stored extent)
            let selected = singletonDominionValue (singleton extent)
            assert "the singleton selects the accepted datum"
              ( selected == TestCellData 7
                && selected == singletonDominionValue (certificate extent)
                && atlasMapAcceptsDatum stored extent selected
                && not (atlasMapAcceptsDatum stored extent (TestCellData 8))
              )
            withTotalAtlasMap rebuilt $ \retained family ->
              assert "reopening a rebuilt map preserves selection at the original region"
                ( atlasMapRegionValid retained extent
                  && singletonDominionValue (family extent) == selected
                  && atlasMapAcceptsDatum retained extent selected )
          mapM_ (\page -> case pageElementIndex (atlasPageElements owner) page (finiteOrdinal 0) of
            Nothing -> fail "missing padded total-map cell"
            Just index -> withPageElement (pageElement index) $ \cell ->
              assert "padded occurrences are valid cells but not genuine final regions"
                (atlasMapCellValid stored cell && not (atlasMapRegionValid stored cell))
            ) [1, 7]
          let underlying = totalAtlasMapUnderlying total
          withAtlasMapExtent underlying $ \_ extent _ _ ->
            assert "forgetting totality retains the accepted carrier"
              (atlasMapAcceptsDatum underlying extent (TestCellData 7)
                && not (atlasMapAcceptsDatum underlying extent (TestCellData 8)))

representedIdentity :: AtlasMap object -> RestrictedStableConfederalDataValue (EmbeddedAtlasMap object) object
representedIdentity valueMap =
  restrictedStableConfederalDataValue (atlasMapAtlas valueMap) identityAtlasConfederationHom

testAtlasMap :: IO ()
testAtlasMap =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        let valueMap =
              atlasMap valueAtlas $ \extent extentDatum ->
                atlasCoverageWitness
                  valueAtlas
                  extent
                  extentDatum
                  extent
                  extentDatum
                  ()
            identityMapHom = identityAtlasMapHom
        in withAtlasMapExtent valueMap $ \_ extent extentDominion covers -> do
          let represented = embedAtlasMap valueMap
              original = representedIdentity valueMap
              step = singletonStep represented (atlasWitness valueAtlas) identityStableAtlasTransversal
              singleton = atlasConfederationWitness (singletonAtlasConfederation valueAtlas)
              count value = withRestrictedStableConfederalDataValue value $ \_ arrow ->
                componentPrimitiveCount (mapAtlasConfederationComponent singleton arrow ())
          assert "singleton restriction exposes each primitive identity in the stored tree"
            (map count [original, step original, step (step original)] == [0, 1, 2])
          withAtlasCoveredPageElement (covers (TestCellData 7)) $ \coveredElement datum ->
            assert "Atlas maps cover every extent datum"
              ( pageElementPage coveredElement == 0
                && rank (atlasDataAt valueAtlas coveredElement) datum == 7
                && rank extentDominion (TestCellData 7) == 7
              )
          withPageElement
            (mapAtlasMapHomElement valueMap identityMapHom extent) $ \mapped ->
              assert "the Atlas-map category inherits Atlas identity"
                (pageElementPage mapped == 0)
          withPageElement
            (mapAtlasHomElement
              (atlasMapInclusionObject atlasMapInclusionFunctor valueMap)
              (atlasMapInclusionHom
                atlasMapInclusionFunctor
                (identityMapHom Category.. identityMapHom))
              extent) $ \mapped ->
                assert "the Atlas Map Inclusion Functor preserves composition"
                  (pageElementPage mapped == 0)
          let mapWitness = atlasMapAtlas valueMap
              transposal =
                atlasTransposal
                  mapWitness
                  identityAtlasHom
                  Just
                  id Just (const ())
              ordered = orderedAtlasTransposal transposal (\_ _ -> ())
              transversal =
                atlasTransversal
                  valueAtlas
                  valueAtlas
                  ordered
                  atlasCoveredPageElementWitness
              transversalMap = atlasTransversalMap transversal
              composedTransversalMap =
                Category.id Category.. transversalMap
          withPageElement
            (mapAtlasTransversalMapElement
              valueMap
              composedTransversalMap
              extent) $ \mapped ->
                assert "Atlas transversal maps inherit transversal actions"
                  (pageElementPage mapped == 0)
          withAtlasCoveredPageElement
            (mapAtlasTransversalMapCoveredPageElement
              composedTransversalMap
              (covers (TestCellData 11))) $ \mapped datum ->
                assert "Atlas transversal maps preserve covered page elements"
                  ( pageElementPage mapped == 0
                    && rank (atlasDataAt valueAtlas mapped) datum == 11
                  )
          withPageElement
            (mapAtlasTransversalElement
              (atlasTransversalMapInclusionObject
                atlasTransversalMapInclusionFunctor
                valueMap)
              (atlasTransversalMapInclusionHom
                atlasTransversalMapInclusionFunctor
                (composedTransversalMap Category.. Category.id))
              extent) $ \mapped ->
                assert
                  "Atlas Transversal Map inclusion preserves composition"
                  (pageElementPage mapped == 0)

-- Two copies of the same representable presheaf have the same action.
-- Only the first copy lies in the image of the navigation.
data TaggedYoneda a x = TaggedYoneda Bool (Yoneda a x)

taggedNavigation :: AtlasWitness a -> Bool -> Navigation a (TaggedYoneda a)
taggedNavigation witness acceptOther =
  navigation witness intoFirst decode (const ())
  where
    target = dataTransformation
      (\f (TaggedYoneda tag x) -> TaggedYoneda tag (mapDataTransformation yoneda f x))
      (const ()) (\_ _ _ -> ())
    intoFirst = dataTransformationHom yoneda target (TaggedYoneda True) (\_ _ -> ())
    decode :: TaggedYoneda owner x -> Maybe (Yoneda owner x)
    decode (TaggedYoneda tag x)
      | tag || acceptOther = Just x
      | otherwise = Nothing

testNavigationAndExpedition :: IO ()
testNavigationAndExpedition =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        let witness = atlasWitness valueAtlas
            valueMap =
              atlasMap valueAtlas $ \extent extentDatum ->
                atlasCoverageWitness
                  valueAtlas
                  extent
                  extentDatum
                  extent
                  extentDatum
                  ()
            valueNavigation =
              navigation witness Category.id Just (const ())
            valueExpedition =
              expedition valueMap Category.id Just (const ())
            refinedExpedition =
              expeditionFromNavigation valueMap valueNavigation
            source = Yoneda identityAtlasHom
        in do
          navigationLeftInverse valueNavigation source `seq`
            expeditionLeftInverse valueExpedition source `seq`
              pure ()
          case navigationPreimage valueNavigation
            (mapNavigation valueNavigation source) of
              Nothing -> fail "navigation left inverse rejected its image"
              Just (Yoneda recovered) ->
                withPageElement
                  (atlasOriginCell valueAtlas) $ \origin ->
                    withPageElement
                      (mapAtlasHomElement witness recovered origin) $ \mapped ->
                        assert "navigations are componentwise monomorphisms"
                          (pageElementPage mapped == 0)
          let strict = taggedNavigation witness False
              permissive = taggedNavigation witness True
              other = TaggedYoneda False source
          case ( mapNavigation strict source
               , mapNavigationHom (navigationHom permissive) source
               , navigationPreimage strict other
               , navigationPreimage permissive other ) of
            (first@(TaggedYoneda True _), second@(TaggedYoneda True _), Nothing, Just (Yoneda path)) -> do
              assert "both navigations recover the first copy"
                (isJust (navigationPreimage strict first)
                  && isJust (navigationPreimage permissive second))
              withPageElement (atlasOriginCell valueAtlas) $ \origin ->
                withPageElement (mapAtlasHomElement (navigationAtlas permissive) path origin) $ \mapped ->
                  assert "the off-image decoder retains the supplied path" (pageElementPage mapped == 0)
            _ -> fail "navigation replaced the supplied off-image decoder"
          let strictExpedition = expeditionFromNavigation valueMap strict
              permissiveExpedition = expeditionFromNavigation valueMap permissive
          assert "refining a navigation preserves its off-image decoder"
            (isNothing (expeditionPreimage strictExpedition other)
              && isJust (expeditionPreimage permissiveExpedition other))
          case expeditionPreimage refinedExpedition
            (mapExpedition refinedExpedition source) of
              Nothing -> fail "expedition left inverse rejected its image"
              Just _ ->
                withAtlasMapExtent
                  (expeditionAtlasMap valueExpedition) $ \_ extent _ _ ->
                    withPageElement
                      (mapAtlasHomElement
                        (expeditionAtlas valueExpedition)
                        identityAtlasHom
                        extent) $ \mapped ->
                          assert
                            "expeditions retain their Atlas-map representation"
                            (pageElementPage mapped == 0)

testDataTransformationMap :: IO ()
testDataTransformationMap = do
  let valueHom = dataTransformationMapHom incrementDataTransformation
      double = testPresheafEndomorphism (* 2)
      afterIncrement = composeDataTransformationHoms double incrementDataTransformation
      afterDouble = incrementDataTransformation Category.. double
      identityHom =
        identityDataTransformationMapHom
          :: DataTransformationMapHom
               TestDataTransformationValue
               TestDataTransformationValue
      doubleHom = dataTransformationMapHom double
      composedHom = composeDataTransformationMapHoms doubleHom valueHom
      categoryComposed = doubleHom Category.. valueHom
      reversedHom = valueHom Category.. doubleHom
      includedHom =
        dataTransformationMapInclusionHom
          dataTransformationMapInclusionFunctor
          (Category.id Category.. categoryComposed Category.. Category.id)
      input = TestDataTransformationValue 29
  dataTransformationHomNaturality afterIncrement Category.id input `seq`
    dataTransformationHomComposition double incrementDataTransformation input `seq`
      dataTransformationHomIdentity input `seq` pure ()
  dataTransformationHomLeftIdentity afterIncrement `seq`
    dataTransformationHomRightIdentity afterIncrement `seq`
      dataTransformationHomRightIdentity identityDataTransformationHom `seq` pure ()
  assert "natural transformation composition uses the mapped middle value"
    ( mapDataTransformationHom afterIncrement input == TestDataTransformationValue 60
      && mapDataTransformationHom afterDouble input == TestDataTransformationValue 59
      && mapDataTransformationHom (Category.id Category.. afterIncrement Category.. Category.id) input
           == TestDataTransformationValue 60
    )
  dataTransformationMapHomNaturality composedHom Category.id input `seq`
    dataTransformationMapInclusionObject
      dataTransformationMapInclusionFunctor
      emptyDataTransformationMap `seq`
        pure ()
  assert "Data Transformation Map identity acts pointwise"
    (mapDataTransformationMapHom identityHom input == input)
  assert "Data Transformation Map composition follows categorical order"
    ( mapDataTransformationMapHom composedHom input == TestDataTransformationValue 60
      && mapDataTransformationMapHom categoryComposed input == TestDataTransformationValue 60
      && mapDataTransformationMapHom reversedHom input == TestDataTransformationValue 59
    )
  assert "the full-subcategory inclusion preserves morphism components"
    ( mapDataTransformationHom includedHom input == mapDataTransformationHom afterIncrement input
      && mapDataTransformationHom (dataTransformationMapHomUnderlying reversedHom) input
        == mapDataTransformationHom afterDouble input
    )

-- Representable reports make the choice of lookup observable, even when
-- all the participating Atlases have the same data.
data SurveyReports target

newtype SurveyReport target source = SurveyReport (AtlasConfederationHom source target)

type instance StableConfederalDataValue (SurveyReports target) source =
  SurveyReport target source

surveyReports
  :: AtlasConfederation scope index
  -> StableConfederalData (SurveyReports (AtlasConfederationObject scope index))
surveyReports _ =
  stableConfederalData
    (\arrow (SurveyReport report) -> SurveyReport (composeAtlasConfederationHoms report arrow))
    (const ())
    (\_ _ _ -> ())

-- Read only the destination tags. Moving a lookup can change the
-- decomposition of the path even when it preserves every destination.
surveyDestinations
  :: AtlasConfederation scope index
  -> AtlasConfederationWitness source
  -> [AtlasConfederationObjectIndex source]
  -> HorizontalSumObserver
       (SurveyReports (AtlasConfederationObject scope index))
       (SurveyReports (AtlasConfederationObject scope index))
       source [Either index index]
surveyDestinations offices source tags =
  horizontalSumObserver (surveyReports offices) (surveyReports offices)
    (\(HorizontalSumGenerator (Survey l r survey (SurveyReport x) (SurveyReport y))) ->
      let path = composeAtlasConfederationHoms (atlasHorizontalSumHom l r offices offices x y) survey
      in map (mapAtlasConfederationIndex source path) tags)
    (const ())

testSurveyLookups :: IO ()
testSurveyLookups =
  emptyAtlas $ \valueAtlas -> do
    let local = singletonAtlasConfederation valueAtlas
        offices = atlasHorizontalSum local local
        reports = surveyReports offices
        joint = horizontalSum reports reports
        source = atlasConfederationWitness offices
        here = SurveyReport identityAtlasConfederationHom
        first = leftAtlasConfederationInclusion local local
        second = rightAtlasConfederationInclusion local local
        lookupAt arrow = mapStableConfederalData reports arrow here
        observer = surveyDestinations offices source [Left (), Right ()]
        destinations value = withHorizontalSumValue value observer
        move = HorizontalSumLookup (SurveyLookups identityAtlasConfederationHom
          (OfficeLookup local offices second here) (OfficeLookup local offices first here))
        expected = [Left (Right ()), Right (Left ())]
        bothLate = mapStableConfederalData joint
          (atlasHorizontalSumHom local local offices offices second first)
          (horizontalSumValue offices offices here here)
        leftEarly = mapStableConfederalData joint
          (atlasHorizontalSumHom local local local offices identityAtlasConfederationHom first)
          (horizontalSumValue local offices (lookupAt second) here)
        rightEarly = mapStableConfederalData joint
          (atlasHorizontalSumHom local local offices local second identityAtlasConfederationHom)
          (horizontalSumValue offices local here (lookupAt first))
        early l r = horizontalSumValue local local (lookupAt l) (lookupAt r)
    assert "either office can perform its own lookup"
      (all ((== expected) . destinations) [bothLate, leftEarly, rightEarly, early second first])
    assert "the observer reads the same destinations on both sides of a paired lookup"
      (horizontalSumObserverLookup observer move `seq`
        destinations (presentHorizontalSum (lookupInSurvey move)) == expected
        && destinations (presentHorizontalSum (lookupInReports reports reports move)) == expected)
    assert "switching one inclusion changes the selected tag"
      (destinations (early first first) == [Left (Left ()), Right (Left ())])
    let unit = emptyAtlasConfederation
        unitReport = identityAtlasConfederationHom
        lookupUnit = OfficeLookup unit unit identityAtlasConfederationHom unitReport
        lookupOffice = OfficeLookup local offices second here
        leftMove = HorizontalSumLookup (SurveyLookups (atlasLeftUnitorInv local) lookupUnit lookupOffice)
        rightMove = HorizontalSumLookup (SurveyLookups (atlasRightUnitorInv local) lookupOffice lookupUnit)
        selected path = mapAtlasConfederationIndex (atlasConfederationWitness local) path ()
        readLeft = horizontalSumObserver emptyMap reports
          (\(HorizontalSumGenerator (Survey l r survey x (SurveyReport y))) ->
            selected (composeAtlasConfederationHoms (atlasLeftUnitorHom offices)
              (composeAtlasConfederationHoms (atlasHorizontalSumHom l r unit offices (emptyPath x) y) survey)))
          (const ())
        readRight = horizontalSumObserver reports emptyMap
          (\(HorizontalSumGenerator (Survey l r survey (SurveyReport x) y)) ->
            selected (composeAtlasConfederationHoms (atlasRightUnitorHom offices)
              (composeAtlasConfederationHoms (atlasHorizontalSumHom l r offices unit x (emptyPath y)) survey)))
          (const ())
        leftValue = mapStableConfederalData (horizontalSum emptyMap reports) (atlasLeftUnitorInv local)
          (horizontalSumValue unit local unitReport (lookupAt second))
        rightValue = mapStableConfederalData (horizontalSum reports emptyMap) (atlasRightUnitorInv local)
          (horizontalSumValue local unit (lookupAt second) unitReport)
    assert "the left Day unit preserves the selected office before and after lookup"
      (checkUnitLookup readLeft leftMove leftValue (selected second))
    assert "the right Day unit preserves the selected office before and after lookup"
      (checkUnitLookup readRight rightMove rightValue (selected second))

checkUnitLookup :: Eq tag => HorizontalSumObserver l r x tag -> HorizontalSumLookup l r x
  -> HorizontalSumValue l r x -> tag -> Bool
checkUnitLookup observer move value expected =
  horizontalSumObserverLookup observer move `seq`
    all (\v -> withHorizontalSumValue v observer == expected)
      [ value
      , presentHorizontalSum (lookupInSurvey move)
      , presentHorizontalSum (lookupInReports (horizontalSumLeft observer) (horizontalSumRight observer) move)
      ]

-- A representable stable presheaf. Moving the lookup changes the stored
-- report, so an observer that drops either arrow fails the test.
data LookupReports target

type instance StableDataTransversalValue (LookupReports target) source =
  StableAtlasTransversal source target

lookupReports :: AtlasWitness target -> StableDataTransversal (LookupReports target)
lookupReports _ =
  stableDataTransversal
    (\arrow report -> composeStableAtlasTransversals report arrow)
    (const ())
    (\_ _ _ -> ())

postLookup
  :: AtlasWitness target
  -> StableAtlasTransversal target target
  -> StableDataTransversalHom (LookupReports target) (LookupReports target)
postLookup witness arrow =
  stableDataTransversalHom reports reports (composeStableAtlasTransversals arrow) (\_ _ -> ())
  where
    reports = lookupReports witness

checkKanLookups
  :: AtlasWitness a
  -> StableAtlasTransversal a a
  -> StableAtlasTransversal a a
  -> (AtlasHom a a -> Natural)
  -> IO ()
checkKanLookups witness doubleArrow incrementArrow runPath = do
  let reports = lookupReports witness
      extension = stableDataTransversalExtensionObject stableDataTransversalExtensionFunctor reports
      extendArrow = stableDataTransversalExtensionHom stableDataTransversalExtensionFunctor
      start = leftKanExtensionValue witness Category.id identityStableAtlasTransversal
      along arrow = mapDataTransformation extension (stableAtlasTransversalHom arrow)
      late = along doubleArrow (along incrementArrow start)
      early = leftKanExtensionValue witness (stableAtlasTransversalHom doubleArrow)
        (mapStableDataTransversal reports incrementArrow identityStableAtlasTransversal)
      staged = incrementArrow Category.. doubleArrow
      second = postLookup witness incrementArrow
      first = postLookup witness doubleArrow
      follow = second Category.. first
      liftReport arrow = mapDataTransformationHom (extendArrow arrow)
      observer = kanObserver reports
        (\_ represented report -> runPath (composeAtlasHoms (stableAtlasTransversalHom report) represented))
        (\_ _ _ _ _ -> ())
      observe value = withLeftKanExtensionValue value observer
  kanReindex reports (stableAtlasTransversalHom doubleArrow) witness
    (stableAtlasTransversalHom incrementArrow) identityStableAtlasTransversal `seq`
    kanMapReport follow witness (stableAtlasTransversalHom doubleArrow) incrementArrow `seq`
    stableDataTransversalHomComposition second first incrementArrow `seq`
    stableDataTransversalHomLeftIdentity follow `seq`
    stableDataTransversalHomRightIdentity follow `seq` pure ()
  kanObserverLookup observer witness witness (stableAtlasTransversalHom doubleArrow)
    incrementArrow identityStableAtlasTransversal `seq` pure ()
  assert "moving the stable lookup across a Kan representative preserves 2*4+1"
    (map observe [late, early, along staged start] == [9, 9, 9]
      && observe (along incrementArrow (along doubleArrow start)) == 10)
  assert "Kan extension maps identity and composite reports in order"
    (observe (liftReport identityStableDataTransversalHom early) == 9
      && all ((== 19) . observe . liftReport follow) [late, early]
      && observe (liftReport (composeStableDataTransversalHoms second first) early) == 19
      && observe (liftReport second (liftReport first late)) == 19
      && observe (liftReport (composeStableDataTransversalHoms first second) early) == 20)

testRestrictedDataTransformations :: IO ()
testRestrictedDataTransformations = do
  let input = TestRestrictedDataValue 29 :: TestRestrictedDataValue ()
      increment = testTransversalEndomorphism (+ 1)
      double = testTransversalEndomorphism (* 2)
      afterIncrement = composeDataTransversalHoms double increment
      afterDouble = increment Category.. double
      confederalForward = composeStableConfederalDataHoms doubleStableConfederalData incrementStableConfederalData
      confederalReverse = incrementStableConfederalData Category.. doubleStableConfederalData
      emptyConfederationIdentity =
        identityAtlasConfederationHom
          :: AtlasConfederationHom
               (AtlasConfederationObject EmptyAtlasConfederationScope Void)
               (AtlasConfederationObject EmptyAtlasConfederationScope Void)
      reindexedEmptyMapIdentity =
        mapStableConfederalData
          emptyMap
          emptyConfederationIdentity
          emptyConfederationIdentity
      summedTransformation =
        testStableConfederalData
          |+| testStableConfederalData
      summedValue =
        horizontalSumValue
          emptyAtlasConfederation
          emptyAtlasConfederation
          (TestRestrictedDataValue 11)
          (TestRestrictedDataValue 17)
      reindexedSummedValue =
        mapStableConfederalData
          summedTransformation
          identityAtlasConfederationHom
          summedValue
      summedHom =
        horizontalSumHom
          testStableConfederalData
          testStableConfederalData
          testStableConfederalData
          testStableConfederalData
          incrementStableConfederalData
          doubleStableConfederalData
      identityKleisliReturn =
        stableConfederalKleisliReturn
          identityStableConfederalMonad
          testStableConfederalData
      boundIdentityKleisli =
        stableConfederalKleisliBind
          identityStableConfederalMonad
          testStableConfederalData
          testStableConfederalData
          incrementIdentityStableConfederalKleisli
          incrementIdentityStableConfederalKleisli
      joinedIdentityValue =
        mapStableConfederalDataHom
          (stableConfederalJoin
            identityStableConfederalMonad
            testStableConfederalData)
          (IdentityStableConfederalValue
            (IdentityStableConfederalValue input))
      mappedIdentityValue =
        mapStableConfederalDataHom
          (stableConfederalFmap
            identityStableConfederalMonad
            testStableConfederalData
            testStableConfederalData
            incrementStableConfederalData)
          (IdentityStableConfederalValue input)
      fubini = stableConfederalFubini
        identityStableConfederalMonad testStableConfederalData testStableConfederalData
      pair = horizontalSumValue emptyAtlasConfederation emptyAtlasConfederation
        (IdentityStableConfederalValue (TestRestrictedDataValue 11))
        (IdentityStableConfederalValue (TestRestrictedDataValue 17))
      identityFubiniValue = mapStableConfederalDataHom fubini pair
      wrapped = identityStableConfederalObject testStableConfederalData
      wrapArrow = stableConfederalFmap
        identityStableConfederalMonad testStableConfederalData testStableConfederalData
      mappedPair = mapStableConfederalDataHom
        (horizontalSumHom wrapped wrapped wrapped wrapped
          (wrapArrow incrementStableConfederalData) (wrapArrow doubleStableConfederalData))
        pair
      applyBoth = stableConfederalFmap
        identityStableConfederalMonad summedTransformation summedTransformation summedHom
  dataTransversalIdentity testDataTransversal input `seq`
    dataTransversalComposition
      testDataTransversal
      identityAtlasTransversal
      identityAtlasTransversal
      input `seq`
        dataTransversalHomNaturality
          afterIncrement identityAtlasTransversal input `seq`
            dataTransversalHomComposition double increment input `seq`
              pure ()
  stableDataTransversalIdentity testStableDataTransversal input `seq`
    stableDataTransversalComposition
      testStableDataTransversal
      identityStableAtlasTransversal
      identityStableAtlasTransversal
      input `seq`
        stableDataTransversalHomNaturality
          incrementStableDataTransversal
          identityStableAtlasTransversal
          input `seq`
            pure ()
  stableConfederalDataIdentity
      testStableConfederalData input `seq`
    stableConfederalDataComposition
      testStableConfederalData
      identityAtlasConfederationHom
      identityAtlasConfederationHom
      input `seq`
        stableConfederalDataHomNaturality
          incrementStableConfederalData
          identityAtlasConfederationHom
          input `seq`
            pure ()
  stableConfederalDataHomComposition doubleStableConfederalData incrementStableConfederalData input `seq`
    stableConfederalDataHomLeftIdentity confederalForward `seq`
    stableConfederalDataHomRightIdentity confederalForward `seq`
    emptyMapLookup emptyConfederationIdentity emptyConfederationIdentity `seq` pure ()
  stableConfederalDataIdentity
      emptyMap emptyConfederationIdentity `seq`
    stableConfederalDataComposition
      emptyMap
      emptyConfederationIdentity
      emptyConfederationIdentity
      emptyConfederationIdentity `seq`
        targetAtlasConfederationWitness
          (atlasConfederationWitness emptyAtlasConfederation)
          (emptyPath reindexedEmptyMapIdentity) `seq`
            pure ()
  stableConfederalDataIdentity
      summedTransformation summedValue `seq`
    stableConfederalDataComposition
      summedTransformation
      identityAtlasConfederationHom
      identityAtlasConfederationHom
      summedValue `seq`
        stableConfederalDataHomNaturality
          summedHom identityAtlasConfederationHom summedValue `seq`
            pure ()
  let action = testStableConfederalData
      effect = identityStableConfederalMonad
      report = IdentityStableConfederalValue input
      nested = IdentityStableConfederalValue report
      first = stableConfederalKleisliArrow incrementIdentityStableConfederalKleisli
      next = composeStableConfederalDataHoms (stableConfederalReturn effect action) doubleStableConfederalData
  stableConfederalEndofunctorIdentity identityStableConfederalEndofunctor action report `seq`
    stableConfederalEndofunctorComposition identityStableConfederalEndofunctor
      action action action doubleStableConfederalData incrementStableConfederalData report `seq` pure ()
  stableConfederalFmapIdentity effect action report `seq`
    stableConfederalFmapComposition effect action action action
      doubleStableConfederalData incrementStableConfederalData report `seq` pure ()
  stableConfederalReturnNatural effect action action incrementStableConfederalData input `seq`
    stableConfederalJoinNatural effect action action incrementStableConfederalData nested `seq` pure ()
  stableConfederalMonadLeftIdentity effect action report `seq`
    stableConfederalMonadRightIdentity effect action report `seq`
    stableConfederalMonadAssociativity effect action (IdentityStableConfederalValue nested) `seq`
    pure ()
  stableConfederalBindBetween effect action action action first next `seq`
    stableConfederalBindEvaluate effect action action first next input `seq` pure ()
  assert "bind applies the continuation under the effect and then joins at its target"
    (identityStableConfederalNatural
       (mapStableConfederalDataHom (stableConfederalBind effect action action first next) input) == 60)
  assert "restricted data presheaves act contravariantly"
    ( mapDataTransversal
        testDataTransversal identityAtlasTransversal input == input
      && mapStableDataTransversal
        testStableDataTransversal identityStableAtlasTransversal input == input
      && mapStableConfederalData
        testStableConfederalData
        identityAtlasConfederationHom
        input == input
      && horizontalSumComponents reindexedSummedValue == (11, 17)
      && identityStableConfederalNatural mappedIdentityValue == 30
      && identityStableConfederalNatural joinedIdentityValue == 29
      && identityHorizontalSumComponents identityFubiniValue == (11, 17)
    )

  let observeMapped arrow = identityStableConfederalNatural
        (mapStableConfederalDataHom (wrapArrow arrow) report)
      observeTwice before after = identityStableConfederalNatural
        (mapStableConfederalDataHom (wrapArrow after)
          (mapStableConfederalDataHom (wrapArrow before) report))
  assert "the identity effect preserves both composition orders and symbolic units"
    (observeMapped identityStableConfederalDataHom == 29
      && observeMapped confederalForward == 60
      && observeMapped confederalReverse == 59
      && observeMapped confederalForward == observeTwice incrementStableConfederalData doubleStableConfederalData
      && observeMapped confederalReverse == observeTwice doubleStableConfederalData incrementStableConfederalData
      && observeTwice identityStableConfederalDataHom incrementStableConfederalData == 30
      && observeTwice incrementStableConfederalData identityStableConfederalDataHom == 30)

  assert "Fubini commutes with distinct actions on the left and right reports"
    (identityHorizontalSumComponents (mapStableConfederalDataHom fubini mappedPair) == (12, 34)
      && identityHorizontalSumComponents (mapStableConfederalDataHom applyBoth identityFubiniValue)
        == (12, 34))

  assert "restricted natural transformations compose pointwise"
    ( mapDataTransversalHom identityDataTransversalHom input == input
      && mapDataTransversalHom afterIncrement input == TestRestrictedDataValue 60
      && mapDataTransversalHom afterDouble input == TestRestrictedDataValue 59
      && mapDataTransversalHom (identityDataTransversalHom Category.. increment)
        input == TestRestrictedDataValue 30
      && mapDataTransversalHom (increment Category.. identityDataTransversalHom)
        input == TestRestrictedDataValue 30
      && mapStableDataTransversalHom
        (incrementStableDataTransversal
          Category.. incrementStableDataTransversal)
        input == TestRestrictedDataValue 31
      && mapStableConfederalDataHom identityStableConfederalDataHom input == input
      && mapStableConfederalDataHom confederalForward input == TestRestrictedDataValue 60
      && mapStableConfederalDataHom confederalReverse input == TestRestrictedDataValue 59
      && mapStableConfederalDataHom
        (incrementStableConfederalData Category.. incrementStableConfederalData)
        input == TestRestrictedDataValue 31
      && horizontalSumComponents
        (mapStableConfederalDataHom summedHom summedValue)
          == (12, 34)
      && identityStableConfederalNatural
        (mapStableConfederalKleisliHom identityKleisliReturn input) == 29
      && identityStableConfederalNatural
        (mapStableConfederalKleisliHom boundIdentityKleisli input) == 31
    )

testForgetStableConfederalData :: IO ()
testForgetStableConfederalData =
  emptyAtlas $ \valueAtlas -> do
    let witness = atlasWitness valueAtlas
        restricted =
          restrictStableConfederalDataToStableAtlases testStableConfederalData testStableDataTransversal
            (\p -> withRestrictedStableConfederalDataValue p $ \_ (TestRestrictedDataValue x) ->
              TestRestrictedDataValue x)
            (\_ _ _ -> ())
        restrictedValue =
          restrictedStableConfederalDataValue
            witness
            (TestRestrictedDataValue 41)
        reindexedRestricted =
          singletonStep (singletonAction restricted) witness identityStableAtlasTransversal restrictedValue
        forgotten =
          forgetStableConfederalDataToDataTransformation
            testStableConfederalData
        extendedValue =
          forgottenStableConfederalDataValue Category.id restrictedValue
        reindexedExtended =
          mapDataTransformation forgotten Category.id extendedValue
        forgottenIncrement =
          stableConfederalDataForgetfulHom
            stableConfederalDataForgetfulFunctor
            incrementStableConfederalData
        mappedExtended =
          mapDataTransformationHom forgottenIncrement extendedValue
        singletonConfederation = singletonAtlasConfederation valueAtlas
        singletonFederation =
          atlasFederation singletonConfederation $ \_ _ ->
            differentPageOrderTypes valueAtlas valueAtlas 0
        embeddedFederationValue =
          embeddedAtlasFederationValue
            identityAtlasConfederationHom
        restrictedFederationValue =
          restrictedStableConfederalDataValue
            witness embeddedFederationValue
        forgottenFederation =
          forgetAtlasFederationToDataTransformation singletonFederation
        extendedFederationValue =
          forgottenStableConfederalDataValue Category.id restrictedFederationValue
        reindexedFederationValue =
          mapDataTransformation
            forgottenFederation Category.id extendedFederationValue
    withRestrictedStableConfederalDataValue reindexedRestricted $ \_
        (TestRestrictedDataValue value) ->
      assert
        "stable confederal restriction acts through singleton confederations"
        (value == 41)
    let observer = kanObserver (observedStableAction restricted)
          (\_ _ (TestRestrictedDataValue x) -> x) (\_ _ _ _ _ -> ())
        readForgotten p = withForgottenStableConfederalDataValue p restricted observer
        forgetHom = stableConfederalDataForgetfulHom stableConfederalDataForgetfulFunctor
        twice = composeStableConfederalDataHoms incrementStableConfederalData incrementStableConfederalData
    assert "singleton lookup agrees with reading the stable report"
      (readSingleton restricted reindexedRestricted ==
        mapStableDataTransversal testStableDataTransversal identityStableAtlasTransversal
          (readSingleton restricted restrictedValue))
    assert "stable confederal forgetting left-Kan-extends to all Atlas arrows"
      (readForgotten reindexedExtended == 41)
    assert "stable confederal forgetting maps natural transformations"
      (readForgotten mappedExtended == 42)
    assert "forgetting preserves symbolic units and composes both report maps"
      (readForgotten (mapDataTransformationHom (forgetHom identityStableConfederalDataHom) extendedValue) == 41
        && readForgotten (mapDataTransformationHom (forgetHom twice) extendedValue) == 43)
    assert "Atlas federation forgetting composes Yoneda, restriction, and Lan"
      (forgottenTag singletonFederation reindexedFederationValue == ())

onePageChartDatum
  :: Atlas atlasScope scope TestCellData () ()
  -> PageElement scope object
  -> TestCellData object
  -> ChartedCellData (AtlasObject atlasScope scope TestCellData) object
onePageChartDatum owner occurrence datum =
  chartCellData owner occurrence datum
    (atlasCoverageWitness owner occurrence datum occurrence datum ()) ()

onePageChartInverse
  :: Atlas atlasScope scope TestCellData () ()
  -> PageElement scope object
  -> TestCellData object
  -> Maybe (ChartedCellData (AtlasObject atlasScope scope TestCellData) object)
onePageChartInverse owner occurrence = Just . onePageChartDatum owner occurrence

-- A Dominion may decode unused ranks to values already in its image. Canonical
-- covered carriers identify these aliases by the least coverage code.
withAliasingDominionAtlas :: (forall a s. Atlas a s TestCellData () () -> result) -> result
withAliasingDominionAtlas useAtlas =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    let dataAt _ = dominion
          (\(TestCellData value) -> 2 * value)
          (\code -> Just (TestCellData (code `div` 2)))
          (const ())
    in atlas valuePagination
      (atlasDataAction (paginationPageElements valuePagination) dataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw useAtlas

testCharterCanonicalCodes :: IO ()
testCharterCanonicalCodes =
  withAliasingDominionAtlas $ \valueAtlas ->
    withAtlasMapExtent (chartAtlasMap valueAtlas) $ \_ _ chartedDom _ ->
      case [(code, value) | code <- [0 .. 30], Just value <- [unrank chartedDom code],
            chartedCellDataValue value == TestCellData 0] of
        (firstCode, first) : (aliasCode, alias) : _ -> do
          assert "distinct successful codes retain one canonical rank"
            (firstCode /= aliasCode && rank chartedDom first == firstCode
              && rank chartedDom alias == firstCode)
          case unrank chartedDom (rank chartedDom alias) of
            Nothing -> fail "canonical Charter rank failed to decode"
            Just recovered -> assert "canonical decoding preserves datum and stored rank"
              (chartedCellDataValue recovered == TestCellData 0
                && rank chartedDom recovered == firstCode)
        _ -> fail "test setup failed: expected two decoder codes for one datum"

-- On a singleton folio the object action is identity. The insertion can
-- still distinguish the two orders of transversal composition on data.
onePageTransversal
  :: Atlas a s TestCellData () ()
  -> (forall (cell :: Type). DomanialInsertion (TestCellData cell) (TestCellData cell))
  -> AtlasTransversal (AtlasObject a s TestCellData) (AtlasObject a s TestCellData)
onePageTransversal owner component =
  let action = atlasMorphismAction identityAtlasObjectMap owner owner id
        (const component) (\_ _ -> ()) (\_ _ -> ())
      hom = atlasHomFor AtlasObjectEquality AtlasObjectEquality (atlasMorphism action)
      native = atlasTransposal (atlasWitness owner) hom Just id Just (const ())
      ordered = orderedAtlasTransposal native (\_ _ -> ())
  in atlasTransversal owner owner ordered $ \covered ->
       withTransversalImage owner ordered covered $ \cell datum ->
         atlasCoverageWitness owner cell datum cell datum ()

-- The forward map and its left inverse on even values are fixed. An odd
-- input distinguishes the two supplied decoders after materialization.
checkCharterMapPreimages
  :: Atlas a s TestCellData () () -> PageElement s cell -> IO ()
checkCharterMapPreimages owner source = do
  let witness = atlasWitness owner
      charted = chartAtlasMap owner
      sourceDatum = onePageChartDatum owner source . TestCellData
      observe datum = (chartedCellDataValue datum, rank (atlasDataAt (chartAtlas owner) source) datum)
  forM_ [Nothing, Just 9] $ \oddPreimage -> do
    let arrow = onePageTransversal owner (doubleWithOddPreimage oddPreimage)
        mapped = chartMap witness witness arrow (onePageChartInverse owner) (\_ _ -> ())
        functor = charterFunctorHom witness witness arrow (onePageChartInverse owner) (\_ _ -> ())
    forM_ [("chartMap", mapped), ("charterFunctorHom", functor)] $ \(name, result) ->
      withAtlasMorphismImage (mapAtlasTransversalMapData charted result source) $ \packet -> do
        let component = ownedInsertionMapping packet
            targetDatum = onePageChartDatum owner (ownedInsertionTarget packet) . TestCellData
            decode = fmap observe . preimage component . targetDatum
        assert (name ++ " doubles the source and recovers the canonical charted datum")
          (chartedCellDataValue (applyInsertion component (sourceDatum 4)) == TestCellData 8
            && decode 8 == Just (observe (sourceDatum 4)))
        assert (name ++ " preserves the chosen inverse on an off-image datum")
          (decode 3 == fmap (observe . sourceDatum) oddPreimage)

checkCartographyLaws
  :: Atlas a s TestCellData () () -> AtlasMap (AtlasObject a s TestCellData)
  -> PageElement s cell -> IO ()
checkCartographyLaws owner valueMap source = do
  let witness = atlasWitness owner
      input = TransversalPayload.TransversalImage source (TestCellData 0)
      first = onePageTransversal owner (domanialInsertion
        (\(TestCellData n) -> TestCellData (n + 1))
        (\(TestCellData n) -> if n == 0 then Nothing else Just (TestCellData (n - 1)))
        (const ()))
      second = onePageTransversal owner doubleTestCellData
      composed = composeAtlasTransversals second first
      liftArrow = chartHomEquivTo valueMap witness
      lifted = liftArrow composed
      lowered = chartHomEquivFrom owner (onePageChartInverse owner) (\_ _ -> ()) lifted
      mapped = charterFunctorHom witness witness second (onePageChartInverse owner) (\_ _ -> ())
      chartedOwner = chartAtlas owner
      image arrow = MaterializedImage.mapMaterializedTransversalImage owner chartedOwner
        (materializeAtlasHom witness (atlasTransversalHom arrow)) input
      observe arrow = case image arrow of
        result@(TransversalPayload.TransversalImage occurrence datum) ->
          ( TransversalPayload.transversalImageValid chartedOwner result
          , sameOccurrenceObservations occurrence source
          , let TestCellData n = chartedCellDataValue datum in n
          , rank (atlasDataAt chartedOwner occurrence) datum
          )
      expected = observe (atlasTransversalMapTransversal lifted)
      left = composeAtlasTransversals (atlasTransversalMapTransversal (liftArrow second)) first
      right = composeAtlasTransversals (atlasTransversalMapTransversal mapped)
        (atlasTransversalMapTransversal (liftArrow first))
      exercise laws = do
        cartographyLeftInverseLaw laws valueMap witness composed
          AtlasObjectEquality owner AtlasObjectEquality owner
          (onePageChartInverse owner) (\_ _ -> ()) input `seq` pure ()
        cartographyRightInverseLaw laws valueMap witness
          AtlasObjectEquality owner AtlasObjectEquality owner lifted
          (onePageChartInverse owner) (\_ _ -> ()) input `seq` pure ()
        cartographyNaturalityLeftLaw laws valueMap valueMap witness
          AtlasObjectEquality owner AtlasObjectEquality owner AtlasObjectEquality owner
          (atlasTransversalMap first) second input `seq` pure ()
        cartographyNaturalityRightLaw laws valueMap witness witness
          AtlasObjectEquality owner AtlasObjectEquality owner AtlasObjectEquality owner
          first second (onePageChartInverse owner) (\_ _ -> ()) input `seq` pure ()
  mapM_ exercise [cartographyAdjunction, cartographyLemma]
  case MaterializedImage.mapMaterializedTransversalImage owner owner
         (materializeAtlasHom witness (atlasTransversalHom lowered)) input of
    result@(TransversalPayload.TransversalImage occurrence (TestCellData n)) ->
      assert "lowering the lifted composite returns the original action"
        (n == 2 && sameOccurrenceObservations occurrence source
          && TransversalPayload.transversalImageValid owner result)
  let (valid, same, value, _) = expected
      (_, _, reversed, _) = observe (atlasTransversalMapTransversal
        (liftArrow (composeAtlasTransversals first second)))
  assert "the lifted composite adds one before doubling"
    (valid && same && value == 2 && reversed == 1)
  assert "lifting after lowering recovers the charted datum and its rank"
    (observe (atlasTransversalMapTransversal (liftArrow lowered)) == expected)
  assert "Charter is natural on the source and target actions"
    (observe left == expected && observe right == expected)

testCharter :: IO ()
testCharter =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        let witness = atlasWitness valueAtlas
            valueMap =
              atlasMap valueAtlas $ \extent extentDatum ->
                atlasCoverageWitness
                  valueAtlas extent extentDatum extent extentDatum ()
            identityWithInverse backward =
              let native = atlasTransposal witness identityAtlasHom backward id Just (const ())
                  ordered = orderedAtlasTransposal native (\_ _ -> ())
              in atlasTransversal valueAtlas valueAtlas ordered atlasCoveredPageElementWitness
            transversal = identityWithInverse Just
            chartedMap = charterFunctorObject valueAtlas
            mapped = charterFunctorHom witness witness transversal (onePageChartInverse valueAtlas) (\_ _ -> ())
            deferredMap = charterFunctorHom witness witness undefined undefined undefined
            lifted = chartLift valueMap witness transversal
            lowered = chartLower valueAtlas (onePageChartInverse valueAtlas) (\_ _ -> ()) lifted
        in withAtlasMapExtent chartedMap $ \_ extent chartedDom covers ->
          case
            [ candidate
            | index <- [0 .. 100]
            , Just candidate <- [unrank chartedDom index]
            , let TestCellData candidateValue =
                    chartedCellDataValue candidate
            , candidateValue == 7
            ] of
            [] -> fail "Charter lost a covered extent page element"
            charted : _ -> do
              let TestCellData value = chartedCellDataValue charted
              assert "Charter retains covered cell data" (value == 7)
              checkCharterMapPreimages valueAtlas extent
              checkCartographyLaws valueAtlas valueMap extent
              assert "charted map owner inspection leaves the arrow and inverse callbacks unevaluated"
                (isJust (atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal deferredMap))
                  && isJust (atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal deferredMap)))
              let recover = onePageChartInverse valueAtlas extent
                  mapPreimage = CharterMapInsertion.chartMapPreimage
                    valueAtlas extent valueAtlas extent doubleTestCellData
              assert "charted map preimage preserves original decoder failure"
                (isNothing (mapPreimage recover charted))
              case recover (TestCellData 8) of
                Nothing -> fail "missing covered mapping target"
                Just target -> do
                  assert "charted map preimage retains the recovered source datum"
                    (fmap chartedCellDataValue (mapPreimage recover target) == Just (TestCellData 4))
                  assert "charted map preimage preserves source decoder failure"
                    (isNothing (mapPreimage (const Nothing) target))
              let counit = chartCounit valueAtlas (onePageChartInverse valueAtlas) (\_ _ -> ())
                  rawCounit = orderedAtlasTransposalTransposal (atlasTransversalOrderedTransposal counit)
                  sourceElement = atlasTransposalElement (atlasWitness (chartAtlas valueAtlas)) extent
                  targetElement = mapAtlasTransposalObject rawCounit sourceElement
                  outside = atlasTransposalElement witness
                    (RawPageElement.PageElement 0 (finiteOrdinal 100) [finiteOrdinal 100]
                      (RawPageElement.pageElementCell extent))
              case atlasTransposalPreimage rawCounit targetElement of
                Nothing -> fail "the counit object inverse lost a genuine image"
                Just original -> withAtlasTransposalElement original $ \occurrence ->
                  withAtlasTransposalElement sourceElement $ \source ->
                    assert "the counit object inverse recovers the complete occurrence"
                      (sameOccurrenceObservations occurrence source)
              assert "the counit inverse regression uses an invalid target"
                (not (atlasTransposalElementValid witness outside))
              case atlasTransposalPreimage rawCounit outside of
                Nothing -> pure ()
                Just _ -> fail "the counit object inverse accepted an invalid target"
              let rawUnit = orderedAtlasTransposalTransposal (CharterUnit.chartUnitOrdered valueMap valueAtlas)
                  unitSource = atlasTransposalElement witness extent
                  unitTarget = mapAtlasTransposalObject rawUnit unitSource
                  outsideTarget = mapAtlasTransposalObject rawUnit outside
                  checkSourceInverse inverse label target expected =
                    case inverse target of
                      Nothing -> fail (label ++ ": missing raw inverse")
                      Just recovered -> withAtlasTransposalElement recovered $ \actual ->
                        withAtlasTransposalElement expected $ \original ->
                          assert label
                            (sameOccurrenceObservations actual original)
              OwnedPageElement.withOriginPageElement (atlasPageElements valueAtlas) $ \originOwned -> do
                let owning = OwnedTransposal.ownedTransposalElementAt valueAtlas originOwned
                    unitImage = mapOwnedAtlasTransposalObject rawUnit owning
                    mappedArrow = atlasTransversalMapTransposal mapped
                    mappedImage = mapOwnedAtlasTransposalObject mappedArrow unitImage
                    composite = composeAtlasTransposals rawCounit
                      (composeAtlasTransposals mappedArrow rawUnit)
                    compositeImage = mapOwnedAtlasTransposalObject composite owning
                    erasure = fmap OwnedTransposal.ownedTransposalElementRaw
                assert "the owning unit inverse retains the complete original occurrence"
                  (erasure (ownedAtlasTransposalPreimage rawUnit unitImage)
                    == Just (OwnedTransposal.ownedTransposalElementRaw owning))
                assert "the owning charted map inverse retains its actual chart source"
                  (erasure (ownedAtlasTransposalPreimage mappedArrow mappedImage)
                    == Just (OwnedTransposal.ownedTransposalElementRaw unitImage))
                assert "the owning Charter composite recovers the original occurrence"
                  (erasure (ownedAtlasTransposalPreimage composite compositeImage)
                    == Just (OwnedTransposal.ownedTransposalElementRaw owning))
              checkSourceInverse (atlasTransposalPreimage rawUnit)
                "the unit object inverse recovers the complete valid occurrence" unitTarget unitSource
              assert "the unit raw inverse regression uses an invalid target"
                (not (atlasTransposalElementValid (atlasWitness (chartAtlas valueAtlas)) outsideTarget))
              checkSourceInverse (atlasTransposalPreimage rawUnit)
                "the unit raw inverse retains off-domain normalization" outsideTarget outside
              checkSourceInverse (atlasTransversalMapPreimage lifted)
                "the composed lift inverse recovers the complete valid occurrence"
                (mapAtlasTransversalMapObject lifted unitSource) unitSource
              checkSourceInverse (atlasTransversalMapPreimage lifted)
                "the composed lift retains a successful off-domain inverse" outsideTarget outside
              let rejectingArrow = identityWithInverse $ \element ->
                    if atlasTransposalElementValid witness element then Just element else Nothing
                  recoveringArrow = identityWithInverse $ \element ->
                    Just (if atlasTransposalElementValid witness element then element else unitSource)
                  rejectingLift = chartLift valueMap witness rejectingArrow
                  compositeLookup second first =
                    atlasTransversalMapPreimage (chartLift valueMap witness
                      (composeAtlasTransversals second first))
              checkSourceInverse (atlasTransversalMapPreimage rejectingLift)
                "the lift preserves the owning round trip with a rejecting inverse"
                (mapAtlasTransversalMapObject rejectingLift unitSource) unitSource
              assert "the composed lift retains the original failed off-domain lookup"
                (isNothing (atlasTransversalMapPreimage rejectingLift outsideTarget))
              -- The two forward actions agree. Only the order of the chosen
              -- inverse callbacks distinguishes these composites.
              checkSourceInverse (compositeLookup recoveringArrow rejectingArrow)
                "the lift passes the recovered middle occurrence to the first inverse"
                outsideTarget unitSource
              assert "the lift stops when the second inverse rejects the target"
                (isNothing (compositeLookup rejectingArrow recoveringArrow outsideTarget))
              case unrank chartedDom (rank chartedDom charted) of
                Nothing -> fail "charted Dominion rank did not round-trip"
                Just roundTripped ->
                  let TestCellData roundTrippedValue =
                        chartedCellDataValue roundTripped
                  in assert "charted Dominion rank round-trips"
                      (roundTrippedValue == 7)
              withAtlasCoveredPageElement (covers charted) $ \coveredElement datum ->
                let TestCellData coveredValue = chartedCellDataValue datum
                in assert "charted objects are Atlas maps"
                    (pageElementPage coveredElement == 0 && coveredValue == 7)
              let counitCovered = mapAtlasTransversalCoveredPageElement counit (covers charted)
              assert "the assembled counit certifies its complete covered output"
                (coveredPageElementValid valueAtlas counitCovered)
              let identityLower = chartHomEquivFrom valueAtlas (onePageChartInverse valueAtlas)
                    (\_ _ -> ()) identityAtlasTransversalMap
                  identityCovered = mapAtlasTransversalCoveredPageElement identityLower (covers charted)
              assert "lowering identity stores coverage owners and covers the original Atlas"
                (isJust (atlasTransversalCoverageSourceOwner identityLower)
                  && isJust (atlasTransversalCoverageTargetOwner identityLower)
                  && coveredPageElementValid valueAtlas identityCovered)
              withAtlasCoveredPageElement identityCovered $ \target datum ->
                assert "lowering identity preserves the complete counit output"
                  (datum == TestCellData 7
                    && sameOccurrenceObservations target extent
                    && coverageWitnessCovers valueAtlas target datum (atlasCoveredPageElementWitness identityCovered))
              withAtlasCoveredPageElement counitCovered $ \target datum ->
                let TestCellData result = datum
                in assert "the assembled counit retains the projected datum and normalized occurrence"
                    (result == 7
                      && sameOccurrenceObservations target extent
                      && coverageWitnessCovers valueAtlas target datum (atlasCoveredPageElementWitness counitCovered))
              withAtlasMorphismImage
                (mapAtlasTransversalData
                  (atlasWitness (chartAtlas valueAtlas))
                  (chartCounit valueAtlas (onePageChartInverse valueAtlas) (\_ _ -> ()))
                  extent) $ \imagePacket ->
                    let target = ownedInsertionTarget imagePacket
                        component = ownedInsertionMapping imagePacket
                    in
                    let TestCellData counitValue =
                          applyInsertion component charted
                    in assert "the chart counit forgets only coverage"
                        (pageElementPage target == 0 && counitValue == 7)
              withAtlasMorphismImage
                (mapAtlasTransversalMapData chartedMap mapped extent) $
                  \imagePacket ->
                    let component = ownedInsertionMapping imagePacket
                    in
                    let TestCellData mappedValue =
                          chartedCellDataValue
                            (applyInsertion component charted)
                    in assert "the Charter functor maps covered page elements"
                        (mappedValue == 7)
              withAtlasMorphismImage
                (mapAtlasTransversalMapData
                  valueMap lifted extent) $ \imagePacket ->
                    let component = ownedInsertionMapping imagePacket
                    in
                    let TestCellData liftedValue =
                          chartedCellDataValue
                            (applyInsertion component (TestCellData 7))
                    in assert "chartLift realizes the forward hom equivalence"
                        (liftedValue == 7)
              withAtlasMorphismImage
                (mapAtlasTransversalData witness lowered extent) $
                  \imagePacket ->
                    let component = ownedInsertionMapping imagePacket
                    in
                    let TestCellData loweredValue =
                          applyInsertion component (TestCellData 7)
                    in assert "chartLower is inverse to chartLift on data"
                        (loweredValue == 7)
              let originalCovered = atlasCoveredByWitness valueAtlas extent (TestCellData 7)
                    (atlasMapCoversDatum valueMap extent (TestCellData 7))
                  unit = CharterUnitTransversal.chartUnit valueMap
                  unitCovered = mapAtlasTransversalCoveredPageElement unit originalCovered
                  liftedArrow = atlasTransversalMapTransversal lifted
                  liftedCovered = mapAtlasTransversalCoveredPageElement liftedArrow originalCovered
                  loweredCovered = mapAtlasTransversalCoveredPageElement lowered originalCovered
              assert "the assembled unit retains its coverage owners and accepts its complete output"
                (isJust (atlasTransversalCoverageSourceOwner unit)
                  && isJust (atlasTransversalCoverageTargetOwner unit)
                  && coveredPageElementValid (chartAtlas valueAtlas) unitCovered)
              withAtlasCoveredPageElement unitCovered $ \target datum ->
                let normalized = normalizeAtlasElement valueAtlas extent
                in assert "the assembled unit covers the actual normalized occurrence and cached datum"
                    (chartedCellDataValue datum == TestCellData 7
                      && sameOccurrenceObservations target normalized
                      && coverageWitnessCovers (chartAtlas valueAtlas) target datum
                           (atlasCoveredPageElementWitness unitCovered))
              assert "the composed lift retains coverage owners and certifies its actual output"
                (isJust (atlasTransversalCoverageSourceOwner liftedArrow)
                  && isJust (atlasTransversalCoverageTargetOwner liftedArrow)
                  && coveredPageElementValid (chartAtlas valueAtlas) liftedCovered)
              withAtlasCoveredPageElement liftedCovered $ \target datum ->
                let normalized = normalizeAtlasElement valueAtlas extent
                in assert "the composed lift covers its complete normalized occurrence and datum"
                    (chartedCellDataValue datum == TestCellData 7
                      && sameOccurrenceObservations target normalized
                      && coverageWitnessCovers (chartAtlas valueAtlas) target datum
                           (atlasCoveredPageElementWitness liftedCovered))
              assert "lowering a composed lifted arrow retains stored coverage owners"
                (isJust (atlasTransversalCoverageSourceOwner lowered)
                  && isJust (atlasTransversalCoverageTargetOwner lowered)
                  && coveredPageElementValid valueAtlas loweredCovered)
              withAtlasCoveredPageElement loweredCovered $ \target datum ->
                assert "lowering a lifted arrow preserves covered data and its witness"
                  (datum == TestCellData 7
                    && sameOccurrenceObservations target extent
                    && coverageWitnessCovers valueAtlas target datum (atlasCoveredPageElementWitness loweredCovered))
-- The intermediate even cell contains 2, but its final region contains only
-- multiples of 4. The other branch contains odd numbers. This inverse obeys
-- its left-inverse law while returning an arbitrary value outside its image.
coverageTestMapData
  :: PageElementArrow scope source target
  -> DomanialInsertion (TestCellData source) (TestCellData target)
coverageTestMapData = coverageTestMapDataWithFinalMultiplier 2

coverageTestMapDataWithFinalMultiplier
  :: Natural
  -> PageElementArrow scope source target
  -> DomanialInsertion (TestCellData source) (TestCellData target)
coverageTestMapDataWithFinalMultiplier finalMultiplier pageArrow =
  let source = arrowSource pageArrow
      target = arrowTarget pageArrow
      evenBranch = pageElementPosition source == finiteOrdinal 0
      (multiplier, offset)
        | pageElementPage target == 0 && pageElementPage source > 0 =
            if evenBranch
              then (if pageElementPage source == 2 then 2 * finalMultiplier else 2, 0)
              else (2, 1)
        | pageElementPage target == 1 && pageElementPage source == 2
            && evenBranch = (finalMultiplier, 0)
        | otherwise = (1, 0)
  in domanialInsertion
      (\(TestCellData value) -> TestCellData (multiplier * value + offset))
      (\(TestCellData value) -> Just (TestCellData
        (if value >= offset && (value - offset) `mod` multiplier == 0
          then (value - offset) `div` multiplier
          else 1)))
      (const ())

withPartialCoverageAtlas
  :: (forall atlasScope scope. Atlas atlasScope scope TestCellData () Bool -> IO ())
  -> IO ()
withPartialCoverageAtlas useAtlas =
  let pages = appendPage
        (appendPage (singletonFolio unitChain) boolChain (Consolidation.op collapseBool))
        boolChain
        (Consolidation.op (consolidation id id (\_ _ right -> right) (const ())))
      dataAt _ = dominion
        (\(TestCellData value) -> value)
        (Just . TestCellData)
        (const ())
  in pagination pages $ \valuePagination ->
    atlas valuePagination (atlasDataAction (paginationPageElements valuePagination) dataAt coverageTestMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw
      testAtlasDisjointLaw useAtlas

wideCoverageWitness
  :: Atlas atlasScope scope TestCellData () Bool
  -> PageElement scope object
  -> TestCellData object
  -> AtlasCoverageWitness (AtlasObject atlasScope scope TestCellData)
wideCoverageWitness valueAtlas occurrence datum@(TestCellData value) =
  let (position, regionValue)
        | pageElementPage occurrence == 0 =
            if even value then (0, value `div` 2) else (1, (value - 1) `div` 2)
        | otherwise = (if pageElementPosition occurrence == finiteOrdinal 0 then 0 else 1, value)
  in case pageElementIndex (atlasPageElements valueAtlas) 2 (finiteOrdinal position) of
    Nothing -> error "missing final region in wide coverage fixture"
    Just index -> withPageElement (pageElement index) $ \region ->
      atlasCoverageWitness valueAtlas occurrence datum region (TestCellData regionValue) ()

coverageWideningComponent
  :: PageElement scope object
  -> DomanialInsertion (TestCellData object) (TestCellData object)
coverageWideningComponent occurrence
  | pageElementPage occurrence == 2 && pageElementPosition occurrence == finiteOrdinal 0 =
      doubleTestCellData
  | otherwise = identityInsertion

testCharterMapUncoveredInverse :: IO ()
testCharterMapUncoveredInverse =
  withPartialCoverageAtlas $ \sourceAtlas ->
    atlas (atlasPagination sourceAtlas)
      (atlasDataAction (atlasPageElements sourceAtlas) testAtlasDataAt (coverageTestMapDataWithFinalMultiplier 1))
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \targetAtlas ->
        let sourceWitness = atlasWitness sourceAtlas
            targetWitness = atlasWitness targetAtlas
            rawHom = atlasHomFor AtlasObjectEquality AtlasObjectEquality (atlasMorphism (atlasMorphismAction identityAtlasObjectMap
              sourceAtlas targetAtlas id coverageWideningComponent (\_ _ -> ()) (\_ _ -> ())))
            -- Exercise complete-action materialization through both identity
            -- and composite syntax, including its inverse composition.
            hom = composeAtlasHoms identityAtlasHom (composeAtlasHoms rawHom identityAtlasHom)
            transposal = atlasTransposal sourceWitness hom
              (\element -> withAtlasTransposalElement element $ \occurrence ->
                Just (atlasTransposalElement sourceWitness occurrence))
              (TransposalReindex.relabelOwnedTransposalElement sourceAtlas targetAtlas)
              (Just . TransposalReindex.relabelOwnedTransposalElement targetAtlas sourceAtlas) (const ())
            ordered = orderedAtlasTransposal transposal (\_ _ -> ())
            transversal = atlasTransversal sourceAtlas targetAtlas ordered $ \covered ->
              withTransversalImage sourceAtlas ordered covered (wideCoverageWitness targetAtlas)
            sourceChart = chartAtlasMap sourceAtlas
            mapped = chartMap sourceWitness targetWitness transversal
              (partialChartInverse sourceAtlas) (\_ _ -> ())
        in case pageElementIndex (atlasPageElements sourceAtlas) 0 (finiteOrdinal 0) of
          Nothing -> fail "missing source origin"
          Just index -> withPageElement (pageElement index) $ \origin ->
            withAtlasMorphismImage (mapAtlasTransversalMapData sourceChart mapped origin) $ \imagePacket -> do
              let sourceObject = atlasTransposalElement (atlasWitness (chartAtlas sourceAtlas)) origin
                  mappedObject = mapAtlasTransversalMapObject mapped sourceObject
                  outsideOccurrence = RawPageElement.PageElement 0 (finiteOrdinal 100)
                    [finiteOrdinal 100] (RawPageElement.pageElementCell origin)
                  outsideTarget = atlasTransposalElement (atlasWitness (chartAtlas targetAtlas)) outsideOccurrence
                  outsideSource = atlasTransposalElement (atlasWitness (chartAtlas sourceAtlas)) outsideOccurrence
                  checkObjectInverse label object expected =
                    case atlasTransversalMapPreimage mapped object of
                      Nothing -> fail (label ++ ": missing original inverse result")
                      Just recovered -> withAtlasTransposalElement recovered $ \actual ->
                        withAtlasTransposalElement expected $ \original ->
                          assert label
                            (sameOccurrenceObservations actual original)
              checkObjectInverse "the assembled charted object inverse recovers its complete source"
                mappedObject sourceObject
              assert "the charted raw inverse regression uses an off-domain target"
                (not (atlasTransposalElementValid (atlasWitness (chartAtlas targetAtlas)) outsideTarget))
              checkObjectInverse "the assembled charted inverse retains successful off-domain lookups"
                outsideTarget outsideSource
              case (pageElementIndex (atlasPageElements sourceAtlas) 2 (finiteOrdinal 0),
                    pageElementIndex (atlasPageElements sourceAtlas) 5 (finiteOrdinal 1)) of
                (Just leftIndex, Just rightIndex) ->
                  withPageElement (pageElement leftIndex) $ \left ->
                  withPageElement (pageElement rightIndex) $ \right -> do
                    let leftElement = atlasTransposalElement (atlasWitness (chartAtlas sourceAtlas)) left
                        rightElement = atlasTransposalElement (atlasWitness (chartAtlas sourceAtlas)) right
                        mappedLeft = mapAtlasTransversalMapObject mapped leftElement
                        mappedRight = mapAtlasTransversalMapObject mapped rightElement
                    assert "the charted map order regression contains a strictly ordered pair"
                      (atlasTransposalElementLT leftElement rightElement)
                    atlasTransversalMapPreservesOrder mapped leftElement rightElement `seq`
                      assert "the assembled charted map preserves order after padding normalization"
                        (atlasTransposalElementLT mappedLeft mappedRight)
                    case OwnedPageElement.withIndexedPageElement (atlasPageElements sourceAtlas) 5 (finiteOrdinal 1)
                      (\_ owning -> atlasTransversalMapLeftInverse mapped
                        (OwnedTransposal.ownedTransposalElementAt (chartAtlas sourceAtlas) owning)) of
                      Nothing -> fail "missing ordered source occurrences for the charted map"
                      Just law -> law `seq`
                        checkObjectInverse "the charted object inverse recovers the normalized padded source"
                          mappedRight rightElement
                _ -> fail "missing ordered source occurrences for the charted map"
              let target = ownedInsertionTarget imagePacket
                  component = ownedInsertionMapping imagePacket
              let targetDatum = chartCellData targetAtlas target (TestCellData 2)
                    (wideCoverageWitness targetAtlas target (TestCellData 2)) ()
              assert "a covered target does not justify an uncovered source preimage"
                (isNothing (preimage component targetDatum))
              case partialChartInverse sourceAtlas origin (TestCellData 7) of
                Nothing -> fail "missing covered source datum"
                Just sourceDatum ->
                  assert "the complete charted component recovers its source"
                    (fmap chartedCellDataValue (preimage component (applyInsertion component sourceDatum))
                      == Just (TestCellData 7))
              case pageElementIndex (atlasPageElements sourceAtlas) 5 (finiteOrdinal 0) of
                Nothing -> fail "missing padded final cell"
                Just paddedCellIndex -> withPageElement (pageElement paddedCellIndex) $ \padded ->
                  case partialChartInverse sourceAtlas padded (TestCellData 1) of
                    Nothing -> fail "missing covered padded datum"
                    Just paddedDatum -> do
                      let restricted = atlasTransversalMapAtlasMapHom mapped
                          pages = atlasMapHomPagination sourceChart restricted
                          toOrigin = pageElementArrow padded origin
                          projections =
                            [ ("transversal map", mapAtlasTransversalMapData sourceChart mapped padded)
                            , ("Atlas-map Hom", mapAtlasMapHomData sourceChart restricted padded)
                            , ("Atlas Hom", mapAtlasHomData (atlasMapAtlas sourceChart)
                                (atlasTransversalMapHom mapped) padded)
                            ]
                      withPageElement (mapAtlasMapHomElement sourceChart restricted padded) $ \projected -> do
                        withPageElement (mapPaginationElement pages padded) $ \cell ->
                          assert "the included pagination retains the padded cell image"
                            (sameOccurrenceObservations cell projected)
                        withPageElement (mapAtlasMorphismElement (materializeAtlasMapHom sourceChart restricted) padded) $ \cell ->
                          assert "Atlas-map materialization retains the complete occurrence"
                            (sameOccurrenceObservations cell projected)
                        forM_ [ ("Atlas-map Hom", mapAtlasMapHomArrow sourceChart restricted toOrigin)
                              , ("pagination", mapPaginationArrow pages toOrigin)
                              ] $ \(route, edge) -> withPageElementArrow edge $ \result ->
                          assert (route ++ " retains both endpoints from the padded cell to the origin")
                            (sameOccurrenceObservations (arrowSource result) projected
                              && sameOccurrenceObservations (arrowTarget result) target)
                        forM_ projections $ \(route, image) -> withAtlasMorphismImage image $ \paddedImage -> do
                          let paddedTarget = ownedInsertionTarget paddedImage
                              paddedComponent = ownedInsertionMapping paddedImage
                              oddTarget = chartCellData targetAtlas paddedTarget (TestCellData 3)
                                (wideCoverageWitness targetAtlas paddedTarget (TestCellData 3)) ()
                          assert (route ++ " normalizes padding and doubles the accepted datum")
                            (sameOccurrenceObservations paddedTarget projected
                              && pageElementPage paddedTarget == 2
                              && chartedCellDataValue (applyInsertion paddedComponent paddedDatum) == TestCellData 2)
                          assert (route ++ " recovers padded data and rejects an off-image odd datum")
                            (fmap chartedCellDataValue
                              (preimage paddedComponent (applyInsertion paddedComponent paddedDatum)) == Just (TestCellData 1)
                              && isNothing (preimage paddedComponent oddTarget))

testCharterPartialInverse :: IO ()
testCharterPartialInverse =
  withPartialCoverageAtlas $ \valueAtlas ->
        let charted = chartAtlas valueAtlas
        in case pageElementIndex (atlasPageElements valueAtlas) 1 (finiteOrdinal 0) of
          Nothing -> fail "missing intermediate even cell"
          Just sourceIndex -> withPageElement (pageElement sourceIndex) $ \source -> do
            let decoded =
                  [ value
                  | candidate <- [0 .. 50]
                  , Just datum <- [unrank (atlasDataAt charted source) candidate]
                  , let TestCellData value = chartedCellDataValue datum
                  ]
            assert "covered intermediate values are enumerated" (0 `elem` decoded && 2 `elem` decoded)
            assert "an arbitrary inverse result does not fabricate coverage"
              (all even decoded && 1 `notElem` decoded)
            case pageElementIndex (atlasPageElements valueAtlas) 0 (finiteOrdinal 0) of
              Nothing -> fail "missing origin cell"
              Just originIndex -> withPageElement (pageElement originIndex) $ \origin ->
                case partialChartInverse valueAtlas origin (TestCellData 1) of
                  Nothing -> fail "missing covered odd origin datum"
                  Just target -> do
                    let component = mapAtlasData charted (pageElementArrow source origin)
                    assert "charted insertion rejects a false preimage of covered target data"
                      (isNothing (preimage component target))
                    mapM_ (\datum ->
                      assert "charted insertion recovers covered source data"
                        (fmap chartedCellDataValue (preimage component (applyInsertion component datum))
                          == Just (chartedCellDataValue datum)))
                      [datum | candidate <- [0 .. 50],
                        Just datum <- [unrank (atlasDataAt charted source) candidate]]

-- A total inverse for the test atlas's covered sub-dominion, with explicit
-- final-region evidence for every accepted value.
partialChartInverse
  :: Atlas atlasScope scope TestCellData () Bool
  -> PageElement scope object
  -> TestCellData object
  -> Maybe (ChartedCellData (AtlasObject atlasScope scope TestCellData) object)
partialChartInverse valueAtlas occurrence datum@(TestCellData value) = do
  (position, regionValue) <- selectedRegion
  regionIndex <- pageElementIndex (atlasPageElements valueAtlas) 2 (finiteOrdinal position)
  withPageElement (pageElement regionIndex) $ \region ->
    Just (chartCellData valueAtlas occurrence datum
      (atlasCoverageWitness valueAtlas occurrence datum region (TestCellData regionValue) ()) ())
  where
    evenBranch = pageElementPosition occurrence == finiteOrdinal 0
    selectedRegion
      | pageElementPage occurrence == 0 =
          if value `mod` 4 == 0 then Just (0, value `div` 4)
          else if odd value then Just (1, (value - 1) `div` 2)
          else Nothing
      | pageElementPage occurrence == 1 && evenBranch =
          if even value then Just (0, value `div` 2) else Nothing
      | otherwise = Just (if evenBranch then 0 else 1, value)

testCharterCounitOrder :: IO ()
testCharterCounitOrder =
  withPartialCoverageAtlas $ \valueAtlas ->
    let charted = chartAtlas valueAtlas
        witness = atlasWitness charted
        ordered = atlasTransversalOrderedTransposal
          (chartCounit valueAtlas (partialChartInverse valueAtlas) (\_ _ -> ()))
    in case (pageElementIndex (atlasPageElements charted) 2 (finiteOrdinal 0),
             pageElementIndex (atlasPageElements charted) 2 (finiteOrdinal 1)) of
      (Just leftIndex, Just rightIndex) ->
        withPageElement (pageElement leftIndex) $ \left ->
        withPageElement (pageElement rightIndex) $ \right -> do
          let leftElement = atlasTransposalElement witness left
              rightElement = atlasTransposalElement witness right
          assert "the counit order regression contains a strictly ordered pair"
            (atlasTransposalElementLT leftElement rightElement)
          mapM_ (\(first, second) -> do
            orderedAtlasTransposalPreservesOrder ordered first second `seq` pure ()
            assert "the counit retains strict, reversed, and equal comparisons"
              (atlasTransposalElementLT first second == atlasTransposalElementLT
                (mapOrderedAtlasTransposalObject ordered first)
                (mapOrderedAtlasTransposalObject ordered second)))
            [(leftElement, rightElement), (rightElement, leftElement), (leftElement, leftElement)]
      _ -> fail "missing the two final regions for the counit order regression"

testCharterCounitUncoveredInverse :: IO ()
testCharterCounitUncoveredInverse =
  withPartialCoverageAtlas $ \valueAtlas ->
    withPageElement (atlasOriginCell valueAtlas) $ \origin ->
      withAtlasMorphismImage
        (mapAtlasTransversalData (atlasWitness (chartAtlas valueAtlas))
          (chartCounit valueAtlas (partialChartInverse valueAtlas) (\_ _ -> ())) origin) $ \imagePacket ->
        let target = ownedInsertionTarget imagePacket
            component = ownedInsertionMapping imagePacket
        in
        case unrank (atlasDataAt valueAtlas target) 2 of
          Nothing -> fail "missing uncovered origin datum"
          Just uncovered -> do
            let coveredValues =
                  [ datum
                  | candidate <- [0 .. 100]
                  , Just datum <- [unrank (atlasDataAt (chartAtlas valueAtlas) origin) candidate]
                  ]
            assert "the counit regression contains covered data" (not (null coveredValues))
            mapM_ (\datum -> assert "the chart counit inverse recovers covered images"
              (fmap chartedCellDataValue (preimage component (applyInsertion component datum))
                == Just (chartedCellDataValue datum))) coveredValues
            rejected <- timeout 200000 (Exception.evaluate (isNothing (preimage component uncovered)))
            assert "the chart counit inverse terminates outside the covered image"
              (rejected == Just True)

-- PageElementCell equality ignores the payload. Observe the chain and its
-- selected position independently of the cached occurrence coordinates.
cellObservation :: PageElement scope object -> (Ordinal, Ordinal)
cellObservation occurrence = withPageElementValue occurrence $ \pageChain value ->
  (chainOrderType pageChain, chainPosition pageChain value)

-- The transposal Eq instance compares only the page and position.
sameOccurrenceObservations :: PageElement s a -> PageElement t b -> Bool
sameOccurrenceObservations actual expected =
  pageElementPage actual == pageElementPage expected
    && pageElementPosition actual == pageElementPosition expected
    && RawPageElement.pageElementTrace actual == RawPageElement.pageElementTrace expected
    && cellObservation actual == cellObservation expected

sameTransposalOccurrence
  :: TransposalElement.TransposalElementData a s d
  -> TransposalElement.TransposalElementData a s d -> Bool
sameTransposalOccurrence actual expected =
  case (TransposalElement.transposalElementSource actual, TransposalElement.transposalElementSource expected) of
    (RawPageElement.SomePageElement x, RawPageElement.SomePageElement y) -> sameOccurrenceObservations x y

testDomanialInclusionUncoveredInverse :: IO ()
testDomanialInclusionUncoveredInverse =
  withPartialCoverageAtlas $ \targetAtlas ->
    let targetCoalition = coalition targetAtlas
        coveredZero =
          [ element
          | candidate <- [0 .. 50]
          , Just element <- [unrank targetCoalition candidate]
          , coalitionElementRank element == 0
          ]
    in withDominionAtlas unitDominion $ \sourceOwner ->
       let sourceAtlas = dominionAtlas sourceOwner
       in case coveredZero of
      [] -> fail "missing covered origin zero"
      zero : _ -> do
        let insertion = domanialInsertion (const zero)
              (\element -> if coalitionElementRank element == 0 then Just () else Nothing)
              (const ())
            arrow = coaToDomInc sourceOwner (atlasWitness targetAtlas) insertion
              (\_ (TestCellData value) -> if value == 0 then Just () else Nothing)
              (\_ _ -> ())
            permissiveArrow = coaToDomInc sourceOwner (atlasWitness targetAtlas) insertion
              (\_ _ -> Just ()) (\_ _ -> ())
            native = orderedAtlasTransposalTransposal
              (atlasTransversalOrderedTransposal (stableAtlasTransversalTransversal arrow))
            observedImage = dominionTransversalImage sourceOwner (atlasWitness targetAtlas) arrow ()
        assert "the public inclusion image law executes on a multi-page target"
          (coaToDomIncImage sourceOwner (atlasWitness targetAtlas) insertion
            (\_ (TestCellData value) -> if value == 0 then Just () else Nothing)
            (\_ _ -> ()) () == ())
        assert "the indexed inclusion observer retains the complete original target coalition"
          (observedImage == zero)
        withCoalitionElement observedImage $ \_ (TestCellData value) ->
          assert "the indexed inclusion observer retains the original target datum" (value == 0)
        OwnedPageElement.withOriginPageElement (atlasPageElements sourceAtlas) $ \origin -> do
          let source = OwnedTransposal.ownedTransposalElementAt sourceAtlas origin
              image = mapOwnedAtlasTransposalObject native source
          case ownedAtlasTransposalPreimage native image of
            Nothing -> fail "the inclusion lost its owning origin"
            Just recovered -> OwnedTransposal.withOwnedTransposalElement recovered $ \owner occurrence ->
              let actual = OwnedPageElement.ownedPageElement occurrence
                  expected = OwnedPageElement.ownedPageElement origin
              in assert "the inclusion recovers the source Atlas and its complete origin"
                   (atlasCardinality owner == 1 && atlasCardinality targetAtlas > 1
                     && sameOccurrenceObservations actual expected)
        case OwnedPageElement.withIndexedPageElement (atlasPageElements targetAtlas) 1 (finiteOrdinal 0)
            (\_ occurrence -> ownedAtlasTransposalPreimage native (OwnedTransposal.ownedTransposalElementAt targetAtlas occurrence)) of
          Nothing -> fail "missing second-page occurrence in the target Atlas"
          Just recovered -> assert "the inclusion rejects an owning target on a different page" (isNothing recovered)
        forM_ [0, 7] $ \page -> withFirstCellAt sourceAtlas page $ \occurrence -> do
          assert "the public component law executes for the rejecting decoder"
            (coaToDomIncComponentInverse sourceOwner (atlasWitness targetAtlas) insertion
              (\_ (TestCellData value) -> if value == 0 then Just () else Nothing)
              (\_ _ -> ()) (RawPageElement.SomePageElement occurrence) == ())
          assert "the public component law executes for the successful off-image decoder"
            (coaToDomIncComponentInverse sourceOwner (atlasWitness targetAtlas) insertion
              (\_ _ -> Just ()) (\_ _ -> ()) (RawPageElement.SomePageElement occurrence) == ())
          withAtlasMorphismImage
            (mapStableAtlasTransversalData (atlasWitness sourceAtlas) arrow occurrence) $
              \imagePacket ->
                let targetOrigin = ownedInsertionTarget imagePacket
                    component = ownedInsertionMapping imagePacket
                in
                case unrank (atlasDataAt targetAtlas targetOrigin) 2 of
                  Nothing -> fail "missing uncovered origin datum"
                  Just uncovered -> do
                    case unrank (atlasDataAt sourceAtlas occurrence) 0 of
                      Nothing -> fail "missing source unit datum"
                      Just sourceDatum ->
                        assert "the adjunction component recovers its covered image"
                          (fmap dominionCellDataValue
                            (preimage component (applyInsertion component sourceDatum)) == Just ())
                    rejected <- timeout 200000 (Exception.evaluate (isNothing (preimage component uncovered)))
                    assert "the adjunction inverse terminates outside the covered image"
                      (rejected == Just True)
          mapM_ (\(candidate, expected) ->
            withDomanialComponentInverse
              (dominionComponentInverse sourceOwner (atlasWitness targetAtlas) candidate
                (RawPageElement.SomePageElement occurrence)) $ \source target accepts backward _ -> do
                assert "the component observer retains the source even on padding"
                  (pageElementPage source == page && sameOccurrenceObservations source occurrence)
                withPageElement (atlasOriginCell targetAtlas) $ \origin ->
                  assert "the component observer selects the target's actual origin"
                    (sameOccurrenceObservations target origin)
                case unrank (atlasDataAt targetAtlas target) 2 of
                  Nothing -> fail "missing component observer's uncovered origin datum"
                  Just uncovered -> do
                    assert "the uncovered datum belongs to the actual component target" (accepts uncovered)
                    retained <- timeout 200000 (Exception.evaluate
                      (fmap dominionCellDataValue (backward uncovered) == expected))
                    assert "the component observer retains the supplied off-image lookup"
                      (retained == Just True))
            [(arrow, Nothing), (permissiveArrow, Just ())]

-- Each elimination hides fresh origin/final carrier types, even though both
-- callbacks recover the same actual owner. Composition must use that owner.
testTransposalActionWitnessComposition :: IO ()
testTransposalActionWitnessComposition =
  emptyAtlas $ \owner ->
    let witness = atlasWitnessData owner
    in withPageElement (atlasOriginCell owner) $ \origin ->
      withAtlasWitnessData witness $ \_ firstOwner ->
        withAtlasWitnessData witness $ \_ secondOwner -> do
          let first = TransposalAction.identityTransposalAction firstOwner
              second = TransposalAction.identityTransposalAction secondOwner
              composed = TransposalAction.composeTransposalActions second first
              valid = atlasTransposalElement witness origin
              outside = atlasTransposalElement witness
                (RawPageElement.PageElement 0 (finiteOrdinal 100) [finiteOrdinal 100]
                  (RawPageElement.pageElementCell origin))
          OwnedPageElement.withOriginPageElement (atlasPageElements firstOwner) $ \originOwned -> do
            let owning = OwnedTransposal.ownedTransposalElementAt firstOwner originOwned
                image = TransposalAction.mapOwnedTransposalAction composed owning
                recovered = TransposalAction.ownedTransposalActionPreimage composed image
            assert "owning composition retains the complete source across witness eliminations"
              (maybe False (sameTransposalOccurrence (OwnedTransposal.ownedTransposalElementRaw owning)
                . OwnedTransposal.ownedTransposalElementRaw) recovered)
          assert "the origin belongs to the witnessed owner" (atlasTransposalElementValid witness valid)
          assert "the raw regression input is outside the witnessed domain"
            (not (atlasTransposalElementValid witness outside))
          mapM_ (\element -> do
            let image = TransposalAction.mapTransposalAction composed element
            assert "composition retains the complete raw occurrence"
              (sameTransposalOccurrence image element)
            assert "composition retains successful inverse results outside the domain"
              (maybe False (sameTransposalOccurrence element)
                (TransposalAction.transposalActionPreimage composed element)))
            [valid, outside]

-- The recovered target must retain the real domain, even though a symbolic
-- identity's raw path predicate accepts values outside that domain.
testTransposalTargetWitness :: IO ()
testTransposalTargetWitness =
  emptyAtlas $ \owner ->
    withPageElement (atlasOriginCell owner) $ \origin -> do
      let witness = atlasWitness owner
          source = atlasTransposalElement witness origin
          outside = atlasTransposalElement witness
            (RawPageElement.PageElement 0 (finiteOrdinal 100) [finiteOrdinal 100]
              (RawPageElement.pageElementCell origin))
          otherCell = atlasTransposalElement witness
            (RawPageElement.PageElement 0 (finiteOrdinal 0) [finiteOrdinal 0]
              (RawPageElement.PageElementCell boolChain False))
          primitive = atlasTransposal witness identityAtlasHom Just id Just (const ())
          identity = identityAtlasTransposal `asTypeOf` primitive
          identityTree = composeAtlasTransposals identity (composeAtlasTransposals identity identity)
          nested = composeAtlasTransposals
            (composeAtlasTransposals identity primitive)
            (composeAtlasTransposals primitive identityTree)
      assert "equal coordinates and a valid trace can hide a different chain"
        (source == otherCell && atlasTransposalElementValid witness otherCell
          && not (sameTransposalOccurrence source otherCell))
      mapM_ (\arrow -> do
        let target = atlasTransposalTargetWitness witness arrow
            image = mapAtlasTransposalObject arrow source
        atlasTransposalOwnedPath witness arrow source `seq` pure ()
        assert "compatible owners propagate source membership through the complete path"
          (atlasTransposalPathValid arrow source)
        atlasTransposalMapValid witness arrow source `seq` pure ()
        assert "the recovered target owns the mapped source" (atlasTransposalElementValid target image)
        assert "the recovered target does not acquire out-of-domain values"
          (not (atlasTransposalElementValid target outside))
        assert "nested syntax retains the source inverse"
          (maybe False (sameTransposalOccurrence source) (atlasTransposalPreimage arrow image))
        forM_ [outside, otherCell] $ \raw -> do
          assert "the indexed Hom retains the raw trace and cell observations"
            (sameTransposalOccurrence raw
              (IndexedObject.mapAtlasObjectHom witness (atlasTransposalHom arrow) raw))
          assert "the indexed inverse preserves the supplied raw result"
            (maybe False (sameTransposalOccurrence raw)
              (IndexedInverse.atlasObjectPreimage owner arrow owner raw))
        OwnedPageElement.withOriginPageElement (atlasPageElements owner) $ \owned -> do
          let x = OwnedTransposal.ownedTransposalElementAt owner owned
              y = IndexedObject.mapOwnedAtlasObjectTransposal owner arrow owner x
              recovered = IndexedInverse.atlasObjectOwnedPreimage owner arrow owner y
          assert "the indexed owning map and inverse retain the original occurrence"
            (sameTransposalOccurrence (OwnedTransposal.ownedTransposalElementRaw y) image
              && maybe False (sameTransposalOccurrence source . OwnedTransposal.ownedTransposalElementRaw) recovered))
        [identity, identityTree, primitive, nested]
      assert "identity-only path acceptance is not owning membership"
        (atlasTransposalPathValid identityTree outside)
      assert "identity witness transport leaves the raw callbacks unchanged"
        (sameTransposalOccurrence (mapAtlasTransposalObject identityTree outside) outside
          && maybe False (sameTransposalOccurrence outside) (atlasTransposalPreimage identityTree outside))

testOrderedAtlasTransposal :: IO ()
testOrderedAtlasTransposal =
  pagination threePageFolio $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        let elements = atlasPageElements valueAtlas
            at position =
              pageElement
                <$> pageElementIndex elements 1 (finiteOrdinal position)
        in case (at 0, at 1) of
          (Just someLeft, Just someRight) ->
            withPageElement someLeft $ \left ->
              withPageElement someRight $ \right -> do
                let witness = atlasWitness valueAtlas
                    transposal =
                      atlasTransposal
                        witness
                        identityAtlasHom
                        Just
                        id Just (const ())
                    ordered =
                      orderedAtlasTransposal transposal (\_ _ -> ())
                    composed = ordered Category.. ordered
                    leftElement = atlasTransposalElement witness left
                    rightElement = atlasTransposalElement witness right
                    wrappedIdentity =
                      orderedAtlasTransposal identityAtlasTransposal (\_ _ -> ())
                    wrappedComposite =
                      orderedAtlasTransposal (transposal Category.. transposal) (\_ _ -> ())
                    examples =
                      [ ("left identity", Category.id, composed)
                      , ("right identity", composed, Category.id)
                      , ("both identities", Category.id, Category.id)
                      , ("reassociation", ordered, composed)
                      , ("wrapped identity", wrappedIdentity, composed)
                      , ("wrapped native composition", wrappedComposite, composed)
                      , ("identity-only native tree", wrappedIdentity, wrappedIdentity)
                      ]
                assert "ordered transposal test source is strictly ordered"
                  (atlasTransposalElementLT leftElement rightElement)
                mapM_ (\(label, second, first) -> do
                  let candidate = second Category.. first
                      mappedLeft = mapOrderedAtlasTransposalObject candidate leftElement
                      mappedRight = mapOrderedAtlasTransposalObject candidate rightElement
                  composeOrderedAtlasTransposalsRetains second first leftElement mappedLeft `seq` pure ()
                  composeOrderedAtlasTransposalsRetains second first rightElement mappedRight `seq` pure ()
                  orderedAtlasTransposalPreservesOrder
                    candidate leftElement rightElement `seq` pure ()
                  orderedAtlasTransposalOwnedOrder witness
                    candidate leftElement rightElement `seq` pure ()
                  IndexedOrder.atlasObjectTransposalPreservesOrder valueAtlas
                    candidate leftElement rightElement `seq` pure ()
                  let indexedMap = IndexedObject.mapAtlasObjectTransposal valueAtlas
                        (orderedAtlasTransposalTransposal candidate)
                  assert ("the explicit object indices retain both ordered images: " ++ label)
                    (sameTransposalOccurrence (indexedMap leftElement) mappedLeft
                      && sameTransposalOccurrence (indexedMap rightElement) mappedRight)
                  assert ("ordered transposal preserves strict order: " ++ label)
                    (atlasTransposalElementLT mappedLeft mappedRight)
                  assert ("ordered transposal retains injectivity: " ++ label)
                    (orderedAtlasTransposalPreimage candidate mappedLeft == Just leftElement)
                  assert ("ordered transposal retains identity forward map: " ++ label)
                    (mappedLeft == leftElement && mappedRight == rightElement)
                  ) examples
          _ -> fail "test setup failed: expected two ordered Atlas elements"

testAtlasTransversal :: IO ()
testAtlasTransversal =
  pagination threePageFolio $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        let elements = atlasPageElements valueAtlas
        in case
          pageElement <$> pageElementIndex elements 2 (finiteOrdinal 5) of
            Nothing ->
              fail "test setup failed: expected a final-region element"
            Just someRegion ->
              withPageElement someRegion $ \region -> do
                let witness = atlasWitness valueAtlas
                    transposal =
                      atlasTransposal
                        witness
                        identityAtlasHom
                        (\element -> if atlasTransposalElementValid witness element then Just element else Nothing)
                        id Just (const ())
                    ordered =
                      orderedAtlasTransposal transposal (\_ _ -> ())
                    transversal =
                      atlasTransversal
                        valueAtlas
                        valueAtlas
                        ordered
                        atlasCoveredPageElementWitness
                    composed = transversal Category.. transversal
                    covered =
                      atlasCoveredPageElement
                        valueAtlas
                        region
                        (TestCellData 7)
                        region
                        (TestCellData 7)
                        ()
                    mappedCovered =
                      mapAtlasTransversalCoveredPageElement composed covered
                    source = atlasTransposalElement witness region
                    outside = atlasTransposalElement witness
                      (RawPageElement.PageElement 0 (finiteOrdinal 100) [finiteOrdinal 100]
                        (RawPageElement.pageElementCell region))
                    pairs =
                      [ ("left identity", identityAtlasTransversal, composed)
                      , ("right identity", composed, identityAtlasTransversal)
                      , ("both identities", identityAtlasTransversal, identityAtlasTransversal)
                      , ("reassociation", transversal, composed)
                      , ("composite second", composed, transversal)
                      ]
                assert "transversal inverse regression target is outside its owner"
                  (not (atlasTransposalElementValid witness outside))
                assert "primitive transversal rejects an inverse outside its image"
                  (atlasTransversalPreimage transversal outside == Nothing)
                maybe (fail "test setup failed: expected a padded final-region occurrence") id $
                  OwnedPageElement.withIndexedPageElement elements 8 (finiteOrdinal 5) $ \_ owned -> do
                    let padded = AtlasOwnership.atlasOwnedElement valueAtlas owned
                        image = TransversalPayload.TransversalImage padded (TestCellData 7)
                        evidence = atlasCoveredPageElementWitness covered
                        packaged = TransversalPayload.coverTransversalImage valueAtlas image evidence
                        observed = TransversalPayload.coveredTransversalImage packaged
                        normalized = TransversalPayload.normalizeTransversalImage valueAtlas observed
                    assert "covered image accepts the original witness at a padded occurrence"
                      (TransversalPayload.transversalImageWitnessCovers valueAtlas image evidence)
                    case observed of
                      TransversalPayload.TransversalImage occurrence datum ->
                        assert "covered image packaging preserves the padded occurrence and datum"
                          (pageElementPage occurrence == 8
                            && rank (atlasDataAt valueAtlas occurrence) datum == 9)
                    case normalized of
                      TransversalPayload.TransversalImage occurrence datum ->
                        assert "covered image normalization preserves the dependent datum"
                          (pageElementPage occurrence == 2
                            && rank (atlasDataAt valueAtlas occurrence) datum == 9)
                    TransversalPayload.coveredTransversalImageWitness valueAtlas packaged `seq` pure ()
                    assert "the retained witness covers both exact and normalized images"
                      (coveredPageElementValid valueAtlas packaged
                        && TransversalPayload.transversalImageWitnessCovers valueAtlas observed evidence
                        && TransversalPayload.transversalImageWitnessCovers valueAtlas normalized evidence)
                    withPageElement (atlasOriginCell valueAtlas) $ \origin -> do
                      let toOrigin = pageElementArrow padded origin
                          expected = normalizeAtlasElement valueAtlas padded
                          checkProjection (label, projection, element, mappedArrow) = do
                            forM_ [element, mapPaginationElement projection padded] $ \result ->
                              withPageElement result $ \mapped ->
                                assert (label ++ " normalizes the padded occurrence")
                                  (sameOccurrenceObservations mapped expected)
                            forM_ [mappedArrow, mapPaginationArrow projection toOrigin] $ \result ->
                              withPageElementArrow result $ \mapped ->
                                assert (label ++ " preserves both included arrow endpoints")
                                  (sameOccurrenceObservations (arrowSource mapped) expected
                                    && sameOccurrenceObservations (arrowTarget mapped) origin)
                      forM_ [identityAtlasTransversal, transversal, composed] $ \arrow -> do
                        let lower = atlasTransversalOrderedTransposal arrow
                            native = orderedAtlasTransposalTransposal lower
                        mapM_ checkProjection
                          [ ("transposal", atlasTransposalPagination witness native,
                              mapAtlasTransposalElement witness native padded,
                              mapAtlasTransposalArrow witness native toOrigin)
                          , ("ordered transposal", orderedAtlasTransposalPagination witness lower,
                              mapOrderedAtlasTransposalElement witness lower padded,
                              mapOrderedAtlasTransposalArrow witness lower toOrigin)
                          , ("transversal", atlasTransversalPagination witness arrow,
                              mapAtlasTransversalElement witness arrow padded,
                              mapAtlasTransversalArrow witness arrow toOrigin)
                          ]
                    mapM_ (\arrow ->
                      withAtlasTransversalCoveredImage valueAtlas arrow packaged $ \owner result -> do
                        let output = TransversalPayload.normalizeTransversalImage owner
                              (TransversalPayload.coveredTransversalImage result)
                            native = TransversalImage.transversalImage witness valueAtlas
                              (atlasTransversalOrderedTransposal arrow) packaged
                            outputWitness = atlasCoveredPageElementWitness result
                        case (output, native) of
                          (TransversalPayload.TransversalImage outputCell (TestCellData outputDatum),
                            TransversalPayload.TransversalImage nativeCell (TestCellData nativeDatum)) ->
                              assert "padded native and covered outputs retain occurrence observations and datum"
                                (pageElementPage outputCell == pageElementPage nativeCell
                                  && pageElementPage nativeCell == 2
                                  && pageElementPosition outputCell == pageElementPosition nativeCell
                                  && RawPageElement.pageElementTrace outputCell == RawPageElement.pageElementTrace nativeCell
                                  && RawPageElement.pageElementCellPosition (RawPageElement.pageElementCell outputCell)
                                    == RawPageElement.pageElementCellPosition (RawPageElement.pageElementCell nativeCell)
                                  && outputDatum == nativeDatum && nativeDatum == 7)
                        assert "the mapper's own witness covers the native image on padded input"
                          (TransversalPayload.transversalImageWitnessCovers owner native outputWitness))
                      [identityAtlasTransversal, transversal, composed]
                mapM_ (\(label, second, first) -> do
                  let candidate = composeAtlasTransversals second first
                  mapM_ (\input -> do
                    let sequential = mapAtlasTransversalObject second (mapAtlasTransversalObject first input)
                    mapM_ (\target -> do
                      composeAtlasTransversalsRetains second first input target `seq` pure ()
                      assert ("transversal normalized inverse matches sequential lookup: " ++ label)
                        (atlasTransversalPreimage candidate target ==
                          (atlasTransversalPreimage second target >>= atlasTransversalPreimage first))) [source, outside]
                    assert ("transversal normalized forward map matches sequential execution: " ++ label)
                      (mapAtlasTransversalObject candidate input == sequential)
                    assert ("transversal normalized path acceptance matches both stages: " ++ label)
                      (atlasTransposalPathValid (atlasTransversalTransposal candidate) input ==
                        (atlasTransposalPathValid (atlasTransversalTransposal first) input &&
                          atlasTransposalPathValid (atlasTransversalTransposal second) (mapAtlasTransversalObject first input))))
                    [source, outside]) pairs
                withAtlasCoveredPageElement mappedCovered $ \mapped datum ->
                  assert "transversals preserve covered final-region page elements"
                    ( pageElementPage mapped == 2
                      && rank (atlasDataAt valueAtlas mapped) datum == 9
                    )
                mapM_ (\arrow ->
                  withAtlasTransversalCoveredImage valueAtlas arrow covered $ \owner image -> do
                    assert "transversal elimination retains the image's certifying owner"
                      (coveredPageElementValid owner image)
                    let canonical = CoalitionElement.coalitionFromCovered owner image
                    assert "transversal images canonicalize using the retained owner"
                      (CoalitionElement.coalitionElementValid owner canonical
                        && CoalitionElement.coalitionElementRank canonical ==
                          coverageWitnessOriginRank (atlasCoveredPageElementWitness image)))
                  [identityAtlasTransversal, transversal, composed]

testStableAtlasTransversal :: IO ()
testStableAtlasTransversal =
  pagination threePageFolio $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \valueAtlas ->
        withPageElement (atlasOriginCell valueAtlas) $ \origin -> do
          let witness = atlasWitness valueAtlas
              transposal =
                atlasTransposal witness identityAtlasHom
                  (\element -> if atlasTransposalElementValid witness element then Just element else Nothing)
                  id Just (const ())
              ordered = orderedAtlasTransposal transposal (\_ _ -> ())
              transversal =
                atlasTransversal
                  valueAtlas
                  valueAtlas
                  ordered
                  atlasCoveredPageElementWitness
              restoreCanonical value =
                let source = CoalitionElement.coalitionElementSource value
                in if CoalitionElement.coalitionElementValid valueAtlas value
                      && RawPageElement.somePageElementPage source == pageElementPage origin
                      && RawPageElement.somePageElementPosition source == pageElementPosition origin
                     then Just value
                     else Nothing
              stable =
                stableAtlasTransversal
                  valueAtlas valueAtlas transversal () restoreCanonical (const ())
              identityRestriction =
                stableAtlasTransversal
                  valueAtlas valueAtlas identityAtlasTransversal () restoreCanonical (const ())
              composed = stable Category.. stable
              compositionCases =
                [ (identityStableAtlasTransversal, identityStableAtlasTransversal)
                , (identityStableAtlasTransversal, stable)
                , (stable, identityStableAtlasTransversal)
                , (stable, stable)
                , (stable, composed)
                , (composed, stable)
                , (stable, identityRestriction)
                , (identityRestriction, stable)
                , (identityRestriction, identityRestriction)
                ]
              originElement = atlasTransposalElement witness origin
              outside = atlasTransposalElement witness
                (RawPageElement.PageElement 0 (finiteOrdinal 100) [finiteOrdinal 100]
                  (RawPageElement.pageElementCell origin))
              mappedOrigin =
                mapStableAtlasTransversalObject composed originElement
          stableAtlasTransversalPreservesExtent composed `seq`
            assert "stable Atlas transversals send extent to extent"
              (mappedOrigin == originElement)
          assert "stable inverse regression target is outside its owner"
            (not (atlasTransposalElementValid witness outside))
          assert "primitive stable transversal rejects an inverse outside its image"
            (stableAtlasTransversalPreimage stable outside == Nothing)
          mapM_ (\(second, first) -> do
            stableAtlasTransversalComposeOwned witness first second `seq` pure ()
            let candidate = composeStableAtlasTransversals second first
            mapM_ (\input -> do
              mapM_ (\target -> do
                composeStableAtlasTransversalsRetains second first input target `seq` pure ()
                assert "stable normalized inverse matches sequential lookup"
                  (stableAtlasTransversalPreimage candidate target ==
                    (stableAtlasTransversalPreimage second target >>= stableAtlasTransversalPreimage first)))
                [originElement, outside]
              assert "stable normalized forward map matches sequential execution"
                (mapStableAtlasTransversalObject candidate input ==
                  mapStableAtlasTransversalObject second (mapStableAtlasTransversalObject first input))
              assert "stable normalized path acceptance matches both stages"
                (atlasTransposalPathValid (stableAtlasTransversalTransposal candidate) input ==
                  (atlasTransposalPathValid (stableAtlasTransversalTransposal first) input &&
                    atlasTransposalPathValid (stableAtlasTransversalTransposal second)
                      (mapStableAtlasTransversalObject first input)))) [originElement, outside])
            compositionCases
          mapM_ (\arrow -> do
            stableAtlasTransversalHomOwned witness arrow `seq` pure ()
            stableAtlasTransversalHomObjects witness arrow originElement `seq` pure ()
            assert "stable native execution agrees with its included Hom"
              (mapStableAtlasTransversalObject arrow originElement ==
                mapAtlasHomObject witness (stableAtlasTransversalHom arrow) originElement))
            (identityStableAtlasTransversal : identityRestriction : stable :
              map (uncurry composeStableAtlasTransversals) compositionCases)

testCoalitionCanonicalCodes :: IO ()
testCoalitionCanonicalCodes =
  withAliasingDominionAtlas $ \valueAtlas ->
    let values = coalition valueAtlas
    in case [(code, value) | code <- [0 .. 30], Just value <- [unrank values code],
             coalitionElementRank value == 0] of
      (firstCode, first) : (aliasCode, alias) : _ -> do
        assert "coalition decoder aliases retain a single canonical code"
          (firstCode /= aliasCode && rank values first == firstCode
            && rank values alias == firstCode
            && CoalitionElement.coalitionElementCode alias == firstCode)
        assert "coalition equality and display use the cached origin rank"
          (alias == first && show alias == "CoalitionElement 0")
        assert "coalition decoding retains canonical payload validity"
          (CoalitionElement.coalitionElementValid valueAtlas first
            && CoalitionElement.coalitionElementValid valueAtlas alias)
        case unrank values (rank values alias) of
          Nothing -> fail "canonical coalition rank failed to decode"
          Just recovered -> do
            assert "coalition canonical decoding retains its public rank"
              (coalitionElementRank recovered == 0 && rank values recovered == firstCode)
            withCoalitionElement recovered $ \_ datum ->
              assert "coalition canonical decoding retains its datum" (datum == TestCellData 0)
      _ -> fail "test setup failed: expected two coalition decoder codes for one datum"

testCoalition :: IO ()
testCoalition =
  pagination (singletonFolio unitChain) $ \valuePagination ->
    atlas
      valuePagination
      (atlasDataAction (paginationPageElements valuePagination) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw
      testAtlasCompositionLaw
      testAtlasCoherenceLaw
      testAtlasDisjointLaw $ \(valueAtlas :: Atlas a s d o f) ->
        let witness = atlasWitness valueAtlas
            transposal =
              atlasTransposal witness identityAtlasHom Just id Just (const ())
            ordered = orderedAtlasTransposal transposal (\_ _ -> ())
            transversal =
              atlasTransversal
                valueAtlas
                valueAtlas
                ordered
                atlasCoveredPageElementWitness
            stable =
              stableAtlasTransversal
                valueAtlas valueAtlas transversal () Just (const ())
            doublingTransversal = onePageTransversal valueAtlas doubleTestCellData
            doublingStable =
              stableAtlasTransversal
                valueAtlas valueAtlas doublingTransversal ()
                recoverHalvedCoalition (const ())
            recoverHalvedCoalition target
              | odd (coalitionElementRank target) = Nothing
              | otherwise = seek 0
              where
                wanted = coalitionElementRank target `div` 2
                seek candidate =
                  case unrank valueCoalition candidate of
                    Just source | coalitionElementRank source == wanted -> Just source
                    _ -> seek (candidate + 1)
            valueCoalition = coalition valueAtlas
        in case
          [ candidate
          | index <- [0 .. 100]
          , Just candidate <- [unrank valueCoalition index]
          , coalitionElementRank candidate == 7
          ] of
            [] -> fail "Coalition lost a covered extent page element"
            element : _ -> do
              let decoded =
                    withCoalitionElement element $ \origin datum ->
                      ( pageElementPage origin
                      , rank (atlasDataAt valueAtlas origin) datum
                      )
              assert "a coalition is the covered chart extent"
                (decoded == (0, 7))
              mapM_ (\arrow ->
                CoalitionElement.withMappedCoalitionElement valueAtlas arrow element $ \owner result -> do
                  assert "coalition mapping retains its certifying target owner"
                    (CoalitionElement.coalitionElementValid owner result)
                  withCoalitionElement result $ \source _ ->
                    withPageElement (atlasOriginCell owner) $ \origin ->
                      assert "coalition mapping retains the canonical target origin coordinates"
                        (pageElementPage source == pageElementPage origin
                          && pageElementPosition source == pageElementPosition origin)
                  assert "coalition mapping agrees with its raw carrier action"
                    (result == CoalitionElement.mapCoalitionElement valueAtlas arrow element))
                [identityAtlasTransversal, transversal, transversal Category.. transversal]
              let mapped =
                    applyInsertion
                      (coalizingFunctorHom valueAtlas valueAtlas stable)
                      element
              assert "the Coalizing functor maps the stable origin component"
                (coalitionElementRank mapped == 7)
              assert "the Coalizing arrow has the inherited partial inverse"
                (preimage
                  (coalizingFunctorHom valueAtlas valueAtlas stable)
                  mapped == Just element)
              assert "a coalition preimage outside the arrow image is total"
                (isNothing (preimage
                  (coalizingFunctorHom
                    valueAtlas valueAtlas doublingStable)
                  element))
              assert "the coalition dominion rank round-trips"
                (unrank valueCoalition (rank valueCoalition element)
                  == Just element)
              let identityMap = coalizingIdentityMap @(AtlasObject a s d) valueAtlas
                  doublingMap = stableCoalitionMap valueAtlas valueAtlas doublingStable
                  doubled = applyInsertion doublingMap element
                  quadrupled = applyInsertion doublingMap doubled
              coalizingFunctorIdentity @(AtlasObject a s d) valueAtlas element `seq` do
                assert "the Coalizing identity preserves the complete canonical record"
                  (applyInsertion identityMap element == element)
                assert "the Coalizing identity inverse returns the same record"
                  (preimage identityMap element == Just element)
              mapM_ (\(first, second) -> do
                let firstMap = stableCoalitionMap valueAtlas valueAtlas first
                    secondMap = stableCoalitionMap valueAtlas valueAtlas second
                    directMap = stableCoalitionMap valueAtlas valueAtlas (second Category.. first)
                coalizingFunctorComposition valueAtlas valueAtlas valueAtlas first second element `seq`
                  assert "normalized Coalizing composition preserves the complete forward result"
                    (applyInsertion directMap element == applyInsertion secondMap (applyInsertion firstMap element))
                mapM_ (\target ->
                  coalizingFunctorCompositionPreimage valueAtlas valueAtlas valueAtlas first second target `seq`
                    assert "normalized Coalizing composition preserves successful and failed inverses"
                      (preimage directMap target ==
                        (preimage secondMap target >>= preimage firstMap)))
                  [element, doubled, quadrupled])
                [ (identityStableAtlasTransversal, doublingStable)
                , (doublingStable, identityStableAtlasTransversal)
                , (doublingStable, doublingStable)
                , (doublingStable Category.. stable, doublingStable)
                ]

withFirstCellAt
  :: Atlas owner scope d origin final -> Natural
  -> (forall object. PageElement scope object -> IO ()) -> IO ()
withFirstCellAt valueAtlas page useCell =
  case pageElementIndex (atlasPageElements valueAtlas) page (finiteOrdinal 0) of
    Nothing -> fail "Domanial Inclusion lost a padded occurrence"
    Just index -> withPageElement (pageElement index) useCell

testDomanialDecoder :: IO ()
testDomanialDecoder =
  withDominionAtlas sparse $ \owner -> do
    let included = dominionAtlas owner
    mapM_ (\page ->
      withFirstCellAt included page $ \occurrence -> do
        let cell = atlasDataAt included occurrence
        mapM_ (\code -> do
          assert "the allocated cell preserves every raw decoder result and its rank"
            (fmap (\datum -> (dominionCellDataValue datum, rank cell datum)) (unrank cell code)
              == fmap (\value -> (value, rank sparse value)) (unrank sparse code))
          assert "checked lookup alone filters an off-image candidate"
            (fmap dominionCellDataValue (lookupRank cell code) == lookupRank sparse code))
          [6, 7, 9])
      [0, 7]
  where
    sparse :: Dominion Natural
    sparse = dominion (* 2) decode (const ())
    decode 7 = Just 42
    decode n | even n = Just (n `div` 2)
             | otherwise = Nothing

testDomanialInclusion :: IO ()
testDomanialInclusion =
  withDominionAtlas (dominion id Just (const ())) $ \naturals -> do
  let successor :: Natural -> Natural
      successor = (+ 1)
      twice :: Natural -> Natural
      twice = (* 2)
      included = dominionAtlas naturals
      includedWitness = atlasWitness included
      (fromCoalition, intoCoalition) = coaDomIncIso naturals
      seven = applyInsertion intoCoalition 7

  assert "Coa (DomInc X) is isomorphic to X"
    (applyInsertion fromCoalition seven == 7)
  assert "the Coa-DomInc counit has a total inverse"
    (preimage fromCoalition 7 == Just seven)
  assert "the Coa-DomInc unit has a total inverse"
    (preimage intoCoalition seven == Just 7)

  coaDomIncIsoLeftInverse naturals seven `seq`
    coaDomIncIsoRightInverse naturals 7 `seq` pure ()

  mapM_ (\page ->
    withFirstCellAt included page $ \occurrence ->
      case unrank (atlasDataAt included occurrence) 7 of
        Nothing -> fail "Domanial Inclusion lost a padded datum"
        Just datum -> do
          let witness = atlasMapCoversDatum (dominionAtlasMap naturals) occurrence datum
          assert "one-page coverage validates the original padded occurrence"
            ( pageElementPage occurrence == page
              && coverageWitnessValid included witness
              && coverageWitnessCovers included occurrence datum witness
            )
          withAtlasCoverageWitness included witness $ \region regionDatum ->
            assert "one-page coverage retains the datum in its actual final region"
              (pageElementPage region == 0 && dominionCellDataValue regionDatum == 7))
    [0, 1, 7]

  let includedIdentity =
        dominionMap naturals naturals
          (identityInsertion :: DomanialInsertion Natural Natural)
      adjointArrow =
        domIncCoaHomEquivTo naturals includedWitness includedIdentity
      restoreIdentity insertion =
        domIncCoaHomEquivFrom naturals includedWitness insertion
          (\_ -> Just . dominionCellDataValue) (\_ _ -> ())
      restoredArrow = restoreIdentity adjointArrow
      mappedSeven = applyInsertion adjointArrow 7

  assert "the forward adjunction map lands in the target coalition"
    (applyInsertion fromCoalition mappedSeven == 7)
  assert "the forward adjunction map retains its inverse witness"
    (preimage adjointArrow mappedSeven == Just 7)

  withPageElement (atlasOriginCell included) $ \origin -> do
    let sourceOrigin = atlasTransposalElement includedWitness origin
        invalidTrace = atlasTransposalElement includedWitness
          (RawPageElement.PageElement (pageElementPage origin) (pageElementPosition origin)
            [finiteOrdinal 100] (RawPageElement.PageElementCell boolChain True))
        otherPosition = atlasTransposalElement includedWitness
          (RawPageElement.PageElement (pageElementPage origin) (finiteOrdinal 100)
            [finiteOrdinal 100] (RawPageElement.pageElementCell origin))
    assert "the inclusion inverse regression keeps coordinates but changes trace validity"
      (invalidTrace == sourceOrigin && not (atlasTransposalElementValid includedWitness invalidTrace))
    withAtlasTransposalElement invalidTrace $ \rawTarget ->
      assert "the inclusion inverse regression distinguishes the raw target cell"
        (RawPageElement.pageElementCellPosition (RawPageElement.pageElementCell rawTarget)
          /= RawPageElement.pageElementCellPosition (RawPageElement.pageElementCell origin))
    let recoveredSource = OwnedPageElement.withOriginPageElement (atlasPageElements included) $ \source ->
          DomanialPreimage.constantObjectPreimageOwnedLeftInverse
            (OwnedTransposal.ownedTransposalElementAt included source)
            sourceOrigin sourceOrigin invalidTrace `seq`
              stableAtlasTransversalPreimage restoredArrow invalidTrace
    case recoveredSource of
      Nothing -> fail "the inclusion object inverse filtered a successful raw lookup"
      Just recovered -> withAtlasTransposalElement recovered $ \actual ->
        assert "the inclusion object inverse retains the complete canonical source"
          (pageElementPage actual == pageElementPage origin
            && pageElementPosition actual == pageElementPosition origin
            && RawPageElement.pageElementTrace actual == RawPageElement.pageElementTrace origin
            && RawPageElement.pageElementCellPosition (RawPageElement.pageElementCell actual)
              == RawPageElement.pageElementCellPosition (RawPageElement.pageElementCell origin))
    assert "the inclusion object inverse rejects a different raw position"
      (isNothing (stableAtlasTransversalPreimage restoredArrow otherPosition))

  withPageElement (atlasOriginCell included) $ \origin ->
    case unrank (atlasDataAt included origin) 7 of
      Nothing -> fail "Domanial Inclusion lost its constant cell datum"
      Just sourceDatum ->
        withAtlasMorphismImage
          (mapStableAtlasTransversalData
            includedWitness restoredArrow origin) $ \imagePacket -> do
              let component = ownedInsertionMapping imagePacket
              let restoredDatum = applyInsertion component sourceDatum
              assert "the two adjunction maps are inverse on data"
                (dominionCellDataValue restoredDatum == 7)
              assert "the reconstructed component inverse is total on images"
                (preimage component restoredDatum == Just sourceDatum)

              let backward _ = Just . dominionCellDataValue
              domIncCoaHomEquivLeftInverseCanonical naturals includedWitness includedIdentity
                backward (\_ _ -> ()) mappedSeven `seq` pure ()
              case dominionAdjunction of
                (leftLaw, rightLaw, _, _) ->
                  leftLaw naturals includedWitness includedIdentity
                    backward (\_ _ -> ()) 7 mappedSeven `seq`
                  rightLaw naturals includedWitness adjointArrow
                    backward (\_ _ -> ()) 7 mappedSeven `seq` pure ()

  let double =
        domanialInsertion
          twice
          (\value ->
            if even value then Just (value `div` 2) else Nothing)
          (const ())
      increment =
        domanialInsertion
          successor
          (\value ->
            if value == 0 then Nothing else Just (value - 1))
          (const ())
      direct = dominionMap naturals naturals
        (composeInsertions increment double)
      incrementArrow = dominionMap naturals naturals increment
      doubleArrow = dominionMap naturals naturals double
      staged = incrementArrow Category.. doubleArrow
      permissiveDouble = domanialInsertion twice
        (\value -> Just (if even value then value `div` 2 else 42)) (const ())
      rejectedCoalitionInverse = domIncToCoa naturals includedWitness
        (dominionMap naturals naturals double)
      retainedCoalitionInverse = domIncToCoa naturals includedWitness
        (dominionMap naturals naturals permissiveDouble)

  mapM_ (\value -> do
    let expectedValue = successor (twice value)
        expected = dominionCoalitionElement naturals expectedValue
        directImage = dominionTransversalImage naturals includedWitness direct value
        stagedImage = dominionTransversalImage naturals includedWitness staged value
    assert "the Dominion observer follows the actual direct and composed arrows"
      (directImage == expected && stagedImage == expected)
    assert "the Dominion observer retains the actual mapped datum"
      (preimage intoCoalition directImage == Just expectedValue
        && preimage intoCoalition stagedImage == Just expectedValue))
    [0, 7, 100]

  assert "the inclusion hom maps retain a failed off-image coalition lookup"
    (isNothing (preimage rejectedCoalitionInverse seven))
  assert "the inclusion hom maps retain the original successful off-image coalition lookup"
    (preimage retainedCoalitionInverse seven == Just 42)

  -- Raw inverse lookup also retains inputs outside the canonical carrier.
  -- Deliberately pair the datum for seven with the witness for eight: the
  -- Haskell constructor accepts this raw call, but its refinement excludes it.
  OwnedPageElement.withOriginPageElement (atlasPageElements included) $ \owned ->
    let origin = OwnedPageElement.ownedPageElement owned
    in case (unrank (atlasDataAt included origin) 7, unrank (atlasDataAt included origin) 8) of
      (Just datum, Just differentDatum) -> do
        let differentWitness = atlasMapCoversDatum (dominionAtlasMap naturals) origin differentDatum
            rawSeven = CoalitionElement.coalitionElement included owned datum differentWitness
            eight = dominionCoalitionElement naturals 8
        assert "the raw coalition regression distinguishes the cached rank from its datum"
          (coalitionElementRank rawSeven == 8
            && not (CoalitionElement.coalitionElementValid included rawSeven)
            && preimage intoCoalition rawSeven == Just 7)
        assert "raw rank equality and display can hide two different stored data"
          (rawSeven == eight && rawSeven /= seven && show rawSeven == "CoalitionElement 8"
            && show rawSeven == show eight && preimage intoCoalition eight == Just 8)
        withCoalitionElement rawSeven $ \source stored ->
          assert "coalition elimination reads the stored occurrence and datum independently of the rank"
            (sameOccurrenceObservations source origin && dominionCellDataValue stored == 7)
        assert "the inclusion hom maps retain failed raw coalition lookups"
          (isNothing (preimage rejectedCoalitionInverse rawSeven))
        assert "the inclusion hom maps retain successful raw off-image coalition lookups"
          (preimage retainedCoalitionInverse rawSeven == Just 42)
        let first = dominionMap naturals naturals permissiveDouble
            second = incrementArrow
            composed = domIncCoaHomEquivTo naturals includedWitness
              (composeStableAtlasTransversals second first)
        case dominionLemma of
          (_, _, leftLaw, rightLaw) ->
            leftLaw naturals naturals included permissiveDouble second 7 rawSeven `seq`
            rightLaw naturals included included first second 7 rawSeven `seq` pure ()
        domanialInclusionFunctorComposition naturals naturals naturals
          permissiveDouble increment 7 rawSeven `seq` pure ()
        assert "the composed hom inverse runs both callbacks on the original raw target"
          (preimage composed rawSeven == Just 3)
        -- Exercise the public normalization law at an invalid cache, a
        -- failed inner lookup and a successful lookup outside the image.
        normalizedRawPreimage second doubleArrow rawSeven `seq`
          normalizedRawPreimage second doubleArrow eight `seq`
          normalizedRawPreimage second first eight `seq` pure ()
        assert "the normalized raw inverse preserves the chosen off-image source"
          ((stableCoalitionRawPreimage (second Category.. first) eight >>= preimage intoCoalition) == Just 42)
        let rawIdentity = stableCoalitionRawPreimage identityStableAtlasTransversal rawSeven
            rawRejected = stableCoalitionRawPreimage
              (dominionMap naturals naturals double) rawSeven
            rawRetained = stableCoalitionRawPreimage
              (dominionMap naturals naturals permissiveDouble) rawSeven
        assert "the raw stable identity retains the noncanonical cached rank"
          (fmap coalitionElementRank rawIdentity == Just 8
            && (rawIdentity >>= preimage intoCoalition) == Just 7)
        let composedIdentity = stableCoalitionRawPreimage (Category.id Category.. identityStableAtlasTransversal) rawSeven
        assert "category identity composition leaves the original malformed record intact"
          (fmap coalitionElementRank composedIdentity == Just 8
            && (composedIdentity >>= preimage intoCoalition) == Just 7)
        let rebuiltIdentity = restoreIdentity
              (domIncCoaHomEquivTo naturals includedWitness identityStableAtlasTransversal)
            canonicalAt expected arrow target =
              case stableCoalitionRawPreimage arrow target of
                Nothing -> False
                Just result ->
                  CoalitionElement.coalitionElementValid included result
                    && coalitionElementRank result == coalitionElementRank expected
                    && CoalitionElement.coalitionElementCode result == CoalitionElement.coalitionElementCode expected
                    && withCoalitionElement result (\source stored ->
                         sameOccurrenceObservations source origin
                           && dominionCellDataValue stored == coalitionElementRank expected)
            canonicalSeven = canonicalAt seven
            three = dominionCoalitionElement naturals 3
        assert "direct and staged inverses restore the complete source from the raw datum"
          (canonicalAt three direct rawSeven && canonicalAt three staged rawSeven)
        assert "direct and staged inverses both propagate a miss in the first insertion"
          (isNothing (stableCoalitionRawPreimage direct eight)
            && isNothing (stableCoalitionRawPreimage staged eight))
        assert "the hom round trip canonicalizes the raw identity's malformed result"
          (not (canonicalSeven identityStableAtlasTransversal rawSeven)
            && canonicalSeven rebuiltIdentity rawSeven
            && canonicalSeven identityStableAtlasTransversal seven
            && canonicalSeven rebuiltIdentity seven)
        assert "a primitive identity already restores the source on malformed targets"
          (canonicalSeven includedIdentity rawSeven && canonicalSeven restoredArrow rawSeven)
        assert "the raw stable observer retains failed native lookups"
          (isNothing rawRejected)
        assert "the raw stable observer retains successful off-image native lookups"
          ((rawRetained >>= preimage intoCoalition) == Just 42
            && fmap coalitionElementRank rawRetained == Just 42)
        let witnessedIdentity = stableCoalitionWitnessPreimage includedWitness
              identityStableAtlasTransversal rawSeven
            witnessedRejected = stableCoalitionWitnessPreimage includedWitness
              (dominionMap naturals naturals double) rawSeven
            witnessedRetained = stableCoalitionWitnessPreimage includedWitness
              (dominionMap naturals naturals permissiveDouble) rawSeven
        assert "the witness-indexed identity retains the complete noncanonical input"
          (fmap coalitionElementRank witnessedIdentity == Just 8
            && (witnessedIdentity >>= preimage intoCoalition) == Just 7)
        assert "the witness-indexed inverse retains failed raw lookups"
          (isNothing witnessedRejected)
        assert "the witness-indexed inverse retains the original off-image success"
          ((witnessedRetained >>= preimage intoCoalition) == Just 42
            && fmap coalitionElementRank witnessedRetained == Just 42)
      _ -> fail "Domanial Inclusion failed to construct the raw inverse regression"

  withPageElement (atlasOriginCell included) $ \origin ->
    case unrank (atlasDataAt included origin) 4 of
      Nothing -> fail "Domanial Inclusion failed to decode a source datum"
      Just sourceDatum ->
        withAtlasMorphismImage
          (mapStableAtlasTransversalData includedWitness direct origin) $
            \directImage ->
              let directComponent = ownedInsertionMapping directImage
              in
              withAtlasMorphismImage
                (mapStableAtlasTransversalData includedWitness staged origin) $
                  \stagedImage -> do
                    let stagedComponent = ownedInsertionMapping stagedImage
                    assert "the Domanial Inclusion preserves composition"
                      ( dominionCellDataValue
                          (applyInsertion directComponent sourceDatum)
                        == dominionCellDataValue
                          (applyInsertion stagedComponent sourceDatum)
                      )
                    checkKanLookups includedWitness doubleArrow incrementArrow $ \path ->
                      withAtlasMorphismImage (mapAtlasHomData includedWitness path origin) $ \image ->
                        dominionCellDataValue (applyInsertion (ownedInsertionMapping image) sourceDatum)
                    domanialInclusionFunctorIdentity naturals 7 `seq`
                      domanialInclusionFunctorComposition naturals naturals naturals
                        double increment 7 mappedSeven `seq` pure ()

-- A two-page collapse must restore the full native trace of a deeper target.
testConcatOwningTransposal :: IO ()
testConcatOwningTransposal =
  pagination threePageFolio $ \pages ->
    atlas pages (atlasDataAction (paginationPageElements pages) testAtlasDataAt testAtlasMapData)
      testAtlasIdentityLaw testAtlasCompositionLaw testAtlasCoherenceLaw testAtlasDisjointLaw $ \owner -> do
        let family = singletonAtlasConfederation owner
            value = ConcatOperator.concatValue @TestRestrictedDataValues @TestRestrictedDataValues
              family family (TestRestrictedDataValue 1) (TestRestrictedDataValue 2)
        ConcatOperator.withConcatOrderedTransposal value $ \sequenceOwner collapsed inclusion -> do
          assert "the concat regression has a sequential presentation deeper than its collapse"
            (atlasCardinality sequenceOwner > atlasCardinality collapsed)
          let native = orderedAtlasTransposalTransposal inclusion
              checkPage page = case OwnedPageElement.withIndexedPageElement
                (atlasPageElements collapsed) page (finiteOrdinal 0) (\_ occurrence -> do
                  let source = OwnedTransposal.ownedTransposalElementAt collapsed occurrence
                      rawSource = OwnedTransposal.ownedTransposalElementRaw source
                      rawTarget = mapAtlasTransposalObject native rawSource
                      target = mapOwnedAtlasTransposalObject native source
                  assert "concat maps an owning source into the actual sequential domain"
                    (atlasTransposalElementValid (atlasWitness sequenceOwner) rawTarget)
                  assert "concat owning mapping erases to its complete native raw image"
                    (OwnedTransposal.ownedTransposalElementRaw target == rawTarget)
                  assert "concat owning inversion recovers the complete collapsed occurrence"
                    (fmap OwnedTransposal.ownedTransposalElementRaw
                      (ownedAtlasTransposalPreimage native target) == Just rawSource)
                  withAtlasTransposalElement rawTarget $ \targetOccurrence -> do
                    let outside = atlasTransposalElement (atlasWitness sequenceOwner)
                          (RawPageElement.PageElement (pageElementPage targetOccurrence)
                            (pageElementPosition targetOccurrence) [] (RawPageElement.pageElementCell targetOccurrence))
                    assert "concat retains successful inverse lookup on an off-domain trace"
                      (not (atlasTransposalElementValid (atlasWitness sequenceOwner) outside)
                        && atlasTransposalPreimage native outside == Just rawSource)) of
                Nothing -> fail "missing concat source occurrence"
                Just action -> action
          mapM_ checkPage [0, 1]
