{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Evidence that Atlas data is covered by data in final regions.
module AtlasCoveredPageElement
  ( AtlasCoverageWitness
  , CoverageWitness
  , AtlasCoveredPageElement
  , CoveredPageElement
  , CoveredPageElementIdentity, coveredPageElementIdentity, coveredPageElementIdentityAgrees
  , atlasCoverageWitness
  , coverageWitnessCovers
  , coverageWitnessValid
  , withAtlasCoverageWitness
  , coverageWitnessOriginRank
  , coverageWitnessRankMatches
  , atlasOriginImageRank
  , coverageWitnessCode
  , coverageWitnessBound
  , coverageWitnessAlongArrow
  , coverageWitnessTransport
  , coverageWitnessNormalized
  , atlasCoveredPageElement
  , atlasCoveredByWitness
  , atlasCoverageAt
  , coverageResultCovers
  , coverageRankCandidate
  , atlasCoveredPageElementAt
  , coverageRankCandidateExact
  , coverageRankWitness
  , atlasCoverageRankWithin
  , atlasCoverageRank
  , atlasCoverageRankLeast
  , coverageRankCanonical
  , coverageRankCanonicalUnique
  , coverageRankCanonicalSameOrigin
  , coverageRankAlongArrow
  , coverageRankNormalized
  , atlasCoveredAt
  , atlasCoveredAtResult
  , withAtlasCoveredPageElement
  , coveredPageElementValid
  , coveredPageElementOwnersAgree
  , coveredPageElementSource
  , withAtlasCoveredPageElementOf
  , coveredObservationAt
  , atlasCoveredPageElementWitness
  ) where

import AtlasCoveredPageElement.Internal
  ( AtlasCoverageWitness
  , CoverageWitness
  , AtlasCoveredPageElement
  , CoveredPageElement
  , atlasCoverageWitness
  , coverageWitnessCovers
  , coverageWitnessValid
  , withAtlasCoverageWitness
  , coverageWitnessOriginRank
  , coverageWitnessRankMatches
  , atlasOriginImageRank
  , coverageWitnessCode
  , coverageWitnessAlongArrow
  , atlasCoveredPageElement
  , withAtlasCoveredPageElement
  , coveredPageElementValid
  , coveredPageElementSource
  , withAtlasCoveredPageElementOf
  , atlasCoveredPageElementWitness
  , atlasCoverageAt
  , coverageResultCovers
  , coverageRankCandidate
  , atlasCoveredPageElementAt
  , coverageRankCandidateExact
  , atlasCoverageRankWithin
  , atlasCoverageRankLeast
  , coverageRankCanonical
  , coverageRankCanonicalUnique
  )

import qualified AtlasCoveredPageElement.Internal as Internal
import Atlas (Atlas, AtlasObject, atlasAcceptsDatum, mapAtlasData, normalizeAtlasElement,
  atlasNormalizationArrow, atlasCoherenceWitness)
import Atlas.Witness (atlasOwner)
import AtlasExtent (cellTraceValid)
import PageElements.Structure (PageElement, SomePageElement (..), PageElementArrow, arrowSource, arrowTarget)
import DomanialInsertion.Core (applyInsertion)
import Numeric.Natural (Natural)

-- | Store the complete dependent payload while hiding its carrier indices.
data CoveredPageElementIdentity where
  CoveredPageElementIdentity :: CoveredPageElement a s d -> CoveredPageElementIdentity

-- ALIGN: ATLAS-COVERED-PAYLOAD-IDENTITY.
{-@ reflect coveredPageElementIdentity @-}
coveredPageElementIdentity :: CoveredPageElement a s d -> CoveredPageElementIdentity
coveredPageElementIdentity = CoveredPageElementIdentity

-- ALIGN: ATLAS-COVERED-PAYLOAD-IDENTITY-AGREES.
{-@ ple coveredPageElementIdentityAgrees @-}
{-@ coveredPageElementIdentityAgrees :: first:CoveredPageElement a s d
      -> second:{CoveredPageElement a s d |
           coveredPageElementIdentity second == coveredPageElementIdentity first}
      -> {first == second} @-}
coveredPageElementIdentityAgrees :: CoveredPageElement a s d -> CoveredPageElement a s d -> ()
coveredPageElementIdentityAgrees _ _ = ()

-- | Equal complete owners define the same covered-data domain, including
-- rejection of invalid payloads and stale cached witnesses.
-- ALIGN: ATLAS-COVERED-OWNER-DOMAIN.
{-@ ple coveredPageElementOwnersAgree @-}
{-@ coveredPageElementOwnersAgree :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> {coveredPageElementValid first == coveredPageElementValid second} @-}
coveredPageElementOwnersAgree :: Atlas a s d o f -> Atlas a s d o2 f2 -> ()
coveredPageElementOwnersAgree _ _ = ()

-- | Retain coverage evidence for the exact cell and datum it certifies.
-- ALIGN: ATLAS-COVERED-BY-WITNESS.
{-@ reflect atlasCoveredByWitness @-}
{-@ ple atlasCoveredByWitness @-}
{-@ atlasCoveredByWitness :: owner:Atlas a s d o f
      -> source:PageElement s object -> datum:d object
      -> witness:{CoverageWitness a s d |
           coverageWitnessCovers owner source datum witness}
      -> {element:CoveredPageElement a s d | coveredPageElementValid owner element
           && coveredPageElementSource element == SomePageElement source
           && atlasCoveredPageElementWitness element == witness} @-}
atlasCoveredByWitness
  :: Atlas a s d o f -> PageElement s object -> d object
  -> CoverageWitness a s d -> CoveredPageElement a s d
atlasCoveredByWitness _ source datum witness = Internal.AtlasCoveredPageElement source datum witness

-- | Evaluate a certified observation at its original dependent carrier.
{-@ ple coveredObservationAt @-}
-- ALIGN: ATLAS-COVERED-OBSERVATION.
{-@ coveredObservationAt :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
      -> observe:(forall cell. occurrence:{PageElement s cell | cellTraceValid owner occurrence}
           -> value:{d cell | atlasAcceptsDatum owner occurrence value}
           -> evidence:{CoverageWitness a s d | coverageWitnessCovers owner occurrence value evidence}
           -> result)
      -> {withAtlasCoveredPageElementOf owner (atlasCoveredByWitness owner source datum witness) observe
           == observe source datum witness} @-}
-- ALIGN: ATLAS-COVERED-RECONSTRUCT.
coveredObservationAt :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
  -> (forall cell. PageElement s cell -> d cell -> CoverageWitness a s d -> result) -> ()
coveredObservationAt owner source datum witness observe =
  withAtlasCoveredPageElementOf owner (atlasCoveredByWitness owner source datum witness) observe `seq`
  observe source datum witness `seq` ()

-- | Preserve the requested occurrence and the success or failure of the
-- original finite lookup. A successful result keeps its original witness.
-- ALIGN: ATLAS-COVERED-DECODE.
{-@ reflect atlasCoveredAt @-}
{-@ ple atlasCoveredAt @-}
{-@ atlasCoveredAt :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source} -> candidate:Natural
      -> {result:Maybe ({element:CoveredPageElement a s d | coveredPageElementValid owner element
           && coveredPageElementSource element == SomePageElement source}) |
           (result == Nothing <=> atlasCoverageAt owner source candidate == Nothing)} @-}
-- ALIGN: ATLAS-COVERED-DECODE-NONE.
-- ALIGN: ATLAS-COVERED-DECODE-SOURCE.
atlasCoveredAt
  :: Atlas a s d o f -> PageElement s object -> Natural
  -> Maybe (CoveredPageElement a s d)
atlasCoveredAt owner source candidate =
  case atlasCoverageAt owner source candidate of
    Nothing -> Nothing
    Just (datum, witness) -> Just (atlasCoveredByWitness owner source datum witness)

-- | Packaging a successful lookup preserves its entire dependent payload.
{-@ ple atlasCoveredAtResult @-}
{-@ atlasCoveredAtResult :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> candidate:Natural -> datum:d object
      -> witness:{CoverageWitness a s d | atlasCoverageAt owner source candidate == Just (datum, witness)}
      -> {atlasCoveredAt owner source candidate ==
           Just (atlasCoveredByWitness owner source datum witness)} @-}
-- ALIGN: ATLAS-COVERED-DECODE-SOME.
-- ALIGN: ATLAS-COVERED-DECODE-OBSERVE.
atlasCoveredAtResult :: Atlas a s d o f -> PageElement s object -> Natural
  -> d object -> CoverageWitness a s d -> ()
atlasCoveredAtResult owner source candidate _ _ =
  atlasCoveredAt owner source candidate `seq` ()

-- | A checked successful enumeration bound supplied by coverage evidence.
{-@ coverageWitnessBound :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
      -> {candidate:Natural | coverageRankCandidate owner source datum candidate} @-}
coverageWitnessBound
  :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> Natural
coverageWitnessBound = Internal.coverageWitnessBound

-- | Rank a covered datum using its retained witness as a finite search bound.
{-@ atlasCoverageRank :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s d | coverageWitnessCovers owner source datum witness}
      -> {found:Natural | coverageRankCandidate owner source datum found
           && coverageRankCanonical owner source datum found} @-}
atlasCoverageRank
  :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d -> Natural
atlasCoverageRank = Internal.atlasCoverageRank

-- | Recover the witness certified by an enumeration rank.
{-@ coverageRankWitness :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> candidate:{Natural | coverageRankCandidate owner source datum candidate}
      -> {result:Maybe ({witness:CoverageWitness a s d |
           coverageWitnessCovers owner source datum witness}) | result /= Nothing} @-}
coverageRankWitness
  :: Atlas a s d o f -> PageElement s object -> d object -> Natural -> Maybe (CoverageWitness a s d)
coverageRankWitness = Internal.coverageRankWitness

-- | Transport a successful or canonical coverage code along a valid data arrow.
{-@ coverageRankAlongArrow :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> candidate:Natural
      -> {coverageRankCandidate owner (arrowSource arrow) datum candidate
           == coverageRankCandidate owner (arrowTarget arrow) (applyInsertion (mapAtlasData owner arrow) datum) candidate
           && coverageRankCanonical owner (arrowSource arrow) datum candidate
           == coverageRankCanonical owner (arrowTarget arrow) (applyInsertion (mapAtlasData owner arrow) datum) candidate} @-}
coverageRankAlongArrow
  :: Atlas a s d o f -> PageElementArrow s source target -> d source -> Natural -> ()
coverageRankAlongArrow = Internal.coverageRankAlongArrow

-- | Keep both coverage-code certificates across the owning normalization.
{-@ coverageRankNormalized :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum} -> candidate:Natural
      -> {coverageRankCandidate owner source datum candidate
           == coverageRankCandidate owner (normalizeAtlasElement owner source) datum candidate
           && coverageRankCanonical owner source datum candidate
           == coverageRankCanonical owner (normalizeAtlasElement owner source) datum candidate} @-}
coverageRankNormalized :: Atlas a s d o f -> PageElement s object -> d object -> Natural -> ()
coverageRankNormalized = Internal.coverageRankNormalized

-- | Retain both directions of coverage transport at the public interface.
-- ALIGN: ATLAS-COVERAGE-TRANSPORT-PUBLIC.
{-@ coverageWitnessTransport :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> witness:CoverageWitness a s d
      -> {coverageWitnessCovers owner (arrowSource arrow) datum witness
           == coverageWitnessCovers owner (arrowTarget arrow)
                (applyInsertion (mapAtlasData owner arrow) datum) witness} @-}
coverageWitnessTransport :: Atlas a s d o f -> PageElementArrow s source target
  -> d source -> CoverageWitness a s d -> ()
coverageWitnessTransport = Internal.coverageWitnessTransport

-- | Normalizing an occurrence retains coverage by the same cached witness.
-- ALIGN: ATLAS-COVERAGE-WITNESS-NORMALIZATION.
{-@ ple coverageWitnessNormalized @-}
{-@ coverageWitnessNormalized :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> witness:CoverageWitness a s d
      -> {coverageWitnessCovers owner source datum witness
           == coverageWitnessCovers owner (normalizeAtlasElement owner source) datum witness} @-}
-- ALIGN: ATLAS-COVERED-NORMALIZATION-SEMANTICS.
coverageWitnessNormalized :: Atlas a s d o f -> PageElement s object
  -> d object -> CoverageWitness a s d -> ()
coverageWitnessNormalized owner source datum witness =
  let arrow = atlasNormalizationArrow owner source
  in atlasCoherenceWitness owner source arrow datum `seq`
     coverageWitnessTransport owner arrow datum witness

-- | Equal origin images have the same canonical-code predicate.
{-@ coverageRankCanonicalSameOrigin :: owner:Atlas a s d o f
      -> source:{PageElement s sourceObject | cellTraceValid owner source}
      -> datum:{d sourceObject | atlasAcceptsDatum owner source datum}
      -> target:{PageElement s targetObject | cellTraceValid owner target}
      -> targetDatum:{d targetObject | atlasAcceptsDatum owner target targetDatum
           && atlasOriginImageRank owner source datum == atlasOriginImageRank owner target targetDatum}
      -> candidate:Natural
      -> {coverageRankCanonical owner source datum candidate == coverageRankCanonical owner target targetDatum candidate} @-}
coverageRankCanonicalSameOrigin
  :: Atlas a s d o f -> PageElement s sourceObject -> d sourceObject
  -> PageElement s targetObject -> d targetObject -> Natural -> ()
coverageRankCanonicalSameOrigin = Internal.coverageRankCanonicalSameOrigin
