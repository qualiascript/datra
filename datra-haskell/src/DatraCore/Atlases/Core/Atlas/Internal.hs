{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Hidden representation of atlas objects.
--
-- The law-bearing data assignment lives in "Atlas.LiquidInternal".
module Atlas.Internal
  ( Atlas
  , AtlasDataAction
  , atlasDataAction
  , AtlasMembership
  , atlasMembership
  , atlasMembershipAccepts
  , atlasRestrictedDataAction
  , atlasPredicateDataAction
  , atlasActionDomain
  , atlasActionMembership
  , atlasActionElementValid
  , atlasActionArrowValid
  , atlasActionDataAt
  , atlasActionMap
  , atlasActionAccepts
  , atlas
  , atlasWithScope
  , AtlasPresentation
  , atlasPresentation
  , atlasPresentationPagination
  , atlasPresentationAction
  , atlasDescription
  , atlasDescriptionMembership
  , atlasDescriptionMap
  , withAtlasPresentation
  , atlasFromPresentationWithScope
  , atlasPagination
  , atlasFolio
  , atlasPageElements
  , atlasCardinality
  , normalizeAtlasElement, normalizeSomeAtlasElement, normalizeSomeAtlasElementRetains
  , normalizeAtlasArrow
  , atlasNormalizationArrow
  , atlasNormalizationAgrees
  , atlasArrowNormalizationAgrees
  , mapAtlasDataNormalized
  , normalizeAtlasElementTraceValid
  , normalizeAtlasArrowTraceValid
  , atlasCoherence
  , atlasDataAt
  , atlasAcceptsDatum
  , atlasAcceptsDatumNormalized
  , mapAtlasData
  , atlasDataCoherence
  , atlasDataCoherenceAgrees
  , normalizeAtlasDatum
  , atlasIdentityWitness
  , atlasCompositionWitness
  , atlasCoherenceWitness
  , atlasDisjointWitness
  , withAtlasPageChain
  , atlasPageCell
  , atlasOriginCell
  , atlasElementLT
  , atlasCoherenceIdempotent
  ) where

import Atlas.LiquidInternal
  ( AtlasAction
  , AtlasMembership
  , atlasMembership
  , atlasMembershipAccepts
  , AtlasData
  , atlasAction
  , atlasActionData
  , atlasDataFinalPage
  , atlasDataTraceLimit
  , atlasActionDataAt
  , atlasActionAccepts
  , atlasActionMap
  , atlasActionDomain
  , atlasActionMembership
  , atlasActionElementValid
  , atlasActionArrowValid
  , atlasData
  , atlasDataIdentityLaw
  , atlasDataCompositionLaw
  , atlasDataCoherenceLaw
  , atlasDataDisjointLaw
  )
import qualified Atlas.LiquidInternal as Action
import Chain (Chain)
import Data.Kind (Type)
import DatraOrdinal (Ordinal, ordinalLT)
import DomanialInsertion.Core
  ( DomanialInsertion (..)
  , identityInsertion
  , identityInsertionApply
  )
import Dominion (Dominion)
import Folio (Folio, withPageAt)
import Numeric.Natural (Natural)
import PageElements (PageElementIndex, PageElements)
import qualified PageElements as Elements
#ifdef DATRA_LIQUID
import PageElements (pageElement, pageElementIndex)
import PageElements.Ownership (pageElementLookupResult)
#endif
import PageElements.Structure
  ( PageElementCell (..)
  , PageElement (..)
  , SomePageElement (..)
  , PageElementArrow (..)
  , SomePageElementArrow (..)
  , somePageElementPage
  , somePageElementPosition
  , somePageElementTrace
  , somePageElementPrecedes
  , somePageElementTransported
  , identityPageElementArrow
  , composePageElementArrows
  , normalizePageElementAt
  , normalizeSomePageElementAt
  , normalizePageElementArrowAt
  , normalizePageElementIdempotentAt
  , normalizePageElementReachableAt
  , pageElementArrow
  , normalizePageElementArrowIdempotentAt
  , traceStartsWith
  , positionAtPage
  )
import Pagination
  ( Pagination
  , PaginationMorphism
  , paginationCardinality
  , paginationCoherence
#ifdef DATRA_LIQUID
  , mapPaginationObject
#endif
  , paginationFolio
  , paginationPageElements
  )

-- | A law-bearing atlas with its own generative identity, built over one
-- generatively scoped pagination.
--
-- @atlasScope@ identifies this particular Atlas object, independently of the
-- pagination's @scope@.  That distinction lets future Atlas morphisms name
-- their exact source and target even when two atlases share one pagination.
--
-- @cellData object@ is the carrier of the dominion attached to the page
-- element identified by @object@.  Keeping this family as an explicit
-- parameter makes the dependent shape of the data assignment visible to
-- Haskell's type checker: the action on an arrow must connect exactly its
-- endpoint cell-data carriers.
--
-- The supplied actions are stored privately and are only called with
-- normalized page elements and arrows.  Consequently, all public observations
-- of a padded occurrence are defined by its last genuine representative.
type role Atlas nominal nominal nominal nominal nominal
{-@ data Atlas atlasScope scope cellData origin final = Atlas
      { storedPagination :: Pagination scope origin final
      , storedAtlasData :: {stored:AtlasData scope cellData |
           atlasDataFinalPage stored == atlasFinalPage storedPagination
           && atlasDataTraceLimit stored == atlasTraceLimit storedPagination
           && Action.atlasActionDomain (atlasActionData stored)
                == Elements.pageElementDomain (paginationPageElements storedPagination)}
      } @-}
data Atlas
  (atlasScope :: Type)
  (scope :: Type)
  (cellData :: Type -> Type)
  origin
  final = Atlas
  { storedPagination :: Pagination scope origin final
  , storedAtlasData :: AtlasData scope cellData
  }

-- | An unallocated, law-bearing description. The private unit scope cannot
-- escape; public allocation introduces a fresh abstract Atlas scope.
type role AtlasPresentation nominal nominal nominal nominal
newtype AtlasPresentation scope cellData origin final =
  AtlasPresentation (Atlas () scope cellData origin final)

{-@ reflect atlasPresentationPagination @-}
atlasPresentationPagination :: AtlasPresentation s d o f -> Pagination s o f
atlasPresentationPagination (AtlasPresentation value) = storedPagination value

{-@ reflect atlasPresentationAction @-}
atlasPresentationAction :: AtlasPresentation s d o f -> AtlasDataAction s d
atlasPresentationAction (AtlasPresentation value) = atlasActionData (storedAtlasData value)

-- | Recover the complete checked presentation, forgetting only the Atlas scope.
-- ALIGN: ATLAS-OWNER-DESCRIPTION.
{-@ reflect atlasDescription @-}
{-@ atlasDescription :: value:Atlas a s d o f
      -> {presentation:AtlasPresentation s d o f |
           atlasPresentationPagination presentation == atlasPagination value
           && atlasPresentationAction presentation == atlasActionData (storedAtlasData value)} @-}
atlasDescription :: Atlas a s d o f -> AtlasPresentation s d o f
atlasDescription (Atlas pages stored) = AtlasPresentation (Atlas pages stored)

-- | Scope selection is confined to the owning implementation.
-- ALIGN: ATLAS-PRESENTATION-ALLOCATION.
-- ALIGN: ATLAS-PRESENTATION-PAGINATION.
-- ALIGN: ATLAS-ALLOCATION-DESCRIPTION.
{-@ reflect atlasFromPresentationWithScope @-}
{-@ atlasFromPresentationWithScope :: presentation:AtlasPresentation s d o f
      -> {value:Atlas a s d o f | atlasDescription value == presentation
           && atlasPagination value == atlasPresentationPagination presentation
           && atlasActionData (storedAtlasData value) == atlasPresentationAction presentation} @-}
atlasFromPresentationWithScope :: AtlasPresentation s d o f -> Atlas a s d o f
atlasFromPresentationWithScope (AtlasPresentation (Atlas pages stored)) = Atlas pages stored

-- | Allocate a checked description without permitting a caller-chosen scope.
{-@ withAtlasPresentation :: presentation:AtlasPresentation s d o f
      -> (forall a. value:{Atlas a s d o f | atlasDescription value == presentation
           && atlasPagination value == atlasPresentationPagination presentation}
           -> result) -> result @-}
withAtlasPresentation :: AtlasPresentation s d o f -> (forall a. Atlas a s d o f -> result) -> result
withAtlasPresentation presentation useAtlas = useAtlas (atlasFromPresentationWithScope presentation)

-- | The object and arrow actions of an Atlas data assignment.
type AtlasDataAction = AtlasAction

-- | Package the dependent cell-data assignment and its arrow action before
-- supplying the laws checked by 'atlas'.
{-@ atlasDataAction :: category:PageElements scope origin final
      -> dataAt:(forall object. occurrence:{PageElement scope object | Elements.pageElementTraceValid category occurrence}
           -> Dominion (cellData object))
      -> mapData:(forall source target. arrow:{PageElementArrow scope source target |
           Elements.pageElementTraceValid category (arrowSource arrow)
           && Elements.pageElementTraceValid category (arrowTarget arrow)}
           -> DomanialInsertion (cellData source) (cellData target))
      -> {action:AtlasDataAction scope cellData |
           PacksAtlasAction action (Elements.pageElementDomain category) Action.AllAtlasData dataAt mapData} @-}
atlasDataAction
  :: PageElements scope origin final
  -> (forall object.
        PageElement scope object -> Dominion (cellData object))
  -> (forall source target.
        PageElementArrow scope source target
        -> DomanialInsertion (cellData source) (cellData target))
  -> AtlasDataAction scope cellData
atlasDataAction category = atlasAction (Elements.pageElementDomain category)

-- | Retain a value-dependent cell carrier through Atlas construction.
{-@ atlasRestrictedDataAction
      :: category:PageElements scope origin final
      -> membership:AtlasMembership scope cellData
      -> dataAt:(forall object. occurrence:{PageElement scope object | Elements.pageElementTraceValid category occurrence}
           -> Dominion ({datum:cellData object | atlasMembershipAccepts membership occurrence datum}))
      -> mapData:(forall source target. arrow:{PageElementArrow scope source target |
           Elements.pageElementTraceValid category (arrowSource arrow)
           && Elements.pageElementTraceValid category (arrowTarget arrow)}
           -> DomanialInsertion
                ({datum:cellData source | atlasMembershipAccepts membership (arrowSource arrow) datum})
                ({datum:cellData target | atlasMembershipAccepts membership (arrowTarget arrow) datum}))
      -> {action:AtlasDataAction scope cellData |
           PacksAtlasAction action (Elements.pageElementDomain category) membership dataAt mapData} @-}
atlasRestrictedDataAction
  :: PageElements scope origin final
  -> AtlasMembership scope cellData
  -> (forall object. PageElement scope object -> Dominion (cellData object))
  -> (forall source target. PageElementArrow scope source target
        -> DomanialInsertion (cellData source) (cellData target))
  -> AtlasDataAction scope cellData
atlasRestrictedDataAction category = Action.atlasRestrictedAction (Elements.pageElementDomain category)

-- | Package a rank-polymorphic predicate with the callbacks it restricts.
-- Keeping this step generic retains the callback types before a concrete
-- phantom data family is supplied.
-- ALIGN: ATLAS-PREDICATE-ACTION.
{-@ opaque-reflect atlasMembership @-}
{-@ atlasPredicateDataAction
      :: category:PageElements scope origin final
      -> accepts:(forall object. PageElement scope object -> cellData object -> Bool)
      -> dataAt:(forall object. occurrence:{PageElement scope object | Elements.pageElementTraceValid category occurrence}
           -> Dominion ({datum:cellData object | accepts occurrence datum}))
      -> mapData:(forall source target. arrow:{PageElementArrow scope source target |
           Elements.pageElementTraceValid category (arrowSource arrow)
           && Elements.pageElementTraceValid category (arrowTarget arrow)}
           -> DomanialInsertion
                ({datum:cellData source | accepts (arrowSource arrow) datum})
                ({datum:cellData target | accepts (arrowTarget arrow) datum}))
      -> {action:AtlasDataAction scope cellData |
           PacksAtlasAction action (Elements.pageElementDomain category) (atlasMembership accepts) dataAt mapData} @-}
atlasPredicateDataAction
  :: PageElements scope origin final
  -> (forall object. PageElement scope object -> cellData object -> Bool)
  -> (forall object. PageElement scope object -> Dominion (cellData object))
  -> (forall source target. PageElementArrow scope source target
        -> DomanialInsertion (cellData source) (cellData target))
  -> AtlasDataAction scope cellData
atlasPredicateDataAction category accepts =
  atlasRestrictedDataAction category (atlasMembership accepts)

-- | Construct an atlas object from a pagination and its canonical data
-- assignment.
--
-- LiquidHaskell checks the following supplied laws pointwise:
--
-- * Identity: the action on @identityPageElementArrow x@ is extensionally
--   'DomanialInsertion.identityInsertion'.
-- * Composition: the action on @g . f@ is extensionally the composite of the
--   actions on @g@ and @f@.
-- * Tall data coherence: the action from an occurrence to its normalized
--   representative is extensionally the identity insertion.  Public data
--   lookup is already defined to be unchanged on page numbers greater than or
--   equal to 'atlasCardinality'.
-- * Pagewise disjointness: for distinct cells on one genuine page, the images
--   of their cell-data carriers under the induced insertions to the origin's
--   cell-data carrier do not intersect.
--
-- The first two make the data assignment a functor to domanial insertions.
-- The third is the explicit tall-stability law.  The fourth is the Atlas
-- separation condition from the Lean definition.  The continuation introduces
-- a fresh @atlasScope@, so that identity cannot escape or be confused with the
-- identity of another Atlas.  Unit arguments on three of the witnesses carry
-- refinement preconditions and have no runtime content.
{-@
atlas
  :: paginationValue:Pagination scope origin final
  -> action:{AtlasDataAction scope cellData |
       Action.atlasActionDomain action == Elements.pageElementDomain (paginationPageElements paginationValue)}
  -> identityLaw:(forall object.
       occurrence:{PageElement scope object | Action.atlasActionElementValid action occurrence}
       -> datum:{cellData object | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) occurrence) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue)
                  (identityPageElementArrow occurrence)))
              datum
            == datum })
  -> compositionLaw:(forall source middle target.
       second:{PageElementArrow scope middle target | Action.atlasActionArrowValid action second}
       -> first:{PageElementArrow scope source middle | Action.atlasActionArrowValid action first}
       -> alignment:{() | arrowTarget first == arrowSource second}
       -> datum:{cellData source | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) (arrowSource first)) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue)
                  (composePageElementArrows second first)))
              datum
            == applyInsertion
                 (atlasActionMap action
                   (normalizePageElementArrowAt
                     (atlasFinalPage paginationValue)
                     (atlasTraceLimit paginationValue) second))
                 (applyInsertion
                   (atlasActionMap action
                     (normalizePageElementArrowAt
                       (atlasFinalPage paginationValue)
                       (atlasTraceLimit paginationValue) first))
                   datum) })
  -> coherenceLaw:(forall object.
       occurrence:{PageElement scope object | Action.atlasActionElementValid action occurrence}
       -> coherenceArrow:{PageElementArrow scope object object | Action.atlasActionArrowValid action coherenceArrow}
       -> conditions:{() |
            arrowSource coherenceArrow == occurrence
            && arrowTarget coherenceArrow == normalizePageElementAt
                 (atlasFinalPage paginationValue)
                 (atlasTraceLimit paginationValue) occurrence}
       -> datum:{cellData object | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) occurrence) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue) coherenceArrow))
              datum
            == datum })
  -> disjointLaw:(forall leftObject rightObject originObject.
       left:{PageElement scope leftObject | Action.atlasActionElementValid action left}
       -> right:{PageElement scope rightObject | Action.atlasActionElementValid action right}
       -> leftToOrigin:{PageElementArrow scope leftObject originObject | Action.atlasActionArrowValid action leftToOrigin}
       -> rightToOrigin:{PageElementArrow scope rightObject originObject | Action.atlasActionArrowValid action rightToOrigin}
       -> conditions:{() |
            pageElementPage right == pageElementPage left
            && pageElementPosition right /= pageElementPosition left
            && pageElementPage left <= atlasFinalPage paginationValue
            && arrowSource leftToOrigin == left
            && pageElementPage (arrowTarget leftToOrigin) == 0
            && arrowSource rightToOrigin == right
            && arrowTarget rightToOrigin == arrowTarget leftToOrigin}
       -> leftDatum:{cellData leftObject | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) left) leftDatum}
       -> rightDatum:{cellData rightObject | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) right) rightDatum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue) leftToOrigin))
              leftDatum
            /= applyInsertion
                 (atlasActionMap action
                   (normalizePageElementArrowAt
                     (atlasFinalPage paginationValue)
                     (atlasTraceLimit paginationValue) rightToOrigin))
                 rightDatum })
  -> useAtlas:(forall atlasScope.
       Atlas atlasScope scope cellData origin final -> result)
  -> result
@-}
atlas
  :: Pagination scope origin final
  -> AtlasDataAction scope cellData
  -> (forall object.
        PageElement scope object -> cellData object -> ())
  -> (forall source middle target.
        PageElementArrow scope middle target
        -> PageElementArrow scope source middle
        -> ()
        -> cellData source
        -> ())
  -> (forall object.
        PageElement scope object
        -> PageElementArrow scope object object
        -> ()
        -> cellData object
        -> ())
  -> (forall leftObject rightObject originObject.
        PageElement scope leftObject
        -> PageElement scope rightObject
        -> PageElementArrow scope leftObject originObject
        -> PageElementArrow scope rightObject originObject
        -> ()
        -> cellData leftObject
        -> cellData rightObject
        -> ())
  -> (forall atlasScope.
        Atlas atlasScope scope cellData origin final -> result)
  -> result
atlas paginationValue action identityLaw compositionLaw coherenceLaw disjointLaw
    useAtlas =
  useAtlas
    (atlasWithScope
      paginationValue
      action
      identityLaw
      compositionLaw
      coherenceLaw
      disjointLaw)

-- | Internal, deterministically named variant of 'atlas'. Derived functors
-- use an input object's type-level name as the output scope, so repeated
-- object and arrow actions agree on exactly the same category object.
-- Public callers continue to use the generative continuation in 'atlas'.
-- ALIGN: ATLAS-MEMBERSHIP-ATLAS-INTERPRETATION.
-- ALIGN: ATLAS-MEMBERSHIP-FUNCTOR-ISOMORPHISM.
{-@
atlasWithScope
  :: paginationValue:Pagination scope origin final
  -> action:{AtlasDataAction scope cellData |
       Action.atlasActionDomain action == Elements.pageElementDomain (paginationPageElements paginationValue)}
  -> identityLaw:(forall object.
       occurrence:{PageElement scope object | Action.atlasActionElementValid action occurrence}
       -> datum:{cellData object | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) occurrence) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue)
                  (identityPageElementArrow occurrence)))
              datum
            == datum })
  -> compositionLaw:(forall source middle target.
       second:{PageElementArrow scope middle target | Action.atlasActionArrowValid action second}
       -> first:{PageElementArrow scope source middle | Action.atlasActionArrowValid action first}
       -> alignment:{() | arrowTarget first == arrowSource second}
       -> datum:{cellData source | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) (arrowSource first)) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue)
                  (composePageElementArrows second first)))
              datum
            == applyInsertion
                 (atlasActionMap action
                   (normalizePageElementArrowAt
                     (atlasFinalPage paginationValue)
                     (atlasTraceLimit paginationValue) second))
                 (applyInsertion
                   (atlasActionMap action
                     (normalizePageElementArrowAt
                       (atlasFinalPage paginationValue)
                       (atlasTraceLimit paginationValue) first))
                   datum) })
  -> coherenceLaw:(forall object.
       occurrence:{PageElement scope object | Action.atlasActionElementValid action occurrence}
       -> coherenceArrow:{PageElementArrow scope object object | Action.atlasActionArrowValid action coherenceArrow}
       -> conditions:{() |
            arrowSource coherenceArrow == occurrence
            && arrowTarget coherenceArrow == normalizePageElementAt
                 (atlasFinalPage paginationValue)
                 (atlasTraceLimit paginationValue) occurrence}
       -> datum:{cellData object | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) occurrence) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue) coherenceArrow))
              datum
            == datum })
  -> disjointLaw:(forall leftObject rightObject originObject.
       left:{PageElement scope leftObject | Action.atlasActionElementValid action left}
       -> right:{PageElement scope rightObject | Action.atlasActionElementValid action right}
       -> leftToOrigin:{PageElementArrow scope leftObject originObject | Action.atlasActionArrowValid action leftToOrigin}
       -> rightToOrigin:{PageElementArrow scope rightObject originObject | Action.atlasActionArrowValid action rightToOrigin}
       -> conditions:{() |
            pageElementPage right == pageElementPage left
            && pageElementPosition right /= pageElementPosition left
            && pageElementPage left <= atlasFinalPage paginationValue
            && arrowSource leftToOrigin == left
            && pageElementPage (arrowTarget leftToOrigin) == 0
            && arrowSource rightToOrigin == right
            && arrowTarget rightToOrigin == arrowTarget leftToOrigin}
       -> leftDatum:{cellData leftObject | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) left) leftDatum}
       -> rightDatum:{cellData rightObject | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) right) rightDatum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue) leftToOrigin))
              leftDatum
            /= applyInsertion
                 (atlasActionMap action
                   (normalizePageElementArrowAt
                     (atlasFinalPage paginationValue)
                     (atlasTraceLimit paginationValue) rightToOrigin))
                 rightDatum })
  -> {value:Atlas atlasScope scope cellData origin final | atlasPagination value == paginationValue
       && atlasActionData (storedAtlasData value) == action}
@-}
atlasWithScope
  :: Pagination scope origin final
  -> AtlasDataAction scope cellData
  -> (forall object.
        PageElement scope object -> cellData object -> ())
  -> (forall source middle target.
        PageElementArrow scope middle target
        -> PageElementArrow scope source middle
        -> ()
        -> cellData source
        -> ())
  -> (forall object.
        PageElement scope object
        -> PageElementArrow scope object object
        -> ()
        -> cellData object
        -> ())
  -> (forall leftObject rightObject originObject.
        PageElement scope leftObject
        -> PageElement scope rightObject
        -> PageElementArrow scope leftObject originObject
        -> PageElementArrow scope rightObject originObject
        -> ()
        -> cellData leftObject
        -> cellData rightObject
        -> ())
  -> Atlas atlasScope scope cellData origin final
atlasWithScope
  paginationValue
  action
  identityLaw
  compositionLaw
  coherenceLaw
  disjointLaw =
    Atlas
      paginationValue
      (atlasData
        (atlasFinalPage paginationValue)
        (atlasTraceLimit paginationValue)
        action
        identityLaw
        compositionLaw
        coherenceLaw
        disjointLaw)

-- | Check the entire data assignment before allocating its object scope.
{-@
atlasPresentation
  :: paginationValue:Pagination scope origin final
  -> action:{AtlasDataAction scope cellData |
       Action.atlasActionDomain action == Elements.pageElementDomain (paginationPageElements paginationValue)}
  -> identityLaw:(forall object.
       occurrence:{PageElement scope object | Action.atlasActionElementValid action occurrence}
       -> datum:{cellData object | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) occurrence) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue)
                  (identityPageElementArrow occurrence)))
              datum
            == datum })
  -> compositionLaw:(forall source middle target.
       second:{PageElementArrow scope middle target | Action.atlasActionArrowValid action second}
       -> first:{PageElementArrow scope source middle | Action.atlasActionArrowValid action first}
       -> alignment:{() | arrowTarget first == arrowSource second}
       -> datum:{cellData source | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) (arrowSource first)) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue)
                  (composePageElementArrows second first)))
              datum
            == applyInsertion
                 (atlasActionMap action
                   (normalizePageElementArrowAt
                     (atlasFinalPage paginationValue)
                     (atlasTraceLimit paginationValue) second))
                 (applyInsertion
                   (atlasActionMap action
                     (normalizePageElementArrowAt
                       (atlasFinalPage paginationValue)
                       (atlasTraceLimit paginationValue) first))
                   datum) })
  -> coherenceLaw:(forall object.
       occurrence:{PageElement scope object | Action.atlasActionElementValid action occurrence}
       -> coherenceArrow:{PageElementArrow scope object object | Action.atlasActionArrowValid action coherenceArrow}
       -> conditions:{() |
            arrowSource coherenceArrow == occurrence
            && arrowTarget coherenceArrow == normalizePageElementAt
                 (atlasFinalPage paginationValue)
                 (atlasTraceLimit paginationValue) occurrence}
       -> datum:{cellData object | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) occurrence) datum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue) coherenceArrow))
              datum
            == datum })
  -> disjointLaw:(forall leftObject rightObject originObject.
       left:{PageElement scope leftObject | Action.atlasActionElementValid action left}
       -> right:{PageElement scope rightObject | Action.atlasActionElementValid action right}
       -> leftToOrigin:{PageElementArrow scope leftObject originObject | Action.atlasActionArrowValid action leftToOrigin}
       -> rightToOrigin:{PageElementArrow scope rightObject originObject | Action.atlasActionArrowValid action rightToOrigin}
       -> conditions:{() |
            pageElementPage right == pageElementPage left
            && pageElementPosition right /= pageElementPosition left
            && pageElementPage left <= atlasFinalPage paginationValue
            && arrowSource leftToOrigin == left
            && pageElementPage (arrowTarget leftToOrigin) == 0
            && arrowSource rightToOrigin == right
            && arrowTarget rightToOrigin == arrowTarget leftToOrigin}
       -> leftDatum:{cellData leftObject | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) left) leftDatum}
       -> rightDatum:{cellData rightObject | atlasActionAccepts action
            (normalizePageElementAt (atlasFinalPage paginationValue)
              (atlasTraceLimit paginationValue) right) rightDatum}
       -> { proof:() |
            applyInsertion
              (atlasActionMap action
                (normalizePageElementArrowAt
                  (atlasFinalPage paginationValue)
                  (atlasTraceLimit paginationValue) leftToOrigin))
              leftDatum
            /= applyInsertion
                 (atlasActionMap action
                   (normalizePageElementArrowAt
                     (atlasFinalPage paginationValue)
                     (atlasTraceLimit paginationValue) rightToOrigin))
                 rightDatum })
  -> {presentation:AtlasPresentation scope cellData origin final | atlasPresentationPagination presentation == paginationValue
       && atlasPresentationAction presentation == action}
@-}
atlasPresentation
  :: Pagination scope origin final
  -> AtlasDataAction scope cellData
  -> (forall object.
        PageElement scope object -> cellData object -> ())
  -> (forall source middle target.
        PageElementArrow scope middle target
        -> PageElementArrow scope source middle
        -> ()
        -> cellData source
        -> ())
  -> (forall object.
        PageElement scope object
        -> PageElementArrow scope object object
        -> ()
        -> cellData object
        -> ())
  -> (forall leftObject rightObject originObject.
        PageElement scope leftObject
        -> PageElement scope rightObject
        -> PageElementArrow scope leftObject originObject
        -> PageElementArrow scope rightObject originObject
        -> ()
        -> cellData leftObject
        -> cellData rightObject
        -> ())
  -> AtlasPresentation scope cellData origin final
atlasPresentation paginationValue action identityLaw compositionLaw coherenceLaw disjointLaw =
  AtlasPresentation (atlasWithScope paginationValue action identityLaw compositionLaw coherenceLaw disjointLaw)

-- | Final genuine page used by Atlas normalization.
{-@ reflect atlasFinalPage @-}
atlasFinalPage :: Pagination scope origin final -> Natural
atlasFinalPage paginationValue = paginationCardinality paginationValue - 1

-- | Maximum transport-trace length used by Atlas normalization.
{-@ reflect atlasTraceLimit @-}
atlasTraceLimit :: Pagination scope origin final -> Int
atlasTraceLimit paginationValue =
  fromIntegral (paginationCardinality paginationValue)

-- | Recover the pagination underlying an atlas.
{-@ reflect atlasPagination @-}
atlasPagination
  :: Atlas atlasScope scope cellData origin final
  -> Pagination scope origin final
atlasPagination = storedPagination

-- | Recover the finite folio underlying an atlas.
{-@ reflect atlasFolio @-}
{-@ atlasFolio :: value:Atlas atlasScope scope cellData origin final
      -> {pages:Folio origin final |
           pages == Elements.pageElementsFolio (paginationPageElements (atlasPagination value))} @-}
atlasFolio
  :: Atlas atlasScope scope cellData origin final
  -> Folio origin final
atlasFolio value = Elements.pageElementsFolio (atlasPageElements value)

-- | Recover the category of page elements underlying an atlas.
{-@ reflect atlasPageElements @-}
atlasPageElements
  :: Atlas atlasScope scope cellData origin final
  -> PageElements scope origin final
atlasPageElements valueAtlas = paginationPageElements (storedPagination valueAtlas)

-- | The number of genuine pages in the atlas's finite presentation.
{-@ reflect atlasCardinality @-}
atlasCardinality
  :: Atlas atlasScope scope cellData origin final
  -> Natural
atlasCardinality value = paginationCardinality (atlasPagination value)

-- | Collapse a tall occurrence to its last genuine representative.
{-@ normalizeAtlasElement :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:PageElement scope object
      -> {result:PageElement scope object |
           pageElementPage result <= atlasDataFinalPage (storedAtlasData value)
           && pageElementPosition result == pageElementPosition occurrence} @-}
normalizeAtlasElement
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> PageElement scope object
{-@ reflect normalizeAtlasElement @-}
normalizeAtlasElement value =
  normalizePageElementAt
    (atlasDataFinalPage (storedAtlasData value))
    (atlasDataTraceLimit (storedAtlasData value))

-- | Normalize both endpoints of a tall page-element arrow.
{-@ reflect normalizeAtlasArrow @-}
{-@ normalizeAtlasArrow :: value:Atlas atlasScope scope cellData origin final
      -> arrow:PageElementArrow scope source target
      -> {result:PageElementArrow scope source target |
           arrowSource result == normalizeAtlasElement value (arrowSource arrow)
           && arrowTarget result == normalizeAtlasElement value (arrowTarget arrow)} @-}
normalizeAtlasArrow
  :: Atlas atlasScope scope cellData origin final
  -> PageElementArrow scope source target
  -> PageElementArrow scope source target
normalizeAtlasArrow value =
  normalizePageElementArrowAt
    (atlasDataFinalPage (storedAtlasData value))
    (atlasDataTraceLimit (storedAtlasData value))

-- | The stored normalization bounds belong to the retained pagination.
{-@ atlasNormalizationAgrees :: owner:Atlas a s d o f -> source:PageElement s object
      -> {normalizeAtlasElement owner source
           == Elements.normalizePageElement (atlasPageElements owner) source} @-}
atlasNormalizationAgrees :: Atlas a s d o f -> PageElement s object -> ()
atlasNormalizationAgrees (Atlas _ _) _ = ()

{-@ atlasArrowNormalizationAgrees :: owner:Atlas a s d o f -> arrow:PageElementArrow s source target
      -> {normalizeAtlasArrow owner arrow
           == Elements.normalizePageElementArrow (atlasPageElements owner) arrow} @-}
atlasArrowNormalizationAgrees :: Atlas a s d o f -> PageElementArrow s source target -> ()
atlasArrowNormalizationAgrees (Atlas _ _) _ = ()

-- | The owning occurrence has a certified arrow to its normalized representative.
-- ALIGN: ATLAS-NORMALIZATION-ARROW.
{-@ atlasNormalizationArrow :: owner:Atlas a s d o f
      -> source:{PageElement s object | AtlasValidCell owner source}
      -> {arrow:PageElementArrow s object object |
           AtlasValidArrow owner arrow && arrowSource arrow == source
           && arrowTarget arrow == normalizeAtlasElement owner source} @-}
atlasNormalizationArrow :: Atlas a s d o f -> PageElement s object -> PageElementArrow s object object
atlasNormalizationArrow owner source =
  normalizeAtlasElementTraceValid owner source `seq`
    normalizePageElementReachableAt (atlasDataFinalPage (storedAtlasData owner))
      (atlasDataTraceLimit (storedAtlasData owner)) source `seq`
      pageElementArrow source (normalizeAtlasElement owner source)

-- | Retain the owning folio's certificate when entering the stored data
-- action, whose inputs are normalized using this Atlas's pagination bounds.
-- ALIGN: ATLAS-TRACE-VALID-NORMALIZATION.
{-@ normalizeAtlasElementTraceValid :: owner:Atlas atlasScope scope cellData origin final
      -> occurrence:{PageElement scope object |
           Elements.pageElementTraceValid (atlasPageElements owner) occurrence}
      -> {Elements.pageElementTraceValid (atlasPageElements owner) (normalizeAtlasElement owner occurrence)} @-}
normalizeAtlasElementTraceValid
  :: Atlas atlasScope scope cellData origin final -> PageElement scope object -> ()
normalizeAtlasElementTraceValid owner occurrence =
  storedAtlasData owner `seq` paginationCardinality (storedPagination owner) `seq`
    Elements.pageElementTraceValidNormalize (atlasPageElements owner) occurrence

-- ALIGN: ATLAS-ARROW-TRACE-VALID-NORMALIZATION.
{-@ normalizeAtlasArrowTraceValid :: owner:Atlas atlasScope scope cellData origin final
      -> arrow:{PageElementArrow scope source target |
           Elements.pageElementTraceValid (atlasPageElements owner) (arrowSource arrow)
           && Elements.pageElementTraceValid (atlasPageElements owner) (arrowTarget arrow)}
      -> {Elements.pageElementTraceValid (atlasPageElements owner) (arrowSource (normalizeAtlasArrow owner arrow))
           && Elements.pageElementTraceValid (atlasPageElements owner) (arrowTarget (normalizeAtlasArrow owner arrow))} @-}
normalizeAtlasArrowTraceValid
  :: Atlas atlasScope scope cellData origin final -> PageElementArrow scope source target -> ()
normalizeAtlasArrowTraceValid owner arrow =
  normalizeAtlasElementTraceValid owner (arrowSource arrow) `seq`
    normalizeAtlasElementTraceValid owner (arrowTarget arrow)

-- | The idempotent pagination endomorphism selecting the finite
-- representatives used by this atlas.
-- ALIGN: ATLAS-COHERENCE-RAW-ACTION.
{-@ atlasCoherence :: owner:Atlas a s d o f -> {result:PaginationMorphism s s |
      mapPaginationObject result == normalizeSomeAtlasElement owner} @-}
atlasCoherence
  :: Atlas atlasScope scope cellData origin final
  -> PaginationMorphism scope scope
atlasCoherence (Atlas pages _) = paginationCoherence pages

{-@ predicate AtlasValidCell A X = Elements.pageElementTraceValid (atlasPageElements A) X @-}
{-@ predicate AtlasValidArrow A H = AtlasValidCell A (arrowSource H) && AtlasValidCell A (arrowTarget H) @-}

-- | Membership in the normalized cell carrier.
{-@ reflect atlasAcceptsDatum @-}
-- ALIGN: ATLAS-DATUM-MEMBERSHIP.
atlasAcceptsDatum
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object -> cellData object -> Bool
atlasAcceptsDatum value occurrence datum =
  atlasActionAccepts (atlasActionData (storedAtlasData value))
    (normalizeAtlasElement value occurrence) datum

-- | Observe membership through the retained presentation without unpacking it
-- at a specialized dependent carrier in client proofs.
-- ALIGN: ATLAS-DESCRIPTION-MEMBERSHIP.
{-@ atlasDescriptionMembership :: value:Atlas a s d o f
      -> occurrence:PageElement s object -> datum:d object
      -> {atlasAcceptsDatum value occurrence datum ==
           atlasMembershipAccepts (atlasActionMembership (atlasPresentationAction (atlasDescription value)))
             (normalizeAtlasElement value occurrence) datum} @-}
atlasDescriptionMembership :: Atlas a s d o f -> PageElement s object -> d object -> ()
atlasDescriptionMembership _ _ _ = ()

-- ALIGN: ATLAS-DATUM-MEMBERSHIP-NORMALIZATION.
{-@ atlasAcceptsDatumNormalized :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:PageElement scope object -> datum:cellData object
      -> {atlasAcceptsDatum value (normalizeAtlasElement value occurrence) datum
           == atlasAcceptsDatum value occurrence datum} @-}
atlasAcceptsDatumNormalized
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object -> cellData object -> ()
atlasAcceptsDatumNormalized value occurrence _ =
  normalizePageElementIdempotentAt (atlasDataFinalPage (storedAtlasData value))
    (atlasDataTraceLimit (storedAtlasData value)) occurrence

-- | Retrieve the dominion carried by a page element.
--
-- The occurrence is normalized before the supplied action is evaluated, so
-- the tall-stability equation
--
-- @
-- atlasDataAt value x
--   = atlasDataAt value (normalizeAtlasElement value x)
-- @
--
-- holds by construction, up to extensional equality of 'Dominion' values.
{-@ opaque-reflect atlasDataAt @-}
{-@ atlasDataAt :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:{PageElement scope object | AtlasValidCell value occurrence}
      -> {result:Dominion ({datum:cellData object | atlasAcceptsDatum value occurrence datum}) |
           result == atlasActionDataAt (atlasPresentationAction (atlasDescription value))
             (normalizeAtlasElement value occurrence)} @-}
-- ALIGN: ATLAS-MEMBERSHIP-RANK-INTERPRETATION.
-- ALIGN: ATLAS-MEMBERSHIP-UNRANK-INTERPRETATION.
atlasDataAt
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> Dominion (cellData object)
atlasDataAt value occurrence =
  normalizeAtlasElementTraceValid value occurrence `seq` atlasActionDataAt
    (atlasActionData (storedAtlasData value))
    (normalizeAtlasElement value occurrence)

-- | Apply the atlas data assignment to a page-element arrow.
--
-- The arrow is normalized before the supplied action is evaluated.  The
-- checked canonical action preserves identities and composition.  Together
-- with normalization preserving those operations, that makes this full
-- tall-spine action functorial and constant on the padded tail.
{-@ mapAtlasData :: value:Atlas atlasScope scope cellData origin final
      -> arrow:{PageElementArrow scope source target | AtlasValidArrow value arrow}
      -> DomanialInsertion
           ({datum:cellData source | atlasAcceptsDatum value (arrowSource arrow) datum})
           ({datum:cellData target | atlasAcceptsDatum value (arrowTarget arrow) datum}) @-}
-- ALIGN: ATLAS-MEMBERSHIP-MAP-INTERPRETATION.
-- ALIGN: ATLAS-MEMBERSHIP-PREIMAGE-INTERPRETATION.
mapAtlasData
  :: Atlas atlasScope scope cellData origin final
  -> PageElementArrow scope source target
  -> DomanialInsertion (cellData source) (cellData target)
{-@ reflect mapAtlasData @-}
mapAtlasData value pageArrow =
  normalizeAtlasArrowTraceValid value pageArrow `seq` atlasActionMap
    (atlasActionData (storedAtlasData value))
    (normalizeAtlasArrow value pageArrow)

-- | Observe the entire stored insertion through the retained presentation.
{-@ atlasDescriptionMap :: value:Atlas a s d o f
      -> arrow:{PageElementArrow s source target | AtlasValidArrow value arrow}
      -> {mapAtlasData value arrow ==
           atlasActionMap (atlasPresentationAction (atlasDescription value))
             (normalizeAtlasArrow value arrow)} @-}
atlasDescriptionMap :: Atlas a s d o f -> PageElementArrow s source target -> ()
atlasDescriptionMap value arrow = normalizeAtlasArrowTraceValid value arrow

-- | Normalizing an arrow again preserves both directions of its data insertion.
-- ALIGN: ATLAS-DATA-MAP-NORMALIZATION.
{-@ mapAtlasDataNormalized :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target | AtlasValidArrow owner arrow}
      -> {mapAtlasData owner (normalizeAtlasArrow owner arrow) == mapAtlasData owner arrow} @-}
mapAtlasDataNormalized :: Atlas a s d o f -> PageElementArrow s source target -> ()
mapAtlasDataNormalized owner arrow =
  normalizeAtlasArrowTraceValid owner arrow `seq`
    normalizePageElementArrowIdempotentAt (atlasDataFinalPage (storedAtlasData owner))
      (atlasDataTraceLimit (storedAtlasData owner)) arrow

-- | The data-layer action from an occurrence to its normalized
-- representative.
--
-- The checked tall-coherence law makes this extensionally the identity
-- insertion.  It is the data component of the Atlas's normalization
-- idempotent. Constructing the identity directly retains the same membership
-- predicate on both ends; 'atlasDataCoherenceAgrees' checks its forward action
-- against the stored normalization arrow.
{-@ atlasDataCoherence :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:PageElement scope object
      -> DomanialInsertion
           ({datum:cellData object | atlasAcceptsDatum value occurrence datum})
           ({datum:cellData object | atlasAcceptsDatum value occurrence datum}) @-}
atlasDataCoherence
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> DomanialInsertion (cellData object) (cellData object)
{-@ reflect atlasDataCoherence @-}
-- ALIGN: ATLAS-DATA-COHERENCE-INSERTION.
atlasDataCoherence _ _ = identityInsertion

-- ALIGN: ATLAS-DATA-COHERENCE-AGREEMENT.
{-@ atlasDataCoherenceAgrees :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:{PageElement scope object | AtlasValidCell value occurrence}
      -> arrow:{PageElementArrow scope object object | AtlasValidArrow value arrow && arrowSource arrow == occurrence && arrowTarget arrow == normalizeAtlasElement value occurrence}
      -> datum:{cellData object | atlasAcceptsDatum value occurrence datum}
      -> {applyInsertion (atlasDataCoherence value occurrence) datum
           == applyInsertion (mapAtlasData value arrow) datum} @-}
atlasDataCoherenceAgrees
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object -> PageElementArrow scope object object
  -> cellData object -> ()
atlasDataCoherenceAgrees value occurrence arrow datum =
  identityInsertionApply datum `seq` atlasCoherenceWitness value occurrence arrow datum

-- | Normalize a datum by applying the data component of Atlas coherence.
--
-- The checked tall-coherence law makes this operation pointwise equal to the
-- identity.
{-@ normalizeAtlasDatum :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:PageElement scope object
      -> {datum:cellData object | atlasAcceptsDatum value occurrence datum}
      -> {datum:cellData object | atlasAcceptsDatum value occurrence datum} @-}
normalizeAtlasDatum
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> cellData object
  -> cellData object
normalizeAtlasDatum value occurrence =
  applyInsertion (atlasDataCoherence value occurrence)

-- | Reuse the checked laws retained by an Atlas. These eliminators keep
-- derived constructions proof-bearing instead of asking them to resupply
-- opaque unit callbacks.
-- ALIGN: ATLAS-IDENTITY-WITNESS.
{-@ atlasIdentityWitness
      :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:{PageElement scope object | AtlasValidCell value occurrence} -> datum:{cellData object | atlasAcceptsDatum value occurrence datum}
      -> {applyInsertion (mapAtlasData value (identityPageElementArrow occurrence)) datum == datum} @-}
atlasIdentityWitness
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> cellData object
  -> ()
atlasIdentityWitness value occurrence datum =
  atlasDataIdentityLaw (storedAtlasData value) occurrence datum

-- ALIGN: ATLAS-COMPOSITION-WITNESS.
{-@ atlasCompositionWitness
      :: value:Atlas atlasScope scope cellData origin final
      -> second:{PageElementArrow scope middle target | AtlasValidArrow value second}
      -> first:{PageElementArrow scope source middle | AtlasValidArrow value first && arrowTarget first == arrowSource second}
      -> datum:{cellData source | atlasAcceptsDatum value (arrowSource first) datum}
      -> {applyInsertion (mapAtlasData value (composePageElementArrows second first)) datum
           == applyInsertion (mapAtlasData value second)
                (applyInsertion (mapAtlasData value first) datum)} @-}
atlasCompositionWitness
  :: Atlas atlasScope scope cellData origin final
  -> PageElementArrow scope middle target
  -> PageElementArrow scope source middle
  -> cellData source
  -> ()
atlasCompositionWitness value second first datum =
  atlasDataCompositionLaw (storedAtlasData value) second first datum

-- ALIGN: ATLAS-COHERENCE-WITNESS.
{-@ atlasCoherenceWitness
      :: value:Atlas atlasScope scope cellData origin final
      -> occurrence:{PageElement scope object | AtlasValidCell value occurrence}
      -> coherenceArrow:{PageElementArrow scope object object | AtlasValidArrow value coherenceArrow && arrowSource coherenceArrow == occurrence
           && arrowTarget coherenceArrow == normalizeAtlasElement value occurrence}
      -> datum:{cellData object | atlasAcceptsDatum value occurrence datum}
      -> {applyInsertion (mapAtlasData value coherenceArrow) datum == datum} @-}
atlasCoherenceWitness
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> PageElementArrow scope object object
  -> cellData object
  -> ()
atlasCoherenceWitness value occurrence coherenceArrow datum =
  atlasDataCoherenceLaw (storedAtlasData value) occurrence coherenceArrow datum

-- ALIGN: ATLAS-DISJOINT-WITNESS.
{-@ atlasDisjointWitness
      :: value:Atlas atlasScope scope cellData origin final
      -> left:{PageElement scope leftObject | AtlasValidCell value left} -> right:{PageElement scope rightObject | AtlasValidCell value right}
      -> leftToOrigin:{PageElementArrow scope leftObject originObject | AtlasValidArrow value leftToOrigin}
      -> rightToOrigin:{PageElementArrow scope rightObject originObject | AtlasValidArrow value rightToOrigin && pageElementPage right == pageElementPage left
           && pageElementPosition right /= pageElementPosition left
           && arrowSource leftToOrigin == left
           && pageElementPage (arrowTarget leftToOrigin) == 0
           && arrowSource rightToOrigin == right
           && arrowTarget rightToOrigin == arrowTarget leftToOrigin}
      -> leftDatum:{cellData leftObject | atlasAcceptsDatum value left leftDatum} -> rightDatum:{cellData rightObject | atlasAcceptsDatum value right rightDatum}
      -> {applyInsertion (mapAtlasData value leftToOrigin) leftDatum
           /= applyInsertion (mapAtlasData value rightToOrigin) rightDatum} @-}
atlasDisjointWitness
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope leftObject
  -> PageElement scope rightObject
  -> PageElementArrow scope leftObject originObject
  -> PageElementArrow scope rightObject originObject
  -> cellData leftObject
  -> cellData rightObject
  -> ()
atlasDisjointWitness value left right leftToOrigin rightToOrigin leftDatum rightDatum =
  let stored = storedAtlasData value
      finalPage = atlasDataFinalPage stored
      traceLimit = atlasDataTraceLimit stored
      normalizedLeft = normalizeAtlasElement value left
      normalizedRight = normalizeAtlasElement value right
      normalizedLeftArrow = normalizeAtlasArrow value leftToOrigin
      normalizedRightArrow = normalizeAtlasArrow value rightToOrigin
  in normalizeAtlasElementTraceValid value left `seq`
     normalizeAtlasElementTraceValid value right `seq`
     normalizeAtlasArrowTraceValid value leftToOrigin `seq`
     normalizeAtlasArrowTraceValid value rightToOrigin `seq`
     normalizePageElementArrowIdempotentAt finalPage traceLimit leftToOrigin `seq`
     normalizePageElementArrowIdempotentAt finalPage traceLimit rightToOrigin `seq`
     atlasAcceptsDatumNormalized value left leftDatum `seq`
     atlasAcceptsDatumNormalized value right rightDatum `seq`
     mapAtlasData value leftToOrigin `seq`
     mapAtlasData value rightToOrigin `seq`
     atlasDataDisjointLaw stored normalizedLeft normalizedRight normalizedLeftArrow normalizedRightArrow leftDatum rightDatum

-- | Eliminate the carrier of the @n@th page chain. Pages at or above the
-- Atlas cardinality are the padded copies of the final genuine chain.
withAtlasPageChain
  :: Atlas atlasScope scope cellData origin final
  -> Natural
  -> (forall page. Chain page -> result)
  -> result
withAtlasPageChain valueAtlas = withPageAt (atlasFolio valueAtlas)

{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect pageElement @-}

-- | Project the exact dependent cell selected by the owner's native
-- lookup. A scalar trace alone leaves the original payload undetermined.
-- ALIGN: ATLAS-PAGE-CELL-LOOKUP.
-- ALIGN: ATLAS-PAGE-CELL-PAYLOAD.
-- ALIGN: ATLAS-PAGE-CELL-OWNED.
{-@ atlasPageCell
      :: valueAtlas:Atlas atlasScope scope cellData origin final
      -> index:{PageElementIndex scope |
           pageElementIndex (atlasPageElements valueAtlas)
               (Elements.pageElementIndexPage index) (Elements.pageElementIndexPosition index) == Just index
           && Elements.pageElementIndexOrigin index
             == Elements.originPageElement (atlasPageElements valueAtlas)
           && Elements.folioTraceLookup (Elements.pageElementsFolio (atlasPageElements valueAtlas))
                (Elements.pageElementIndexPage index) (Elements.pageElementIndexPosition index)
                == Just (Elements.pageElementIndexTrace index)}
      -> {element:SomePageElement scope |
           element == pageElement index
           && pageElementLookupResult (pageElementIndex (atlasPageElements valueAtlas)
                (Elements.pageElementIndexPage index) (Elements.pageElementIndexPosition index)) == Just element
           && somePageElementTrace element == Elements.pageElementIndexTrace index
           && somePageElementPrecedes element
             (Elements.originPageElement (atlasPageElements valueAtlas))
           && somePageElementTransported element
             (Elements.originPageElement (atlasPageElements valueAtlas))
           && somePageElementPage element == Elements.pageElementIndexPage index
           && somePageElementPosition element == Elements.pageElementIndexPosition index
           && len (somePageElementTrace element) == Elements.pageElementIndexPage index + 1
           && traceStartsWith (Elements.pageElementIndexPosition index) (somePageElementTrace element)
           && Elements.somePageElementTraceValid (atlasPageElements valueAtlas) element} @-}
atlasPageCell
  :: Atlas atlasScope scope cellData origin final
  -> PageElementIndex scope
  -> SomePageElement scope
atlasPageCell _ index = Elements.pageElement index

-- | The unique origin cell of an Atlas.
-- ALIGN: ATLAS-ORIGIN-CELL-PAYLOAD.
{-@ atlasOriginCell
      :: valueAtlas:Atlas atlasScope scope cellData origin final
      -> {element:SomePageElement scope |
           element == Elements.originPageElement (atlasPageElements valueAtlas)} @-}
atlasOriginCell
  :: Atlas atlasScope scope cellData origin final
  -> SomePageElement scope
atlasOriginCell valueAtlas = Elements.originPageElement (atlasPageElements valueAtlas)

-- | Compare two cells after transporting them to their common earliest page.
-- Inputs on the padded tail are normalized before comparison.
atlasElementLT
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope leftObject
  -> PageElement scope rightObject
  -> Bool
atlasElementLT valueAtlas left right =
  let normalizedLeft = normalizeAtlasElement valueAtlas left
      normalizedRight = normalizeAtlasElement valueAtlas right
      commonPage = min
        (pageElementPage normalizedLeft)
        (pageElementPage normalizedRight)
  in case
      ( positionAtPage commonPage normalizedLeft
      , positionAtPage commonPage normalizedRight
      ) of
        (Just leftPosition, Just rightPosition) ->
          ordinalLT leftPosition rightPosition
        _ -> False

-- | Pointwise idempotence of the Atlas coherence map.
-- ALIGN: ATLAS-COHERENCE-IDEMPOTENT.
{-@ atlasCoherenceIdempotent :: owner:Atlas a s d o f
      -> source:PageElement s object
      -> {normalizeAtlasElement owner (normalizeAtlasElement owner source)
           == normalizeAtlasElement owner source} @-}
atlasCoherenceIdempotent
  :: Atlas atlasScope scope cellData origin final
  -> PageElement scope object
  -> ()
atlasCoherenceIdempotent owner =
  normalizePageElementIdempotentAt (atlasDataFinalPage (storedAtlasData owner))
    (atlasDataTraceLimit (storedAtlasData owner))

-- | Normalize an occurrence while retaining its hidden cell identity.
-- ALIGN: ATLAS-RAW-OBJECT-NORMALIZATION.
{-@ reflect normalizeSomeAtlasElement @-}
normalizeSomeAtlasElement :: Atlas a s d o f -> SomePageElement s -> SomePageElement s
normalizeSomeAtlasElement owner =
  normalizeSomePageElementAt
    (atlasDataFinalPage (storedAtlasData owner))
    (atlasDataTraceLimit (storedAtlasData owner))

-- | The existential observation retains the exact normalized typed occurrence.
-- ALIGN: ATLAS-RAW-OBJECT-NORMALIZATION-RETAINS.
{-@ normalizeSomeAtlasElementRetains :: owner:Atlas a s d o f -> source:PageElement s object
      -> {normalizeSomeAtlasElement owner (SomePageElement source) == SomePageElement (normalizeAtlasElement owner source)} @-}
normalizeSomeAtlasElementRetains :: Atlas a s d o f -> PageElement s object -> ()
normalizeSomeAtlasElementRetains _ _ = ()
