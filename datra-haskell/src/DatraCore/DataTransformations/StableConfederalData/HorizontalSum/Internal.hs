{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=12" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Day convolution and the separate syntax used for Atlas presentations.
module HorizontalSum.Internal
  ( HorizontalSumValues, HorizontalSumValue
  , horizontalSumValue, horizontalSum, (|+|), horizontalSumHom
  , HorizontalSumGenerators, HorizontalSumGenerator (..), Survey (..)
  , horizontalSumGenerator, horizontalSumGenerators
  , presentHorizontalSum
  , HorizontalSumLookup (..), OfficeLookup (..), SurveyLookups (..)
  , lookupInSurvey, lookupInReports
  , HorizontalSumObserver, horizontalSumObserver, horizontalSumLeft, horizontalSumRight
  , withHorizontalSumValue, horizontalSumObserverLookup
  ) where

import AtlasConfederation
  ( AtlasConfederation, MergedAtlasConfederationScope, mergeAtlasConfederationHoms
  , AtlasConfederationHom, AtlasConfederationObject
  , composeAtlasConfederationHoms, identityAtlasConfederationHom
  , atlasConfederationHomRightIdentity, atlasConfederationHomAssociativity )
import Data.Kind (Type)
#ifdef DATRA_LIQUID
import AtlasConfederation (atlasConfederationWitness, targetAtlasConfederationWitness)
#endif
import StableConfederalData.Presheaf
  ( StableConfederalData, StableConfederalDataHom, StableConfederalDataValue
  , PathIso (..), directPath, mapStableConfederalData
  , stableConfederalData, stableConfederalDataHom, mapStableConfederalDataHom )

data HorizontalSumValues (left :: Type) (right :: Type)
data HorizontalSumGenerators (left :: Type) (right :: Type)

-- | A chosen presentation retains both families, the survey and its two reports.
data Survey l r x a i b j = Survey
  (AtlasConfederation a i) (AtlasConfederation b j)
  (AtlasConfederationHom x (AtlasConfederationObject (MergedAtlasConfederationScope a b) (Either i j)))
  (StableConfederalDataValue l (AtlasConfederationObject a i))
  (StableConfederalDataValue r (AtlasConfederationObject b j))

type role HorizontalSumGenerator nominal nominal nominal
data HorizontalSumGenerator l r x where
  HorizontalSumGenerator :: Survey l r x a i b j -> HorizontalSumGenerator l r x

type instance StableConfederalDataValue (HorizontalSumGenerators l r) x =
  HorizontalSumGenerator l r x

-- | Only the lookup-invariant observer may eliminate a Day value.
type role HorizontalSumValue nominal nominal nominal
data HorizontalSumValue l r x = Day (HorizontalSumGenerator l r x)

type instance StableConfederalDataValue (HorizontalSumValues l r) x =
  HorizontalSumValue l r x

{-@ reflect presentHorizontalSum @-}
presentHorizontalSum :: HorizontalSumGenerator l r x -> HorizontalSumValue l r x
presentHorizontalSum = Day

{-@ reflect horizontalSumGenerator @-}
horizontalSumGenerator
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> StableConfederalDataValue
       left (AtlasConfederationObject leftScope leftIndex)
  -> StableConfederalDataValue
       right (AtlasConfederationObject rightScope rightIndex)
  -> HorizontalSumGenerator
       left
       right
       (AtlasConfederationObject
         (MergedAtlasConfederationScope leftScope rightScope)
         (Either leftIndex rightIndex))
horizontalSumGenerator left right x y =
  HorizontalSumGenerator (Survey left right identityAtlasConfederationHom x y)

-- | Present the two reports with the identity survey.
-- ALIGN: HOR-SUM-INTRO.
{-@ reflect horizontalSumValue @-}
horizontalSumValue
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> StableConfederalDataValue
       left (AtlasConfederationObject leftScope leftIndex)
  -> StableConfederalDataValue
       right (AtlasConfederationObject rightScope rightIndex)
  -> HorizontalSumValue
       left
       right
       (AtlasConfederationObject
         (MergedAtlasConfederationScope leftScope rightScope)
         (Either leftIndex rightIndex))
horizontalSumValue l r x y = presentHorizontalSum (horizontalSumGenerator l r x y)

{-@ reflect reindexGenerator @-}
-- ALIGN: HOR-SUM-RAW-REINDEX.
reindexGenerator :: AtlasConfederationHom a b -> HorizontalSumGenerator l r b -> HorizontalSumGenerator l r a
reindexGenerator f (HorizontalSumGenerator (Survey l r survey x y)) =
  HorizontalSumGenerator (Survey l r (composeAtlasConfederationHoms survey f) x y)

-- ALIGN: HOR-SUM-IDENTITY.
{-@ ple generatorIdentity @-}
{-@ reflect generatorIdentity @-}
{-@ generatorIdentity :: p:HorizontalSumGenerator l r a
      -> {reindexGenerator identityAtlasConfederationHom p == p} @-}
generatorIdentity :: HorizontalSumGenerator l r a -> ()
generatorIdentity (HorizontalSumGenerator (Survey _ _ survey _ _)) = atlasConfederationHomRightIdentity survey

-- ALIGN: HOR-SUM-COMPOSITION.
{-@ ple generatorComposition @-}
{-@ reflect generatorComposition @-}
{-@ generatorComposition :: g:AtlasConfederationHom b c -> f:AtlasConfederationHom a b
      -> p:HorizontalSumGenerator l r c
      -> {reindexGenerator (composeAtlasConfederationHoms g f) p ==
          reindexGenerator f (reindexGenerator g p)} @-}
generatorComposition :: AtlasConfederationHom b c -> AtlasConfederationHom a b
  -> HorizontalSumGenerator l r c -> ()
generatorComposition g f (HorizontalSumGenerator (Survey _ _ survey _ _)) =
  atlasConfederationHomAssociativity survey g f

-- The raw presentation and the sealed Day value use the very same action.
-- Resolve the associated carrier at a fixed object, with both inverse laws.
data DayEncoding v l r = DayEncoding (StableConfederalData l) (StableConfederalData r)
  (forall x. PathIso (HorizontalSumGenerator l r x) (StableConfederalDataValue v x))

{-@ reflect dayIso @-}
dayIso :: DayEncoding v l r -> PathIso (HorizontalSumGenerator l r x) (StableConfederalDataValue v x)
dayIso (DayEncoding _ _ iso) = iso

-- ALIGN: HOR-SUM-ENCODE-REINDEX.
{-@ reflect reindexDay @-}
reindexDay :: DayEncoding v l r -> AtlasConfederationHom a b
  -> StableConfederalDataValue v b -> StableConfederalDataValue v a
reindexDay rep f p = packPath (dayIso rep) (reindexGenerator f (unpackPath (dayIso rep) p))

{-@ ple dayIdentity @-}
{-@ reflect dayIdentity @-}
{-@ dayIdentity :: rep:DayEncoding v l r -> p:StableConfederalDataValue v x
      -> {reindexDay rep identityAtlasConfederationHom p == p} @-}
dayIdentity :: DayEncoding v l r -> StableConfederalDataValue v x -> ()
dayIdentity rep p =
  generatorIdentity (unpackPath (dayIso rep) p) `seq` recoverValue (dayIso rep) p

{-@ ple dayComposition @-}
{-@ reflect dayComposition @-}
{-@ dayComposition :: rep:DayEncoding v l r -> g:AtlasConfederationHom b c -> f:AtlasConfederationHom a b
      -> p:StableConfederalDataValue v c
      -> {reindexDay rep (composeAtlasConfederationHoms g f) p == reindexDay rep f (reindexDay rep g p)} @-}
dayComposition :: DayEncoding v l r -> AtlasConfederationHom b c -> AtlasConfederationHom a b
  -> StableConfederalDataValue v c -> ()
dayComposition rep g f p =
  let raw = unpackPath (dayIso rep) p
  in generatorComposition g f raw `seq` recoverPath (dayIso rep) (reindexGenerator g raw)

-- ALIGN: HOR-SUM-ENCODE.
{-@ reflect dayAction @-}
dayAction :: DayEncoding v l r -> StableConfederalData v
dayAction rep = stableConfederalData (reindexDay rep) (dayIdentity rep) (dayComposition rep)

{-@ reflect generatorIso @-}
generatorIso :: PathIso (HorizontalSumGenerator l r x)
  (StableConfederalDataValue (HorizontalSumGenerators l r) x)
generatorIso = directPath

-- | The raw action for geometry that retains a choice of presentation.
{-@ reflect horizontalSumGenerators @-}
horizontalSumGenerators :: StableConfederalData l -> StableConfederalData r
  -> StableConfederalData (HorizontalSumGenerators l r)
horizontalSumGenerators l r = dayAction (DayEncoding l r generatorIso)

{-@ ple sealedIso @-}
{-@ reflect sealedIso @-}
sealedIso :: PathIso (HorizontalSumGenerator l r x) (HorizontalSumValue l r x)
sealedIso = PathIso Day (\(Day p) -> p) (\_ -> ()) (\(Day _) -> ())

{-@ reflect valueIso @-}
valueIso :: PathIso (HorizontalSumGenerator l r x) (StableConfederalDataValue (HorizontalSumValues l r) x)
valueIso = sealedIso

{-@ reflect dayValues @-}
dayValues :: StableConfederalData l -> StableConfederalData r -> DayEncoding (HorizontalSumValues l r) l r
dayValues l r = DayEncoding l r valueIso

-- | Day convolution extending Atlas horizontal sum to stable confederal data.
-- ALIGN: HOR-SUM-ACTION.
-- ALIGN: HOR-SUM-LOOKUP.
-- ALIGN: HOR-SUM-OBSERVE.
-- ALIGN: HOR-SUM-OBSERVE-LOOKUP.
-- ALIGN: HOR-SUM-COHERENCE.
-- ALIGN: HOR-SUM-LEFT-UNIT.
-- ALIGN: HOR-SUM-RIGHT-UNIT.
{-@ inline horizontalSum @-}
horizontalSum :: StableConfederalData l -> StableConfederalData r
  -> StableConfederalData (HorizontalSumValues l r)
horizontalSum l r = dayAction (dayValues l r)

-- | Infix form of 'horizontalSum'.
infixr 6 |+|

-- ALIGN: HOR-SUM-BIFUNCTOR.
(|+|)
  :: StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalData (HorizontalSumValues left right)
(|+|) = horizontalSum

{-@ reflect mapGenerator @-}
-- ALIGN: HOR-SUM-RAW-MAP.
mapGenerator :: StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> HorizontalSumGenerator a b x -> HorizontalSumGenerator c d x
mapGenerator f g (HorizontalSumGenerator (Survey l r survey x y)) =
  HorizontalSumGenerator (Survey l r survey (mapStableConfederalDataHom f x) (mapStableConfederalDataHom g y))

{-@ ple generatorNaturality @-}
{-@ reflect generatorNaturality @-}
{-@ generatorNaturality :: f:StableConfederalDataHom a c -> g:StableConfederalDataHom b d
      -> u:AtlasConfederationHom x y -> p:HorizontalSumGenerator a b y
      -> {mapGenerator f g (reindexGenerator u p) == reindexGenerator u (mapGenerator f g p)} @-}
generatorNaturality :: StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> AtlasConfederationHom x y -> HorizontalSumGenerator a b y -> ()
generatorNaturality _ _ _ (HorizontalSumGenerator (Survey _ _ _ _ _)) = ()

-- ALIGN: HOR-SUM-ENCODE-MAP.
{-@ reflect mapDay @-}
mapDay :: DayEncoding v a b -> DayEncoding w c d
  -> StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> StableConfederalDataValue v x -> StableConfederalDataValue w x
mapDay src tgt f g p = packPath (dayIso tgt) (mapGenerator f g (unpackPath (dayIso src) p))

-- ALIGN: HOR-SUM-ENCODE-SQUARE.
{-@ ple dayNaturality @-}
{-@ reflect dayNaturality @-}
{-@ dayNaturality :: src:DayEncoding v a b -> tgt:DayEncoding w c d
      -> f:StableConfederalDataHom a c -> g:StableConfederalDataHom b d
      -> u:AtlasConfederationHom x y -> p:StableConfederalDataValue v y
      -> {mapDay src tgt f g (mapStableConfederalData (dayAction src) u p)
            == mapStableConfederalData (dayAction tgt) u (mapDay src tgt f g p)} @-}
dayNaturality :: DayEncoding v a b -> DayEncoding w c d
  -> StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> AtlasConfederationHom x y -> StableConfederalDataValue v y -> ()
dayNaturality src tgt f g u p =
  let raw = unpackPath (dayIso src) p
  in recoverPath (dayIso src) (reindexGenerator u raw) `seq`
     recoverPath (dayIso tgt) (mapGenerator f g raw) `seq`
     generatorNaturality f g u raw

{-@ reflect dayHom @-}
{-@ dayHom :: src:DayEncoding v a b -> tgt:DayEncoding w c d
      -> StableConfederalDataHom a c -> StableConfederalDataHom b d
      -> {h:StableConfederalDataHom v w |
           stableConfederalDataCompatible h && not (stableConfederalDataUnit h) &&
           stableConfederalDataSource h == Just (dayAction src) &&
           stableConfederalDataTarget h == Just (dayAction tgt)} @-}
dayHom :: DayEncoding v a b -> DayEncoding w c d
  -> StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> StableConfederalDataHom v w
dayHom src tgt f g =
  stableConfederalDataHom (dayAction src) (dayAction tgt)
    (mapDay src tgt f g) (dayNaturality src tgt f g)

#ifdef DATRA_LIQUID
data ConfederalObject where
  ConfederalObject :: StableConfederalData v -> ConfederalObject
#endif

{-@ predicate BetweenConfederalActions S T H =
      stableConfederalDataCompatible H &&
      (stableConfederalDataUnit H => ConfederalObject S == ConfederalObject T) &&
      (not (stableConfederalDataUnit H) =>
        (stableConfederalDataSource H == Just S && stableConfederalDataTarget H == Just T)) @-}

-- | Apply the two transformations at the actual families of the reports.
-- ALIGN: HOR-SUM-HOM.
-- ALIGN: HOR-SUM-OBSERVE-MAP.
-- ALIGN: HOR-SUM-TENSOR-MAP.
-- ALIGN: HOR-SUM-STORED-MAP.
-- ALIGN: HOR-SUM-ENCODE-ARROW.
{-@ reflect horizontalSumHom @-}
{-@ horizontalSumHom :: a:StableConfederalData v -> b:StableConfederalData w
      -> c:StableConfederalData s -> d:StableConfederalData t
      -> {f:StableConfederalDataHom v s | BetweenConfederalActions a c f}
      -> {g:StableConfederalDataHom w t | BetweenConfederalActions b d g}
      -> {h:StableConfederalDataHom (HorizontalSumValues v w) (HorizontalSumValues s t) |
           stableConfederalDataCompatible h && not (stableConfederalDataUnit h) &&
           stableConfederalDataSource h == Just (horizontalSum a b) &&
           stableConfederalDataTarget h == Just (horizontalSum c d)} @-}
horizontalSumHom :: StableConfederalData a -> StableConfederalData b
  -> StableConfederalData c -> StableConfederalData d
  -> StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> StableConfederalDataHom (HorizontalSumValues a b) (HorizontalSumValues c d)
horizontalSumHom a b c d f g = dayHom (dayValues a b) (dayValues c d) f g

-- | A report and the actual arrow selected to look it up.
{-@ data OfficeLookup v a i c k = OfficeLookup
      { officeBefore :: AtlasConfederation a i
      , officeAfter :: AtlasConfederation c k
      , officeArrow :: {f:AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k) |
                          FamilyBetween officeBefore officeAfter f}
      , officeReport :: StableConfederalDataValue v (AtlasConfederationObject c k)
      } @-}
data OfficeLookup v a i c k = OfficeLookup
  (AtlasConfederation a i) (AtlasConfederation c k)
  (AtlasConfederationHom (AtlasConfederationObject a i) (AtlasConfederationObject c k))
  (StableConfederalDataValue v (AtlasConfederationObject c k))

-- | The same two lookups serve both presentations. Either may be an identity.
data SurveyLookups l r x a i b j c k d m = SurveyLookups
  (AtlasConfederationHom x (AtlasConfederationObject (MergedAtlasConfederationScope a b) (Either i j)))
  (OfficeLookup l a i c k) (OfficeLookup r b j d m)

type role HorizontalSumLookup nominal nominal nominal
data HorizontalSumLookup l r x where
  HorizontalSumLookup :: SurveyLookups l r x a i b j c k d m -> HorizontalSumLookup l r x

{-@ reflect lookupInSurvey @-}
lookupInSurvey :: HorizontalSumLookup l r x -> HorizontalSumGenerator l r x
lookupInSurvey (HorizontalSumLookup (SurveyLookups u (OfficeLookup ls lt f x) (OfficeLookup rs rt g y))) =
  HorizontalSumGenerator (Survey lt rt
    (composeAtlasConfederationHoms (mergeAtlasConfederationHoms ls rs lt rt f g) u) x y)

{-@ reflect lookupInReports @-}
lookupInReports :: StableConfederalData l -> StableConfederalData r
  -> HorizontalSumLookup l r x -> HorizontalSumGenerator l r x
lookupInReports l r (HorizontalSumLookup (SurveyLookups u (OfficeLookup ls _ f x) (OfficeLookup rs _ g y))) =
  HorizontalSumGenerator (Survey ls rs u (mapStableConfederalData l f x) (mapStableConfederalData r g y))

{-@ predicate DayLookup L R H M = H (lookupInSurvey M) == H (lookupInReports L R M) @-}
type role HorizontalSumObserver nominal nominal nominal nominal
{-@ data HorizontalSumObserver l r x z = HorizontalSumObserver
      { dayLeft :: StableConfederalData l
      , dayRight :: StableConfederalData r
      , dayRead :: HorizontalSumGenerator l r x -> z
      , dayLaw :: m:HorizontalSumLookup l r x -> {DayLookup dayLeft dayRight dayRead m}
      } @-}
data HorizontalSumObserver l r x z = HorizontalSumObserver
  (StableConfederalData l) (StableConfederalData r)
  (HorizontalSumGenerator l r x -> z)
  (HorizontalSumLookup l r x -> ())

-- | Register a handler that gives the same answer when either or both
-- reports do their own lookup.
-- ALIGN: HOR-SUM-RAW-OBSERVER.
{-@ ple horizontalSumObserver @-}
{-@ reflect horizontalSumObserver @-}
{-@ horizontalSumObserver :: l:StableConfederalData a -> r:StableConfederalData b
      -> h:(HorizontalSumGenerator a b x -> z)
      -> (m:HorizontalSumLookup a b x -> {DayLookup l r h m})
      -> {obs:HorizontalSumObserver a b x z | horizontalSumLeft obs == l && horizontalSumRight obs == r} @-}
horizontalSumObserver :: StableConfederalData l -> StableConfederalData r
  -> (HorizontalSumGenerator l r x -> z) -> (HorizontalSumLookup l r x -> ())
  -> HorizontalSumObserver l r x z
horizontalSumObserver = HorizontalSumObserver

{-@ reflect horizontalSumLeft @-}
horizontalSumLeft :: HorizontalSumObserver l r x z -> StableConfederalData l
horizontalSumLeft (HorizontalSumObserver l _ _ _) = l

{-@ reflect horizontalSumRight @-}
horizontalSumRight :: HorizontalSumObserver l r x z -> StableConfederalData r
horizontalSumRight (HorizontalSumObserver _ r _ _) = r

-- ALIGN: HOR-SUM-OBSERVERS.
{-@ reflect withHorizontalSumValue @-}
withHorizontalSumValue :: HorizontalSumValue l r x -> HorizontalSumObserver l r x z -> z
withHorizontalSumValue (Day p) (HorizontalSumObserver _ _ observe _) = observe p

-- ALIGN: HOR-SUM-RAW-PRESENT.
{-@ ple horizontalSumObserverLookup @-}
{-@ horizontalSumObserverLookup :: obs:HorizontalSumObserver l r x z -> m:HorizontalSumLookup l r x
      -> {withHorizontalSumValue (presentHorizontalSum (lookupInSurvey m)) obs ==
          withHorizontalSumValue (presentHorizontalSum
            (lookupInReports (horizontalSumLeft obs) (horizontalSumRight obs) m)) obs} @-}
horizontalSumObserverLookup :: HorizontalSumObserver l r x z -> HorizontalSumLookup l r x -> ()
horizontalSumObserverLookup (HorizontalSumObserver _ _ _ law) = law
