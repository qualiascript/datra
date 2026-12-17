-- | Pure exact regular string-language algebra and ACI-normalized
-- Brzozowski-derivative decision engine over 256-bit 'CharSet' minterms.
--
-- Domain-agnostic: knows no Datra digits, signs, underscores, or surface
-- syntax, and imposes no arbitrary fuel or finite-enumeration caps.
module DatraTypes.Strings.Internal.Lang
  ( StringLang
  , langEmpty
  , langIsEmpty
  , langIsSingleChar
  , langEmptyString
  , langCharSet
  , langByte
  , langBytes
  , langLiteral
  , langString
  , langAnyChar
  , langStr
  , langInhabitedStr
  , langStar
  , langRepeat
  , langConcat
  , langUnion
  , langNullable
  , langAlphabet
  , langSingleLiteral
  , langStartsWithByte
  , langMember
  , langOverlapWitness
  , langIsSubset
  , langEqual
  , langCardinalityWitness
  , langFiniteEnumeration
  , langConcatCollision
  , NonEmptyStringLang
  , nonEmptyStringLang
  , nonEmptyLangToLang
  , nonEmptyLangLiteral
  , nonEmptyLangSingleLiteral
  , nonEmptyLangUnion
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangIsSubset
  , nonEmptyLangCardinalityWitness
  , nonEmptyLangFiniteKeys
  , nonEmptyLangRepresentative
  , nonEmptyLangStartsWithByte
  , nonEmptyLangHasBytePrefix
  , StringFederation (..)
  , stringFederationMember
  , NonEmptyStringFederation
  , nonEmptyStringFederation
  , nonEmptyFederationLang
  , nonEmptyFederationMember
  ) where

import Data.Foldable (minimumBy)
import Data.List (genericReplicate, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Ord (comparing)
import Data.Sequence (Seq (..))
import Data.Sequence qualified as Seq
import Data.Set qualified as Set
import DatraTypes.Strings.Internal.Byte
import DatraTypes.Strings.Internal.Text
import Evaluation.Cardinality.Witness (CardinalityWitness (..))
import Evaluation.Specification.Decision (Decision (..), mapDecision)
import Numeric.Natural (Natural)

-- | Internal normalized syntax tree with derived structural 'Eq'/'Ord' for
-- ACI deduplication and BFS state caching. Public 'StringLang' wraps this
-- opaquely with exact extensional 'Eq' and no exported structural 'Ord'.
data RawStringLang
  = LangEmpty
  | LangEps
  | LangCharSet !CharSet
  | LangConcat [RawStringLang]
  | LangUnion [RawStringLang]
  | LangStar RawStringLang
  deriving (Eq, Ord, Show)

newtype StringLang = StringLang { unStringLang :: RawStringLang }
  deriving (Show)

instance Eq StringLang where
  (==) = langEqual

langEqual :: StringLang -> StringLang -> Bool
langEqual left@(StringLang rawL) right@(StringLang rawR) =
  rawL == rawR
    || (langIsSubset left right == DecisionProved ()
          && langIsSubset right left == DecisionProved ())

langEmpty :: StringLang
langEmpty = StringLang LangEmpty

langIsEmpty :: StringLang -> Bool
langIsEmpty (StringLang LangEmpty) = True
langIsEmpty _ = False

langIsSingleChar :: StringLang -> Bool
langIsSingleChar (StringLang (LangCharSet cs)) = charSetSize cs > 0
langIsSingleChar _ = False

langEmptyString :: StringLang
langEmptyString = StringLang LangEps

langCharSet :: CharSet -> StringLang
langCharSet cs
  | charSetNull cs = langEmpty
  | otherwise = StringLang (LangCharSet cs)

langByte :: DatraByte -> StringLang
langByte = StringLang . LangCharSet . singletonCharSet

langBytes :: [DatraByte] -> StringLang
langBytes [] = langEmptyString
langBytes [byte] = langByte byte
langBytes bytes = StringLang (LangConcat (map (LangCharSet . singletonCharSet) bytes))

langLiteral :: NonEmptyDatraString -> StringLang
langLiteral = langBytes . toBytes

langString :: Maybe NonEmptyDatraString -> StringLang
langString = maybe langEmptyString langLiteral

langAnyChar :: StringLang
langAnyChar = StringLang (LangCharSet allCharSet)

langStr :: StringLang
langStr = StringLang (LangStar (LangCharSet allCharSet))

langInhabitedStr :: StringLang
langInhabitedStr = langConcat [langAnyChar, langStr]

langStar :: StringLang -> StringLang
langStar (StringLang raw) = StringLang (rawStar raw)
  where
    rawStar LangEmpty = LangEps
    rawStar LangEps = LangEps
    rawStar (LangStar inner) = LangStar inner
    rawStar inner = LangStar inner

langRepeat :: Natural -> StringLang -> StringLang
langRepeat minimumCount inner@(StringLang raw)
  | raw == LangEmpty = if minimumCount == 0 then langEmptyString else langEmpty
  | raw == LangEps = langEmptyString
  | otherwise =
      langConcat (genericReplicate minimumCount inner <> [langStar inner])

langConcat :: [StringLang] -> StringLang
langConcat = StringLang . rawConcat . map unStringLang

rawConcat :: [RawStringLang] -> RawStringLang
rawConcat pieces =
  let flat = concatMap flatten pieces
  in if LangEmpty `elem` flat
      then LangEmpty
      else case filter (/= LangEps) flat of
        [] -> LangEps
        [single] -> single
        many -> LangConcat many
  where
    flatten (LangConcat nested) = nested
    flatten other = [other]

langUnion :: [StringLang] -> StringLang
langUnion = StringLang . rawUnion . map unStringLang

rawUnion :: [RawStringLang] -> RawStringLang
rawUnion branches =
  let flat = filter (/= LangEmpty) (concatMap flatten branches)
      (charSets, others) = foldr splitCharSet ([], []) flat
      mergedChars =
        [ LangCharSet combined
        | not (null charSets)
        , let combined = foldl' charSetUnion emptyCharSet charSets
        , not (charSetNull combined)
        ]
      normalized = dedupSorted (sort (mergedChars <> others))
  in case normalized of
      [] -> LangEmpty
      [single] -> single
      many -> LangUnion many
  where
    flatten (LangUnion nested) = nested
    flatten other = [other]
    splitCharSet (LangCharSet cs) (css, rest) = (cs : css, rest)
    splitCharSet other (css, rest) = (css, other : rest)
    dedupSorted [] = []
    dedupSorted [x] = [x]
    dedupSorted (x : y : rest)
      | x == y = dedupSorted (y : rest)
      | otherwise = x : dedupSorted (y : rest)

langNullable :: StringLang -> Bool
langNullable = rawNullable . unStringLang

rawNullable :: RawStringLang -> Bool
rawNullable lang = case lang of
  LangEmpty -> False
  LangEps -> True
  LangCharSet _ -> False
  LangConcat pieces -> all rawNullable pieces
  LangUnion branches -> any rawNullable branches
  LangStar _ -> True

rawDeriv :: DatraByte -> RawStringLang -> RawStringLang
rawDeriv byte lang = case lang of
  LangEmpty -> LangEmpty
  LangEps -> LangEmpty
  LangCharSet cs -> if charSetMember byte cs then LangEps else LangEmpty
  LangUnion branches -> rawUnion (map (rawDeriv byte) branches)
  LangConcat [] -> LangEmpty
  LangConcat (first : rest) ->
    let stepped = rawConcat (rawDeriv byte first : rest)
    in if rawNullable first
        then rawUnion [stepped, rawDeriv byte (rawConcat rest)]
        else stepped
  LangStar inner -> rawConcat [rawDeriv byte inner, LangStar inner]

rawCharSets :: RawStringLang -> [CharSet]
rawCharSets lang = case lang of
  LangEmpty -> []
  LangEps -> []
  LangCharSet cs -> [cs]
  LangConcat pieces -> concatMap rawCharSets pieces
  LangUnion branches -> concatMap rawCharSets branches
  LangStar inner -> rawCharSets inner

-- | Exact byte alphabet of a normalized 'StringLang': every 'LangCharSet'
-- remaining after smart-constructor normalization is reachable.
langAlphabet :: StringLang -> CharSet
langAlphabet = foldl' charSetUnion emptyCharSet . rawCharSets . unStringLang

-- | Extract a concrete literal in O(n) when a normalized language is
-- structurally a single literal string (used to materialize exact strings
-- without running DFA cardinality).
langSingleLiteral :: StringLang -> Maybe (Maybe NonEmptyDatraString)
langSingleLiteral = rawSingleLiteral . unStringLang
  where
    rawSingleLiteral LangEps = Just Nothing
    rawSingleLiteral (LangCharSet cs)
      | charSetSize cs == 1 = Just . fromByte <$> charSetMinByte cs
      | otherwise = Nothing
    rawSingleLiteral (LangConcat pieces) =
      fmap mconcat (traverse rawSingleLiteral pieces)
    rawSingleLiteral _ = Nothing

langStartsWithByte :: DatraByte -> StringLang
langStartsWithByte byte = langConcat [langByte byte, langStr]

mintermReps :: [RawStringLang] -> [(CharSet, DatraByte)]
mintermReps langs =
  [ (cs, rep)
  | cs <- charSetMinterms (concatMap rawCharSets langs)
  , Just rep <- [charSetMinByte cs]
  ]

-- | Exact @O(|s|)@ membership via Brzozowski derivatives.
langMember :: StringLang -> Maybe NonEmptyDatraString -> Decision ()
langMember (StringLang lang) candidate =
  if rawNullable (foldl' (flip rawDeriv) lang (maybe [] toBytes candidate))
    then DecisionProved ()
    else DecisionRefuted

-- | Shared BFS over reachable product states @(RawStringLang, RawStringLang)@.
bfsProduct
  :: RawStringLang
  -> RawStringLang
  -> (RawStringLang -> RawStringLang -> [DatraByte] -> Maybe a)
  -> (RawStringLang -> RawStringLang -> Bool)
  -> Maybe a
bfsProduct left0 right0 goal keep =
  go Set.empty (Seq.singleton ((left0, right0), []))
  where
    reps = map snd (mintermReps [left0, right0])
    go _ Seq.Empty = Nothing
    go visited (((left, right), revPath) :<| queue)
      | not (keep left right) = go visited queue
      | Just hit <- goal left right revPath = Just hit
      | Set.member (left, right) visited = go visited queue
      | otherwise =
          let visited' = Set.insert (left, right) visited
              nextStates =
                [ ((dl, dr), byte : revPath)
                | byte <- reps
                , let dl = rawDeriv byte left
                      dr = rawDeriv byte right
                , keep dl dr
                , not (Set.member (dl, dr) visited')
                ]
          in go visited' (queue <> Seq.fromList nextStates)

-- | Decide whether @L1 ∩ L2@ is inhabited, returning the shortest concrete
-- overlapping string witness when proved non-empty or 'DecisionRefuted' when disjoint.
langOverlapWitness :: StringLang -> StringLang -> Decision (Maybe NonEmptyDatraString)
langOverlapWitness (StringLang left0) (StringLang right0) =
  maybe DecisionRefuted DecisionProved
    (bfsProduct left0 right0
      (\l r revPath ->
        if rawNullable l && rawNullable r
          then Just (nonEmptyFromBytes (reverse revPath))
          else Nothing)
      (\l r -> l /= LangEmpty && r /= LangEmpty))

-- | Decide @L1 ⊆ L2@ via exact product BFS checking for any reachable
-- counterexample @(nullable L1 && not (nullable L2))@.
langIsSubset :: StringLang -> StringLang -> Decision ()
langIsSubset (StringLang left0) (StringLang right0)
  | left0 == LangEmpty || left0 == right0 = DecisionProved ()
  | otherwise =
      maybe (DecisionProved ()) (const DecisionRefuted)
        (bfsProduct left0 right0
          (\l r _ -> if rawNullable l && not (rawNullable r) then Just () else Nothing)
          (\l _ -> l /= LangEmpty))

data NodeCount
  = CountFinite !Natural
  | CountInfinite
  deriving (Eq)

buildLangDfa
  :: RawStringLang
  -> (Set.Set Int, Map.Map Int [(CharSet, Int)])
buildLangDfa initial =
  go (Map.singleton initial 0) 1 (Seq.singleton (initial, 0)) Set.empty Map.empty
  where
    reps = mintermReps [initial]

    go _ _ Seq.Empty acc edg = (acc, edg)
    go ids nextId ((state, sid) :<| queue) acc edg =
      let acc' = if rawNullable state then Set.insert sid acc else acc
          step (m, nid, q, out) (cs, repByte) =
            let nextState = rawDeriv repByte state
            in if nextState == LangEmpty
                then (m, nid, q, out)
                else case Map.lookup nextState m of
                  Just tid -> (m, nid, q, (cs, tid) : out)
                  Nothing ->
                    ( Map.insert nextState nid m
                    , nid + 1
                    , q :|> (nextState, nid)
                    , (cs, nid) : out
                    )
          (ids', nextId', queue', revTransitions) =
            foldl' step (ids, nextId, queue, []) reps
      in go ids' nextId' queue' acc' (Map.insert sid (reverse revTransitions) edg)

-- | Extract up to two distinct shortest strings from a non-empty-state DFA in
-- @O(|Q|)@ time (each DFA state needs at most two prefix visits).
takeTwoDfaWitnesses
  :: Set.Set Int
  -> Map.Map Int [(CharSet, Int)]
  -> [Maybe NonEmptyDatraString]
takeTwoDfaWitnesses accepting edges =
  go Map.empty (Seq.singleton (0 :: Int, [])) []
  where
    go _ _ found | length found >= 2 = reverse found
    go _ Seq.Empty found = reverse found
    go visits ((u, revBytes) :<| q) found =
      let seenCount = Map.findWithDefault (0 :: Int) u visits
      in if seenCount >= 2
          then go visits q found
          else
            let visits' = Map.insert u (seenCount + 1) visits
                candidate = nonEmptyFromBytes (reverse revBytes)
                found' =
                  if Set.member u accepting && candidate `notElem` found
                    then candidate : found
                    else found
            in if length found' >= 2
                then reverse found'
                else
                  let nextEntries =
                        [ (dst, b : revBytes)
                        | (cs, dst) <- Map.findWithDefault [] u edges
                        , b <- take 2 (charSetToBytes cs)
                        ]
                  in go visits' (q <> Seq.fromList nextEntries) found'

-- | Exact certified cardinality witness for a 'StringLang'.
langCardinalityWitness :: StringLang -> CardinalityWitness (Maybe NonEmptyDatraString)
langCardinalityWitness (StringLang LangEmpty) = CardEmpty
langCardinalityWitness (StringLang LangEps) = CardSingleton Nothing
langCardinalityWitness (StringLang lang0) =
  let (accepting, edges) = buildLangDfa lang0
  in case takeTwoDfaWitnesses accepting edges of
      first : second : _ -> CardMultiple first second
      [only] -> CardSingleton only
      [] -> CardEmpty

-- | Exact deduplicated finite count and lazy enumeration for a 'StringLang',
-- returning 'Nothing' when the language is infinite.
-- Every reachable DFA state in a normalized 'StringLang' is non-empty by
-- structural induction, so any cycle implies infinitely many accepting paths.
langFiniteEnumeration :: StringLang -> Maybe (Natural, [Maybe NonEmptyDatraString])
langFiniteEnumeration (StringLang LangEmpty) = Just (0, [])
langFiniteEnumeration (StringLang LangEps) = Just (1, [Nothing])
langFiniteEnumeration (StringLang lang0) =
  let (accepting, edges) = buildLangDfa lang0
      (memo, _) = analyzeNode accepting edges Set.empty Map.empty (0 :: Int)
  in case Map.findWithDefault (CountFinite 0) (0 :: Int) memo of
      CountFinite total -> Just (total, enumerateDfa 0 accepting edges)
      CountInfinite -> Nothing
  where
    analyzeNode accepting edges visiting memo node
      | Just cached <- Map.lookup node memo = (memo, cached)
      | Set.member node visiting = (memo, CountInfinite)
      | otherwise =
          let visiting' = Set.insert node visiting
              outs = Map.findWithDefault [] node edges
              (memo', childResults) =
                foldl'
                  (\(m, acc) (cs, dst) ->
                    let (m', res) = analyzeNode accepting edges visiting' m dst
                    in (m', (cs, res) : acc))
                  (memo, [])
                  outs
              here = if Set.member node accepting then 1 else 0
              result
                | any (\(_, c) -> c == CountInfinite) childResults = CountInfinite
                | otherwise =
                    CountFinite
                      (here + sum [charSetSize cs * n | (cs, CountFinite n) <- childResults])
          in (Map.insert node result memo', result)

    enumerateDfa startId accepting edges =
      map nonEmptyFromBytes (go startId)
      where
        go u =
          let self = [[] | Set.member u accepting]
              rest =
                [ b : suffix
                | (cs, dst) <- Map.findWithDefault [] u edges
                , b <- charSetToBytes cs
                , suffix <- go dst
                ]
          in self <> rest

data AmbiguityState
  = BothInA !RawStringLang
  | FirstInB !RawStringLang !RawStringLang
  | BothInB !RawStringLang !RawStringLang
  deriving (Eq, Ord)

-- | Decide whether concatenation @L_0 · L_1 · ... · L_{k-1}@ is unambiguous.
-- Returns @Nothing@ when unambiguous, or @Just witness@ with a concrete
-- colliding string when two distinct factorizations spell the same string.
langConcatCollision :: [StringLang] -> Maybe (Maybe NonEmptyDatraString)
langConcatCollision pieces
  | length pieces < 2 = Nothing
  | otherwise = case traverse shortestMember pieces of
      Nothing -> Nothing
      Just reps -> go Nothing (zip pieces reps)
  where
    shortestMember lang = case langOverlapWitness lang lang of
      DecisionProved witness -> Just witness
      _ -> Nothing
    go _ [] = Nothing
    go _ [_] = Nothing
    go prefix ((first, firstRep) : rest) =
      case pairCollision (unStringLang first) (unStringLang (langConcat (map fst rest))) of
        Just suffix -> Just (prefix <> suffix)
        Nothing -> go (prefix <> firstRep) rest

pairCollision :: RawStringLang -> RawStringLang -> Maybe (Maybe NonEmptyDatraString)
pairCollision langA langB
  | langA == LangEmpty || langB == LangEmpty = Nothing
  | otherwise = bfs Set.empty (Seq.singleton (BothInA langA, []))
  where
    reps = map snd (mintermReps [langA, langB])

    bfs _ Seq.Empty = Nothing
    bfs visited ((state, revPath) :<| queue)
      | Set.member state visited = bfs visited queue
      | BothInB b1 b2 <- state
      , rawNullable b1 && rawNullable b2 =
          Just (nonEmptyFromBytes (reverse revPath))
      | otherwise =
          let visited' = Set.insert state visited
              nextStates =
                [ entry
                | entry@(nextState, _) <- expandState state revPath
                , Set.notMember nextState visited'
                ]
          in bfs visited' (queue <> Seq.fromList nextStates)

    expandState state revPath = case state of
      BothInA a ->
        let stayInA =
              [ (BothInA d, byte : revPath)
              | byte <- reps
              , let d = rawDeriv byte a
              , d /= LangEmpty
              ]
            splitFirstNow =
              if rawNullable a
                then
                  [ (FirstInB db da2, byte : revPath)
                  | byte <- reps
                  , let db = rawDeriv byte langB
                        da2 = rawDeriv byte a
                  , db /= LangEmpty && da2 /= LangEmpty
                  ]
                else []
        in stayInA <> splitFirstNow
      FirstInB b1 a2 ->
        let staySplit =
              [ (FirstInB db da2, byte : revPath)
              | byte <- reps
              , let db = rawDeriv byte b1
                    da2 = rawDeriv byte a2
              , db /= LangEmpty && da2 /= LangEmpty
              ]
            splitSecondNow =
              [(BothInB b1 langB, revPath) | rawNullable a2]
        in staySplit <> splitSecondNow
      BothInB b1 b2 ->
        [ (BothInB d1 d2, byte : revPath)
        | byte <- reps
        , let d1 = rawDeriv byte b1
              d2 = rawDeriv byte b2
        , d1 /= LangEmpty && d2 /= LangEmpty
        ]

-- | Sealed regular string language proven to be both inhabited and
-- non-nullable (@not (langIsEmpty lang) && not (langNullable lang)@),
-- centralizing the single-literal fast path in 'NonEmptyLangSingle'
-- (invariant: @NonEmptyLangSingle lit@ iff cardinality is 1).
data NonEmptyStringLang
  = NonEmptyLangSingle !NonEmptyDatraString
  | NonEmptyLangGeneral !StringLang !NonEmptyDatraString
  deriving (Show)

instance Eq NonEmptyStringLang where
  NonEmptyLangSingle left == NonEmptyLangSingle right = left == right
  NonEmptyLangGeneral left _ == NonEmptyLangGeneral right _ = langEqual left right
  _ == _ = False

nonEmptyLangRepresentative :: NonEmptyStringLang -> NonEmptyDatraString
nonEmptyLangRepresentative (NonEmptyLangSingle lit) = lit
nonEmptyLangRepresentative (NonEmptyLangGeneral _ rep) = rep

nonEmptyLangToLang :: NonEmptyStringLang -> StringLang
nonEmptyLangToLang (NonEmptyLangSingle lit) = langLiteral lit
nonEmptyLangToLang (NonEmptyLangGeneral lang _) = lang

nonEmptyLangSingleLiteral :: NonEmptyStringLang -> Maybe NonEmptyDatraString
nonEmptyLangSingleLiteral (NonEmptyLangSingle lit) = Just lit
nonEmptyLangSingleLiteral (NonEmptyLangGeneral _ _) = Nothing

nonEmptyStringLang :: StringLang -> Maybe NonEmptyStringLang
nonEmptyStringLang lang
  | langIsEmpty lang || langNullable lang = Nothing
  | Just (Just literal) <- langSingleLiteral lang =
      Just (NonEmptyLangSingle literal)
  | otherwise = case langCardinalityWitness lang of
      CardEmpty -> Nothing
      CardSingleton (Just literal) -> Just (NonEmptyLangSingle literal)
      CardSingleton Nothing -> Nothing
      CardMultiple (Just rep) _ -> Just (NonEmptyLangGeneral lang rep)
      _ -> Nothing

nonEmptyLangLiteral :: NonEmptyDatraString -> NonEmptyStringLang
nonEmptyLangLiteral = NonEmptyLangSingle

nonEmptyLangUnion :: NonEmpty NonEmptyStringLang -> NonEmptyStringLang
nonEmptyLangUnion (single :| []) = single
nonEmptyLangUnion langs@(first :| rest) =
  case first of
    NonEmptyLangSingle lit
      | all (sameSingle lit) rest -> NonEmptyLangSingle lit
    _ ->
      let combined = langUnion (map nonEmptyLangToLang (NonEmpty.toList langs))
          rep = minimumBy (comparing (\s -> (nonEmptyLength s, s)))
            (fmap nonEmptyLangRepresentative langs)
      in case langSingleLiteral combined of
          Just (Just lit) -> NonEmptyLangSingle lit
          _ -> NonEmptyLangGeneral combined rep
  where
    sameSingle lit (NonEmptyLangSingle other) = lit == other
    sameSingle _ (NonEmptyLangGeneral _ _) = False

nonEmptyLangMember :: NonEmptyStringLang -> NonEmptyDatraString -> Decision ()
nonEmptyLangMember (NonEmptyLangSingle lit) candidate
  | lit == candidate = DecisionProved ()
  | otherwise = DecisionRefuted
nonEmptyLangMember (NonEmptyLangGeneral lang _) candidate =
  langMember lang (Just candidate)

nonEmptyLangOverlapWitness
  :: NonEmptyStringLang
  -> NonEmptyStringLang
  -> Decision NonEmptyDatraString
nonEmptyLangOverlapWitness (NonEmptyLangSingle left) (NonEmptyLangSingle right)
  | left == right = DecisionProved left
  | otherwise = DecisionRefuted
nonEmptyLangOverlapWitness (NonEmptyLangSingle left) (NonEmptyLangGeneral right _) =
  case langMember right (Just left) of
    DecisionProved () -> DecisionProved left
    _ -> DecisionRefuted
nonEmptyLangOverlapWitness (NonEmptyLangGeneral left _) (NonEmptyLangSingle right) =
  case langMember left (Just right) of
    DecisionProved () -> DecisionProved right
    _ -> DecisionRefuted
nonEmptyLangOverlapWitness (NonEmptyLangGeneral left _) (NonEmptyLangGeneral right _) =
  case langOverlapWitness left right of
    DecisionProved (Just witness) -> DecisionProved witness
    _ -> DecisionRefuted

nonEmptyLangIsSubset
  :: NonEmptyStringLang
  -> NonEmptyStringLang
  -> Decision ()
nonEmptyLangIsSubset (NonEmptyLangSingle left) right = nonEmptyLangMember right left
nonEmptyLangIsSubset (NonEmptyLangGeneral _ _) (NonEmptyLangSingle _) = DecisionRefuted
nonEmptyLangIsSubset (NonEmptyLangGeneral left _) (NonEmptyLangGeneral right _) =
  langIsSubset left right

nonEmptyLangCardinalityWitness
  :: NonEmptyStringLang
  -> CardinalityWitness NonEmptyDatraString
nonEmptyLangCardinalityWitness (NonEmptyLangSingle lit) = CardSingleton lit
nonEmptyLangCardinalityWitness (NonEmptyLangGeneral lang rep) =
  case langCardinalityWitness lang of
    CardMultiple (Just a) (Just b) -> CardMultiple a b
    _ -> CardSingleton rep

nonEmptyLangFiniteKeys :: NonEmptyStringLang -> Maybe [NonEmptyDatraString]
nonEmptyLangFiniteKeys (NonEmptyLangSingle lit) = Just [lit]
nonEmptyLangFiniteKeys (NonEmptyLangGeneral lang _) =
  catMaybes . snd <$> langFiniteEnumeration lang

nonEmptyLangStartsWithByte :: DatraByte -> NonEmptyStringLang -> Bool
nonEmptyLangStartsWithByte byte (NonEmptyLangSingle lit) =
  nonEmptyHeadByte lit == byte
nonEmptyLangStartsWithByte byte (NonEmptyLangGeneral lang _) =
  langIsSubset lang (langStartsWithByte byte) == DecisionProved ()

nonEmptyLangHasBytePrefix :: DatraByte -> NonEmptyStringLang -> Maybe NonEmptyDatraString
nonEmptyLangHasBytePrefix byte (NonEmptyLangSingle lit)
  | nonEmptyHeadByte lit == byte = Just lit
  | otherwise = Nothing
nonEmptyLangHasBytePrefix byte (NonEmptyLangGeneral lang _) =
  case langOverlapWitness lang (langStartsWithByte byte) of
    DecisionProved (Just witness) -> Just witness
    _ -> Nothing

-- | Minimal 2-field witness-bearing decoder reserved strictly for compiled
-- string template images.
data StringFederation witness = StringFederation
  { stringFederationLang :: !StringLang
  , stringFederationSelect :: Maybe NonEmptyDatraString -> Decision witness
  }

instance Functor StringFederation where
  fmap transform federation =
    federation
      { stringFederationSelect = mapDecision transform . stringFederationSelect federation
      }

stringFederationMember :: StringFederation witness -> Maybe NonEmptyDatraString -> Decision witness
stringFederationMember federation candidate =
  case langMember (stringFederationLang federation) candidate of
    DecisionRefuted -> DecisionRefuted
    _ -> stringFederationSelect federation candidate

-- | Sealed non-empty witness-bearing decoder for declaration-head template images.
data NonEmptyStringFederation witness = NonEmptyStringFederation
  { nonEmptyFederationLang :: !NonEmptyStringLang
  , nonEmptyFederationSelect :: NonEmptyDatraString -> Decision witness
  }

nonEmptyStringFederation :: StringFederation witness -> Maybe (NonEmptyStringFederation witness)
nonEmptyStringFederation federation = do
  lang <- nonEmptyStringLang (stringFederationLang federation)
  pure (NonEmptyStringFederation lang (stringFederationSelect federation . Just))

nonEmptyFederationMember
  :: NonEmptyStringFederation witness
  -> NonEmptyDatraString
  -> Decision witness
nonEmptyFederationMember federation candidate =
  case nonEmptyLangMember (nonEmptyFederationLang federation) candidate of
    DecisionRefuted -> DecisionRefuted
    _ -> nonEmptyFederationSelect federation candidate
