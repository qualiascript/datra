-- | Pure exact regular string-language algebra and ACI-normalized
-- Brzozowski-derivative decision engine over 256-bit 'CharSet' minterms.
--
-- Domain-agnostic: knows no Datra digits, signs, underscores, or surface
-- syntax, and imposes no arbitrary fuel or finite-enumeration caps.
module DatraTypes.Strings.Internal.Lang
  ( StringLang (..)
  , langEmpty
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
  , LangCardinality (..)
  , langCardinality
  , langFiniteKeys
  , langConcatCollision
  , NonEmptyStringLang
  , nonEmptyStringLang
  , nonEmptyLangToLang
  , nonEmptyLangLiteral
  , nonEmptyLangUnion
  , nonEmptyLangMember
  , nonEmptyLangOverlapWitness
  , nonEmptyLangFiniteKeys
  , nonEmptyLangRepresentative
  , nonEmptyLangStartsWithByte
  , StringFederation (..)
  , stringFederationLiteral
  , stringFederationMember
  ) where

import Data.List (foldl', genericReplicate, sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Sequence (Seq (..))
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import DatraTypes.Strings.Internal.Byte
import DatraTypes.Strings.Internal.Text
import Evaluation.Specification.Decision (Decision (..), mapDecision)
import Numeric.Natural (Natural)

-- | Exact ACI-normalized regular string language over 8-bit 'DatraByte's.
data StringLang
  = LangEmpty
  | LangEps
  | LangCharSet !CharSet
  | LangConcat [StringLang]
  | LangUnion [StringLang]
  | LangStar StringLang
  deriving (Eq, Ord, Show)

langEmpty :: StringLang
langEmpty = LangEmpty

langEmptyString :: StringLang
langEmptyString = LangEps

langCharSet :: CharSet -> StringLang
langCharSet cs
  | charSetNull cs = LangEmpty
  | otherwise = LangCharSet cs

langByte :: DatraByte -> StringLang
langByte = LangCharSet . singletonCharSet

langBytes :: [DatraByte] -> StringLang
langBytes [] = LangEps
langBytes [byte] = langByte byte
langBytes bytes = LangConcat (map langByte bytes)

langLiteral :: NonEmptyDatraString -> StringLang
langLiteral = langBytes . toBytes

langString :: Maybe NonEmptyDatraString -> StringLang
langString = maybe LangEps langLiteral

langAnyChar :: StringLang
langAnyChar = LangCharSet allCharSet

langStr :: StringLang
langStr = LangStar langAnyChar

langInhabitedStr :: StringLang
langInhabitedStr = langConcat [langAnyChar, langStr]

langStar :: StringLang -> StringLang
langStar LangEmpty = LangEps
langStar LangEps = LangEps
langStar (LangStar inner) = LangStar inner
langStar inner = LangStar inner

langRepeat :: Natural -> StringLang -> StringLang
langRepeat minimumCount inner
  | inner == LangEmpty = if minimumCount == 0 then LangEps else LangEmpty
  | inner == LangEps = LangEps
  | otherwise =
      langConcat (genericReplicate minimumCount inner <> [langStar inner])

langConcat :: [StringLang] -> StringLang
langConcat pieces =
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
langUnion branches =
  let flat = filter (/= LangEmpty) (concatMap flatten branches)
      (charSets, others) = foldr splitCharSet ([], []) flat
      mergedChars = [langCharSet (foldl' charSetUnion emptyCharSet charSets) | not (null charSets)]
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
langNullable lang = case lang of
  LangEmpty -> False
  LangEps -> True
  LangCharSet _ -> False
  LangConcat pieces -> all langNullable pieces
  LangUnion branches -> any langNullable branches
  LangStar _ -> True

langDeriv :: DatraByte -> StringLang -> StringLang
langDeriv byte lang = case lang of
  LangEmpty -> LangEmpty
  LangEps -> LangEmpty
  LangCharSet cs -> if charSetMember byte cs then LangEps else LangEmpty
  LangUnion branches -> langUnion (map (langDeriv byte) branches)
  LangConcat [] -> LangEmpty
  LangConcat (first : rest) ->
    let stepped = langConcat (langDeriv byte first : rest)
    in if langNullable first
        then langUnion [stepped, langDeriv byte (langConcat rest)]
        else stepped
  LangStar inner -> langConcat [langDeriv byte inner, LangStar inner]

langCharSets :: StringLang -> [CharSet]
langCharSets lang = case lang of
  LangEmpty -> []
  LangEps -> []
  LangCharSet cs -> [cs]
  LangConcat pieces -> concatMap langCharSets pieces
  LangUnion branches -> concatMap langCharSets branches
  LangStar inner -> langCharSets inner

-- | Exact byte alphabet of a normalized 'StringLang': every 'LangCharSet'
-- remaining after smart-constructor normalization is reachable.
langAlphabet :: StringLang -> CharSet
langAlphabet = foldl' charSetUnion emptyCharSet . langCharSets

-- | Extract a concrete literal in O(n) when a normalized language is
-- structurally a single literal string (used to materialize exact strings
-- without running DFA cardinality).
langSingleLiteral :: StringLang -> Maybe (Maybe NonEmptyDatraString)
langSingleLiteral LangEps = Just Nothing
langSingleLiteral (LangCharSet cs)
  | charSetSize cs == 1 = Just . fromByte <$> charSetMinByte cs
  | otherwise = Nothing
langSingleLiteral (LangConcat pieces) =
  fmap mconcat (traverse langSingleLiteral pieces)
langSingleLiteral _ = Nothing

langStartsWithByte :: DatraByte -> StringLang
langStartsWithByte byte = langConcat [langByte byte, langStr]

mintermReps :: [StringLang] -> [(CharSet, DatraByte)]
mintermReps langs =
  [ (cs, rep)
  | cs <- charSetMinterms (concatMap langCharSets langs)
  , Just rep <- [charSetMinByte cs]
  ]

-- | Exact @O(|s|)@ membership via Brzozowski derivatives.
langMember :: StringLang -> Maybe NonEmptyDatraString -> Decision ()
langMember lang candidate =
  if langNullable (foldl' (flip langDeriv) lang (maybe [] toBytes candidate))
    then DecisionProved ()
    else DecisionRefuted

-- | Shared BFS over reachable product states @(StringLang, StringLang)@.
bfsProduct
  :: StringLang
  -> StringLang
  -> (StringLang -> StringLang -> [DatraByte] -> Maybe a)
  -> (StringLang -> StringLang -> Bool)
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
                , let dl = langDeriv byte left
                      dr = langDeriv byte right
                , keep dl dr
                , not (Set.member (dl, dr) visited')
                ]
          in go visited' (queue <> Seq.fromList nextStates)

-- | Decide whether @L1 ∩ L2@ is inhabited, returning the shortest concrete
-- overlapping string witness when proved non-empty or 'DecisionRefuted' when disjoint.
langOverlapWitness :: StringLang -> StringLang -> Decision (Maybe NonEmptyDatraString)
langOverlapWitness left0 right0 =
  maybe DecisionRefuted DecisionProved
    (bfsProduct left0 right0
      (\l r revPath ->
        if langNullable l && langNullable r
          then Just (nonEmptyFromBytes (reverse revPath))
          else Nothing)
      (\l r -> l /= LangEmpty && r /= LangEmpty))

-- | Decide @L1 ⊆ L2@ via exact product BFS checking for any reachable
-- counterexample @(nullable L1 && not (nullable L2))@.
langIsSubset :: StringLang -> StringLang -> Decision ()
langIsSubset left0 right0
  | left0 == LangEmpty || left0 == right0 = DecisionProved ()
  | otherwise =
      maybe (DecisionProved ()) (const DecisionRefuted)
        (bfsProduct left0 right0
          (\l r _ -> if langNullable l && not (langNullable r) then Just () else Nothing)
          (\l _ -> l /= LangEmpty))

data LangCardinality
  = LangCardEmpty
  | LangCardFinite !Natural [Maybe NonEmptyDatraString]
  | LangCardInfinite !(Maybe NonEmptyDatraString) !(Maybe NonEmptyDatraString)
  deriving (Eq, Show)

data NodeCount
  = CountFinite !Natural
  | CountInfinite
  deriving (Eq)

-- | Exact deduplicated cardinality and lazy members / witnesses for a 'StringLang'.
-- Every reachable DFA state in a normalized 'StringLang' is non-empty by
-- structural induction, so any cycle implies infinitely many accepting paths.
langCardinality :: StringLang -> LangCardinality
langCardinality LangEmpty = LangCardEmpty
langCardinality LangEps = LangCardFinite 1 [Nothing]
langCardinality lang0 =
  let (accepting, edges) = buildDfa lang0
      (memo, _) = analyzeNode accepting edges Set.empty Map.empty 0
  in case Map.findWithDefault (CountFinite 0) 0 memo of
      CountFinite 0 -> LangCardEmpty
      CountFinite total -> LangCardFinite total (enumerateDfa 0 accepting edges)
      CountInfinite ->
        case takeTwoWitnesses 0 accepting edges of
          first : second : _ -> LangCardInfinite first second
          [only] -> LangCardFinite 1 [only]
          [] -> LangCardEmpty
  where
    reps = mintermReps [lang0]

    buildDfa initial = go (Map.singleton initial 0) 1 (Seq.singleton (initial, 0)) Set.empty Map.empty
      where
        go _ _ Seq.Empty acc edg = (acc, edg)
        go ids nextId ((state, sid) :<| queue) acc edg =
          let acc' = if langNullable state then Set.insert sid acc else acc
              step (m, nid, q, out) (cs, repByte) =
                let nextState = langDeriv repByte state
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

    takeTwoWitnesses startId accepting edges =
      go (Seq.singleton (startId, [])) []
      where
        go _ found | length found >= 2 = reverse found
        go Seq.Empty found = reverse found
        go ((u, revBytes) :<| q) found =
          let candidate = nonEmptyFromBytes (reverse revBytes)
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
                in go (q <> Seq.fromList nextEntries) found'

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

langFiniteKeys :: StringLang -> Maybe [Maybe NonEmptyDatraString]
langFiniteKeys lang = case langCardinality lang of
  LangCardEmpty -> Just []
  LangCardFinite _ members -> Just members
  LangCardInfinite _ _ -> Nothing

data AmbiguityState
  = BothInA !StringLang
  | FirstInB !StringLang !StringLang
  | BothInB !StringLang !StringLang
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
      case pairCollision first (langConcat (map fst rest)) of
        Just suffix -> Just (prefix <> suffix)
        Nothing -> go (prefix <> firstRep) rest

pairCollision :: StringLang -> StringLang -> Maybe (Maybe NonEmptyDatraString)
pairCollision langA langB
  | langA == LangEmpty || langB == LangEmpty = Nothing
  | otherwise = bfs Set.empty (Seq.singleton (BothInA langA, []))
  where
    reps = map snd (mintermReps [langA, langB])

    bfs _ Seq.Empty = Nothing
    bfs visited ((state, revPath) :<| queue)
      | Set.member state visited = bfs visited queue
      | BothInB b1 b2 <- state
      , langNullable b1 && langNullable b2 =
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
              , let d = langDeriv byte a
              , d /= LangEmpty
              ]
            splitFirstNow =
              if langNullable a
                then
                  [ (FirstInB db da2, byte : revPath)
                  | byte <- reps
                  , let db = langDeriv byte langB
                        da2 = langDeriv byte a
                  , db /= LangEmpty && da2 /= LangEmpty
                  ]
                else []
        in stayInA <> splitFirstNow
      FirstInB b1 a2 ->
        let staySplit =
              [ (FirstInB db da2, byte : revPath)
              | byte <- reps
              , let db = langDeriv byte b1
                    da2 = langDeriv byte a2
              , db /= LangEmpty && da2 /= LangEmpty
              ]
            splitSecondNow =
              [(BothInB b1 langB, revPath) | langNullable a2]
        in staySplit <> splitSecondNow
      BothInB b1 b2 ->
        [ (BothInB d1 d2, byte : revPath)
        | byte <- reps
        , let d1 = langDeriv byte b1
              d2 = langDeriv byte b2
        , d1 /= LangEmpty && d2 /= LangEmpty
        ]

-- | Sealed regular string language proven to be both inhabited and
-- non-nullable (@lang /= LangEmpty && not (langNullable lang)@), carrying its
-- deterministic shortest nonempty representative by construction.
data NonEmptyStringLang = NonEmptyStringLang
  { nonEmptyLangRepresentative :: !NonEmptyDatraString
  , nonEmptyLangToLang :: !StringLang
  }
  deriving (Eq, Ord, Show)

nonEmptyStringLang :: StringLang -> Maybe NonEmptyStringLang
nonEmptyStringLang lang
  | lang == LangEmpty || langNullable lang = Nothing
  | Just (Just literal) <- langSingleLiteral lang =
      Just (NonEmptyStringLang literal lang)
  | otherwise = case langOverlapWitness lang lang of
      DecisionProved (Just rep) -> Just (NonEmptyStringLang rep lang)
      _ -> Nothing

nonEmptyLangLiteral :: NonEmptyDatraString -> NonEmptyStringLang
nonEmptyLangLiteral text = NonEmptyStringLang text (langLiteral text)

nonEmptyLangUnion :: NonEmpty NonEmptyStringLang -> NonEmptyStringLang
nonEmptyLangUnion langs@(first :| _) =
  let combined = langUnion (map nonEmptyLangToLang (NonEmpty.toList langs))
      rep = case langOverlapWitness combined combined of
        DecisionProved (Just shortest) -> shortest
        _ -> nonEmptyLangRepresentative first
  in NonEmptyStringLang rep combined

nonEmptyLangMember :: NonEmptyStringLang -> NonEmptyDatraString -> Decision ()
nonEmptyLangMember lang = langMember (nonEmptyLangToLang lang) . Just

nonEmptyLangOverlapWitness
  :: NonEmptyStringLang
  -> NonEmptyStringLang
  -> Decision NonEmptyDatraString
nonEmptyLangOverlapWitness left right =
  case langOverlapWitness (nonEmptyLangToLang left) (nonEmptyLangToLang right) of
    DecisionProved (Just witness) -> DecisionProved witness
    _ -> DecisionRefuted

nonEmptyLangFiniteKeys :: NonEmptyStringLang -> Maybe [NonEmptyDatraString]
nonEmptyLangFiniteKeys lang =
  catMaybes <$> langFiniteKeys (nonEmptyLangToLang lang)

nonEmptyLangStartsWithByte :: DatraByte -> NonEmptyStringLang -> Bool
nonEmptyLangStartsWithByte byte lang =
  langIsSubset (nonEmptyLangToLang lang) (langStartsWithByte byte) == DecisionProved ()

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

stringFederationLiteral :: Maybe NonEmptyDatraString -> witness -> StringFederation witness
stringFederationLiteral expected witness =
  StringFederation (langString expected) $ \candidate ->
    if candidate == expected then DecisionProved witness else DecisionRefuted

stringFederationMember :: StringFederation witness -> Maybe NonEmptyDatraString -> Decision witness
stringFederationMember federation candidate =
  case langMember (stringFederationLang federation) candidate of
    DecisionRefuted -> DecisionRefuted
    _ -> stringFederationSelect federation candidate
