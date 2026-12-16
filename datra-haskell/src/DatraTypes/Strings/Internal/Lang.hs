-- | Pure regular string-language algebra and exact ACI-normalized
-- Brzozowski-derivative decision engine over 256-bit 'CharSet' minterms.
--
-- Domain-agnostic: knows no Datra digits, signs, underscores, or surface
-- syntax, and imposes no arbitrary fuel or finite-enumeration caps.
module DatraTypes.Strings.Internal.Lang
  ( RegularLang (..)
  , regEmpty
  , regEps
  , regCharSet
  , regByte
  , regBytes
  , regNonEmptyString
  , regDatraString
  , regAnyChar
  , regStr
  , regInhabitedStr
  , regRepeat
  , regConcat
  , regUnion
  , regStar
  , regNullable
  , regDeriv
  , OpaqueBounds (..)
  , StringLang (..)
  , langEmpty
  , langEmptyString
  , langLiteral
  , langDatraString
  , langCharSet
  , langAnyChar
  , langStr
  , langInhabitedStr
  , langStartsWithByte
  , langConcat
  , langUnion
  , langRepeat
  , langOpaque
  , langSuperset
  , langMember
  , langOverlapWitness
  , langIsSubset
  , langEquals
  , LangCardinality (..)
  , langCardinality
  , langUnambiguousConcat
  , StringFederation (..)
  , stringFederationEmpty
  , stringFederationLiteral
  , stringFederationUnion
  , stringFederationConcat
  , stringFederationMember
  , stringFederationSubset
  , stringFederationOverlap
  , stringFederationCardinality
  , stringFederationFiniteKeys
  , stringFederationSkeleton
  ) where

import Data.List (foldl', genericReplicate, sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Sequence (Seq (..))
import Data.Sequence qualified as Seq
import Data.Set (Set)
import Data.Set qualified as Set
import DatraTypes.Strings.Internal.Byte
import DatraTypes.Strings.Internal.Text
import Evaluation.Specification.Decision (Decision (..), decideAll, decideAny, mapDecision)
import Numeric.Natural (Natural)

-- | ACI-normalized regular expressions over 8-bit 'DatraByte's.
data RegularLang
  = RegEmpty
  | RegEps
  | RegCharSet !CharSet
  | RegConcat [RegularLang]
  | RegUnion [RegularLang]
  | RegStar RegularLang
  deriving (Eq, Ord, Show)

regEmpty :: RegularLang
regEmpty = RegEmpty

regEps :: RegularLang
regEps = RegEps

regCharSet :: CharSet -> RegularLang
regCharSet cs
  | charSetNull cs = RegEmpty
  | otherwise = RegCharSet cs

regByte :: DatraByte -> RegularLang
regByte = RegCharSet . singletonCharSet

regBytes :: [DatraByte] -> RegularLang
regBytes [] = RegEps
regBytes [byte] = regByte byte
regBytes bytes = RegConcat (map regByte bytes)

regNonEmptyString :: NonEmptyDatraString -> RegularLang
regNonEmptyString = regBytes . toBytes

regDatraString :: DatraString -> RegularLang
regDatraString EmptyDatraString = RegEps
regDatraString (NonEmptyDatraStringValue text) = regNonEmptyString text

regAnyChar :: RegularLang
regAnyChar = RegCharSet allCharSet

regStr :: RegularLang
regStr = RegStar regAnyChar

regInhabitedStr :: RegularLang
regInhabitedStr = regConcat [regAnyChar, regStr]

regStar :: RegularLang -> RegularLang
regStar RegEmpty = RegEps
regStar RegEps = RegEps
regStar (RegStar inner) = RegStar inner
regStar inner = RegStar inner

regRepeat :: Natural -> RegularLang -> RegularLang
regRepeat minimumCount inner
  | inner == RegEmpty = if minimumCount == 0 then RegEps else RegEmpty
  | inner == RegEps = RegEps
  | otherwise =
      regConcat (genericReplicate minimumCount inner <> [regStar inner])

regConcat :: [RegularLang] -> RegularLang
regConcat pieces =
  let flat = concatMap flatten pieces
  in if RegEmpty `elem` flat
      then RegEmpty
      else case filter (/= RegEps) flat of
        [] -> RegEps
        [single] -> single
        many -> RegConcat many
  where
    flatten (RegConcat nested) = nested
    flatten other = [other]

regUnion :: [RegularLang] -> RegularLang
regUnion branches =
  let flat = filter (/= RegEmpty) (concatMap flatten branches)
      (charSets, others) = foldr splitCharSet ([], []) flat
      mergedChars = case charSets of
        [] -> []
        _ -> [regCharSet (foldl' charSetUnion emptyCharSet charSets)]
      normalized = dedupSorted (sort (mergedChars <> others))
  in case normalized of
      [] -> RegEmpty
      [single] -> single
      many -> RegUnion many
  where
    flatten (RegUnion nested) = nested
    flatten other = [other]
    splitCharSet (RegCharSet cs) (css, rest) = (cs : css, rest)
    splitCharSet other (css, rest) = (css, other : rest)
    dedupSorted [] = []
    dedupSorted [x] = [x]
    dedupSorted (x : y : rest)
      | x == y = dedupSorted (y : rest)
      | otherwise = x : dedupSorted (y : rest)

-- | Whether a 'RegularLang' accepts the empty string.
regNullable :: RegularLang -> Bool
regNullable lang = case lang of
  RegEmpty -> False
  RegEps -> True
  RegCharSet _ -> False
  RegConcat pieces -> all regNullable pieces
  RegUnion branches -> any regNullable branches
  RegStar _ -> True

-- | Brzozowski derivative with respect to one byte.
regDeriv :: DatraByte -> RegularLang -> RegularLang
regDeriv byte lang = case lang of
  RegEmpty -> RegEmpty
  RegEps -> RegEmpty
  RegCharSet cs -> if charSetMember byte cs then RegEps else RegEmpty
  RegUnion branches -> regUnion (map (regDeriv byte) branches)
  RegConcat [] -> RegEmpty
  RegConcat (first : rest) ->
    let stepped = regConcat (regDeriv byte first : rest)
    in if regNullable first
        then regUnion [stepped, regDeriv byte (regConcat rest)]
        else stepped
  RegStar inner -> regConcat [regDeriv byte inner, RegStar inner]

regCharSets :: RegularLang -> [CharSet]
regCharSets lang = case lang of
  RegEmpty -> []
  RegEps -> []
  RegCharSet cs -> [cs]
  RegConcat pieces -> concatMap regCharSets pieces
  RegUnion branches -> concatMap regCharSets branches
  RegStar inner -> regCharSets inner

-- | Conservative regular over-approximation for opaque string predicates.
newtype OpaqueBounds = OpaqueBounds
  { opaqueSuperset :: RegularLang
  }
  deriving (Eq, Ord, Show)

-- | Unified string language: exact 'RegularLang' or opaque predicate bounded
-- by a regular superset.
data StringLang
  = RegularStringLang !RegularLang
  | OpaqueStringLang !OpaqueBounds !(DatraString -> Decision ())

langEmpty :: StringLang
langEmpty = RegularStringLang RegEmpty

langEmptyString :: StringLang
langEmptyString = RegularStringLang RegEps

langLiteral :: NonEmptyDatraString -> StringLang
langLiteral = RegularStringLang . regNonEmptyString

langDatraString :: DatraString -> StringLang
langDatraString = RegularStringLang . regDatraString

langCharSet :: CharSet -> StringLang
langCharSet = RegularStringLang . regCharSet

langAnyChar :: StringLang
langAnyChar = RegularStringLang regAnyChar

langStr :: StringLang
langStr = RegularStringLang regStr

langInhabitedStr :: StringLang
langInhabitedStr = RegularStringLang regInhabitedStr

langStartsWithByte :: DatraByte -> StringLang
langStartsWithByte byte = RegularStringLang (regConcat [regByte byte, regStr])

langOpaque :: RegularLang -> (DatraString -> Decision ()) -> StringLang
langOpaque superset = OpaqueStringLang (OpaqueBounds superset)

langSuperset :: StringLang -> RegularLang
langSuperset (RegularStringLang r) = r
langSuperset (OpaqueStringLang (OpaqueBounds r) _) = r

langConcat :: [StringLang] -> StringLang
langConcat pieces
  | any isLangEmpty pieces = langEmpty
  | otherwise = case traverse extractRegular pieces of
      Just regs -> RegularStringLang (regConcat regs)
      Nothing ->
        let superset = regConcat (map langSuperset pieces)
        in OpaqueStringLang (OpaqueBounds superset) (concatPredicate pieces)
  where
    isLangEmpty (RegularStringLang RegEmpty) = True
    isLangEmpty _ = False
    extractRegular (RegularStringLang r) = Just r
    extractRegular _ = Nothing
    concatPredicate [] candidate =
      case candidate of
        EmptyDatraString -> DecisionProved ()
        _ -> DecisionRefuted
    concatPredicate [single] candidate = langMember single candidate
    concatPredicate (first : rest) candidate =
      let bytes = datraStringToBytes candidate
          splits =
            [ (fromBytes (take i bytes), fromBytes (drop i bytes))
            | i <- [0 .. length bytes]
            ]
      in decideAny
          [ mapDecision (const ())
              (decideAll [langMember first left, concatPredicate rest right])
          | (left, right) <- splits
          ]

langUnion :: [StringLang] -> StringLang
langUnion branches =
  let nonEmptyBranches = filter (not . isLangEmpty) branches
  in case nonEmptyBranches of
      [] -> langEmpty
      [single] -> single
      _ -> case traverse extractRegular nonEmptyBranches of
        Just regs -> RegularStringLang (regUnion regs)
        Nothing ->
          let superset = regUnion (map langSuperset nonEmptyBranches)
          in OpaqueStringLang (OpaqueBounds superset) $ \candidate ->
              decideAny (map (`langMember` candidate) nonEmptyBranches)
  where
    isLangEmpty (RegularStringLang RegEmpty) = True
    isLangEmpty _ = False
    extractRegular (RegularStringLang r) = Just r
    extractRegular _ = Nothing

langRepeat :: Natural -> StringLang -> StringLang
langRepeat minimumCount (RegularStringLang inner) =
  RegularStringLang (regRepeat minimumCount inner)
langRepeat minimumCount (OpaqueStringLang (OpaqueBounds superset) predicate) =
  let repeatedSuperset = regRepeat minimumCount superset
  in OpaqueStringLang (OpaqueBounds repeatedSuperset) $ \candidate ->
      case langMember (RegularStringLang repeatedSuperset) candidate of
        DecisionRefuted -> DecisionRefuted
        _ ->
          if minimumCount == 0 && candidate == EmptyDatraString
            then DecisionProved ()
            else
              if minimumCount == 1 && candidate /= EmptyDatraString
                then case predicate candidate of
                  DecisionProved () -> DecisionProved ()
                  _ -> DecisionUndecidable
                else DecisionUndecidable

-- | Exact @O(|s|)@ membership for regular languages; predicate check for opaque.
langMember :: StringLang -> DatraString -> Decision ()
langMember (RegularStringLang reg) candidate =
  let finalState = foldl' (flip regDeriv) reg (datraStringToBytes candidate)
  in if regNullable finalState then DecisionProved () else DecisionRefuted
langMember (OpaqueStringLang (OpaqueBounds superset) predicate) candidate =
  case langMember (RegularStringLang superset) candidate of
    DecisionRefuted -> DecisionRefuted
    _ -> predicate candidate

-- | Decide whether @L1 ∩ L2@ is inhabited, returning the shortest concrete
-- overlapping string witness when proved non-empty, 'DecisionRefuted' when
-- proved disjoint, or 'DecisionUndecidable' for unresolved opaque predicates.
langOverlapWitness :: StringLang -> StringLang -> Decision DatraString
langOverlapWitness (RegularStringLang left) (RegularStringLang right) =
  regOverlapWitness left right
langOverlapWitness left right =
  case regOverlapWitness (langSuperset left) (langSuperset right) of
    DecisionRefuted -> DecisionRefuted
    DecisionProved candidate ->
      case (langMember left candidate, langMember right candidate) of
        (DecisionProved (), DecisionProved ()) -> DecisionProved candidate
        _ -> DecisionUndecidable
    DecisionUndecidable -> DecisionUndecidable

regOverlapWitness :: RegularLang -> RegularLang -> Decision DatraString
regOverlapWitness left0 right0
  | left0 == RegEmpty || right0 == RegEmpty = DecisionRefuted
  | otherwise = bfs Set.empty (Seq.singleton ((left0, right0), []))
  where
    minterms = charSetMinterms (regCharSets left0 <> regCharSets right0)
    representatives = [b | cs <- minterms, Just b <- [charSetMinByte cs]]
    bfs _ Seq.Empty = DecisionRefuted
    bfs visited (((left, right), revPath) :<| queue)
      | left == RegEmpty || right == RegEmpty = bfs visited queue
      | regNullable left && regNullable right =
          DecisionProved (fromBytes (reverse revPath))
      | Set.member (left, right) visited = bfs visited queue
      | otherwise =
          let visited' = Set.insert (left, right) visited
              nextStates =
                [ ((dl, dr), byte : revPath)
                | byte <- representatives
                , let dl = regDeriv byte left
                      dr = regDeriv byte right
                , dl /= RegEmpty && dr /= RegEmpty
                , not (Set.member (dl, dr) visited')
                ]
          in bfs visited' (queue <> Seq.fromList nextStates)

-- | Decide @L1 ⊆ L2@ via exact product BFS over @(L1, L2)@ checking for any
-- reachable counterexample @(nullable L1 && not (nullable L2))@.
langIsSubset :: StringLang -> StringLang -> Decision ()
langIsSubset (RegularStringLang left) (RegularStringLang right) =
  regIsSubset left right
langIsSubset left (RegularStringLang right) =
  case regIsSubset (langSuperset left) right of
    DecisionProved () -> DecisionProved ()
    _ -> DecisionUndecidable
langIsSubset (RegularStringLang RegEmpty) _ = DecisionProved ()
langIsSubset _ _ = DecisionUndecidable

regIsSubset :: RegularLang -> RegularLang -> Decision ()
regIsSubset left0 right0
  | left0 == RegEmpty = DecisionProved ()
  | left0 == right0 = DecisionProved ()
  | otherwise = bfs Set.empty (Seq.singleton (left0, right0))
  where
    minterms = charSetMinterms (regCharSets left0 <> regCharSets right0)
    representatives = [b | cs <- minterms, Just b <- [charSetMinByte cs]]
    bfs _ Seq.Empty = DecisionProved ()
    bfs visited ((left, right) :<| queue)
      | left == RegEmpty = bfs visited queue
      | regNullable left && not (regNullable right) = DecisionRefuted
      | Set.member (left, right) visited = bfs visited queue
      | otherwise =
          let visited' = Set.insert (left, right) visited
              nextStates =
                [ (dl, dr)
                | byte <- representatives
                , let dl = regDeriv byte left
                      dr = regDeriv byte right
                , dl /= RegEmpty
                , not (Set.member (dl, dr) visited')
                ]
          in bfs visited' (queue <> Seq.fromList nextStates)

langEquals :: StringLang -> StringLang -> Decision ()
langEquals left right =
  mapDecision (const ()) (decideAll [langIsSubset left right, langIsSubset right left])

data LangCardinality
  = LangCardEmpty
  | LangCardFinite !Natural [DatraString]
  | LangCardInfinite !DatraString !DatraString
  | LangCardUnknown
  deriving (Eq, Show)

-- | Exact deduplicated cardinality and lazy members / witnesses for a 'StringLang'.
langCardinality :: StringLang -> LangCardinality
langCardinality (OpaqueStringLang (OpaqueBounds superset) _) =
  case langCardinality (RegularStringLang superset) of
    LangCardEmpty -> LangCardEmpty
    _ -> LangCardUnknown
langCardinality (RegularStringLang RegEmpty) = LangCardEmpty
langCardinality (RegularStringLang RegEps) =
  LangCardFinite 1 [EmptyDatraString]
langCardinality (RegularStringLang reg0) =
  let (startId, accepting, edges) = buildDfa reg0
      live = coaccessible accepting edges
  in if not (Set.member startId live)
      then LangCardEmpty
      else
        let liveEdges =
              Map.map (filter (\(_, target) -> Set.member target live))
                (Map.restrictKeys edges live)
            liveAccepting = Set.intersection accepting live
        in case topoOrder live liveEdges of
            Nothing ->
              case takeTwoWitnesses startId liveAccepting liveEdges of
                first : second : _ -> LangCardInfinite first second
                _ -> LangCardUnknown
            Just ordered ->
              let counts = foldl' (accumulateCount liveAccepting liveEdges) Map.empty (reverse ordered)
                  total = Map.findWithDefault 0 startId counts
              in LangCardFinite total (enumerateDfa startId liveAccepting liveEdges)
  where
    minterms = charSetMinterms (regCharSets reg0)
    mintermReps = [(cs, b) | cs <- minterms, Just b <- [charSetMinByte cs]]

    buildDfa :: RegularLang -> (Int, Set Int, Map Int [(CharSet, Int)])
    buildDfa initial = go (Map.singleton initial 0) 1 (Seq.singleton (initial, 0)) Set.empty Map.empty
      where
        go _ _ Seq.Empty acc edg = (0, acc, edg)
        go ids nextId ((state, sid) :<| queue) acc edg =
          let acc' = if regNullable state then Set.insert sid acc else acc
              step (m, nid, q, out) (cs, repByte) =
                let nextState = regDeriv repByte state
                in if nextState == RegEmpty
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
                foldl' step (ids, nextId, queue, []) mintermReps
              edg' = Map.insert sid (reverse revTransitions) edg
          in go ids' nextId' queue' acc' edg'

    coaccessible :: Set Int -> Map Int [(CharSet, Int)] -> Set Int
    coaccessible accepting edges =
      let revAdj =
            Map.foldrWithKey
              (\src outs acc ->
                foldl' (\m (_, dst) -> Map.insertWith (<>) dst [src] m) acc outs)
              Map.empty
              edges
          bfs seen Seq.Empty = seen
          bfs seen (u :<| q) =
            let preds = filter (`Set.notMember` seen) (Map.findWithDefault [] u revAdj)
                seen' = foldl' (flip Set.insert) seen preds
            in bfs seen' (q <> Seq.fromList preds)
      in bfs accepting (Seq.fromList (Set.toList accepting))

    topoOrder :: Set Int -> Map Int [(CharSet, Int)] -> Maybe [Int]
    topoOrder nodes edges =
      let zeroIn = Map.fromSet (const (0 :: Int)) nodes
          inDeg =
            Map.foldr
              (\outs acc ->
                foldl' (\m (_, dst) -> Map.adjust (+ 1) dst m) acc outs)
              zeroIn
              edges
          initial = Seq.fromList [u | (u, d) <- Map.toList inDeg, d == 0]
          go Seq.Empty _ out
            | length out == Set.size nodes = Just (reverse out)
            | otherwise = Nothing
          go (u :<| q) degs out =
            let targets = map snd (Map.findWithDefault [] u edges)
                step (dMap, qq) dst =
                  let d' = Map.findWithDefault 0 dst dMap - 1
                      dMap' = Map.insert dst d' dMap
                  in (dMap', if d' == 0 then qq :|> dst else qq)
                (degs', q') = foldl' step (degs, q) targets
            in go q' degs' (u : out)
      in go initial inDeg []

    accumulateCount
      :: Set Int
      -> Map Int [(CharSet, Int)]
      -> Map Int Natural
      -> Int
      -> Map Int Natural
    accumulateCount accepting edges counts node =
      let here = if Set.member node accepting then 1 else 0
          outgoing =
            sum
              [ charSetSize cs * Map.findWithDefault 0 dst counts
              | (cs, dst) <- Map.findWithDefault [] node edges
              ]
      in Map.insert node (here + outgoing) counts

    takeTwoWitnesses :: Int -> Set Int -> Map Int [(CharSet, Int)] -> [DatraString]
    takeTwoWitnesses startId accepting edges =
      go (Seq.singleton (startId, [])) []
      where
        go _ found | length found >= 2 = reverse found
        go Seq.Empty found = reverse found
        go ((u, revBytes) :<| q) found =
          let candidate = fromBytes (reverse revBytes)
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

    -- Deterministic DFA transitions use pairwise-disjoint CharSets, so each
    -- accepting path in the DAG yields a unique string lazily without duplicates.
    enumerateDfa :: Int -> Set Int -> Map Int [(CharSet, Int)] -> [DatraString]
    enumerateDfa startId accepting edges =
      map fromBytes (go startId)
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

-- | Decide whether concatenation @L_0 · L_1 · ... · L_{k-1}@ is unambiguous.
langUnambiguousConcat :: [StringLang] -> Decision ()
langUnambiguousConcat [] = DecisionProved ()
langUnambiguousConcat [_] = DecisionProved ()
langUnambiguousConcat pieces =
  case traverse extractRegular pieces of
    Nothing -> DecisionUndecidable
    Just regs -> go regs
  where
    extractRegular (RegularStringLang r) = Just r
    extractRegular _ = Nothing
    go [] = DecisionProved ()
    go [_] = DecisionProved ()
    go (first : rest) =
      case regUnambiguousPair first (regConcat rest) of
        DecisionProved () -> go rest
        other -> other

data AmbiguityState
  = BothInA !RegularLang
  | FirstInB !RegularLang !RegularLang
  | BothInB !RegularLang !RegularLang
  deriving (Eq, Ord)

regUnambiguousPair :: RegularLang -> RegularLang -> Decision ()
regUnambiguousPair langA langB
  | langA == RegEmpty || langB == RegEmpty = DecisionProved ()
  | otherwise = bfs Set.empty (Seq.singleton (BothInA langA))
  where
    minterms = charSetMinterms (regCharSets langA <> regCharSets langB)
    representatives = [b | cs <- minterms, Just b <- [charSetMinByte cs]]

    bfs _ Seq.Empty = DecisionProved ()
    bfs visited (state :<| queue)
      | Set.member state visited = bfs visited queue
      | BothInB b1 b2 <- state
      , regNullable b1 && regNullable b2 = DecisionRefuted
      | otherwise =
          let visited' = Set.insert state visited
              nextStates =
                filter (`Set.notMember` visited') (expandState state)
          in bfs visited' (queue <> Seq.fromList nextStates)

    expandState :: AmbiguityState -> [AmbiguityState]
    expandState state = case state of
      BothInA a ->
        let stayInA =
              [ BothInA d
              | byte <- representatives
              , let d = regDeriv byte a
              , d /= RegEmpty
              ]
            splitFirstNow =
              if regNullable a
                then
                  [ FirstInB db da2
                  | byte <- representatives
                  , let db = regDeriv byte langB
                        da2 = regDeriv byte a
                  , db /= RegEmpty && da2 /= RegEmpty
                  ]
                else []
        in stayInA <> splitFirstNow
      FirstInB b1 a2 ->
        let staySplit =
              [ FirstInB db da2
              | byte <- representatives
              , let db = regDeriv byte b1
                    da2 = regDeriv byte a2
              , db /= RegEmpty && da2 /= RegEmpty
              ]
            splitSecondNow =
              if regNullable a2
                then [BothInB b1 langB]
                else []
        in staySplit <> splitSecondNow
      BothInB b1 b2 ->
        [ BothInB d1 d2
        | byte <- representatives
        , let d1 = regDeriv byte b1
              d2 = regDeriv byte b2
        , d1 /= RegEmpty && d2 /= RegEmpty
        ]

-- | Opaque witness-bearing string federation replacing @StringImage@.
data StringFederation witness = StringFederation
  { stringFederationLang :: !StringLang
  , stringFederationSelect :: DatraString -> Decision witness
  }

instance Functor StringFederation where
  fmap transform federation =
    federation
      { stringFederationSelect = mapDecision transform . stringFederationSelect federation
      }

stringFederationEmpty :: StringFederation witness
stringFederationEmpty = StringFederation langEmpty (const DecisionRefuted)

stringFederationLiteral :: DatraString -> witness -> StringFederation witness
stringFederationLiteral expected witness =
  StringFederation (langDatraString expected) $ \candidate ->
    if candidate == expected then DecisionProved witness else DecisionRefuted

stringFederationUnion
  :: StringFederation witness
  -> StringFederation witness
  -> StringFederation witness
stringFederationUnion left right =
  StringFederation
    (langUnion [stringFederationLang left, stringFederationLang right])
    (\candidate ->
      decideAny
        [ stringFederationSelect left candidate
        , stringFederationSelect right candidate
        ])

stringFederationConcat
  :: (a -> b -> c)
  -> StringFederation a
  -> StringFederation b
  -> StringFederation c
stringFederationConcat combine left right =
  StringFederation
    combinedLang
    (\candidate ->
      case langMember combinedLang candidate of
        DecisionRefuted -> DecisionRefuted
        _ ->
          let bytes = datraStringToBytes candidate
              splits =
                [ (fromBytes (take i bytes), fromBytes (drop i bytes))
                | i <- [0 .. length bytes]
                ]
          in decideAny
              [ case (stringFederationSelect left l, stringFederationSelect right r) of
                  (DecisionProved lw, DecisionProved rw) -> DecisionProved (combine lw rw)
                  (DecisionRefuted, _) -> DecisionRefuted
                  (_, DecisionRefuted) -> DecisionRefuted
                  _ -> DecisionUndecidable
              | (l, r) <- splits
              ])
  where
    combinedLang = langConcat [stringFederationLang left, stringFederationLang right]

stringFederationMember :: StringFederation witness -> DatraString -> Decision witness
stringFederationMember federation candidate =
  case langMember (stringFederationLang federation) candidate of
    DecisionRefuted -> DecisionRefuted
    _ -> stringFederationSelect federation candidate

stringFederationSubset :: StringFederation a -> StringFederation b -> Decision ()
stringFederationSubset left right =
  langIsSubset (stringFederationLang left) (stringFederationLang right)

stringFederationOverlap
  :: StringFederation left
  -> StringFederation right
  -> Decision (DatraString, left, right)
stringFederationOverlap left right =
  case langOverlapWitness (stringFederationLang left) (stringFederationLang right) of
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable -> DecisionUndecidable
    DecisionProved witness ->
      case (stringFederationSelect left witness, stringFederationSelect right witness) of
        (DecisionProved leftWitness, DecisionProved rightWitness) ->
          DecisionProved (witness, leftWitness, rightWitness)
        _ -> DecisionUndecidable

stringFederationCardinality :: StringFederation witness -> LangCardinality
stringFederationCardinality = langCardinality . stringFederationLang

stringFederationFiniteKeys :: StringFederation witness -> Maybe [DatraString]
stringFederationFiniteKeys federation =
  case stringFederationCardinality federation of
    LangCardEmpty -> Just []
    LangCardFinite _ members -> Just members
    _ -> Nothing

-- | O(1)-lazy skeleton federation for unevaluated template heads: literal
-- chunks are exact while capture holes remain @Σ*@.
stringFederationSkeleton :: [Either DatraString ()] -> StringFederation ()
stringFederationSkeleton pieces =
  let lang =
        langConcat
          [ case piece of
              Left literal -> langDatraString literal
              Right () -> langStr
          | piece <- pieces
          ]
  in StringFederation lang (langMember lang)
