-- | Single opaque authority for 'NamedNamespace', 'DependentDeclarationFamily',
-- 'LazyMember', 'OrdinalAvailability', and 'DeclarationFamilyEnumeration'.
-- Hidden in Cabal @other-modules@; re-exported opaquely through 'DatraTypes'.
module Evaluation.Namespace
  ( LazyMember (demandNamedMember)
  , lazyMember
  , mapLazyMember
  , NamedNamespace
  , OrdinalMemberProjection
  , OrdinalAvailability
  , DeclarationFamilyEnumeration
  , DependentDeclarationFamily
  , emptyNamedNamespace
  , singletonNamedNamespace
  , namedNamespaceFromSelector
  , mapNamedNamespace
  , filterMapNamedNamespace
  , selectNamedNamespaceMember
  , namedNamespaceIsEmpty
  , langFiniteKeysOverlapping
  , namedNamespaceMatchingKeys
  , appendNamedNamespaces
  , unionNamedNamespaces
  , ordinalProjection
  , singletonOrdinalProjection
  , ordinalAvailable
  , ordinalUnavailable
  , requireOrdinalAvailable
  , appendOrdinalAvailability
  , makeDeclarationFamilyEnumeration
  , unavailableDeclarationFamilyEnumeration
  , combineDeclarationFamilyEnumerations
  , emptyDependentDeclarationFamily
  , isEmptyDependentDeclarationFamily
  , valueDeclarationFamily
  , enumeratedDeclarationFamily
  , indexedDeclarationFamily
  , dependentDeclarationFamilyNamespace
  , dependentDeclarationFamilyEnumeration
  , mapDependentDeclarationFamily
  , filterMapDependentDeclarationFamily
  , appendDependentDeclarationFamilies
  , unionDependentDeclarationFamilies
  , specificationTargetPresentation
  , specifyDependentDeclarationFamily
  , coalizeDependentDeclarationFamily
  , coalizeDependentDeclarationFamilyWith
  , finiteDependentDeclarationFamilyMembers
  , enumerateOrdinalProjection
  ) where

import BooleanType (DatraBoolean (..))
import Data.Maybe (catMaybes)
import DatraLanguage.SlotIndex (indexedSlots, listSlotAt, slotOffset)
import DatraOrdinal
  ( Ordinal
  , finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omega
  )
import DatraTypes.Strings.Internal.Lang
  ( StringLang
  , langEmpty
  , langFiniteEnumeration
  , langIsEmpty
  , langMember
  , langOverlapWitness
  , langUnion
  , nonEmptyLangToLang
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyStringToText
  )
import Evaluation.Error (InterpretingError (..), NameOverlap (..))
import Evaluation.Specification.Decision (decisionNotRefuted, decisionRefuted)
import Evaluation.Value
import Numeric.Natural (Natural)
import OrdinalEnumeration (enumerationRank, ordinalAtEnumerationRank, ordinalEnumeration)

lazyMember :: Either InterpretingError NamedMember -> LazyMember
lazyMember = LazyMember

mapLazyMember
  :: (NamedMember -> Either InterpretingError NamedMember)
  -> LazyMember
  -> LazyMember
mapLazyMember f (LazyMember demand) = LazyMember (demand >>= f)

emptyNamedNamespace :: NamedNamespace
emptyNamedNamespace = NamedNamespace langEmpty (const (Right Nothing))

keyInDomain :: StringLang -> NonEmptyDatraString -> Bool
keyInDomain domain candidate =
  decisionNotRefuted (langMember domain (Just candidate))

singletonNamedNamespace
  :: StringLang
  -> (NonEmptyDatraString -> Either InterpretingError NamedMember)
  -> NamedNamespace
singletonNamedNamespace domain select = NamedNamespace domain $ \key ->
  if keyInDomain domain key
    then Right (Just (LazyMember (select key)))
    else Right Nothing

namedNamespaceFromSelector
  :: StringLang
  -> (NonEmptyDatraString -> Either InterpretingError (Maybe LazyMember))
  -> NamedNamespace
namedNamespaceFromSelector = NamedNamespace

selectNamedNamespaceMember
  :: NamedNamespace
  -> NonEmptyDatraString
  -> Either InterpretingError (Maybe LazyMember)
selectNamedNamespaceMember = namedNamespaceSelectMember

namedNamespaceIsEmpty :: NamedNamespace -> Bool
namedNamespaceIsEmpty = langIsEmpty . namedNamespaceKeyDomain

langFiniteKeysOverlapping
  :: StringLang
  -> NonEmptyStringLang
  -> Either InterpretingError [NonEmptyDatraString]
langFiniteKeysOverlapping domain queryLang
  | decisionRefuted (langOverlapWitness domain (nonEmptyLangToLang queryLang)) = Right []
  | Just (_, keys) <- langFiniteEnumeration domain = Right (catMaybes keys)
  | otherwise = Left AmbiguousStringTemplate

namedNamespaceMatchingKeys
  :: NonEmptyStringLang
  -> NamedNamespace
  -> Either InterpretingError [NonEmptyDatraString]
namedNamespaceMatchingKeys queryLang ns =
  langFiniteKeysOverlapping (namedNamespaceKeyDomain ns) queryLang

-- | Strictly phase-1 lazy mapping over namespace values: never forces a
-- member's payload during key selection (preserves laziness for streams).
mapNamedNamespace
  :: (NamedMember -> Either InterpretingError NamedMember)
  -> NamedNamespace
  -> NamedNamespace
mapNamedNamespace f ns = NamedNamespace (namedNamespaceKeyDomain ns) $ \key ->
  fmap (mapLazyMember f) <$> namedNamespaceSelectMember ns key

-- | Explicit filtering map over namespace members (demands each matched member
-- to decide whether to retain or drop it).
filterMapNamedNamespace
  :: (NamedMember -> Either InterpretingError (Maybe NamedMember))
  -> NamedNamespace
  -> NamedNamespace
filterMapNamedNamespace f ns = NamedNamespace (namedNamespaceKeyDomain ns) $ \key -> do
  matched <- namedNamespaceSelectMember ns key
  case matched of
    Nothing -> Right Nothing
    Just (LazyMember demand) -> case demand >>= f of
      Left failure -> Right (Just (LazyMember (Left failure)))
      Right Nothing -> Right Nothing
      Right (Just member) -> Right (Just (LazyMember (Right member)))

combineNamedNamespaces
  :: (NonEmptyDatraString -> LazyMember -> LazyMember -> Either InterpretingError LazyMember)
  -> NamedNamespace
  -> NamedNamespace
  -> NamedNamespace
combineNamedNamespaces mergeCollision left right = NamedNamespace domain select
  where
    domain = langUnion [namedNamespaceKeyDomain left, namedNamespaceKeyDomain right]
    select key
      | not (keyInDomain domain key) = Right Nothing
      | otherwise = do
          l <- namedNamespaceSelectMember left key
          r <- namedNamespaceSelectMember right key
          case (l, r) of
            (Nothing, m) -> Right m
            (m, Nothing) -> Right m
            (Just lMember, Just rMember) -> Just <$> mergeCollision key lMember rMember

appendNamedNamespaces :: NamedNamespace -> NamedNamespace -> NamedNamespace
appendNamedNamespaces = combineNamedNamespaces $ \key _ _ ->
  Left (OverlappingNames (NameOverlap (Just (nonEmptyStringToText key)) Nothing))

unionNamedNamespaces
  :: ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> NamedNamespace
  -> NamedNamespace
  -> NamedNamespace
unionNamedNamespaces combine = combineNamedNamespaces $ \key lMember rMember ->
  Right $ LazyMember $ do
    lv <- demandNamedMember lMember
    rv <- demandNamedMember rMember
    NamedMember (nonEmptyStringToText key) <$> combine [namedMemberValue lv, namedMemberValue rv]

ordinalProjection
  :: Ordinal
  -> (Ordinal -> Either InterpretingError (Maybe NamedMember))
  -> OrdinalMemberProjection
ordinalProjection orderType lookupAt =
  OrdinalSequence orderType (Just . lookupAt)

singletonOrdinalProjection
  :: Either InterpretingError NamedMember
  -> OrdinalMemberProjection
singletonOrdinalProjection member =
  singletonOrdinalSequence (Just <$> member)

ordinalMemberAt
  :: OrdinalMemberProjection
  -> Ordinal
  -> Either InterpretingError (Maybe NamedMember)
ordinalMemberAt proj position =
  maybe (Right Nothing) id (ordinalSequenceValueAt proj position)

mapOrdinalMemberProjection
  :: (NamedMember -> Either InterpretingError (Maybe NamedMember))
  -> OrdinalMemberProjection
  -> OrdinalMemberProjection
mapOrdinalMemberProjection f =
  fmap (>>= maybe (Right Nothing) f)

ordinalAvailable :: OrdinalMemberProjection -> OrdinalAvailability
ordinalAvailable = OrdinalAvailable

ordinalUnavailable :: InterpretingError -> OrdinalAvailability
ordinalUnavailable = OrdinalUnavailable

requireOrdinalAvailable
  :: OrdinalAvailability
  -> Either InterpretingError OrdinalMemberProjection
requireOrdinalAvailable (OrdinalAvailable proj) = Right proj
requireOrdinalAvailable (OrdinalUnavailable err) = Left err

appendOrdinalAvailability
  :: [Either InterpretingError OrdinalAvailability]
  -> Either InterpretingError OrdinalAvailability
appendOrdinalAvailability = foldr step (Right mempty)
  where
    step left right = do
      l <- left
      case l of
        OrdinalUnavailable err -> Right (OrdinalUnavailable err)
        OrdinalAvailable lp -> (OrdinalAvailable lp <>) <$> right

makeDeclarationFamilyEnumeration
  :: Either InterpretingError OrdinalMemberProjection
  -> Either InterpretingError OrdinalAvailability
  -> DeclarationFamilyEnumeration
makeDeclarationFamilyEnumeration = DeclarationFamilyEnumeration

unavailableDeclarationFamilyEnumeration
  :: InterpretingError
  -> DeclarationFamilyEnumeration
unavailableDeclarationFamilyEnumeration err =
  DeclarationFamilyEnumeration (Left err) (Right (OrdinalUnavailable err))

combineDeclarationFamilyEnumerations
  :: [DeclarationFamilyEnumeration]
  -> Maybe DeclarationFamilyEnumeration
combineDeclarationFamilyEnumerations [] = Nothing
combineDeclarationFamilyEnumerations enumerations = Just $
  DeclarationFamilyEnumeration
    (mconcat <$> traverse familyCollectionProjection enumerations)
    (appendOrdinalAvailability (map familyOrdinalProjection enumerations))

valueDeclarationFamily :: NamedNamespace -> DependentDeclarationFamily
valueDeclarationFamily ns = DependentDeclarationFamily ns Nothing

emptyDependentDeclarationFamily :: DependentDeclarationFamily
emptyDependentDeclarationFamily = valueDeclarationFamily emptyNamedNamespace

isEmptyDependentDeclarationFamily :: Maybe DependentDeclarationFamily -> Bool
isEmptyDependentDeclarationFamily Nothing = True
isEmptyDependentDeclarationFamily (Just family) =
  namedNamespaceIsEmpty (dependentDeclarationFamilyNamespace family)

enumeratedDeclarationFamily
  :: NamedNamespace
  -> Maybe DeclarationFamilyEnumeration
  -> DependentDeclarationFamily
enumeratedDeclarationFamily = DependentDeclarationFamily

indexedDeclarationFamily
  :: [(String, NonEmptyStringLang)]
  -> (Natural -> Either InterpretingError (Maybe InterpretedValue))
  -> DependentDeclarationFamily
indexedDeclarationFamily names lookupAt =
  DependentDeclarationFamily ns (Just enumeration)
  where
    domain = langUnion (map (nonEmptyLangToLang . snd) names)
    indexed = indexedSlots names
    projection = OrdinalSequence (finiteOrdinal (fromIntegral (length names))) $ \position -> do
      idx <- naturalAtOrdinal position
      (label, _) <- listSlotAt idx names
      pure (fmap (NamedMember label) <$> lookupAt idx)
    enumeration = DeclarationFamilyEnumeration
      (Right projection)
      (Right (OrdinalAvailable projection))
    ns = NamedNamespace domain $ \key ->
      if not (keyInDomain domain key)
        then Right Nothing
        else case [slot | (slot, (_, lang)) <- indexed, keyInDomain (nonEmptyLangToLang lang) key] of
          [] -> Right Nothing
          [slot] -> Right $ Just $ LazyMember $ do
            let label = nonEmptyStringToText key
            val <- lookupAt (slotOffset slot) >>= maybe (Left (UnknownIdentifier label)) Right
            Right (NamedMember label val)
          _ -> Left (OverlappingNames (NameOverlap (Just (nonEmptyStringToText key)) Nothing))

-- | Shared family transformation helper parameterized by the namespace and
-- ordinal-projection mappers.
mapDeclarationFamilyWith
  :: (NamedNamespace -> NamedNamespace)
  -> (OrdinalMemberProjection -> OrdinalMemberProjection)
  -> DependentDeclarationFamily
  -> DependentDeclarationFamily
mapDeclarationFamilyWith mapNs mapProj source = DependentDeclarationFamily
  (mapNs (dependentDeclarationFamilyNamespace source))
  (mapEnum <$> dependentDeclarationFamilyEnumeration source)
  where
    mapEnum enumeration = DeclarationFamilyEnumeration
      (mapProj <$> familyCollectionProjection enumeration)
      (fmap mapAvail (familyOrdinalProjection enumeration))
    mapAvail (OrdinalUnavailable err) = OrdinalUnavailable err
    mapAvail (OrdinalAvailable proj) = OrdinalAvailable (mapProj proj)

-- | Strictly phase-1 lazy mapping over a declaration family's members.
mapDependentDeclarationFamily
  :: (NamedMember -> Either InterpretingError NamedMember)
  -> DependentDeclarationFamily
  -> DependentDeclarationFamily
mapDependentDeclarationFamily f =
  mapDeclarationFamilyWith (mapNamedNamespace f) (mapOrdinalMemberProjection (fmap Just . f))

-- | Explicit filtering map over a declaration family's members.
filterMapDependentDeclarationFamily
  :: (NamedMember -> Either InterpretingError (Maybe NamedMember))
  -> DependentDeclarationFamily
  -> DependentDeclarationFamily
filterMapDependentDeclarationFamily f =
  mapDeclarationFamilyWith (filterMapNamedNamespace f) (mapOrdinalMemberProjection f)

foldDependentDeclarationFamilies
  :: (NamedNamespace -> NamedNamespace -> NamedNamespace)
  -> [Maybe DependentDeclarationFamily]
  -> Maybe DependentDeclarationFamily
foldDependentDeclarationFamilies step families =
  case [dependentDeclarationFamilyNamespace f | Just f <- families] of
    [] -> Nothing
    first : rest -> Just (valueDeclarationFamily (foldl' step first rest))

appendDependentDeclarationFamilies
  :: [Maybe DependentDeclarationFamily]
  -> Maybe DependentDeclarationFamily
appendDependentDeclarationFamilies = foldDependentDeclarationFamilies appendNamedNamespaces

unionDependentDeclarationFamilies
  :: ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> [Maybe DependentDeclarationFamily]
  -> Maybe DependentDeclarationFamily
unionDependentDeclarationFamilies combine =
  foldDependentDeclarationFamilies (unionNamedNamespaces combine)

-- | An argumentative-map specification records which ordered target alternative
-- matched this source. Fiber access and named projection follow that alternative.
specificationTargetPresentation
  :: InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> InterpretedValue
specificationTargetPresentation target member =
  case (exactValueForm target, member) of
    (Just (ArgumentativeMapForm _ underlying), EvaluatedArgumentativeMapMember _ selected) ->
      selectedAlternative underlying selected
    (Just (ArgumentativeMapForm _ underlying), _) -> selectedAlternative underlying member
    _ -> target
  where
    selectedAlternative value witness =
      case (exactValueForm value, witness) of
        (Just (EitherForm alternatives), EvaluatedEitherMember side selected) ->
          selectedAlternative
            (case side of
              DatraFalse -> evaluatedEitherLeft alternatives
              DatraTrue -> evaluatedEitherRight alternatives)
            selected
        _ -> value

specifyDependentDeclarationFamily
  :: (InterpretedValue -> InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> Maybe DependentDeclarationFamily
specifyDependentDeclarationFamily specify sourceValue target member =
  case (mSourceNs, mTargetNs) of
    (Nothing, Nothing) -> Nothing
    _ -> Just (valueDeclarationFamily (NamedNamespace domain select))
  where
    targetPresentation = specificationTargetPresentation target member
    mSourceNs = dependentDeclarationFamilyNamespace <$> interpretedDependentDeclarationFamily sourceValue
    mTargetNs = dependentDeclarationFamilyNamespace <$> interpretedDependentDeclarationFamily targetPresentation
    domain = langUnion (catMaybes [namedNamespaceKeyDomain <$> mSourceNs, namedNamespaceKeyDomain <$> mTargetNs])
    targetMap = interpretedMap targetPresentation
    sourceMap = interpretedMap sourceValue

    -- An assignment or specification target (e.g. @a : Nat := 2@ top-level or
    -- nested inside a sequential map) specifies against its target type
    -- annotation (@Nat@), not its default value (@2 ~> Nat@).
    specificationTargetType = valueFederation

    select key
      | not (keyInDomain domain key) = Right Nothing
      | otherwise = do
          src <- maybe (Right Nothing) (`namedNamespaceSelectMember` key) mSourceNs
          tgt <- maybe (Right Nothing) (`namedNamespaceSelectMember` key) mTargetNs
          case (src, tgt) of
            (Just sMember, Just tMember) ->
              Right $ Just $ LazyMember $ do
                s <- demandNamedMember sMember
                t <- demandNamedMember tMember
                NamedMember (nonEmptyStringToText key)
                  <$> specify (namedMemberValue s) (specificationTargetType (namedMemberValue t))
            (Just sMember, Nothing) -> Right (Just sMember)
            (Nothing, Just _) -> selectPositional key
            (Nothing, Nothing) -> Right Nothing

    selectPositional key =
      case naturalAtOrdinal (interpretedMapFinalOrderType targetMap) of
        Nothing -> Right Nothing
        Just count -> do
          let label = nonEmptyStringToText key
          matches <- concat <$> traverse (matchSlot key) (naturalsBelow count)
          case matches of
            [] -> Right Nothing
            [(index, tMember)] -> Right $ Just $ LazyMember $ do
              sField <- interpretedMapValueAtChecked sourceMap (finiteOrdinal index)
                >>= maybe (Left (UnknownIdentifier label)) Right
              tVal <- demandNamedMember tMember
              NamedMember label <$> specify sField (specificationTargetType (namedMemberValue tVal))
            _ -> Left (OverlappingNames (NameOverlap (Just label) Nothing))

    matchSlot key index = do
      mField <- interpretedMapValueAtChecked targetMap (finiteOrdinal index)
      case mField >>= interpretedDependentDeclarationFamily of
        Nothing -> Right []
        Just fieldFamily -> do
          matched <- namedNamespaceSelectMember (dependentDeclarationFamilyNamespace fieldFamily) key
          pure [(index, m) | Just m <- [matched]]

selectEnumerationProjection
  :: DependentDeclarationFamily
  -> Either InterpretingError (Maybe OrdinalMemberProjection)
selectEnumerationProjection family =
  case dependentDeclarationFamilyEnumeration family of
    Nothing -> Right Nothing
    Just enumeration -> do
      ordinal <- familyOrdinalProjection enumeration
      chosen <- case ordinal of
        OrdinalAvailable projection -> pure projection
        OrdinalUnavailable _ -> familyCollectionProjection enumeration
      pure (Just chosen)

coalizeDependentDeclarationFamilyWith
  :: (NamedMember -> InterpretedValue)
  -> DependentDeclarationFamily
  -> Either InterpretingError (Maybe InterpretedValue)
coalizeDependentDeclarationFamilyWith projectMember family = do
  mChosen <- selectEnumerationProjection family
  pure $ fmap
    (\chosen ->
      let normalized = enumerateOrdinalProjection chosen
      in withDependentDeclarationFamily family $
          makeCheckedLazyMapValue
            (ordinalSequenceOrderType normalized)
            (fmap (fmap projectMember) . ordinalMemberAt normalized))
    mChosen

coalizeDependentDeclarationFamily
  :: DependentDeclarationFamily
  -> Either InterpretingError (Maybe InterpretedValue)
coalizeDependentDeclarationFamily =
  coalizeDependentDeclarationFamilyWith namedMemberValue

-- | Materialize a finite list of named members from a declaration family's
-- enumeration when its ordinal length is finite, returning 'Nothing' for
-- transfinite families without forcing beyond the finite prefix.
finiteDependentDeclarationFamilyMembers
  :: DependentDeclarationFamily
  -> Either InterpretingError (Maybe [NamedMember])
finiteDependentDeclarationFamilyMembers family = do
  mChosen <- selectEnumerationProjection family
  case mChosen of
    Nothing -> Right (Just [])
    Just chosen -> case naturalAtOrdinal (ordinalSequenceOrderType chosen) of
      Nothing -> Right Nothing
      Just count -> do
        members <- traverse (ordinalMemberAt chosen . finiteOrdinal) (naturalsBelow count)
        pure (sequence members)

enumerateOrdinalProjection :: OrdinalMemberProjection -> OrdinalMemberProjection
enumerateOrdinalProjection source =
  case naturalAtOrdinal sourceOrder of
    Just _ -> source
    Nothing -> OrdinalSequence omega memberAt
  where
    sourceOrder = ordinalSequenceOrderType source
    traversal = ordinalEnumeration sourceOrder
    memberAt position = do
      rank <- naturalAtOrdinal position
      sourcePosition <- ordinalAtEnumerationRank traversal (enumerationRank rank)
      ordinalSequenceValueAt source sourcePosition
