-- | Query template preparation and lazy row selection for @~@ lookup.
-- @rule@ declarations are excluded from @~@ results while still shadowing outer
-- bindings via lexical precedence.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Data.List (sortOn)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes, mapMaybe)
import Data.Set qualified as Set
import DatraLanguage.AST (SimpleIdentifierString (..), simpleIdentifierStringText)
import DatraLanguage.Scoping (staticIdentifierNames)
import DatraLanguage.SlotIndex (listSlotAt)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Lookup (lookupKeyFieldName, lookupValueFieldName)
import DatraTypes.Scope
  ( DependentDeclarationBinding (dependentDeclarationBindingHead)
  , DependentDeclarationImplementation (BoundEvaluatedValue)
  , DependentDeclarationLayer (dependentDeclarationLayerGroup)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , declarationGroupEntries
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression.Template
  ( prepareTemplateNameInverse
  , recoverTemplateName
  , requireNameWitness
  , templateNameLanguage
  , templateNameSourceOrder
  )
import Evaluation.Scope
  ( declarationBranchSkeletonLang
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationIsRule
  , scopedIdentifierBranches
  )
import Evaluation.Scope.Lookup
  ( SelectMember
  , resolveIdentifierAccess
  , scopeLookupNameExists
  )
import FoliageMap (foliageMap, foliageMapRankOf)

evaluateLookup
  :: SelectMember
  -> Scope
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateLookup select scope query =
  case Strings.valueString query of
    Just Nothing -> Right (makeAtlasMap 0 [])
    Just (Just literal) -> do
      let key = Strings.nonEmptyStringToText literal
      exists <- contains key
      pure (lookupResult resolve [(literal, key) | exists])
    Nothing -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup contains resolve scope template
      Nothing
        | Strings.valueProducesStrings query ->
            evaluateTemplateLookup contains resolve scope
              (Strings.singletonCaptureTemplate query query)
        | otherwise -> Left (LookupRequiresString (interpretedValueKind query))
  where
    contains = scopeLookupNameExists select scope
    resolve = resolveIdentifierAccess select scope

evaluateTemplateLookup
  :: (String -> Either InterpretingError Bool)
  -> (String -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateTemplateLookup contains resolve scope template = do
  inverse <- prepareTemplateNameInverse scope template
  let queryLang = templateNameLanguage inverse
      traversal = foliageMap (templateNameSourceOrder inverse)
      ranked entry@(literal, key) = do
        witness <- recoverTemplateName inverse literal >>= requireNameWitness
        case witness of
          Just (position, _)
            | Just rank <- foliageMapRankOf traversal position -> do
                visible <- contains key
                pure (if visible then Just (rank, entry) else Nothing)
          _ -> pure Nothing
  candidates <- case Strings.langFiniteEnumeration queryLang of
    Just (_, keys) ->
      pure [(lit, Strings.nonEmptyStringToText lit) | Just lit <- keys]
    Nothing ->
      scopeLayerCandidates queryLang (scopeDependentDeclarationLayers scope)
  matches <- catMaybes <$> traverse ranked (stableUnique candidates)
  pure (lookupResult resolve (map snd (sortOn fst matches)))

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [(Strings.NonEmptyDatraString, String)]
  -> InterpretedValue
lookupResult _ [] = makeAtlasMap 0 []
lookupResult resolve keys =
  makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position >>= (`listSlotAt` keys) of
      Just (literal, key) -> Just . lookupRowValue literal <$> resolve key
      Nothing -> Right Nothing)

lookupRowValue
  :: Strings.NonEmptyDatraString
  -> InterpretedValue
  -> InterpretedValue
lookupRowValue literal resolved =
  makeAtlasMapPreservingSingleton 2
    [ fieldType lookupKeyFieldName (Strings.nonEmptyStringValue literal)
    , fieldType lookupValueFieldName resolved
    ]
  where
    fieldType (SimpleIdentifierString raw) underlying =
      case Strings.nonEmptyFromText raw of
        Just fieldLit -> identifierTypeValue (Strings.nonEmptyLangLiteral fieldLit) underlying
        Nothing -> underlying

scopeLayerCandidates
  :: Strings.StringLang
  -> [DependentDeclarationLayer]
  -> Either InterpretingError [(Strings.NonEmptyDatraString, String)]
scopeLayerCandidates queryLang layers =
  map (\lit -> (lit, Strings.nonEmptyStringToText lit)) . concat
    <$> traverse (layerLookupKeys queryLang) layers

layerLookupKeys
  :: Strings.StringLang
  -> DependentDeclarationLayer
  -> Either InterpretingError [Strings.NonEmptyDatraString]
layerLookupKeys queryLang layer =
  concat <$> traverse (entryLookupKeys queryLang)
    (declarationGroupEntries (dependentDeclarationLayerGroup layer))

entryLookupKeys
  :: Strings.StringLang
  -> (ScopedDependentDeclaration, Maybe DeclarationNameEvidence)
  -> Either InterpretingError [Strings.NonEmptyDatraString]
entryLookupKeys queryLang (scoped, mEvidence)
  | scopedDependentDeclarationIsRule scoped = Right []
  | BoundEvaluatedValue names _ <- scopedDependentDeclarationImplementation scoped =
      case Strings.langOverlapWitness (Strings.nonEmptyLangToLang names) queryLang of
        DecisionRefuted -> Right []
        _ -> maybe (Left AmbiguousStringTemplate) Right (Strings.nonEmptyLangFiniteKeys names)
  | Just evidence <- mEvidence =
      concat <$> traverse (branchKeys queryLang)
        (zip (scopedIdentifierBranches scoped) (declarationPreparedBranches evidence))
  | otherwise =
      Right (mapMaybe
        (Strings.nonEmptyFromText . simpleIdentifierStringText)
        (staticIdentifierNames (dependentDeclarationBindingHead (scopedDeclarationBinding scoped))))

branchKeys
  :: Strings.StringLang
  -> (NonEmpty.NonEmpty (StringTemplateInterpolation Expression), Either InterpretingError PreparedDependentDeclaration)
  -> Either InterpretingError [Strings.NonEmptyDatraString]
branchKeys queryLang (writtenBranch, preparedEither) =
  case Strings.langOverlapWitness (declarationBranchSkeletonLang (NonEmpty.toList writtenBranch)) queryLang of
    DecisionRefuted -> Right []
    _ -> do
      prepared <- preparedEither
      case prepared of
        LiteralDeclarationBranch lit -> Right [lit]
        ParameterizedDeclarationBranch _ branchTemplate -> do
          federation <- Strings.prepareTemplateIdentifierImage branchTemplate
          let branchLang = Strings.nonEmptyFederationLang federation
          case Strings.langOverlapWitness (Strings.nonEmptyLangToLang branchLang) queryLang of
            DecisionRefuted -> Right []
            _ -> maybe (Left AmbiguousStringTemplate) Right (Strings.nonEmptyLangFiniteKeys branchLang)

stableUnique :: [(Strings.NonEmptyDatraString, String)] -> [(Strings.NonEmptyDatraString, String)]
stableUnique = go Set.empty
  where
    go _ [] = []
    go seen (entry@(literal, _) : remaining)
      | Set.member literal seen = go seen remaining
      | otherwise = entry : go (Set.insert literal seen) remaining
