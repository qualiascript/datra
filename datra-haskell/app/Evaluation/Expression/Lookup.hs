-- | Query template preparation and lazy row selection for @~@ lookup.
-- @rule@ declarations are excluded from @~@ results while still shadowing outer
-- bindings via lexical precedence.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Data.List (sortOn)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression
  , StringTemplateInterpolation
  )
import DatraLanguage.ContextualDeclaration (contextualSurfaceName)
import DatraLanguage.SlotIndex (listSlotAt)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Lookup (lookupKeyFieldName, lookupValueFieldName)
import DatraTypes.Scope
  ( DependentDeclarationImplementation
      ( BoundDeclarationSyntax
      , BoundEvaluatedValue
      , ContextualSurfaceBinding
      )
  , DependentDeclarationLayer
  , DependentDeclarationLayerContent (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration
  , declarationGroupEntries
  , layerContent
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
  , layerExposesName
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
    Just (Just literal) -> lookupLiteral literal
    Nothing -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup contains resolve scope template
      Nothing -> case identifierExpressionLang query of
        Just idLang -> case Strings.nonEmptyLangSingleLiteral idLang of
          Just literal -> lookupLiteral literal
          Nothing ->
            let asStrings = Strings.stringFederationValue (Strings.nonEmptyLangToLang idLang)
            in evaluateTemplateLookup contains resolve scope
                (Strings.singletonCaptureTemplate asStrings asStrings)
        Nothing
          | Strings.valueProducesStrings query ->
              evaluateTemplateLookup contains resolve scope
                (Strings.singletonCaptureTemplate query query)
          | otherwise -> Left (LookupRequiresString (interpretedValueKind query))
  where
    contains = scopeLookupNameExists select scope
    resolve = resolveIdentifierAccess select scope
    lookupLiteral literal = do
      exists <- contains (Strings.nonEmptyStringToText literal)
      pure (lookupResult resolve [literal | exists])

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
      ranked literal = do
        witness <- recoverTemplateName inverse literal >>= requireNameWitness
        case witness of
          Just (position, _)
            | Just rank <- foliageMapRankOf traversal position -> do
                visible <- contains (Strings.nonEmptyStringToText literal)
                pure (if visible then Just (rank, literal) else Nothing)
          _ -> pure Nothing
  candidates <- case Strings.langFiniteEnumeration queryLang of
    Just (_, keys) -> pure (catMaybes keys)
    Nothing -> concat <$> traverse (layerLookupKeys queryLang) (scopeDependentDeclarationLayers scope)
  matches <- catMaybes <$> traverse ranked (stableUnique candidates)
  pure (lookupResult resolve (map snd (sortOn fst matches)))

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [Strings.NonEmptyDatraString]
  -> InterpretedValue
lookupResult _ [] = makeAtlasMap 0 []
lookupResult resolve keys =
  makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position >>= (`listSlotAt` keys) of
      Just literal -> Just . lookupRowValue literal <$> resolve (Strings.nonEmptyStringToText literal)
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
    fieldType ident underlying =
      either (const underlying) (`identifierTypeValue` underlying) (simpleIdentifierNameLang ident)

layerLookupKeys
  :: Strings.StringLang
  -> DependentDeclarationLayer
  -> Either InterpretingError [Strings.NonEmptyDatraString]
layerLookupKeys queryLang layer =
  filter (layerExposesName layer . Strings.nonEmptyStringToText) <$>
    case layerContent layer of
      DeclarationGroupLayer group ->
        concat <$> traverse (entryLookupKeys queryLang) (declarationGroupEntries group)
      ValueNamespaceLayer ns ->
        let domain = namedNamespaceKeyDomain ns
        in case Strings.langOverlapWitness domain queryLang of
            DecisionRefuted -> Right []
            _ -> case Strings.langFiniteEnumeration domain of
              Just (_, keys) -> Right (catMaybes keys)
              Nothing -> Left AmbiguousStringTemplate

entryLookupKeys
  :: Strings.StringLang
  -> (ScopedDependentDeclaration, Maybe DeclarationNameEvidence)
  -> Either InterpretingError [Strings.NonEmptyDatraString]
entryLookupKeys queryLang (scoped, mEvidence)
  | scopedDependentDeclarationIsRule scoped = Right []
  | Just names <- boundNames =
      case Strings.langOverlapWitness (Strings.nonEmptyLangToLang names) queryLang of
        DecisionRefuted -> Right []
        _ -> maybe (Left AmbiguousStringTemplate) Right (Strings.nonEmptyLangFiniteKeys names)
  | Just evidence <- mEvidence =
      concat <$> traverse (branchKeys queryLang)
        (zip (scopedIdentifierBranches scoped) (declarationPreparedBranches evidence))
  | otherwise =
      concat <$> traverse (uncheckedBranchKeys queryLang . NonEmpty.toList)
        (scopedIdentifierBranches scoped)
  where
    boundNames = case scopedDependentDeclarationImplementation scoped of
      BoundEvaluatedValue names _ -> Just names
      BoundDeclarationSyntax names _ _ -> Just names
      ContextualSurfaceBinding role _ ->
        Strings.nonEmptyLangLiteral <$> Strings.nonEmptyFromText (contextualSurfaceName role)
      _ -> Nothing

uncheckedBranchKeys
  :: Strings.StringLang
  -> [StringTemplateInterpolation Expression]
  -> Either InterpretingError [Strings.NonEmptyDatraString]
uncheckedBranchKeys queryLang parts =
  let skel = declarationBranchSkeletonLang parts
  in case Strings.langOverlapWitness skel queryLang of
    DecisionRefuted -> Right []
    _ -> case Strings.langSingleLiteral skel of
      Just (Just lit) -> Right [lit]
      _ -> Left AmbiguousStringTemplate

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

stableUnique :: [Strings.NonEmptyDatraString] -> [Strings.NonEmptyDatraString]
stableUnique = go Set.empty
  where
    go _ [] = []
    go seen (literal : remaining)
      | Set.member literal seen = go seen remaining
      | otherwise = literal : go (Set.insert literal seen) remaining
