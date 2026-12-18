-- | Query template preparation, 'OrdinalEnumeration' ranking, and lazy row assembly for
-- @~@ lookup. All lexical visibility, @rule@ exclusion, and layer/namespace key
-- discovery belong to 'Evaluation.Scope.Lookup'.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Data.List (sortOn)
import Data.Maybe (catMaybes)
import Data.Set qualified as Set
import DatraLanguage.SlotIndex (listSlotAt)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Lookup (lookupKeyFieldName, lookupValueFieldName)
import DatraTypes.Scope (Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression.Template
  ( prepareTemplateNameInverse
  , recoverTemplateName
  , requireNameWitness
  , templateNameLanguage
  , templateNameSourceOrder
  )
import Evaluation.Scope.Lookup
  ( SelectMember
  , resolveIdentifierAccess
  , scopeLookupCandidateKeys
  , scopeLookupNameVisible
  )
import OrdinalEnumeration (enumerationRankOfOrdinal, ordinalEnumeration)

evaluateLookup
  :: SelectMember
  -> Scope
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateLookup select scope query =
  case Strings.valueString query of
    Just Nothing -> Right emptyAtlasMap
    Just (Just literal) -> lookupLiteral literal
    Nothing -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup contains resolve scope template
      Nothing -> case identifierExpressionLang query of
        Just idLang -> case Strings.nonEmptyLangSingleLiteral idLang of
          Just literal -> lookupLiteral literal
          Nothing ->
            let asStrings = Strings.stringLangValue (Strings.nonEmptyLangToLang idLang)
            in evaluateTemplateLookup contains resolve scope
                (Strings.singletonCaptureTemplate asStrings asStrings)
        Nothing
          | Strings.valueProducesStrings query ->
              evaluateTemplateLookup contains resolve scope
                (Strings.singletonCaptureTemplate query query)
          | otherwise -> Left (LookupRequiresString (interpretedValueKind query))
  where
    contains = scopeLookupNameVisible select scope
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
      traversal = ordinalEnumeration (templateNameSourceOrder inverse)
      ranked literal = do
        witness <- recoverTemplateName inverse literal >>= requireNameWitness
        case witness of
          Just (position, _)
            | Just rank <- enumerationRankOfOrdinal traversal position -> do
                visible <- contains (Strings.nonEmptyStringToText literal)
                pure (if visible then Just (rank, literal) else Nothing)
          _ -> pure Nothing
  candidates <- case Strings.langFiniteEnumeration queryLang of
    Just (_, keys) -> pure (catMaybes keys)
    Nothing -> scopeLookupCandidateKeys queryLang scope
  matches <- catMaybes <$> traverse ranked (stableUnique candidates)
  pure (lookupResult resolve (map snd (sortOn fst matches)))

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [Strings.NonEmptyDatraString]
  -> InterpretedValue
lookupResult _ [] = emptyAtlasMap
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
  makeFlatAtlasMapPreservingSingleton
    [ fieldType lookupKeyFieldName (Strings.nonEmptyStringValue literal)
    , fieldType lookupValueFieldName resolved
    ]
  where
    fieldType ident underlying =
      either (const underlying) (`identifierTypeValue` underlying) (simpleIdentifierNameLang ident)

stableUnique :: [Strings.NonEmptyDatraString] -> [Strings.NonEmptyDatraString]
stableUnique = go Set.empty
  where
    go _ [] = []
    go seen (literal : remaining)
      | Set.member literal seen = go seen remaining
      | otherwise = literal : go (Set.insert literal seen) remaining
