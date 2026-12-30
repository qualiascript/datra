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
  case interpretedStringTemplate query of
    Just template -> evaluateTemplateLookup contains resolve scope template
    Nothing -> case identifierExpressionLang query of
      Just idLang ->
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

evaluateTemplateLookup
  :: (Strings.NonEmptyDatraString -> Either InterpretingError Bool)
  -> (Strings.NonEmptyDatraString -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateTemplateLookup contains resolve scope template = do
  mInverse <- prepareTemplateNameInverse scope template
  case mInverse of
    Nothing -> pure emptyAtlasMap
    Just inverse -> do
      let queryLang = templateNameLanguage inverse
          traversal = ordinalEnumeration (templateNameSourceOrder inverse)
          ranked literal = do
            witness <- recoverTemplateName inverse literal >>= requireNameWitness
            case witness of
              Just (position, _)
                | Just rank <- enumerationRankOfOrdinal traversal position -> do
                    visible <- contains literal
                    pure (if visible then Just (rank, literal) else Nothing)
              _ -> pure Nothing
      candidates <- case Strings.nonEmptyLangFiniteKeys queryLang of
        Just keys -> pure keys
        Nothing -> scopeLookupCandidateKeys queryLang scope
      matches <- catMaybes <$> traverse ranked (stableUnique candidates)
      pure (lookupResult resolve (map snd (sortOn fst matches)))

lookupResult
  :: (Strings.NonEmptyDatraString -> Either InterpretingError InterpretedValue)
  -> [Strings.NonEmptyDatraString]
  -> InterpretedValue
lookupResult _ [] = emptyAtlasMap
lookupResult resolve keys =
  makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position >>= (`listSlotAt` keys) of
      Just literal ->
        resolve literal >>= fmap Just . lookupRowValue literal
      Nothing -> Right Nothing)

lookupRowValue
  :: Strings.NonEmptyDatraString
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
lookupRowValue literal resolved = do
  keyField <- Strings.validateNonEmptyDatraString "key"
  valueField <- Strings.validateNonEmptyDatraString "value"
  pure $ makeFlatAtlasMapPreservingSingleton
    [ identifierTypeValue (Strings.nonEmptyLangLiteral keyField) (Strings.nonEmptyStringValue literal)
    , identifierTypeValue (Strings.nonEmptyLangLiteral valueField) resolved
    ]

stableUnique :: [Strings.NonEmptyDatraString] -> [Strings.NonEmptyDatraString]
stableUnique = go Set.empty
  where
    go _ [] = []
    go seen (literal : remaining)
      | Set.member literal seen = go seen remaining
      | otherwise = literal : go (Set.insert literal seen) remaining
