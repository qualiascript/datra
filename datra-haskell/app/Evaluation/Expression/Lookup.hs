-- | Query template preparation and lazy row selection. Lexical precedence
-- and declaration evaluation belong to the resolver supplied by the caller.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Control.Monad (foldM)
import Data.List (sortOn)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set qualified as Set
import DatraLanguage.AST (simpleIdentifierStringText)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import DatraTypes
import DatraTypes.Lookup (lookupKeyFieldName, lookupValueFieldName)
import DatraTypes.Scope
  ( Scope (scopeDependentDeclarationLayers)
  , DependentDeclarationLayer (dependentDeclarationLayerMembers)
  )
import Evaluation.Expression.Template
  ( canonicalTemplateText
  , compileCaptureOrdinalFamily
  , matchEvaluatedTemplate
  , templateCaptures
  )
import Evaluation.Scope (dependentDeclarationSingletonName)
import FoliageMap (foliageMap, foliageMapRankOf)

evaluateLookup
  :: (String -> Either InterpretingError Bool)
  -> (String -> Either InterpretingError InterpretedValue)
  -> Scope
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateLookup contains resolve scope query =
  case interpretedSemanticResult query of
    CanonicalAsciiString key ->
      do
        exists <- contains key
        lookupResult resolve [key | exists]
    _ -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup resolve scope template
      Nothing -> Left (LookupRequiresString (interpretedValueKind query))

evaluateTemplateLookup
  :: (String -> Either InterpretingError InterpretedValue)
  -> Scope
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateTemplateLookup resolve scope template = do
  family <- compileLookupCaptureFamily template
  keys <- selectTemplateLookupKeys template family (scopeLookupKeys scope)
  lookupResult resolve keys

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [String]
  -> Either InterpretingError InterpretedValue
lookupResult resolve keys =
  Right (makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position of
      Just index -> case valueAt index keys of
        Just key -> Just <$> (resolve key >>= lookupRowValue key)
        Nothing -> Right Nothing
      Nothing -> Right Nothing))
  where
    valueAt 0 (value : _) = Just value
    valueAt index (_ : remaining) = valueAt (index - 1) remaining
    valueAt _ [] = Nothing

selectTemplateLookupKeys
  :: EvaluatedStringTemplate
  -> OrdinalIndexedProductFamily
  -> [String]
  -> Either InterpretingError [String]
selectTemplateLookupKeys _ _ [] = Right []
selectTemplateLookupKeys template family keys = case naturalAtOrdinal order of
  Just size -> do
    matches <- foldM collectFiniteMatch Map.empty (naturalsBelow size)
    pure (map fst (sortOn (fst . snd) (Map.toList matches)))
  Nothing -> do
    inverse <- maybe (Left InjectiveValueConstructionNotImplemented) Right
      (ordinalIndexedProductPositionsOf family)
    matches <- catMaybes <$> traverse (selectInfiniteMatch inverse) keys
    pure (map snd (sortOn fst matches))
  where
    order = ordinalIndexedProductOrderType family
    traversal = foliageMap order
    requestedKeys = Set.fromList keys

    collectFiniteMatch matches rank = case
        ordinalIndexedProductValuesAt family (finiteOrdinal rank) of
      Nothing -> Right matches
      Just values -> do
        key <- canonicalTemplateText template values
        let identity = map interpretedSemanticResult values
        if Set.notMember key requestedKeys
          then Right matches
          else case Map.lookup key matches of
            Nothing -> Right (Map.insert key (rank, identity) matches)
            Just (_, existing)
              | existing == identity -> Right matches
              | otherwise -> Left AmbiguousStringTemplate

    selectInfiniteMatch inverse key = do
      witness <- matchEvaluatedTemplate template key
      case witness of
        Nothing -> Right Nothing
        Just values -> do
          ranks <- catMaybes <$> traverse (verifyPosition key) (inverse values)
          pure (case ranks of
            [] -> Nothing
            first : rest -> Just (minimum (first : rest), key))

    verifyPosition key position = case do
        values <- ordinalIndexedProductValuesAt family position
        rank <- foliageMapRankOf traversal position
        pure (values, rank) of
      Nothing -> Right Nothing
      Just (values, rank) -> do
        projected <- canonicalTemplateText template values
        pure (if projected == key then Just rank else Nothing)

lookupRowValue
  :: String
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
lookupRowValue key resolved = do
  keyValue <- asciiStringValue key
  pure (makeAtlasMapPreservingSingleton 2
    [ simpleIdentifierTypeValue
        (simpleIdentifierStringText lookupKeyFieldName) keyValue
    , simpleIdentifierTypeValue
        (simpleIdentifierStringText lookupValueFieldName) resolved
    ])

compileLookupCaptureFamily
  :: EvaluatedStringTemplate
  -> Either InterpretingError OrdinalIndexedProductFamily
compileLookupCaptureFamily template = case templateCaptures template of
  [] -> Left AmbiguousStringTemplate
  captures -> compileCaptureOrdinalFamily captures

scopeLookupKeys :: Scope -> [String]
scopeLookupKeys scope = stableUnique
  [ name
  | layer <- scopeDependentDeclarationLayers scope
  , scoped <- dependentDeclarationLayerMembers layer
  , Just name <- [dependentDeclarationSingletonName scoped]
  ]
  where
    stableUnique = go Set.empty
    go _ [] = []
    go seen (name : remaining)
      | Set.member name seen = go seen remaining
      | otherwise = name : go (Set.insert name seen) remaining
