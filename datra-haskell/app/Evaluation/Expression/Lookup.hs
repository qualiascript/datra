-- | Query template preparation and lazy row selection. Lexical precedence
-- and declaration evaluation belong to the resolver supplied by the caller.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Data.List (sortOn)
import Data.Maybe (catMaybes)
import Data.Set qualified as Set
import DatraLanguage.AST (simpleIdentifierStringText)
import DatraLanguage.Scoping (staticIdentifierNames)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Lookup (lookupKeyFieldName, lookupValueFieldName)
import DatraTypes.Scope
  ( DependentDeclarationBinding (dependentDeclarationBindingHead)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , dependentDeclarationLayerMembers
  , DependentDeclarationImplementation (BoundGenericWitness)
  )
import Evaluation.Expression.Template
  ( prepareTemplateNameInverse
  , recoverTemplateName
  , requireNameWitness
  , templateNameSourceOrder
  )
import Evaluation.Scope (scopedDependentDeclarationImplementation)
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
        pure (lookupResult resolve [key | exists])
    _ -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup resolve scope template
      Nothing -> Left (LookupRequiresString (interpretedValueKind query))

evaluateTemplateLookup
  :: (String -> Either InterpretingError InterpretedValue)
  -> Scope
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateTemplateLookup resolve scope template = do
  inverse <- if any isCapture (evaluatedStringTemplateSegments template)
    then prepareTemplateNameInverse template
    else Left AmbiguousStringTemplate
  let traversal = foliageMap (templateNameSourceOrder inverse)
      ranked key = do
        witness <- recoverTemplateName inverse key >>= requireNameWitness
        pure $ do
          (position, _) <- witness
          rank <- foliageMapRankOf traversal position
          pure (rank, key)
  matches <- catMaybes <$> traverse ranked (scopeLookupKeys scope)
  pure (lookupResult resolve (map snd (sortOn fst matches)))
  where
    isCapture EvaluatedStringTemplateCapture {} = True
    isCapture EvaluatedStringTemplateLiteral {} = False

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [String]
  -> InterpretedValue
lookupResult _ [] = makeAtlasMap 0 []
lookupResult resolve keys =
  makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position of
      Just index -> case valueAt index keys of
        Just key -> Just <$> (resolve key >>= lookupRowValue key)
        Nothing -> Right Nothing
      Nothing -> Right Nothing)
  where
    valueAt 0 (value : _) = Just value
    valueAt index (_ : remaining) = valueAt (index - 1) remaining
    valueAt _ [] = Nothing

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

scopeLookupKeys :: Scope -> [String]
scopeLookupKeys scope = stableUnique
  [ name
  | layer <- scopeDependentDeclarationLayers scope
  , scoped <- dependentDeclarationLayerMembers layer
  , name <- case scopedDependentDeclarationImplementation scoped of
      BoundGenericWitness names _ -> maybe [] id (finiteStringImageKeys (genericNameImage names))
      _ -> map simpleIdentifierStringText
        (staticIdentifierNames (dependentDeclarationBindingHead (scopedDeclarationBinding scoped)))
  ]
  where
    stableUnique = go Set.empty
    go _ [] = []
    go seen (name : remaining)
      | Set.member name seen = go seen remaining
      | otherwise = name : go (Set.insert name seen) remaining
