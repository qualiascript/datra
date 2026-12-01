module Evaluation.Scope.DependentDeclarations
  ( enterDependentDeclarationScope
  , publishDependentDeclaration
  , predeclareDependentDeclarationLets
  , openDependentDeclarationScope
  , dependentDeclarationsForValue
  , dependentDeclarationFamilyValue
  ) where

import DatraLanguage.AST
import DatraLanguage.DependentDeclaration
import DatraTypes
import DatraTypes.Scope
import Evaluation.Scope
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)

enterDependentDeclarationScope :: salt -> Scope -> Scope
enterDependentDeclarationScope salt = enterDependentDeclarationFrame
  . enterScope salt genericContinuationHandoff

enterDependentDeclarationFrame :: Scope -> Scope
enterDependentDeclarationFrame scope = scope
  { scopeDependentDeclarationLayers =
      dependentDeclarationLayer [] : scopeDependentDeclarationLayers scope }

publishDependentDeclaration :: Expression -> Scope -> Maybe Scope
publishDependentDeclaration expressionValue scope = do
  declaration <- dependentDeclaration expressionValue
  let names = bindingNames expressionValue
      retained = filter (not . declarationMatchesAny names)
      scoped = ScopedDependentDeclaration
        scope scope (sourceDependentDeclarationBinding declaration)
      publish layer = layer
        { dependentDeclarationLayerMembers =
            retained (dependentDeclarationLayerMembers layer) <> [scoped] }
  pure scope
    { scopeDependentDeclarationLayers =
        case scopeDependentDeclarationLayers scope of
          layer : outer
            | dependentDeclarationLayerImportPolicy layer ==
                LocalDeclarationLayer -> publish layer : outer
          layers -> publish (dependentDeclarationLayer []) : layers
    }
  where
    declarationMatchesAny names scoped =
      case scopedDependentDeclarationValue scoped of
        Nothing -> False
        Just declaration -> not (null
          (filter (`elem` names)
            (bindingNames (DeclarationExpression declaration))))

predeclareDependentDeclarationLets :: [Expression] -> Scope -> Scope
predeclareDependentDeclarationLets entries scope = foldl publish scope entries
  where
    publish current entry
      | maybe False dependentDeclarationIsLet (dependentDeclaration entry) =
          maybe current id (publishDependentDeclaration entry current)
      | otherwise = current

openDependentDeclarationScope
  :: (Scope -> Expression -> Maybe InterpretedValue)
  -> DeclarationLayerImportPolicy
  -> Scope
  -> Expression
  -> Scope
openDependentDeclarationScope evaluate policy enclosing source =
  case evaluate enclosing source >>= either (const Nothing) Just
      . dependentDeclarationsForValue of
    Just declarations ->
      extendImportedDependentDeclarations policy declarations enclosing
    Nothing -> enclosing

-- | The one value-level scope-opening boundary. A value is openable exactly
-- when it carries the declaration-family capability produced by @this@ (or a
-- value-preserving projection of it). Each member already contains its full
-- evaluated declaration; names are never used to reconstruct declarations.
dependentDeclarationsForValue
  :: InterpretedValue
  -> Either InterpretingError [DependentDeclarationBinding]
dependentDeclarationsForValue value = do
  family <- maybe
    (Left (NamedAccessFailed NamedFieldMapNotInspectable))
    Right
    (interpretedDependentDeclarationFamily value)
  declarations <- dependentDeclarationFamilyDeclarations family ()
  pure (map evaluatedDependentDeclarationBinding declarations)

-- | Construct the ordinary Datra value projected by a complete declaration
-- family. The family remains the authority; named and ordinal maps are only
-- value projections. Contextual @this@ values and the explicit host use this
-- same boundary.
dependentDeclarationFamilyValue
  :: DependentDeclarationFamily
  -> Either InterpretingError InterpretedValue
dependentDeclarationFamilyValue family =
  case dependentDeclarationFamilyNamedView family of
    Nothing -> Right (attach (makeAtlasMap 0 []))
    Just view -> do
      collection <- coalizeNamedMapView view
      let declared = attach collection
      case coalizeNamedOrdinalMapView view of
        Right ordinal -> Right (withCoalizedMapView ordinal declared)
        Left LookupCaptureHasNoGenericMapView {} -> Right declared
        Left failure -> Left failure
  where
    attach = withDependentDeclarationFamily family
