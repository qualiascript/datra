module Evaluation.Scope.DependentDeclarations
  ( enterDependentDeclarationScope
  , publishDependentDeclaration
  , predeclareDependentDeclarationLets
  , openDependentDeclarationScope
  ) where

import DatraLanguage.AST
import DatraLanguage.DependentDeclaration
import DatraTypes (InterpretedValue)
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
      scoped = ScopedDatraDependentDeclaration scope scope declaration Nothing
      publish layer = layer
        { dependentDeclarationLayerMembers =
            retained (dependentDeclarationLayerMembers layer) <> [scoped] }
  pure scope
    { scopeDependentDeclarationLayers =
        case scopeDependentDeclarationLayers scope of
          layer : outer
            | dependentDeclarationLayerOrigin layer == SourceDeclarationLayer
            , dependentDeclarationLayerImportPolicy layer ==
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
  case evaluate enclosing source >>= (`runtimePublicScopeForValue` enclosing) of
    Just public -> installOpenedLayers policy enclosing public
    Nothing -> enclosing

installOpenedLayers
  :: DeclarationLayerImportPolicy
  -> Scope
  -> Scope
  -> Scope
installOpenedLayers policy enclosing opened = enclosing
  { scopeDependentDeclarationLayers =
      map (withDeclarationLayerImportPolicy policy) publicLayers
        <> scopeDependentDeclarationLayers enclosing
  }
  where
    publicLayers = take 1
      [ layer
      | layer <- scopeDependentDeclarationLayers opened
      , dependentDeclarationLayerOrigin layer == SourceDeclarationLayer
      ]
