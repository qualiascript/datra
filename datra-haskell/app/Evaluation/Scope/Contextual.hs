-- | Install, inspect, and isolate the ordinary declarations for contextual levels.
module Evaluation.Scope.Contextual
  ( extendContextualScope
  , extendConstantContextualScope
  , contextualLayerRole
  , isContextualLayer
  , isolateContextualScope
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST (DeclarationModifier (DeclarationDef, DeclarationRule))
import DatraLanguage.ContextualDeclaration
import DatraTypes
import DatraTypes.Contextual
import DatraTypes.Scope
import Evaluation.Scope
  ( evaluatedDependentDeclaration
  , replaceDependentDeclarationLayer
  , sourceDependentDeclarationBinding
  )

contextualLayerRole :: DependentDeclarationLayer -> Maybe ContextualRole
contextualLayerRole layer = case dependentDeclarationLayerIdentity layer of
  Just (ContextualDeclarationLayer role) -> Just role
  Nothing -> Nothing

isContextualLayer :: DependentDeclarationLayer -> Bool
isContextualLayer = isJust . contextualLayerRole

-- | Drop ambient user declarations while retaining contextual layers and
-- attaching closed opened-provider groups for closed-block replay.
isolateContextualScope :: [OpenedDeclarationProvider] -> Scope -> Scope
isolateContextualScope providers scope = scope
  { scopeDependentDeclarationLayers =
      filter isContextualLayer (scopeDependentDeclarationLayers scope)
  , scopeRetainedDeclarationProviders = providers
  }

extendContextualScope
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> Scope
extendContextualScope role value parent =
  let level = ContextualLevel value
      levels = level :| contextualLevelsFor role
        (scopeContextualLevels parent)
      private = (evaluatedDependentDeclaration
        (contextualPrivateName role)
        (contextualFunction role levels))
        { dependentDeclarationBindingModifiers = [DeclarationRule, DeclarationDef] }
      surface = sourceDependentDeclarationBinding
        (contextualSurfaceDeclaration role)
      withLevel = parent
        { scopeContextualLevels = prependContextualLevel role level
            (scopeContextualLevels parent) }
  in replaceDependentDeclarationLayer
      (ContextualDeclarationLayer role)
      [private, surface]
      withLevel

extendConstantContextualScope
  :: ContextualRole
  -> InterpretedValue
  -> Scope
  -> Scope
extendConstantContextualScope role value =
  extendContextualScope role (Right value)

-- | A contextual function has the exact valued-natural domain of its
-- available same-kind lexical levels. @_this n@ and @_it n@ lower inside the
-- native closure to @_inner_this @ n@ and @_inner_it @ n@ respectively.
contextualFunction
  :: ContextualRole
  -> NonEmpty ContextualLevel
  -> InterpretedValue
contextualFunction role retainedLevels =
  makeFunctionValue (EvaluatedFunction
    domain
    anyTypeValue
    Nothing
    Nothing
    []
    signatureSource
    (Just prepare')
    (Just invoke)
    False
    Nothing
    Nothing)
  where
    prepare' = prepare schema
    levels = NonEmpty.toList retainedLevels
    domain = either (const anyTypeValue) id
      (valuedNaturalRangeValue 0 maximumDepth)
    schema = argumentSlotSchema Nothing False domain (Just (naturalValue 0))
    maximumDepth = fromIntegral (length levels - 1)
    signatureSource = contextualFunctionSource role maximumDepth

    -- The surface spelling has no holes and therefore supplies the empty map.
    -- Contextual depth zero is the function's ordinary default; explicit
    -- @_this n@ and @_it n@ calls overload that default with @n@.
    prepare selectedSchema supplied = do
      (depth, bindings) <- overloadArgumentSchemaComplete selectedSchema supplied
      pure (PreparedFunctionArgument supplied depth bindings Nothing)

    invoke _ _ prepared = do
      depth <- requireFiniteInteger
        (functionPreparedArgument prepared)
      value <- accessContextualLevels depth levels
      pure (EvaluatedFunctionInvocation value Nothing)

-- | Access the closure-local @_inner_this@ or @_inner_it@ map without forcing
-- unrelated recursive levels.
accessContextualLevels
  :: Integer
  -> [ContextualLevel]
  -> Either InterpretingError InterpretedValue
accessContextualLevels depth levels
  | depth < 0 = unavailable
  | otherwise = select depth levels
  where
    select _ [] = unavailable
    select 0 (ContextualLevel value : _) = value
    select remaining (_ : outer) = select (remaining - 1) outer
    unavailable = Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)
