-- | Install and access the ordinary declarations for contextual levels.
module Evaluation.Scope.Contextual
  ( extendContextualScope
  , extendConstantContextualScope
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (DeclarationModifier (DeclarationDef), Expression (..))
import DatraLanguage.ContextualDeclaration
import DatraTypes
import DatraTypes.Contextual
import DatraTypes.Scope
import Evaluation.Scope
  ( evaluatedDependentDeclaration
  , replaceDependentDeclarationLayer
  , sourceDependentDeclarationBinding
  )

extendContextualScope
  :: ContextualRole
  -> (ReductionContext -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Scope
extendContextualScope role value parent =
  let level = ContextualLevel value
      levels = level :| contextualLevelsFor role
        (scopeContextualLevels parent)
      private = (evaluatedDependentDeclaration
        (contextualPrivateName role)
        (contextualFunction levels))
        { dependentDeclarationBindingModifiers = [DeclarationDef] }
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
  extendContextualScope role (const (Right value))

-- | A contextual function has the exact valued-natural domain of its
-- available same-kind lexical levels. @_this n@ and @_it n@ lower inside the
-- native closure to @_inner_this @ n@ and @_inner_it @ n@ respectively.
contextualFunction
  :: NonEmpty ContextualLevel
  -> InterpretedValue
contextualFunction retainedLevels =
  makeFunctionValue (EvaluatedFunction
    domain
    anyTypeValue
    Nothing
    Nothing
    Nothing
    signatureSource
    (Just (prepare schema))
    (Just invoke)
    False)
  where
    levels = NonEmpty.toList retainedLevels
    domain = either (const anyTypeValue) id
      (valuedNaturalRangeValue 0 maximumDepth)
    schema = argumentSlotSchema Nothing False domain (Just (naturalValue 0))
    maximumDepth = fromIntegral (length levels - 1)
    domainExpression = ValuedNaturalRange 0 maximumDepth
    signatureSource = makeFunctionSource (makeClosedExpression []
      (FunctionTypeExpression domainExpression AnyType))

    -- The surface spelling has no holes and therefore supplies the empty map.
    -- Contextual depth zero is the function's ordinary default; explicit
    -- @_this n@ and @_it n@ calls overload that default with @n@.
    prepare selectedSchema supplied = do
      (depth, bindings) <- overloadArgumentSchemaComplete selectedSchema supplied
      pure (PreparedFunctionArgument supplied depth bindings Nothing)

    invoke _ _ reduction prepared = do
      depth <- requireFiniteInteger
        (functionPreparedArgument prepared)
      value <- accessContextualLevels reduction depth levels
      pure (EvaluatedFunctionInvocation value Nothing)

-- | Access the closure-local @_inner_this@ or @_inner_it@ map without forcing
-- unrelated recursive levels.
accessContextualLevels
  :: ReductionContext
  -> Integer
  -> [ContextualLevel]
  -> Either InterpretingError InterpretedValue
accessContextualLevels reduction depth levels
  | depth < 0 = unavailable
  | otherwise = select depth levels
  where
    select _ [] = unavailable
    select 0 (ContextualLevel value : _) = value reduction
    select remaining (_ : outer) = select (remaining - 1) outer
    unavailable = Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)
