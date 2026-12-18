-- | Install and isolate unmarked contextual bindings (@this@/@_this@, @it@/@_it@)
-- as ordinary 'LocalDeclarationLayer' declarations via 'ContextualBinding'.
module Evaluation.Scope.Contextual
  ( extendContextualScope
  , extendConstantContextualScope
  , isolateContextualScope
  ) where

import Data.List (find)
import Data.Maybe (catMaybes)
import DatraLanguage.AST (literalIdentifierExpression)
import DatraLanguage.ContextualDeclaration
import DatraLanguage.SlotIndex
  ( nextSlot
  , prevSlot
  , slotFromInteger
  , slotOffset
  , zeroSlot
  )
import DatraTypes
import DatraTypes.Scope
import Evaluation.Scope
  ( extendDependentDeclarations
  , isolateLocalBindings
  , scopeLocalDeclarationMembers
  , scopedDependentDeclarationImplementation
  )

-- | Drop ambient user declarations while retaining the latest contextual
-- bindings for closed-block replay.
isolateContextualScope :: [OpenedDeclarationProvider] -> Scope -> Scope
isolateContextualScope = isolateLocalBindings keepLatestContextual
  where
    keepLatestContextual locals = concatMap latestRole [minBound .. maxBound]
      where
        latestRole role = catMaybes
          [ find (isContextualPrivate role) locals
          , find (isContextualSurface role) locals
          ]
        isContextualPrivate role scoped =
          case scopedDependentDeclarationImplementation scoped of
            ContextualBinding r (Just _) _ -> r == role
            _ -> False
        isContextualSurface role scoped =
          case scopedDependentDeclarationImplementation scoped of
            ContextualBinding r Nothing _ -> r == role
            _ -> False

extendContextualScope
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> Scope
extendContextualScope role value parent =
  let prev = findContextualAccessor role parent
      maxDepth = maybe zeroSlot (nextSlot . fst) prev
      private = DependentDeclarationBinding
        { dependentDeclarationBindingHead = literalIdentifierExpression (contextualIdentifier role)
        , dependentDeclarationBindingModifiers = []
        , dependentDeclarationBindingImplementation =
            ContextualBinding role (Just maxDepth)
              (Right (contextualFunction maxDepth value (snd <$> prev)))
        }
      surface = DependentDeclarationBinding
        { dependentDeclarationBindingHead = literalIdentifierExpression (contextualSurfaceIdentifier role)
        , dependentDeclarationBindingModifiers = []
        , dependentDeclarationBindingImplementation =
            ContextualBinding role Nothing value
        }
  in extendDependentDeclarations [private, surface] parent

extendConstantContextualScope
  :: ContextualRole
  -> InterpretedValue
  -> Scope
  -> Scope
extendConstantContextualScope role value =
  extendContextualScope role (Right value)

findContextualAccessor
  :: ContextualRole
  -> Scope
  -> Maybe (ContextualDepth, FunctionInvoker)
findContextualAccessor role scope =
  case [ (depth, invoker)
       | scoped <- scopeLocalDeclarationMembers scope
       , ContextualBinding r (Just depth) (Right val) <- [scopedDependentDeclarationImplementation scoped]
       , r == role
       , Just fn <- [interpretedFunction val]
       , Just invoker <- [functionInvoker fn]
       ] of
    found : _ -> Just found
    [] -> Nothing

-- | A contextual accessor has domain @0 .. maxDepth@ and chains depth @n > 0@
-- lazily to its enclosing contextual function without storing a parallel stack.
contextualFunction
  :: ContextualDepth
  -> Either InterpretingError InterpretedValue
  -> Maybe FunctionInvoker
  -> InterpretedValue
contextualFunction maxDepth currentValue prevInvoker =
  makeFunctionValue (EvaluatedFunction
    domain
    anyTypeValue
    Nothing
    (Just prepare')
    (CallableFunction opaqueFunctionBodyIdentity [] invoke False)
    Nothing)
  where
    domain = either (const anyTypeValue) id
      (valuedNaturalRangeValue 0 (slotOffset maxDepth))
    schema = argumentSlotSchema Nothing False domain (Just (naturalValue 0))

    prepare' supplied = do
      (depth, bindings) <- overloadArgumentSchemaComplete schema supplied
      pure (PreparedFunctionArgument supplied depth (MatchedArgumentBindings [] bindings) Nothing)

    invoke ident activation prepared = do
      depthInt <- requireFiniteInteger (functionPreparedArgument prepared)
      depth <- maybe unavailable Right (slotFromInteger depthInt)
      case prevSlot depth of
        Nothing -> (\v -> EvaluatedFunctionInvocation v Nothing) <$> currentValue
        Just parentDepth -> case prevInvoker of
          Just invokeParent ->
            let arg = naturalValue (slotOffset parentDepth)
            in invokeParent ident activation (PreparedFunctionArgument arg arg mempty Nothing)
          Nothing -> unavailable

    unavailable = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
