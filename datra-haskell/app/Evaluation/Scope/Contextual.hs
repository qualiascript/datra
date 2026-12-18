-- | Install and isolate unmarked contextual bindings (@this@/@_this@, @it@/@_it@)
-- as ordinary 'LocalDeclarationLayer' declarations whose depth chains directly
-- through 'ContextualFunctionSource'.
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
  , scopedDependentDeclarationImplementation
  )

-- | Drop ambient user declarations while retaining the latest contextual
-- bindings for closed-block replay.
isolateContextualScope :: [OpenedDeclarationProvider] -> Scope -> Scope
isolateContextualScope providers scope = scope
  { scopeDependentDeclarationLayers =
      [LocalDeclarationLayer (UncheckedDeclarations kept) | not (null kept)]
  , scopeRetainedDeclarationProviders = providers
  }
  where
    locals =
      [ scoped
      | LocalDeclarationLayer group <- scopeDependentDeclarationLayers scope
      , scoped <- declarationGroupMembers group
      ]
    kept = concatMap latestRole [minBound .. maxBound]
    latestRole role = catMaybes
      [ find (isContextualPrivate role) locals
      , find (isContextualSurface role) locals
      ]
    isContextualPrivate role scoped =
      case scopedDependentDeclarationImplementation scoped of
        BoundEvaluatedValue _ val ->
          fmap fst (contextualFunctionInfo val) == Just role
        _ -> False
    isContextualSurface role scoped =
      case scopedDependentDeclarationImplementation scoped of
        ContextualSurfaceBinding r _ -> r == role
        _ -> False

extendContextualScope
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> Scope
extendContextualScope role value parent =
  let prev = findContextualFunction role parent
      maxDepth = maybe zeroSlot (nextSlot . fst) prev
      privateLang = either (error . show) id (simpleIdentifierNameLang (contextualIdentifier role))
      private = DependentDeclarationBinding
        { dependentDeclarationBindingHead = literalIdentifierExpression (contextualIdentifier role)
        , dependentDeclarationBindingModifiers = []
        , dependentDeclarationBindingImplementation =
            BoundEvaluatedValue privateLang
              (contextualFunction role maxDepth value (snd <$> prev))
        }
      surface = DependentDeclarationBinding
        { dependentDeclarationBindingHead = literalIdentifierExpression (contextualSurfaceIdentifier role)
        , dependentDeclarationBindingModifiers = []
        , dependentDeclarationBindingImplementation =
            ContextualSurfaceBinding role value
        }
  in extendDependentDeclarations [private, surface] parent

extendConstantContextualScope
  :: ContextualRole
  -> InterpretedValue
  -> Scope
  -> Scope
extendConstantContextualScope role value =
  extendContextualScope role (Right value)

findContextualFunction
  :: ContextualRole
  -> Scope
  -> Maybe (ContextualDepth, EvaluatedFunction)
findContextualFunction role scope =
  case [ (depth, fn)
       | LocalDeclarationLayer group <- scopeDependentDeclarationLayers scope
       , scoped <- declarationGroupMembers group
       , BoundEvaluatedValue _ val <- [scopedDependentDeclarationImplementation scoped]
       , Just fn <- [interpretedFunction val]
       , Just (r, depth) <- [functionSource fn >>= functionSourceContextual]
       , r == role
       ] of
    found : _ -> Just found
    [] -> Nothing

contextualFunctionInfo :: InterpretedValue -> Maybe (ContextualRole, ContextualDepth)
contextualFunctionInfo val =
  interpretedFunction val >>= functionSource >>= functionSourceContextual

-- | A contextual accessor has domain @0 .. maxDepth@ and chains depth @n > 0@
-- lazily to its enclosing contextual function without storing a parallel stack.
contextualFunction
  :: ContextualRole
  -> ContextualDepth
  -> Either InterpretingError InterpretedValue
  -> Maybe EvaluatedFunction
  -> InterpretedValue
contextualFunction role maxDepth currentValue prevFn =
  makeFunctionValue (EvaluatedFunction
    domain
    anyTypeValue
    Nothing
    (Just signatureSource)
    []
    signatureSource
    (Just prepare')
    (Just invoke)
    False
    Nothing
    Nothing)
  where
    domain = either (const anyTypeValue) id
      (valuedNaturalRangeValue 0 (slotOffset maxDepth))
    schema = argumentSlotSchema Nothing False domain (Just (naturalValue 0))
    signatureSource = contextualFunctionSource role maxDepth

    prepare' supplied = do
      (depth, bindings) <- overloadArgumentSchemaComplete schema supplied
      pure (PreparedFunctionArgument supplied depth (MatchedArgumentBindings [] bindings) Nothing)

    invoke ident activation prepared = do
      depthInt <- requireFiniteInteger (functionPreparedArgument prepared)
      depth <- maybe unavailable Right (slotFromInteger depthInt)
      case prevSlot depth of
        Nothing -> (\v -> EvaluatedFunctionInvocation v Nothing) <$> currentValue
        Just parentDepth -> case prevFn >>= functionInvoke of
          Just invokeParent ->
            let arg = naturalValue (slotOffset parentDepth)
            in invokeParent ident activation (PreparedFunctionArgument arg arg mempty Nothing)
          Nothing -> unavailable

    unavailable = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
