-- | Install and isolate unmarked contextual bindings (@this@/@_this@, @it@/@_it@)
-- as ordinary local declarations backed directly by a 'NonEmpty' 'ContextualChain'.
module Evaluation.Scope.Contextual
  ( extendContextualScope
  , extendContextualScopeWithDeclarations
  , extendConstantContextualScope
  , isolateContextualScope
  , contextualFunction
  , evaluateContextualBinding
  ) where

import Data.List (find)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe, mapMaybe)
import DatraLanguage.AST (literalIdentifierExpression)
import DatraLanguage.ContextualDeclaration
import DatraLanguage.SlotIndex (listSlotAt)
import DatraTypes
import DatraTypes.Scope
import Evaluation.Scope
  ( extendDependentDeclarationsWithMembers
  , isolateLocalBindings
  , scopeLocalDeclarationMembers
  , scopedDependentDeclarationImplementation
  )

-- | Drop ambient user declarations while retaining the latest contextual
-- binding for each @(ContextualRole, ContextualTarget)@ pair.
isolateContextualScope :: [OpenedDeclarationProvider] -> Scope -> Scope
isolateContextualScope = isolateLocalBindings keepLatest
  where
    allKeys = [(r, t) | r <- [minBound .. maxBound], t <- [minBound .. maxBound]]
    keepLatest locals = mapMaybe (\key -> find (hasKey key) locals) allKeys
    hasKey (role, target) scoped = case scopedDependentDeclarationImplementation scoped of
      ContextualBinding r t _ -> r == role && t == target
      _ -> False

extendContextualScopeWithDeclarations
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> (Scope, [ScopedDependentDeclaration])
extendContextualScopeWithDeclarations role value parent =
  let prevChain = findContextualChain role parent
      chain = value :| maybe [] NonEmpty.toList prevChain
      mkBinding ident target = DependentDeclarationBinding
        { dependentDeclarationBindingHead = literalIdentifierExpression ident
        , dependentDeclarationBindingModifiers = []
        , dependentDeclarationBindingImplementation = ContextualBinding role target chain
        }
  in extendDependentDeclarationsWithMembers
       [ mkBinding (contextualIdentifier role) ContextualPrivate
       , mkBinding (contextualSurfaceIdentifier role) ContextualSurface
       ]
       parent

extendContextualScope
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> Scope
extendContextualScope role value =
  fst . extendContextualScopeWithDeclarations role value

extendConstantContextualScope
  :: ContextualRole
  -> InterpretedValue
  -> Scope
  -> Scope
extendConstantContextualScope role value =
  extendContextualScope role (Right value)

findContextualChain :: ContextualRole -> Scope -> Maybe ContextualChain
findContextualChain role scope = listToMaybe
  [ chain
  | scoped <- scopeLocalDeclarationMembers scope
  , ContextualBinding r ContextualPrivate chain <- [scopedDependentDeclarationImplementation scoped]
  , r == role
  ]

evaluateContextualBinding
  :: ContextualTarget
  -> ContextualChain
  -> Either InterpretingError InterpretedValue
evaluateContextualBinding ContextualSurface chain = NonEmpty.head chain
evaluateContextualBinding ContextualPrivate chain = Right (contextualFunction chain)

-- | Materialize a contextual accessor (@_this@/@_it@) directly from its
-- 'ContextualChain'. Domain @0 .. maxDepth@ is derived from the chain length
-- and depth @n@ indexes the chain directly.
contextualFunction :: ContextualChain -> InterpretedValue
contextualFunction chain =
  makeFunctionValue (EvaluatedFunction
    domain
    anyTypeValue
    Nothing
    (Just prepare')
    (CallableFunction opaqueFunctionBodyIdentity [] invoke False)
    Nothing
    Nothing)
  where
    maxDepth = fromIntegral (length (NonEmpty.tail chain))
    domain = either (const anyTypeValue) id (valuedNaturalRangeValue 0 maxDepth)
    schema = argumentSlotSchema UnnamedSlot domain (Just (naturalValue 0))

    prepare' supplied = do
      (depth, bindings) <- overloadArgumentSchemaComplete schema supplied
      pure (PreparedFunctionArgument supplied depth (MatchedArgumentBindings [] bindings) Nothing)

    invoke _ _ prepared = do
      depth <- requireFiniteInteger (functionPreparedArgument prepared)
      case listSlotAt depth (NonEmpty.toList chain) of
        Just entry -> (\v -> EvaluatedFunctionInvocation v Nothing) <$> entry
        Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
