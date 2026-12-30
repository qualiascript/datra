-- | Install and isolate unmarked contextual bindings (@this@/@_this@, @it@/@_it@)
-- as ordinary local declarations backed directly by a 'NonEmpty' 'ContextualChain'.
module Evaluation.Scope.Contextual
  ( extendContextualScope
  , extendContextualProviderScope
  , extendContextualScopeWithDeclarations
  , extendConstantContextualScope
  , isolateContextualScope
  , contextualEntryProviderAt
  , contextualFunction
  , evaluateContextualBinding
  ) where

import Data.List (find)
import Data.Bifunctor (first)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe, mapMaybe)
import DatraLanguage.ContextualDeclaration
import DatraLanguage.SlotIndex (atSlot, listSlotAt)
import DatraTypes
import DatraTypes.Scope
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (ContextualDeclarationBinding)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( extendDependentDeclarationsWithMembers
  , isolateLocalBindings
  , scopeLocalDeclarationMembers
  )

-- | Drop ambient user declarations while retaining the latest contextual
-- binding for each @(ContextualRole, ContextualTarget)@ pair.
isolateContextualScope :: [OpenedDeclarationProvider] -> Scope -> Scope
isolateContextualScope = isolateLocalBindings keepLatest
  where
    allKeys = [(r, t) | r <- [minBound .. maxBound], t <- [minBound .. maxBound]]
    keepLatest locals = mapMaybe (\key -> find (hasKey key) locals) allKeys
    hasKey (role, target) scoped = case scopedDeclarationBinding scoped of
      ContextualDeclarationBinding r t _ -> r == role && t == target
      _ -> False

extendContextualEntryWithDeclarations
  :: ContextualRole
  -> ContextualEntry
  -> Scope
  -> (Scope, [ScopedDependentDeclaration])
extendContextualEntryWithDeclarations role entry parent =
  let prevChain = findContextualChain role parent
      chain = entry :| maybe [] NonEmpty.toList prevChain
  in extendDependentDeclarationsWithMembers
       [ ContextualDeclarationBinding role ContextualPrivate chain
       , ContextualDeclarationBinding role ContextualSurface chain
       ]
       parent

extendContextualScopeWithDeclarations
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> (Scope, [ScopedDependentDeclaration])
extendContextualScopeWithDeclarations role value =
  extendContextualEntryWithDeclarations role (ContextualEntry value Nothing)

extendContextualProviderScope
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> DeclarationGroup
  -> Scope
  -> Scope
extendContextualProviderScope role value group =
  fst . extendContextualEntryWithDeclarations role (ContextualEntry value (Just group))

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

-- | Inspect static 'DeclarationGroup' provider metadata for a contextual slot
-- without forcing its lazy 'contextualEntryValue' thunk.
contextualEntryProviderAt
  :: ContextualRole
  -> ContextualDepth
  -> Scope
  -> Maybe DeclarationGroup
contextualEntryProviderAt role depth scope = do
  chain <- findContextualChain role scope
  entry <- atSlot depth (NonEmpty.toList chain)
  contextualEntryProvider entry

findContextualChain :: ContextualRole -> Scope -> Maybe ContextualChain
findContextualChain role scope = listToMaybe
  [ chain
  | scoped <- scopeLocalDeclarationMembers scope
  , ContextualDeclarationBinding r ContextualPrivate chain <- [scopedDeclarationBinding scoped]
  , r == role
  ]

evaluateContextualBinding
  :: ContextualTarget
  -> ContextualChain
  -> Either InterpretingError InterpretedValue
evaluateContextualBinding ContextualSurface chain =
  contextualEntryValue (NonEmpty.head chain)
evaluateContextualBinding ContextualPrivate chain = Right (contextualFunction chain)

-- | Materialize a contextual accessor (@_this@/@_it@) directly from its
-- 'ContextualChain'. Domain @0 .. maxDepth@ is derived from the chain length
-- and depth @n@ indexes the chain directly.
contextualFunction :: ContextualChain -> InterpretedValue
contextualFunction chain =
  makeCallableFunctionValue domain anyTypeValue (Just prepare')
    opaqueFunctionBodyIdentity [] invoke InvokerValidatesCodomain Nothing Nothing
  where
    maxDepth = fromIntegral (length (NonEmpty.tail chain))
    domain = either (const anyTypeValue) id (valuedNaturalRangeValue 0 maxDepth)
    schema = argumentSlotSchema UnnamedSlot domain (Just (naturalValue 0))

    prepare' supplied = first toCallPreparationFailure $ do
      (depth, bindings) <- overloadArgumentSchemaComplete schema supplied
      pure (PreparedFunctionArgument supplied depth bindings)

    invoke _ _ prepared = do
      depth <- requireFiniteInteger (functionPreparedArgument prepared)
      case listSlotAt depth (NonEmpty.toList chain) of
        Just entry -> (\v -> EvaluatedFunctionInvocation v Nothing) <$> contextualEntryValue entry
        Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
