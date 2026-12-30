-- | Install and isolate unmarked contextual bindings (@this@/@_this@, @it@/@_it@)
-- as ordinary local declarations backed directly by a 'NonEmpty' 'ContextualChain'.
module Evaluation.Scope.Contextual
  ( extendContextualScope
  , extendContextualProviderScope
  , extendContextualScopeWithDeclarations
  , extendAbstractContextualScope
  , extendConstantContextualScope
  , isolateContextualScope
  , contextualEntryProviderAt
  , contextualEntryOccurrenceAt
  , contextualChainOccurrences
  , contextualFunction
  , evaluateContextualBinding
  ) where

import Data.Bifunctor (first)
import Data.List (find)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe, mapMaybe)
import DatraLanguage.ContextualDeclaration
import DatraLanguage.SlotIndex (atSlot, listSlotAt)
import DatraTypes
import DatraTypes.Scope
import DatraTypes.Scope.Internal
  ( ContextualEntry (..)
  , ContextualPayload (..)
  , DeclarationGroup (UncheckedDeclarations)
  , DependentDeclarationBinding (ContextualDeclarationBinding)
  , ScopedDependentDeclaration (ScopedDependentDeclaration, scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( isolateLocalBindings
  , pushLocalDeclarationGroup
  , reserveDeclarationOccurrence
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
  -> ContextualPayload
  -> Maybe DeclarationGroup
  -> Scope
  -> (Scope, DeclarationOccurrence, [ScopedDependentDeclaration])
extendContextualEntryWithDeclarations role payload mProvider parent =
  let prevChain = findContextualChain role parent
      (privateOcc, allocated1) = reserveDeclarationOccurrence parent
      (surfaceOcc, allocated) = reserveDeclarationOccurrence allocated1
      entry = ContextualEntry surfaceOcc payload mProvider
      chain = entry :| maybe [] NonEmpty.toList prevChain
      privateDecl = ScopedDependentDeclaration privateOcc scope
        (ContextualDeclarationBinding role ContextualPrivate chain)
      surfaceDecl = ScopedDependentDeclaration surfaceOcc scope
        (ContextualDeclarationBinding role ContextualSurface chain)
      decls = [privateDecl, surfaceDecl]
      scope = pushLocalDeclarationGroup (UncheckedDeclarations decls) allocated
  in (scope, surfaceOcc, decls)

extendContextualScopeWithDeclarations
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> (Scope, [ScopedDependentDeclaration])
extendContextualScopeWithDeclarations role value parent =
  let (scope, _, decls) = extendContextualEntryWithDeclarations
        role (ContextualRuntimeValue value) Nothing parent
  in (scope, decls)

-- | Push a static-analysis contextual placeholder frame (no runtime value)
-- and return its allocated 'DeclarationOccurrence'.
extendAbstractContextualScope
  :: ContextualRole
  -> Scope
  -> (Scope, DeclarationOccurrence)
extendAbstractContextualScope role parent =
  let (scope, occ, _) = extendContextualEntryWithDeclarations
        role ContextualAbstractFrame Nothing parent
  in (scope, occ)

extendContextualProviderScope
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> DeclarationGroup
  -> Scope
  -> Scope
extendContextualProviderScope role value group parent =
  let (scope, _, _) = extendContextualEntryWithDeclarations
        role (ContextualRuntimeValue value) (Just group) parent
  in scope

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

contextualEntryAt
  :: ContextualRole
  -> ContextualDepth
  -> Scope
  -> Maybe ContextualEntry
contextualEntryAt role depth scope = do
  chain <- findContextualChain role scope
  atSlot depth (NonEmpty.toList chain)

-- | Inspect static 'DeclarationGroup' provider metadata for a contextual slot
-- without forcing its lazy runtime value thunk.
contextualEntryProviderAt
  :: ContextualRole
  -> ContextualDepth
  -> Scope
  -> Maybe DeclarationGroup
contextualEntryProviderAt role depth scope =
  contextualEntryAt role depth scope >>= contextualEntryProvider

-- | Inspect the 'DeclarationOccurrence' of a contextual frame at @depth@
-- without forcing its lazy runtime value thunk.
contextualEntryOccurrenceAt
  :: ContextualRole
  -> ContextualDepth
  -> Scope
  -> Maybe DeclarationOccurrence
contextualEntryOccurrenceAt role depth scope =
  contextualEntryOccurrence <$> contextualEntryAt role depth scope

-- | All 'DeclarationOccurrence's along @role@'s contextual chain in @scope@.
contextualChainOccurrences
  :: ContextualRole
  -> Scope
  -> [DeclarationOccurrence]
contextualChainOccurrences role scope =
  maybe [] (map contextualEntryOccurrence . NonEmpty.toList) (findContextualChain role scope)

findContextualChain :: ContextualRole -> Scope -> Maybe ContextualChain
findContextualChain role scope = listToMaybe
  [ chain
  | scoped <- scopeLocalDeclarationMembers scope
  , ContextualDeclarationBinding r ContextualPrivate chain <- [scopedDeclarationBinding scoped]
  , r == role
  ]

evaluateContextualPayload :: ContextualPayload -> Either InterpretingError InterpretedValue
evaluateContextualPayload (ContextualRuntimeValue value) = value
evaluateContextualPayload ContextualAbstractFrame = Left OperationHasNoEffect

evaluateContextualBinding
  :: ContextualTarget
  -> ContextualChain
  -> Either InterpretingError InterpretedValue
evaluateContextualBinding ContextualSurface chain =
  evaluateContextualPayload (contextualEntryPayload (NonEmpty.head chain))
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
        Just entry ->
          (\v -> EvaluatedFunctionInvocation v Nothing)
            <$> evaluateContextualPayload (contextualEntryPayload entry)
        Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
