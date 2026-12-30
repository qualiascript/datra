-- | Enforce generic telescope, witness, protection, existential package
-- validation, and coalized projection rules.
--
-- Isolated from raw string / 'NonEmptyStringLang' logic: generic binders and
-- ordinary parameters are tracked strictly by position ('genericBinderPosition'
-- / 'ParameterSlotIndex') and opaque 'BinderName' capabilities (precomputed
-- 'NamePrivacy', overlap, admittance, and reference matching — no 'Eq').
module Evaluation.Function.Generics
  ( validateGenericFunctionType
  , isGenericSumBinder
  , isGenericProductBinder
  , activeGenericMap
  , genericDomainBindings
  , genericWitnessDeclaration
  , evaluateGenericBound
  , DomainTelescopeMode (..)
  , walkDomainTelescope
  , inferGenericArgument
  , genericFamilyEnvelope
  , buildExistentialPackageView
  , genericFunctionCoalizedMapView
  ) where

import Control.Monad (foldM, unless)
import Control.Monad.Trans.Writer.Strict (runWriter, tell)
import Data.Bifunctor (first)
import Data.List (find)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Monoid (Any (..))
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , traverseExpressionChildren
  )
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , Interpreter
  , askScope
  , captureEval
  , deferEval
  , evalExpression
  , freshEvalIdentity
  , liftEitherEval
  , withActiveGenericsM
  , withEvalIdentity
  , withEvalScope
  )
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , functionTypeIdentifiers
  )
import DatraTypes.Scope
  ( DeclarationOccurrence
  , DependentDeclarationBinding
  , Scope
  , scopeActivation
  )
import Evaluation.Scope
  ( bindBinderName
  , bindParameterSlot
  , enterScope
  , extendDependentDeclarations
  , handoffScopeValue
  , withDetachedActivation
  )
import Evaluation.Scope.Protection (authorizeProtectedValue, protectWithOriginsOf)

validateGenericFunctionType
  :: Interpreter
  -> [GenericBinder NamedSlotBinding]
  -> Expression
  -> Expression
  -> Either InterpretingError ()
validateGenericFunctionType evaluate generics domain codomain = do
  checkDistinctPairs validatePeer generics
  checkForwardGenericBoundReference evaluate generics
  let introduced = functionTypeIdentifiers domain <> functionTypeIdentifiers codomain
  mapM_ (\binder -> mapM_ (validateIdentifier binder) introduced) generics
  where
    validatePeer binder peer =
      requireDisjointNameOverlap
        (Just <$> binderNamesOverlap
          (namedSlotBinder (genericBinderNames binder))
          (namedSlotBinder (genericBinderNames peer)))
        (Just (binderSource binder, binderSource peer))

    validateIdentifier binder (nameExpr, providerExpr) = do
      mOther <- evaluateStaticIdentifierName evaluate nameExpr
      case mOther of
        Nothing -> pure ()
        Just otherName ->
          requireDisjointNameOverlap
            (Just <$> binderNamesOverlap (namedSlotBinder (genericBinderNames binder)) otherName)
            (Just (binderSource binder, providerExpr))

    binderSource = GenericIntroductionExpression . genericBinderArgument

isGenericSumBinder :: GenericBinder a -> Bool
isGenericSumBinder binder = case genericArgumentPolarity (genericBinderArgument binder) of
  GenericSum -> True
  GenericProduct -> False

isGenericProductBinder :: GenericBinder a -> Bool
isGenericProductBinder binder = case genericArgumentPolarity (genericBinderArgument binder) of
  GenericProduct -> True
  GenericSum -> False

-- | Build the scoped active-generic lookup map binding each inline
-- 'GenericArgument' AST node directly to its evaluated/protected witness.
activeGenericMap
  :: [GenericBinder NamedSlotBinding]
  -> Map GenericBinderIndex InterpretedValue
  -> Map (GenericArgument Expression) InterpretedValue
activeGenericMap binders witnesses = Map.fromList
  [ (genericBinderArgument binder, value)
  | binder <- binders
  , Just value <- [Map.lookup (genericBinderPosition binder) witnesses]
  ]

genericWitnessDeclaration
  :: GenericBinder NamedSlotBinding -> InterpretedValue -> DependentDeclarationBinding
genericWitnessDeclaration binder witness =
  bindBinderName (genericArgumentName (genericBinderArgument binder))
    (namedSlotBinder (genericBinderNames binder)) witness

-- | Install completed generic witness and named ordinary parameter slots in
-- ascending slot order, retaining each opaque 'BinderName' namespace.
genericDomainBindings
  :: [GenericBinder NamedSlotBinding] -> MatchedArgumentBindings -> [DependentDeclarationBinding]
genericDomainBindings binders supplied =
  [ genericWitnessDeclaration binder value
  | binder <- binders
  , Just value <- [Map.lookup (genericBinderPosition binder) (matchedGenericBindings supplied)]
  ]
  <> [bindParameterSlot name value | (name, value) <- matchedNamedBindings supplied]

evaluateGenericBound
  :: [DependentDeclarationBinding]
  -> GenericBinder NamedSlotBinding
  -> EvalM InterpretedValue
evaluateGenericBound prior binder = case genericArgumentBound (genericBinderArgument binder) of
  Nothing -> pure anyTypeValue
  Just boundExpr -> do
    scope <- askScope
    withEvalScope (extendDependentDeclarations prior scope) (evalExpression boundExpr)

requireGenericWitness
  :: GenericBinder NamedSlotBinding
  -> Map GenericBinderIndex InterpretedValue
  -> Either InterpretingError InterpretedValue
requireGenericWitness binder bindings =
  maybe
    (Left (UnknownIdentifier (binderNameDiagnosticLabel (namedSlotBinder (genericBinderNames binder)))))
    Right
    (Map.lookup (genericBinderPosition binder) bindings)

-- | Mode for the single unified domain-telescope pass:
--   * 'ValidateDomainOnly': overload-selection validation (skipping trusted
--     generic positions, validating all remaining generic bounds and ordinary
--     slot annotations).
--   * 'ValidateAndProtectDomain': invocation-time pass anchored to 'bodySeed''s
--     activation and pre-reserved generic 'DeclarationOccurrence's, validating
--     ordinary slot annotations and stamping each existential @^T@ witness with
--     its exact owning 'DeclarationOccurrence' in one walk.
data DomainTelescopeMode
  = ValidateDomainOnly (Set GenericBinderIndex)
  | ValidateAndProtectDomain Scope (Map GenericBinderIndex DeclarationOccurrence)

-- | Single unified telescope walk over generic binders and matched ordinary
-- slots (named and unnamed).
walkDomainTelescope
  :: DomainTelescopeMode
  -> [GenericBinder NamedSlotBinding]
  -> Map ParameterSlotIndex CompiledOrdinarySlot
  -> MatchedArgumentBindings
  -> EvalM MatchedArgumentBindings
walkDomainTelescope mode generics ordinarySlots supplied = do
  parent <- askScope
  (evalBase, protectScope) <- case mode of
    ValidateDomainOnly _ -> pure (parent, Nothing)
    ValidateAndProtectDomain bodyScope _ -> do
      domainId <- freshEvalIdentity
      let ds = enterScope domainId (withDetachedActivation (scopeActivation bodyScope) parent)
      pure (ds, Just ds)

  let walkGenerics prepared [] = pure prepared
      walkGenerics prepared (binder : remaining) = do
        let position = genericBinderPosition binder
            dependentScope = genericDomainBindings generics
              (makeMatchedArgumentBindings prepared Map.empty)
        witness <- liftEitherEval (requireGenericWitness binder (matchedGenericBindings supplied))
        nextWitness <- case (mode, protectScope) of
          (ValidateDomainOnly trusted, _) -> do
            unless (Set.member position trusted) $ do
              target <- withEvalScope evalBase (evaluateGenericBound dependentScope binder)
              () <$ liftEitherEval (specifyValues witness target)
            pure witness
          (ValidateAndProtectDomain _ occurrences, Just ds) ->
            case genericArgumentPolarity (genericBinderArgument binder) of
              GenericSum ->
                pure (maybe witness (`protectWithOccurrence` witness) (Map.lookup position occurrences))
              GenericProduct -> do
                target <- withEvalScope ds (evaluateGenericBound dependentScope binder)
                pure (protectWithOriginsOf [target] witness)
          _ -> pure witness
        walkGenerics (Map.insert position nextWitness prepared) remaining

      walkSlots _ prepared [] = pure prepared
      walkSlots preparedGenerics prepared ((slotIdx, binding) : remaining) = do
        nextBinding <- case Map.lookup slotIdx ordinarySlots >>= ordinarySlotAnnotation of
          Just annotation -> do
            let slotScope = extendDependentDeclarations
                  (genericDomainBindings generics
                    (makeMatchedArgumentBindings preparedGenerics prepared))
                  evalBase
            target <- withEvalScope slotScope (evalExpression annotation)
            case protectScope of
              Nothing -> do
                () <$ liftEitherEval (specifyValues (matchedSlotValue binding) target)
                pure binding
              Just ds -> do
                let activation = scopeActivation ds
                    authTarget = either id id (authorizeProtectedValue activation target)
                    authValue = either id id (authorizeProtectedValue activation (matchedSlotValue binding))
                () <$ liftEitherEval (specifyValues authValue authTarget)
                pure (binding { matchedSlotValue = protectWithOriginsOf [target] (matchedSlotValue binding) })
          Nothing -> pure binding
        walkSlots preparedGenerics (Map.insert slotIdx nextBinding prepared) remaining

  preparedGenerics <- walkGenerics Map.empty generics
  preparedSlots <- withActiveGenericsM (activeGenericMap generics preparedGenerics) $
    walkSlots preparedGenerics Map.empty (Map.toAscList (matchedSlotBindings supplied))
  pure $ case protectScope of
    Nothing -> makeMatchedArgumentBindings preparedGenerics preparedSlots
    Just ds -> makeMatchedArgumentBindings
      (Map.map (handoffScopeValue ds) preparedGenerics)
      (Map.map (\b -> b { matchedSlotValue = handoffScopeValue ds (matchedSlotValue b) }) preparedSlots)

inferGenericArgument
  :: [GenericBinder NamedSlotBinding]
  -> GenericArgumentBinder
  -> InterpretedValue
  -> [InterpretedValue]
  -> Map GenericBinderIndex InterpretedValue
  -> EvalM InterpretedValue
inferGenericArgument generics binder _ evidence prior = do
  selected <- liftEitherEval $ maybe (Left (UnknownIdentifier label)) Right
    (find ((== genericArgumentBinderPosition binder) . genericBinderPosition) generics)
  let currentBindings = genericDomainBindings generics
        (makeMatchedArgumentBindings prior Map.empty)
  bound <- evaluateGenericBound currentBindings selected
  admissible <- liftEitherEval (collectAdmissible bound evidence)
  liftEitherEval $ case admissible of
    [] -> Left (OverloadError OverloadNoMatch)
    firstCandidate : remaining -> foldM combineInferenceEvidence firstCandidate remaining
  where
    label = binderNameDiagnosticLabel (genericArgumentBinderName binder)

    collectAdmissible _ [] = Right []
    collectAdmissible bound (candidate : rest) =
      case specifyValues candidate bound of
        Right _ -> (candidate :) <$> collectAdmissible bound rest
        Left err -> case toCallPreparationFailure err of
          CallHardFailure failure -> Left failure
          _ -> collectAdmissible bound rest

    combineInferenceEvidence left right =
      case decideValueSubfederation left right of
        DecisionProved () -> Right right
        DecisionUndecidable -> undecidableSubfederation
        DecisionRefuted -> case decideValueSubfederation right left of
          DecisionProved () -> Right left
          DecisionUndecidable -> undecidableSubfederation
          DecisionRefuted -> eitherValue left right

    undecidableSubfederation =
      Left (AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))

-- | Single authority constructing an optional 'ExistentialPackageView' for
-- functions carrying @^T@ generic-sum binders, keeping package validation and
-- lazy reservation-target construction together in 'Evaluation.Function.Generics'.
buildExistentialPackageView
  :: [GenericBinder NamedSlotBinding]
  -> ArgumentSchema
  -> InterpretedValue
  -> Expression
  -> Map GenericBinderIndex InterpretedValue
  -> (Map GenericBinderIndex InterpretedValue -> InterpretedValue
      -> Either CallPreparationFailure PreparedFunctionArgument)
  -> (EvaluationIdentity -> ScopeActivation -> PreparedFunctionArgument
      -> Either InterpretingError (Scope, InterpretedValue, Scope))
  -> (Expression -> ScopeActivation -> PreparedFunctionArgument
      -> EvalM (Scope, InterpretedValue, Scope))
  -> EvalM (Maybe ExistentialPackageView)
buildExistentialPackageView generics schema input result upperBounds prepareWith evaluateBody evaluateBodyWithM
  | not (any isGenericSumBinder generics) = pure Nothing
  | otherwise = do
      captured <- askScope
      existentialId <- freshEvalIdentity
      reservationTarget <- makeExistentialReservationTarget
        generics result upperBounds prepareWith evaluateBodyWithM
      pure $ Just $ makeExistentialPackageView
        input
        (validateExistentialPackage existentialId (scopeActivation captured) schema
          (prepareWith Map.empty) evaluateBody)
        reservationTarget

-- | Validate an existential package against a generic-sum function's parameter
-- prefix and evaluated fibre.
validateExistentialPackage
  :: EvaluationIdentity
  -> ScopeActivation
  -> ArgumentSchema
  -> (InterpretedValue -> Either CallPreparationFailure PreparedFunctionArgument)
  -> (EvaluationIdentity -> ScopeActivation -> PreparedFunctionArgument
      -> Either InterpretingError (Scope, InterpretedValue, Scope))
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
validateExistentialPackage existentialId activation schema prepare evaluateBody source = do
  rows <- argumentRows source
  tryPackageRows Nothing (indexedEvaluationIdentities existentialId rows)
  where
    tryPackageRows Nothing [] = Left (OverloadError OverloadNoMatch)
    tryPackageRows (Just failure) [] = Left failure
    tryPackageRows previousFailure ((rowId, row) : remainingRows) =
      case splitGenericPrefix schema row of
        Nothing -> tryPackageRows previousFailure remainingRows
        Just (prefix, fibreSource) ->
          case validatePackageRow rowId prefix fibreSource of
            Right selected -> Right selected
            Left failure -> tryPackageRows (Just failure) remainingRows

    validatePackageRow rowId prefix fibreMembers = do
      preparedCall <- first callPreparationError (prepare (makeFlatAtlasMap prefix))
      (bodyScope, protectedFibre, _) <- evaluateBody rowId activation preparedCall
      fibre <- case authorizeProtectedValue (scopeActivation bodyScope) protectedFibre of
        Right actual -> Right actual
        Left _ -> Left (OverloadError OverloadNoMatch)
      _ <- specifyValues (makeFlatAtlasMap fibreMembers) fibre
      pure source

-- | Strictly lazy existential reservation target: neither @prepareWith@ nor
-- the function body is forced at function creation time.
makeExistentialReservationTarget
  :: [GenericBinder NamedSlotBinding]
  -> Expression
  -> Map GenericBinderIndex InterpretedValue
  -> (Map GenericBinderIndex InterpretedValue -> InterpretedValue
      -> Either CallPreparationFailure PreparedFunctionArgument)
  -> (Expression -> ScopeActivation -> PreparedFunctionArgument
      -> EvalM (Scope, InterpretedValue, Scope))
  -> EvalM (Maybe InterpretedValue)
makeExistentialReservationTarget generics result upperBounds prepareWith evaluateBodyWithM = do
  captured <- askScope
  deferred <- case genericFamilyEnvelope generics result of
    Nothing -> pure (Right Nothing)
    Just envelopeResult -> deferEval $
      case prepareWith upperBounds emptyAtlasMap of
        Left _ -> pure Nothing
        Right preparedCall -> do
          (bodyScope, value, _) <- evaluateBodyWithM envelopeResult
            (scopeActivation captured) preparedCall
          pure (either (const Nothing) Just
            (authorizeProtectedValue (scopeActivation bodyScope) value))
  pure (either (const Nothing) id deferred)

-- | A leading ordinal-indexed generic gives a function an ordinary lazy Atlas
-- view. Atomic valued ranges and products of them share this interface.
genericFunctionCoalizedMapView
  :: [GenericBinder NamedSlotBinding]
  -> ( Map GenericBinderIndex InterpretedValue
       -> InterpretedValue
       -> Either CallPreparationFailure PreparedFunctionArgument)
  -> ( EvaluationIdentity
       -> ScopeActivation
       -> PreparedFunctionArgument
       -> Either InterpretingError EvaluatedFunctionInvocation)
  -> EvalM (Maybe InterpretedValue)
genericFunctionCoalizedMapView generics prepare invoke = do
  rootId <- freshEvalIdentity
  captured <- askScope
  evalBound <- captureEval (\(boundId, selectedScope, binder) ->
    withEvalIdentity boundId (evaluateGenericBound selectedScope binder))
  let build currentId selected [] = do
        prepared <- first callPreparationError (prepare selected emptyAtlasMap)
        invocation <- invoke currentId (scopeActivation captured) prepared
        let mapped = functionInvocationValue invocation
        pure (if isEmptyMap mapped then Nothing else Just mapped)
      build currentId selected (binder : remaining) = do
        let boundId :& nextId :& _ = forkIdentities currentId
            selectedScope = genericDomainBindings generics
              (makeMatchedArgumentBindings selected Map.empty)
        bound <- evalBound (boundId, selectedScope, binder)
        case interpretedDependentDeclarationFamily bound of
          Just sourceFamily
            | isJust (dependentDeclarationFamilyEnumeration sourceFamily) ->
                let mappedFamily = filterMapDependentDeclarationFamily
                      (mapNamedMember nextId selected binder remaining bound)
                      sourceFamily
                in coalizeDependentDeclarationFamily mappedFamily
          _ -> case ordinalIndexedValueFamily bound of
            Nothing -> pure Nothing
            Just family -> pure (Just (makeCheckedLazyMapValue
              (ordinalFamilyOrderType family)
              (\position -> ordinalFamilyValueAt family position >>= maybe (Right Nothing)
                (\witness -> build nextId
                  (Map.insert (genericBinderPosition binder) witness selected)
                  remaining))))

      mapNamedMember nextId selected binder remaining bound member = do
        witness <- case dependentSumElementType bound of
          Just elementType -> specifyDependentSumElement
            (namedMemberValue member) elementType
          Nothing -> Right (namedMemberValue member)
        mapped <- build nextId
            (Map.insert (genericBinderPosition binder) witness selected)
            remaining
        pure (NamedMember (namedMemberName member) <$> mapped)
  liftEitherEval $ case generics of
    [] -> Right Nothing
    _ -> build rootId Map.empty generics

-- | Replace a prefix ending at a generic-sum witness with its open-prefix
-- envelope so argument matching can reserve admitted names before choosing one
-- concrete page.
genericFamilyEnvelope
  :: [GenericBinder NamedSlotBinding]
  -> Expression
  -> Maybe Expression
genericFamilyEnvelope generics expressionValue
  | null sumBinders = Nothing
  | otherwise = case runWriter (go expressionValue) of
      (transformed, Any True) -> Just transformed
      (_, Any False) -> Nothing
  where
    sumBinders = filter isGenericSumBinder generics
    go current =
      case current of
        SuperEllipsisRange lower (IdentifierReference name)
          | any ((`binderNameMatchesReference` name) . namedSlotBinder . genericBinderNames) sumBinders ->
              tell (Any True) >> SuperEllipsisRangePlus <$> go lower
        FunctionTypeExpression {} -> pure current
        _ -> traverseExpressionChildren go current
