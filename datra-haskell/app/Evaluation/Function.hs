-- | Prepare and invoke a selected function with its result contract.
module Evaluation.Function
  ( applyFunction
  , createFunctionWithEvaluatedTypes
  , createPrimitiveFunctionWithEvaluatedTypes
  , seedCallableValue
  , evaluateFunctionType
  , PreparedFunctionSignature
  , prepareFunctionSignature
  ) where

import Control.Monad.Trans.State.Strict (StateT (..), runStateT)
import Data.Bifunctor (first)
import Data.Foldable (toList)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression (..))
import DatraLanguage.ContextualDeclaration (ContextualRole (..))
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askScope
  , captureEval
  , captureInterpreter
  , deferEval
  , evalExpression
  , freshEvalIdentity
  , liftEitherEval
  , throwEval
  , withActiveGenericsM
  , withEvalIdentity
  , withEvalScope
  , withFreshResolution
  )
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , prepareFunctionDomain
  )
import DatraTypes.Scope
  ( DeclarationOccurrence
  , DependentDeclarationBinding
  , Scope
  , ScopedDependentDeclaration
  , scopeActivation
  )
import Evaluation.Closure
  ( FunctionClosureTarget (..)
  , closeFunctionBlock
  )
import Evaluation.Expression.Block
  ( BlockFrameMode (..)
  , blockClosureTargetFor
  , installResolvedBlock
  , resolveExpressionBlock
  )
import Evaluation.Function.Generics
import Evaluation.Inverse (deriveFunctionInverse)
import Evaluation.Scope
  ( enterScopeWithDeclarationsM
  , enterScopeWithReceiverM
  , extendAllocatedDeclarations
  , extendDependentDeclarations
  , extendParameterBindings
  , handoffScopeValue
  , reserveDeclarationOccurrences
  , scopeProtectedValues
  , withDetachedActivation
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import Evaluation.Scope.Lookup (SelectMember)

data PreparedFunctionSignature = PreparedFunctionSignature
  { signatureParameterSchema :: ArgumentSchema
  , signatureGenericBinders :: [GenericBinder NamedSlotBinding]
  , signatureOrdinarySlots :: Map ParameterSlotIndex CompiledOrdinarySlot
  , signatureUpperBounds :: Map GenericBinderIndex InterpretedValue
  , signatureStaticCodomain :: Either InterpretingError InterpretedValue
  }

prepareFunctionSignature
  :: Expression
  -> Expression
  -> EvalM PreparedFunctionSignature
prepareFunctionSignature domain codomain = do
  captured <- askScope
  interpret <- captureInterpreter
  generics <- liftEitherEval (prepareGenericBinders interpret domain)
  liftEitherEval (validateGenericFunctionType interpret generics domain codomain)
  (prepared, boundedScope) <- runStateT
    (traverse bindUpperBound (prepareFunctionDomain generics domain)) captured
  let upperBounds = Map.fromList
        [(genericBinderPosition binder, bound) | (binder, bound) <- toList prepared]
  interpretBounded <- withEvalScope boundedScope $
    withActiveGenericsM (activeGenericMap generics upperBounds) captureInterpreter
  schema <- liftEitherEval (compileParametersWithGenerics interpretBounded prepared)
  staticCodomain <- deferEval (withEvalScope boundedScope (evalExpression codomain))
  pure PreparedFunctionSignature
    { signatureParameterSchema = schema
    , signatureGenericBinders = generics
    , signatureOrdinarySlots = argumentSchemaOrdinarySlots schema
    , signatureUpperBounds = upperBounds
    , signatureStaticCodomain = staticCodomain
    }
  where
    bindUpperBound binder = StateT $ \scope -> do
      bound <- withEvalScope scope (evaluateGenericBound [] binder)
      pure ((binder, bound), extendDependentDeclarations
        [genericWitnessDeclaration binder bound] scope)

evaluateFunctionType
  :: ScopeActivation
  -> Expression
  -> PreparedFunctionSignature
  -> Maybe FunctionSignatureAttachment
  -> Either InterpretingError InterpretedValue
evaluateFunctionType protection written signature attach = do
  let schema = signatureParameterSchema signature
  input <- parameterDomain schema
  output <- signatureStaticCodomain signature
  let prepare argument = first toCallPreparationFailure $ do
        (prepared, bindings) <- overloadArgumentSchemaComplete schema argument
        pure (PreparedFunctionArgument argument prepared bindings)
  withProtected2 protection input output $ \actualInput actualOutput ->
    pure (makeFunctionSignatureValue actualInput actualOutput prepare written attach)

buildFunctionArgumentPreparer
  :: PreparedFunctionSignature
  -> EvalM
      (Map GenericBinderIndex InterpretedValue
       -> InterpretedValue
       -> Either CallPreparationFailure PreparedFunctionArgument)
buildFunctionArgumentPreparer signature = do
  let schema = signatureParameterSchema signature
      generics = signatureGenericBinders signature
      ordinarySlots = signatureOrdinarySlots signature
      inferredGenericPositions = argumentSchemaInferredGenericPositions schema
  inferArg <- captureEval (\(binder, target, evidence, prior) ->
    inferGenericArgument generics binder target evidence prior)
  validateArgs <- captureEval (\(trusted, selectedBindings) ->
    () <$ walkDomainTelescope (ValidateDomainOnly trusted) generics ordinarySlots selectedBindings)
  pure $ \trusted argument -> first toCallPreparationFailure $ do
    (prepared, selectedBindings) <-
      overloadArgumentSchemaCompleteWithTrustedGenerics
        (\b t e p -> inferArg (b, t, e, p))
        trusted schema argument
    validateArgs (Set.union (Map.keysSet trusted) inferredGenericPositions, selectedBindings)
    supplied <- argumentSchemaValidationArgument schema argument prepared
    pure (PreparedFunctionArgument supplied prepared selectedBindings)

genericCodomainBindings
  :: [GenericBinder NamedSlotBinding]
  -> MatchedArgumentBindings
  -> [DependentDeclarationBinding]
genericCodomainBindings generics protectedDomain =
  [ genericWitnessDeclaration binder value
  | binder <- generics
  , isGenericProductBinder binder
  , Just value <- [Map.lookup (genericBinderPosition binder) (matchedGenericBindings protectedDomain)]
  , not (valueIsScopeProtected value)
  ]

specifyDynamicCodomainM
  :: Scope
  -> Expression
  -> InterpretedValue
  -> EvalM EvaluatedFunctionInvocation
specifyDynamicCodomainM codomainEvaluationScope writtenCodomain value = do
  dynamicOutput <- withEvalScope codomainEvaluationScope (evalExpression writtenCodomain)
  let handedOutput = handoffScopeValue codomainEvaluationScope dynamicOutput
  specified <- liftEitherEval (contextuallySpecify value handedOutput)
  pure (EvaluatedFunctionInvocation specified (Just handedOutput))

createPrimitiveFunctionWithEvaluatedTypes
  :: Expression
  -> PreparedFunctionSignature
  -> InterpretedValue
  -> EvalM InterpretedValue
createPrimitiveFunctionWithEvaluatedTypes writtenCodomain signature bodyValue = do
  captured <- askScope
  (bodyId, bodyInvoke, bodyInverse) <- maybe
    (throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative))
    pure
    (primitiveFunctionBodyParts bodyValue)
  let schema = signatureParameterSchema signature
      generics = signatureGenericBinders signature
      ordinarySlots = signatureOrdinarySlots signature
  input <- liftEitherEval (parameterDomain schema)
  output <- liftEitherEval (signatureStaticCodomain signature)
  let protected = protectWithOriginsOf (scopeProtectedValues captured <> [input, output])
  if null generics
    then do
      let prepare argument = first toCallPreparationFailure $ do
            (prepared, bindings) <- overloadArgumentSchemaComplete schema argument
            pure (PreparedFunctionArgument argument prepared bindings)
      pure (protected
        (makeCallableFunctionValue input output (Just prepare)
          bodyId [] bodyInvoke EnforceStaticCodomain Nothing bodyInverse))
    else do
      prepareWith <- buildFunctionArgumentPreparer signature
      invoke <- captureEval (\(callId, callerActivation, preparedCall) ->
        withEvalIdentity callId $ do
          let callCaptured = withDetachedActivation callerActivation captured
          bodySeed <- enterFunctionBlockSeedM callerActivation callCaptured
          let (_, allocatedGenerics) = reserveDeclarationOccurrences generics bodySeed
              genericOccurrences = Map.fromList
                [(genericBinderPosition binder, occ) | (occ, binder) <- allocatedGenerics]
          protectedDomain <- withEvalScope callCaptured $
            walkDomainTelescope (ValidateAndProtectDomain bodySeed genericOccurrences)
              generics ordinarySlots (functionPreparedBindings preparedCall)
          invocation <- liftEitherEval (bodyInvoke callId callerActivation preparedCall)
          codomainEvaluationScope <- enterScopeWithDeclarationsM
            (genericCodomainBindings generics protectedDomain) callCaptured
          specifyDynamicCodomainM codomainEvaluationScope writtenCodomain
            (functionInvocationValue invocation))
      pure (protected
        (makeCallableFunctionValue input output (Just (prepareWith Map.empty))
          bodyId [] (\i a p -> invoke (i, a, p)) InvokerValidatesCodomain Nothing bodyInverse))

createFunctionWithEvaluatedTypes
  :: SelectMember
  -> Maybe DeclarationOccurrence
  -> (Expression, Expression)
  -> PreparedFunctionSignature
  -> EvaluatedExpressionBlock
  -> EvalM InterpretedValue
createFunctionWithEvaluatedTypes select declarationSelf
    annotatedSignature signature evaluatedBlock = do
  captured <- askScope
  replayId <- freshEvalIdentity
  fnId <- freshEvalIdentity
  inverseProbeId <- freshEvalIdentity
  let resolved = resolveExpressionBlock replayId captured evaluatedBlock
      bodyScopes = blockOriginScopes resolved
      bodyResultScope = blockResultScope bodyScopes
      bindings = blockOriginDeclarations resolved
      result = blockOriginResult resolved
      schema = signatureParameterSchema signature
      ordinarySlots = signatureOrdinarySlots signature
      generics = signatureGenericBinders signature
      parameters = parameterBindings schema
      (writtenDomain, writtenCodomain) = annotatedSignature
  liftEitherEval $ checkDistinctPairs
    (\(leftName, _) (rightName, _) ->
      case binderNamesOverlap leftName rightName of
        DecisionProved witness -> Left (OverlappingBindings witness)
        _ -> Right ())
    parameters
  input <- liftEitherEval (parameterDomain schema)
  output <- liftEitherEval (signatureStaticCodomain signature)
  prepareWith <- buildFunctionArgumentPreparer signature
  let evaluateBodyWithM = evaluateFunctionBodyM captured bodyResultScope resolved generics ordinarySlots
      evaluateBodyM = evaluateBodyWithM result
  evaluateBody <- captureEval (\(callId, act, call) ->
    withEvalIdentity callId (evaluateBodyM act call))
  invoke <- captureEval (\(callId, callerActivation, preparedCall) ->
    withEvalIdentity callId $
      invokeEvaluatedFunctionM evaluateBodyM writtenCodomain callerActivation preparedCall)
  let invokeFn i a p = invoke (i, a, p)
      (bodyIdentity, retainedInputs) = buildFunctionClosure select captured resolved
        declarationSelf generics parameters writtenDomain writtenCodomain
  existentialView <- buildExistentialPackageView generics schema input result
    (signatureUpperBounds signature) prepareWith (\i a p -> evaluateBody (i, a, p)) evaluateBodyWithM
  let inverseParameters =
        if all (isJust . ordinarySlotName) (Map.elems ordinarySlots)
          then parameters
          else []
  deferredCoalized <- if null generics
    then pure (Right Nothing)
    else deferEval (genericFunctionCoalizedMapView generics prepareWith invokeFn)
  runInverse <- captureEval (\fn ->
    withEvalScope bodyResultScope $
      deriveFunctionInverse
        (FunctionInsertionId fnId) generics inverseParameters input output
        bindings result
        (\arg -> fst <$> applyFunction inverseProbeId (scopeActivation captured) fn arg))
  let attachCoalized fn
        | null generics = fn
        | otherwise = withDeferredCoalizedMapView deferredCoalized fn
      projectedFunction = attachCoalized $
        makeCallableFunctionValue input output (Just (prepareWith Map.empty))
          bodyIdentity retainedInputs invokeFn InvokerValidatesCodomain
          existentialView (Just (runInverse projectedFunction))
  pure (protectWithOriginsOf
    (scopeProtectedValues captured <> foldMap scopeProtectedValues bodyScopes)
    projectedFunction)

evaluateFunctionBodyM
  :: Scope
  -> Scope
  -> EvaluatedExpressionBlockOrigin
  -> [GenericBinder NamedSlotBinding]
  -> Map ParameterSlotIndex CompiledOrdinarySlot
  -> Expression
  -> ScopeActivation
  -> PreparedFunctionArgument
  -> EvalM (Scope, InterpretedValue, Scope)
evaluateFunctionBodyM captured bodyResultScope resolved generics ordinarySlots
    bodyResult callerActivation preparedCall = do
  let argument = functionPreparedArgument preparedCall
      selectedBindings = functionPreparedBindings preparedCall
      callCaptured = withDetachedActivation callerActivation captured
  bodySeed <- enterFunctionBlockSeedM callerActivation bodyResultScope
  let (afterGenerics, allocatedGenerics) = reserveDeclarationOccurrences generics bodySeed
      genericOccurrences = Map.fromList
        [(genericBinderPosition binder, occ) | (occ, binder) <- allocatedGenerics]
  protectedDomain <- withEvalScope callCaptured $
    walkDomainTelescope (ValidateAndProtectDomain bodySeed genericOccurrences)
      generics ordinarySlots selectedBindings
  let codomainScope = genericCodomainBindings generics protectedDomain
      bodyArgument = protectWithOriginsOf
        (Map.elems (matchedGenericBindings protectedDomain)
          <> matchedSlotValues protectedDomain)
        argument
      withIt = extendConstantContextualScope ContextualIt bodyArgument afterGenerics
      allocatedGenericBindings =
        [ (occ, genericWitnessDeclaration binder value)
        | (occ, binder) <- allocatedGenerics
        , Just value <- [Map.lookup (genericBinderPosition binder) (matchedGenericBindings protectedDomain)]
        ]
      (withGenerics, _) = extendAllocatedDeclarations allocatedGenericBindings withIt
      bodyBase = extendParameterBindings (matchedNamedBindings protectedDomain) withGenerics
  bodyScope <- withFreshResolution $
    installResolvedBlock AdmittedBlockFrame resolved bodyBase
  value <- withFreshResolution $
    withEvalScope bodyScope (evalExpression bodyResult)
  codomainEvaluationScope <- enterScopeWithDeclarationsM codomainScope callCaptured
  pure (bodyScope, value, codomainEvaluationScope)

invokeEvaluatedFunctionM
  :: (ScopeActivation -> PreparedFunctionArgument -> EvalM (Scope, InterpretedValue, Scope))
  -> Expression
  -> ScopeActivation
  -> PreparedFunctionArgument
  -> EvalM EvaluatedFunctionInvocation
invokeEvaluatedFunctionM evaluateBodyM writtenCodomain callerActivation preparedCall = do
  (bodyScope, escaped, codomainEvaluationScope) <- evaluateBodyM callerActivation preparedCall
  specifyDynamicCodomainM codomainEvaluationScope writtenCodomain (handoffScopeValue bodyScope escaped)

-- | Lazy closure collection: constructing a function does not force an eager
-- AST walk or capture-schema demand until equality inspects the function's
-- body identity or retained inputs.
buildFunctionClosure
  :: SelectMember
  -> Scope
  -> EvaluatedExpressionBlockOrigin
  -> Maybe DeclarationOccurrence
  -> [GenericBinder NamedSlotBinding]
  -> [(BinderName, InterpretedValue)]
  -> Expression
  -> Expression
  -> (FunctionBodyIdentity, [ScopedDependentDeclaration])
buildFunctionClosure select captured resolved declarationSelf
    generics parameters writtenDomain writtenCodomain =
  case closeFunctionBlock select FunctionClosureTarget
      { functionClosureSignatureScope = captured
      , functionClosureBlock = blockClosureTargetFor resolved
      , functionClosureSelf = declarationSelf
      , functionClosureGenericNames = map (binderNameLanguage . namedSlotBinder . genericBinderNames) generics
      , functionClosureParameterNames = map (binderNameLanguage . fst) parameters
      , functionClosureDomain = writtenDomain
      , functionClosureCodomain = writtenCodomain
      } of
    Right (Just (closedBody, evalInputs)) -> (closedBody, evalInputs)
    _ -> (opaqueFunctionBodyIdentity, [])

-- | Convert a provisionally evaluated declaration body into a callable value
-- during cyclic signature or head resolution. Handles both host primitive
-- bodies and source @ExpressionBlock@ bodies through one authority.
seedCallableValue
  :: BlockFrameMode
  -> InterpretedValue
  -> EvalM InterpretedValue
seedCallableValue frameMode value
  | Just bodyValue <- interpretedFunctionBodyValue value = pure bodyValue
  | Just block <- interpretedExpressionBlock value = do
      captured <- askScope
      replayId <- freshEvalIdentity
      let resolved = resolveExpressionBlock replayId captured block
          bodyResultScope = blockResultScope (blockOriginScopes resolved)
          result = blockOriginResult resolved
          prepare arg = Right (PreparedFunctionArgument arg arg mempty)
      invoke <- captureEval (\(callId, callerActivation, preparedCall) ->
        withEvalIdentity callId $ do
          bodySeed <- enterFunctionBlockSeedM callerActivation bodyResultScope
          let bodyBase = extendConstantContextualScope ContextualIt
                (functionPreparedArgument preparedCall) bodySeed
          bodyScope <- withFreshResolution $
            installResolvedBlock frameMode resolved bodyBase
          val <- withFreshResolution $
            withEvalScope bodyScope (evalExpression result)
          pure (EvaluatedFunctionInvocation (handoffScopeValue bodyScope val) Nothing))
      pure (makeTemplateCallableValue anyTypeValue anyTypeValue Nothing (Just prepare)
        Nothing (\i a p -> invoke (i, a, p)) Nothing)
  | otherwise = pure value

enterFunctionBlockSeedM :: ScopeActivation -> Scope -> EvalM Scope
enterFunctionBlockSeedM callerActivation =
  enterScopeWithReceiverM callerActivation
    . withDetachedActivation callerActivation

-- | Separate signature-body attachment from overloaded function invocation.
attachBodyToSignature
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Either InterpretingError (InterpretedValue, Maybe InterpretedValue))
attachBodyToSignature callable input = do
  sig <- interpretedFunction callable
  attach <- functionSignatureAttach sig
  case interpretedExpressionBlock input of
    Just block -> Just ((, Just callable) <$> signatureAttachBlock attach block)
    Nothing -> case interpretedFunctionBodyValue input of
      Just _ -> Just ((, Just callable) <$> signatureAttachPrimitive attach input)
      Nothing -> Nothing

applyFunction
  :: EvaluationIdentity
  -> ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError
      (InterpretedValue, Maybe InterpretedValue)
applyFunction identity activation callable input =
  case attachBodyToSignature callable input of
    Just attached -> attached
    Nothing -> case interpretedInhabitant callable of
      Just (bound, fnTerm) ->
        case selectFunctionCandidate (preparationsFor bound) of
          Right (function, _) ->
            let codomain = functionCodomain function
            in Right
              ( makeInhabitantValue codomain
                  (SymbolicApplication fnTerm (symbolicTermOf input))
              , Just codomain
              )
          Left failure -> Left failure
      Nothing -> case selectFunctionCandidate (preparationsFor callable) of
        Right (function, preparedCall)
          | Just invoke <- functionInvoker function -> do
            invocation <- invoke identity activation preparedCall
            let value = functionInvocationValue invocation
            if functionValidatesResult function
              then do
                checked <- contextuallySpecify value (functionCodomain function)
                pure (checked, Just (functionCodomain function))
              else pure (value, functionInvocationContract invocation)
        Right _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        Left failure -> Left failure
  where
    preparationsFor target = [(function, prepare function)
      | function <- functionAlternatives target]
    prepare function =
      case attempt input of
        Right prepared -> Right prepared
        Left CallAlternativeMismatch
          | Just erased <- stripOuterIdentifierValue input -> attempt erased
        Left failure -> Left failure
      where
        attempt argument = case functionPrepare function of
          Just operation -> operation argument
          Nothing -> first toCallPreparationFailure $
            PreparedFunctionArgument argument argument mempty
              <$ validateFunctionInput argument (functionDomain function)
