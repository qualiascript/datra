-- | Prepare and invoke a selected function with its result contract.
module Evaluation.Function
  ( applyFunction
  , createFunctionWithEvaluatedTypes
  , seedCallableValue
  , evaluateFunctionType
  , PreparedFunctionSignature
  , prepareFunctionSignature
  ) where

import Control.Monad.Trans.State.Strict (StateT (..), runStateT)
import Data.Foldable (toList)
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.ContextualDeclaration (ContextualRole (..))
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askIdentity
  , askScope
  , captureEval
  , captureInterpreter
  , deferEval
  , evalExpression
  , inEvalContext
  , liftEitherEval
  , withEvalIdentity
  , withFreshResolution
  )
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , prepareFunctionDomain
  )
import DatraTypes.Scope
  ( DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopeActivation
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Closure (FunctionClosureTarget (..), closeFunctionBlock)
import Evaluation.Closure.Resolver (scopeClosureResolver)
import Evaluation.Expression.Block
  ( BlockFrameMode (..)
  , blockClosureTargetFor
  , installResolvedBlock
  , resolveExpressionBlock
  )
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Function.Generics
import Evaluation.Inverse (deriveFunctionInverse)
import Evaluation.Scope
  ( enterScopeWithDeclarations
  , enterScopeWithReceiver
  , extendDependentDeclarations
  , handoffScopeValue
  , scopeProtectedValues
  , withDetachedActivation
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import Evaluation.Scope.GenericProtection (genericContinuationHandoff, genericFunctionReturnHandoff)
import Evaluation.Scope.Protection
  ( authorizeProtectedValue, protectWithPoliciesOf, runProtected2
  , valueIsScopeProtected
  )

data PreparedFunctionSignature = PreparedFunctionSignature
  { signatureParameterSchema :: ArgumentSchema
  , signatureGenericBinders :: [GenericBinder NamedSlotBinding]
  , signatureOrdinarySlots :: [CompiledOrdinarySlot]
  , signatureUpperBounds :: [(GenericBinderIndex, InterpretedValue)]
  , signatureStaticCodomain :: Either InterpretingError InterpretedValue
  }

prepareFunctionSignature
  :: Expression
  -> Expression
  -> EvalM PreparedFunctionSignature
prepareFunctionSignature domain codomain = do
  identity <- askIdentity
  captured <- askScope
  let interpId :& boundsId :& _ = forkIdentities identity
  interpret <- withEvalIdentity interpId captureInterpreter
  generics <- liftEitherEval (prepareGenericBinders interpret domain)
  liftEitherEval (validateGenericFunctionType interpret generics domain codomain)
  (prepared, boundedScope) <- runStateT
    (traverse (bindUpperBound boundsId) (prepareFunctionDomain
      (SimpleIdentifierString . Strings.nonEmptyLangRepresentative . binderNameLanguage . namedSlotBinder) generics domain)) captured
  interpretBounded <- inEvalContext interpId boundedScope captureInterpreter
  schema <- liftEitherEval (compileParametersWithGenerics interpretBounded prepared)
  staticCodomain <- deferEval (inEvalContext interpId boundedScope (evalExpression codomain))
  pure PreparedFunctionSignature
    { signatureParameterSchema = schema
    , signatureGenericBinders = generics
    , signatureOrdinarySlots = argumentSchemaOrdinarySlots schema
    , signatureUpperBounds =
        [(genericBinderPosition binder, bound) | (binder, bound) <- toList prepared]
    , signatureStaticCodomain = staticCodomain
    }
  where
    bindUpperBound boundsId binder = StateT $ \scope -> do
      bound <- inEvalContext (slotEvaluationIdentity (genericBinderPosition binder) boundsId) scope
        (evaluateGenericBound [] binder)
      pure ((binder, bound), extendDependentDeclarations
        (genericWitnessDeclarations binder bound) scope)

evaluateFunctionType
  :: ScopeActivation
  -> Expression
  -> PreparedFunctionSignature
  -> Maybe (EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
evaluateFunctionType protection written signature attachBlock = do
  let schema = signatureParameterSchema signature
  input <- parameterDomain schema
  output <- signatureStaticCodomain signature
  let prepare argument = do
        (prepared, bindings) <- overloadArgumentSchemaComplete schema argument
        pure (PreparedFunctionArgument argument prepared (MatchedArgumentBindings [] bindings) Nothing)
  runProtected2 protection input output $ \actualInput actualOutput ->
    pure (makeFunctionValue
      (EvaluatedFunction actualInput actualOutput Nothing (Just prepare)
        (FunctionSignature written attachBlock) Nothing Nothing))

createFunctionWithEvaluatedTypes
  :: (Scope -> String -> Either InterpretingError (Maybe ScopedDependentDeclaration))
  -> Maybe DeclarationOccurrence
  -> (Expression, Expression)
  -> PreparedFunctionSignature
  -> EvaluatedExpressionBlock
  -> EvalM InterpretedValue
createFunctionWithEvaluatedTypes selectCapture declarationSelf
    annotatedSignature signature evaluatedBlock = do
  identity <- askIdentity
  captured <- askScope
  let replayId :& prepareId :& existentialId :& reservationId :& coalizedId :& inverseStaticId :& inverseProbeId :& fnId :& _ =
        forkIdentities identity
      inferId :& validateId :& _ = forkIdentities prepareId
      resolved = resolveExpressionBlock replayId captured evaluatedBlock
      bodyScopes = blockOriginScopes resolved
      bodyResultScope = blockResultScope bodyScopes
      bindings = blockOriginDeclarations resolved
      result = blockOriginResult resolved
      schema = signatureParameterSchema signature
      ordinarySlots = signatureOrdinarySlots signature
      generics = signatureGenericBinders signature
      inferredGenericPositions = argumentSchemaInferredGenericPositions schema
      parameters = parameterBindings schema
  liftEitherEval $ checkDistinctPairs
    (\(leftName, _) (rightName, _) ->
      case binderNamesOverlap leftName rightName of
        DecisionProved witness -> Left (OverlappingBindings witness)
        _ -> Right ())
    parameters
  input <- liftEitherEval (parameterDomain schema)
  output <- liftEitherEval (signatureStaticCodomain signature)
  let (writtenDomain, writtenCodomain) = annotatedSignature
  inferArg <- captureEval (\(binder, target, evidence, prior) ->
    withEvalIdentity inferId (inferGenericArgument generics binder target evidence prior))
  validateArgs <- captureEval (\(trusted, selectedBindings) ->
    withEvalIdentity validateId
      (validateGenericArgumentsExcept trusted generics ordinarySlots selectedBindings))
  let prepareWith trusted argument = do
        (prepared, selectedBindings) <-
          overloadArgumentSchemaCompleteWithTrustedGenerics
          (\b t e p -> inferArg (b, t, e, p))
          trusted schema argument
        _ <- validateArgs (map fst trusted <> inferredGenericPositions, selectedBindings)
        supplied <- if argumentSchemaHasInferredGenerics schema
          then argumentSchemaValidationArgument schema prepared
          else Right argument
        pure (PreparedFunctionArgument supplied prepared selectedBindings Nothing)
      prepare = prepareWith []
      evaluatePreparedBodyWithM bodyResult invocationIdentity
          callerActivation preparedCall = do
        let argument = functionPreparedArgument preparedCall
            selectedBindings = functionPreparedBindings preparedCall
            callCaptured = withDetachedActivation callerActivation captured
            bodyScopeId :& bodyDeclsId :& bodyValId :& validateCallId :& domainId :& codomainScopeId :& _ =
              forkIdentities invocationIdentity
            bodySeed = enterFunctionBlockSeed bodyScopeId callerActivation bodyResultScope
        inEvalContext validateCallId callCaptured $
          validateGenericArgumentsExcept (map genericBinderPosition generics) generics
            ordinarySlots selectedBindings
        protectedDomain <- inEvalContext domainId callCaptured $
          prepareProtectedDomain bodySeed generics ordinarySlots selectedBindings
        let codomainScope = concat
              [ genericWitnessDeclarations binder value
              | binder <- generics
              , genericArgumentPolarity (genericBinderArgument binder) == GenericProduct
              , Just value <- [lookup (genericBinderPosition binder) (matchedGenericBindings protectedDomain)]
              , not (valueIsScopeProtected value) ]
            bodyArgument = protectWithPoliciesOf
              (scopeActivation bodySeed)
              (map snd (matchedGenericBindings protectedDomain)
                <> map matchedBindingValue (matchedNamedBindings protectedDomain))
              argument
            localDeclarations = genericDomainBindings generics protectedDomain
            bodyBase = extendDependentDeclarations localDeclarations
              (extendConstantContextualScope
                ContextualIt bodyArgument bodySeed)
        bodyScope <- withFreshResolution $
          installResolvedBlock AdmittedBlockFrame bodyDeclsId resolved bodyBase
        value <- withFreshResolution $
          inEvalContext bodyValId bodyScope (evalExpression bodyResult)
        let codomainEvaluationScope = enterScopeWithDeclarations codomainScopeId
              codomainScope genericContinuationHandoff callCaptured
        pure (bodyScope, value, codomainEvaluationScope)
      evaluatePreparedBodyM = evaluatePreparedBodyWithM result
  evaluatePreparedBody <- captureEval (\(evalId, act, call) ->
    evaluatePreparedBodyM evalId act call)
  invoke <- captureEval (\(invocationIdentity, callerActivation, preparedCall) -> do
    let bodyEvalId :& codomainValId :& _ = forkIdentities invocationIdentity
    (bodyScope, escaped, codomainEvaluationScope) <-
      evaluatePreparedBodyM bodyEvalId callerActivation preparedCall
    let handed = handoffScopeValue bodyScope escaped
    dynamicOutput <- inEvalContext codomainValId codomainEvaluationScope
      (evalExpression writtenCodomain)
    let handedOutput = handoffScopeValue codomainEvaluationScope dynamicOutput
    specified <- liftEitherEval (contextuallySpecify handed handedOutput)
    pure (EvaluatedFunctionInvocation specified (Just handedOutput)))
  let invokeFn i a p = invoke (i, a, p)
  resolve <- scopeClosureResolver selectCapture
  let (bodyIdentity, retainedInputs) = case closeFunctionBlock FunctionClosureTarget
          { functionClosureSignatureResolver = resolve captured
          , functionClosureBlock = blockClosureTargetFor resolve resolved
          , functionClosureSelf = declarationSelf
          , functionClosureGenericNames = map (binderNameLanguage . namedSlotBinder . genericBinderNames) generics
          , functionClosureParameterNames = map (binderNameLanguage . fst) parameters
          , functionClosureDomain = writtenDomain
          , functionClosureCodomain = writtenCodomain
          } of
        Right (Just (closedBody, evalInputs)) -> (closedBody, evalInputs)
        _ -> (opaqueFunctionBodyIdentity, [])
      implementation = EvaluatedFunction input output Nothing (Just prepare)
        (CallableFunction bodyIdentity retainedInputs invokeFn False) Nothing Nothing
      functionValue = makeFunctionValue implementation
      validateExistentialPackage source = do
        rows <- argumentRows source
        tryPackageRows source Nothing (indexedEvaluationIdentities existentialId rows)
      tryPackageRows _ Nothing [] = Left (OverloadError OverloadNoMatch)
      tryPackageRows _ (Just failure) [] = Left failure
      tryPackageRows source previousFailure ((rowId, row) : remainingRows) =
        case splitExistentialRow generics row of
          Nothing -> tryPackageRows source previousFailure remainingRows
          Just (prefix, fibreSource) ->
            case validatePackageRow rowId source prefix fibreSource of
              Right selected -> Right selected
              Left failure ->
                tryPackageRows source (Just failure) remainingRows
      validatePackageRow rowId source prefix fibreMembers = do
        preparedCall <- prepare (makeFlatAtlasMap prefix)
        (bodyScope, protectedFibre, _) <- evaluatePreparedBody
          (rowId, scopeActivation captured, preparedCall)
        fibre <- case authorizeProtectedValue
            (scopeActivation bodyScope) protectedFibre of
          Right actual -> Right actual
          Left _ -> Left (OverloadError OverloadNoMatch)
        let fibreSource = makeFlatAtlasMap fibreMembers
        _ <- specifyValues fibreSource fibre
        pure source
      existentialFunction
        | any
            ((== GenericSum)
              . genericArgumentPolarity
              . genericBinderArgument)
            generics =
            attachExistentialDependentSum input validateExistentialPackage functionValue
        | otherwise = functionValue
  reservationTarget <- case genericFamilyEnvelope generics result of
    Nothing -> pure Nothing
    Just envelopeResult ->
      case prepareWith (signatureUpperBounds signature) emptyAtlasMap of
        Left _ -> pure Nothing
        Right preparedCall -> do
          envelopeAttempt <- deferEval (evaluatePreparedBodyWithM envelopeResult
            reservationId (scopeActivation captured) preparedCall)
          pure $ case envelopeAttempt of
            Left _ -> Nothing
            Right (bodyScope, value, _) ->
              either (const Nothing) Just
                (authorizeProtectedValue (scopeActivation bodyScope) value)
  let reservedFunction = maybe existentialFunction
        (`withDependentSumReservationTarget` existentialFunction)
        reservationTarget
  coalizedMapView <- withEvalIdentity coalizedId $
    genericFunctionCoalizedMapView generics prepareWith invokeFn
  let projectedFunction = maybe reservedFunction
        (`withCoalizedMapView` reservedFunction) coalizedMapView
      inverseParameters =
        if all (isJust . ordinarySlotName) ordinarySlots
          then parameters
          else []
  inverseProof <- deferEval $
    inEvalContext inverseStaticId bodyResultScope $
      deriveFunctionInverse
        (FunctionInsertionId fnId) generics inverseParameters input output
        bindings result
        (\arg -> fst <$> applyFunction inverseProbeId
          (scopeActivation captured) projectedFunction arg)
  let annotatedFunction = withFunctionInverse inverseProof projectedFunction
  pure (protectWithPoliciesOf
    (scopeActivation captured)
    (scopeProtectedValues captured <> foldMap scopeProtectedValues bodyScopes)
    annotatedFunction)

-- | Convert a provisionally evaluated declaration body into a callable value
-- during cyclic signature or head resolution. Handles both host primitive
-- bodies and source @ExpressionBlock@ bodies through one authority.
seedCallableValue
  :: BlockFrameMode
  -> InterpretedValue
  -> EvalM InterpretedValue
seedCallableValue frameMode value
  | Just body <- interpretedFunctionBody value = pure (makeFunctionValue body)
  | Just block <- interpretedExpressionBlock value = do
      identity <- askIdentity
      captured <- askScope
      let replayId :& _ = forkIdentities identity
          resolved = resolveExpressionBlock replayId captured block
          bodyResultScope = blockResultScope (blockOriginScopes resolved)
          result = blockOriginResult resolved
          prepare arg = Right (PreparedFunctionArgument arg arg mempty Nothing)
      invoke <- captureEval (\(invocationIdentity, callerActivation, preparedCall) -> do
        let bodyScopeId :& bodyDeclsId :& bodyValId :& _ = forkIdentities invocationIdentity
            bodySeed = enterFunctionBlockSeed bodyScopeId callerActivation bodyResultScope
            bodyBase = extendConstantContextualScope ContextualIt
              (functionPreparedArgument preparedCall) bodySeed
        bodyScope <- withFreshResolution $
          installResolvedBlock frameMode bodyDeclsId resolved bodyBase
        val <- withFreshResolution $
          inEvalContext bodyValId bodyScope (evalExpression result)
        pure (EvaluatedFunctionInvocation (handoffScopeValue bodyScope val) Nothing))
      pure (makeFunctionValue (EvaluatedFunction
        anyTypeValue anyTypeValue Nothing (Just prepare)
        (DeclarationTemplateCallable Nothing (\i a p -> invoke (i, a, p))) Nothing Nothing))
  | otherwise = pure value

enterFunctionBlockSeed :: EvaluationIdentity -> ScopeActivation -> Scope -> Scope
enterFunctionBlockSeed scopeId callerActivation =
  enterScopeWithReceiver scopeId callerActivation genericFunctionReturnHandoff
    . withDetachedActivation callerActivation

applyFunction
  :: EvaluationIdentity
  -> ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError
      (InterpretedValue, Maybe InterpretedValue)
applyFunction _identity _activation callable input
  | Just sig <- interpretedFunction callable
  , FunctionSignature _ (Just attach) <- functionKind sig
  , Just block <- interpretedExpressionBlock input = do
      attached <- attach block
      pure (attached, Just callable)
  | Just sig <- interpretedFunction callable
  , FunctionSignature _ Nothing <- functionKind sig
  , Just body <- interpretedFunctionBody input
  , PrimitiveFunctionBody bodyId bodyInvoke <- functionKind body =
      let composedPrepare = case (functionPrepare sig, functionPrepare body) of
            (Just prepSig, Just prepBody) -> Just $ \arg -> do
              sigArg <- prepSig arg
              bodyArg <- prepBody (functionPreparedArgument sigArg)
              pure sigArg
                { functionPreparedArgument = functionPreparedArgument bodyArg
                , functionPreparedBindings =
                    functionPreparedBindings sigArg <> functionPreparedBindings bodyArg
                }
            (Just prepSig, Nothing) -> Just prepSig
            (Nothing, prepBody) -> prepBody
          combined = makeFunctionValue EvaluatedFunction
            { functionDomain = functionDomain sig
            , functionCodomain = functionCodomain sig
            , functionSyntax = functionSyntax sig
            , functionPrepare = composedPrepare
            , functionKind = CallableFunction bodyId [] bodyInvoke True
            , functionDependentSum = maybe (functionDependentSum sig) Just (functionDependentSum body)
            , functionInverse = interpretedFunctionInverse input
            }
      in Right (combined, Just callable)
applyFunction identity activation callable input =
  case selectFunctionCandidate preparations of
    Right (function, preparedCall)
      | Just invoke <- functionInvoker function -> do
        invocation <- invoke identity activation preparedCall
        let value = functionInvocationValue invocation
        (result, contract) <- if functionValidatesResult function
          then do
            checked <- contextuallySpecify value (functionCodomain function)
            pure (checked, Just (functionCodomain function))
          else pure (value, functionInvocationContract invocation)
        pure (result, contract)
    Right _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Left failure -> Left failure
  where
    preparations = [(function, prepare function)
      | function <- functionAlternatives callable]
    prepare function =
      case attempt input of
        Right prepared -> Right prepared
        Left failure@(OverloadError OverloadNamedPrivateSlot) -> Left failure
        Left original -> case stripOuterIdentifierValue input of
          Just erased -> attempt erased
          Nothing -> Left original
      where
        attempt argument = case functionPrepare function of
          Just operation -> operation argument
          Nothing -> PreparedFunctionArgument argument argument mempty Nothing
            <$ validateFunctionInput argument (functionDomain function)
