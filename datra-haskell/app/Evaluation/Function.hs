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
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter, emptyResolutionStack)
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
import Evaluation.Closure (FunctionClosureTarget (..), closeFunctionBlock)
import Evaluation.Closure.Resolver (scopeClosureResolver)
import Evaluation.Expression.Block
  ( BlockFrameAdmitter
  , blockClosureTargetFor
  , installResolvedBlock
  , resolveExpressionBlock
  , uncheckedBlockFrameAdmitter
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
  , signatureGenericBinders :: [GenericBinder BinderName]
  , signatureOrdinarySlots :: [CompiledOrdinarySlot]
  , signatureUpperBounds :: [(GenericBinderIndex, InterpretedValue)]
  , signatureStaticCodomain :: Either InterpretingError InterpretedValue
  }

prepareFunctionSignature
  :: ScopedInterpreter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> Expression
  -> Expression
  -> Either InterpretingError PreparedFunctionSignature
prepareFunctionSignature evaluate identity captured resolving domain codomain = do
  generics <- prepareGenericBinders (interpret captured) domain
  validateGenericFunctionType (interpret captured) generics domain codomain
  (prepared, boundedScope) <- runStateT
    (traverse bindUpperBound (prepareFunctionDomain
      (SimpleIdentifierString . binderNameDiagnosticLabel) generics domain)) captured
  schema <- compileParametersWithGenerics (interpret boundedScope) prepared
  pure PreparedFunctionSignature
    { signatureParameterSchema = schema
    , signatureGenericBinders = generics
    , signatureOrdinarySlots = argumentSchemaOrdinarySlots schema
    , signatureUpperBounds =
        [(genericBinderPosition binder, bound) | (binder, bound) <- toList prepared]
    , signatureStaticCodomain = interpret boundedScope codomain
    }
  where
    interpId :& boundsId :& _ = forkIdentities identity
    interpret scope = evaluate interpId scope resolving
    bindUpperBound binder = StateT $ \scope -> do
      bound <- evaluateGenericBound evaluate
        (slotEvaluationIdentity (genericBinderPosition binder) boundsId)
        scope resolving [] binder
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
  :: ScopedInterpreter
  -> BlockFrameAdmitter
  -> (Scope -> String -> Either InterpretingError (Maybe ScopedDependentDeclaration))
  -> Maybe DeclarationOccurrence
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> (Expression, Expression)
  -> PreparedFunctionSignature
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
createFunctionWithEvaluatedTypes evaluate admitter selectCapture declarationSelf identity captured resolving
    annotatedSignature signature evaluatedBlock = do
  let replayId :& prepareId :& existentialId :& reservationId :& coalizedId :& inverseStaticId :& inverseProbeId :& fnId :& _ =
        forkIdentities identity
      inferId :& validateId :& _ = forkIdentities prepareId
      resolved = resolveExpressionBlock replayId captured evaluatedBlock
      bodyScopes = blockOriginScopes resolved
      bodyResultScope = blockResultScope bodyScopes
      bindings = blockOriginDeclarations resolved
      result = blockOriginResult resolved
  let schema = signatureParameterSchema signature
      ordinarySlots = signatureOrdinarySlots signature
      generics = signatureGenericBinders signature
      inferredGenericPositions = argumentSchemaInferredGenericPositions schema
      parameters = parameterBindings schema
  checkDistinctPairs
    (\(leftName, _) (rightName, _) ->
      case binderNamesOverlap leftName rightName of
        DecisionProved witness -> Left (OverlappingBindings witness)
        _ -> Right ())
    parameters
  input <- parameterDomain schema
  output <- signatureStaticCodomain signature
  let (writtenDomain, writtenCodomain) = annotatedSignature
      prepareWith trusted argument = do
        (prepared, selectedBindings) <-
          overloadArgumentSchemaCompleteWithTrustedGenerics
          (inferGenericArgument evaluate inferId captured resolving generics)
          trusted schema argument
        _ <- validateGenericArgumentsExcept evaluate validateId
          (map fst trusted <> inferredGenericPositions)
          captured resolving generics ordinarySlots selectedBindings
        supplied <- if argumentSchemaHasInferredGenerics schema
          then argumentSchemaValidationArgument schema prepared
          else Right argument
        pure (PreparedFunctionArgument supplied prepared selectedBindings Nothing)
      prepare = prepareWith []
      evaluatePreparedBodyWith bodyResult invocationIdentity
          callerActivation preparedCall = do
        let argument = functionPreparedArgument preparedCall
            selectedBindings = functionPreparedBindings preparedCall
            callCaptured = withDetachedActivation callerActivation captured
            bodyScopeId :& bodyDeclsId :& bodyValId :& validateCallId :& domainId :& codomainScopeId :& _ =
              forkIdentities invocationIdentity
            bodySeed = enterFunctionBlockSeed bodyScopeId callerActivation bodyResultScope
        validateGenericArgumentsExcept evaluate validateCallId
          (map genericBinderPosition generics)
          callCaptured resolving generics
          ordinarySlots selectedBindings
        protectedDomain <- prepareProtectedDomain evaluate domainId
          bodySeed callCaptured resolving generics
          ordinarySlots selectedBindings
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
        let localDeclarations = genericDomainBindings generics protectedDomain
            bodyBase = extendDependentDeclarations localDeclarations
              (extendConstantContextualScope
                ContextualIt bodyArgument bodySeed)
        bodyScope <- installResolvedBlock admitter bodyDeclsId resolved bodyBase
        value <- evaluate bodyValId bodyScope emptyResolutionStack bodyResult
        let escaped = value
            codomainEvaluationScope = enterScopeWithDeclarations codomainScopeId
              codomainScope genericContinuationHandoff callCaptured
        pure (bodyScope, escaped, codomainEvaluationScope)
      evaluatePreparedBody = evaluatePreparedBodyWith result
      invoke invocationIdentity callerActivation preparedCall = do
        let bodyEvalId :& codomainValId :& _ = forkIdentities invocationIdentity
        (bodyScope, escaped, codomainEvaluationScope) <-
          evaluatePreparedBody bodyEvalId callerActivation preparedCall
        let handed = handoffScopeValue bodyScope escaped
        dynamicOutput <- evaluate codomainValId
          codomainEvaluationScope resolving writtenCodomain
        let handedOutput = handoffScopeValue
              codomainEvaluationScope dynamicOutput
        specified <- contextuallySpecify handed handedOutput
        pure (EvaluatedFunctionInvocation specified (Just handedOutput))
  let resolve = scopeClosureResolver evaluate resolving selectCapture
      (bodyIdentity, retainedInputs) = case closeFunctionBlock FunctionClosureTarget
          { functionClosureSignatureResolver = resolve captured
          , functionClosureBlock = blockClosureTargetFor resolve resolved
          , functionClosureSelf = declarationSelf
          , functionClosureGenericNames = map (binderNameLanguage . genericBinderNames) generics
          , functionClosureParameterNames = map (binderNameLanguage . fst) parameters
          , functionClosureDomain = writtenDomain
          , functionClosureCodomain = writtenCodomain
          } of
        Right (Just (closedBody, evalInputs)) -> (closedBody, evalInputs)
        _ -> (opaqueFunctionBodyIdentity, [])
      implementation = EvaluatedFunction input output Nothing (Just prepare)
        (CallableFunction bodyIdentity retainedInputs invoke False) Nothing Nothing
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
          rowId (scopeActivation captured) preparedCall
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
    Nothing -> Right Nothing
    Just envelopeResult ->
      case prepareWith (signatureUpperBounds signature) emptyAtlasMap of
        Left _ -> Right Nothing
        Right preparedCall ->
          case evaluatePreparedBodyWith envelopeResult
              reservationId (scopeActivation captured) preparedCall of
            Left _ -> Right Nothing
            Right (bodyScope, value, _) ->
              case authorizeProtectedValue
                  (scopeActivation bodyScope) value of
                Left _ -> Right Nothing
                Right actual -> Right (Just actual)
  let reservedFunction = maybe existentialFunction
        (`withDependentSumReservationTarget` existentialFunction)
        reservationTarget
  coalizedMapView <- genericFunctionCoalizedMapView evaluate
    coalizedId captured resolving generics prepareWith invoke
  let projectedFunction = maybe reservedFunction
        (`withCoalizedMapView` reservedFunction) coalizedMapView
      inverseParameters =
        if all (isJust . ordinarySlotName) ordinarySlots
          then parameters
          else []
      inverseProof = deriveFunctionInverse evaluate inverseStaticId bodyResultScope resolving
        (FunctionInsertionId fnId) generics inverseParameters input output
        bindings result
        (\arg -> fst <$> applyFunction inverseProbeId
          (scopeActivation captured) projectedFunction arg)
      annotatedFunction = withFunctionInverse inverseProof projectedFunction
  pure (protectWithPoliciesOf
    (scopeActivation captured)
    (scopeProtectedValues captured <> foldMap scopeProtectedValues bodyScopes)
    annotatedFunction)

-- | Convert a provisionally evaluated declaration body into a callable value
-- during cyclic signature or head resolution. Handles both host primitive
-- bodies and source @ExpressionBlock@ bodies through one authority.
seedCallableValue
  :: ScopedInterpreter
  -> Maybe BlockFrameAdmitter
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
seedCallableValue evaluate mAdmitter identity captured _resolving value
  | Just body <- interpretedFunctionBody value = Right (makeFunctionValue body)
  | Just block <- interpretedExpressionBlock value = do
      let replayId :& _ = forkIdentities identity
          resolved = resolveExpressionBlock replayId captured block
          bodyResultScope = blockResultScope (blockOriginScopes resolved)
          result = blockOriginResult resolved
          admitter = maybe uncheckedBlockFrameAdmitter id mAdmitter
          prepare arg = Right (PreparedFunctionArgument arg arg mempty Nothing)
          invoke invocationIdentity callerActivation preparedCall = do
            let bodyScopeId :& bodyDeclsId :& bodyValId :& _ = forkIdentities invocationIdentity
                bodySeed = enterFunctionBlockSeed bodyScopeId callerActivation bodyResultScope
                bodyBase = extendConstantContextualScope ContextualIt
                  (functionPreparedArgument preparedCall) bodySeed
            bodyScope <- installResolvedBlock admitter bodyDeclsId resolved bodyBase
            val <- evaluate bodyValId bodyScope emptyResolutionStack result
            pure (EvaluatedFunctionInvocation (handoffScopeValue bodyScope val) Nothing)
      Right (makeFunctionValue (EvaluatedFunction
        anyTypeValue anyTypeValue Nothing (Just prepare)
        (DeclarationTemplateCallable Nothing invoke) Nothing Nothing))
  | otherwise = Right value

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
