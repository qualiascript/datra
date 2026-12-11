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
import Data.Maybe (isNothing)
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.ContextualDeclaration (ContextualRole (..))
import DatraTypes
import DatraTypes.Closure
  ( BlockClosureTarget (..)
  , FunctionBlockClosure (..)
  , FunctionClosureTarget (..)
  , SelfClosureTarget (..)
  )
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , PreparedFunctionDomain (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , prepareFunctionDomain
  )
import DatraTypes.Scope
  ( Scope (..)
  , ScopedDependentDeclaration
  )
import Evaluation.Closure (closeFunctionBlock)
import Evaluation.Closure.Resolver (scopeClosureResolver)
import Evaluation.Expression.Block (ResolvedExpressionBlock (..), resolveExpressionBlock)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Function.Generics
import Evaluation.Inverse (deriveFunctionInverse)
import Evaluation.Scope
  ( enterScopeWithDeclarations
  , enterScopeWithReceiver
  , extendDependentDeclarations
  , handoffScopeValue
  , scopeChildEvaluationIdentity
  , scopeEvaluationIdentity
  , scopeProtectedValues
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import Evaluation.Scope.Frame (installUncheckedDeclarationScope)
import Evaluation.Scope.GenericProtection (genericContinuationHandoff, genericFunctionReturnHandoff)
import Evaluation.Scope.Protection
  ( authorizeProtectedValue, protectWithPoliciesOf, runProtected2
  , valueIsScopeProtected
  )

data PreparedFunctionSignature = PreparedFunctionSignature
  { signatureParameterSchema :: ArgumentSchema
  , signatureGenericBinders :: [GenericBinder GenericNameFamily]
  , signatureOrdinaryDomain :: [Expression]
  , signatureUpperBounds :: [(Int, InterpretedValue)]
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
      (SimpleIdentifierString . genericNameRepresentative) generics domain)) captured
  schema <- compileParametersWithGenerics (interpret boundedScope) prepared
  pure PreparedFunctionSignature
    { signatureParameterSchema = schema
    , signatureGenericBinders = generics
    , signatureOrdinaryDomain = ordinaryDomain prepared
    , signatureUpperBounds =
        [(genericBinderPosition binder, bound) | (binder, bound) <- toList prepared]
    , signatureStaticCodomain = interpret boundedScope codomain
    }
  where
    interpret scope = evaluate (childEvaluationIdentity 0 identity) scope resolving
    bindUpperBound binder = StateT $ \scope -> do
      bound <- evaluateGenericBound evaluate
        (scopeChildEvaluationIdentity (fromIntegral (genericBinderPosition binder)) scope)
        scope resolving [] binder
      pure ((binder, bound), extendDependentDeclarations
        (genericWitnessDeclarations binder bound) scope)
    ordinaryDomain prepared =
      case prepared of
        PreparedFunctionDomain PreparedScalarFunctionDomain
            [PreparedOrdinaryFunctionDomainMember expressionValue] -> domainEntries expressionValue
        _ ->
          [ expressionValue
          | PreparedOrdinaryFunctionDomainMember expressionValue <- preparedFunctionDomainMembers prepared
          ]
    domainEntries expressionValue = case expressionValue of
      ArgumentativeMap entries -> entries
      AtlasMap entries -> entries
      MapSequence entries -> entries
      MapConcatenation left right -> domainEntries left <> domainEntries right
      _ -> [expressionValue]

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
  let signatureSource = makeFunctionSource (makeClosedExpression [] written)
      prepare argument = do
        (prepared, bindings) <- overloadArgumentSchemaComplete schema argument
        pure (PreparedFunctionArgument argument prepared bindings Nothing)
  runProtected2 protection input output $ \actualInput actualOutput ->
    pure (makeFunctionValue
      (EvaluatedFunction actualInput actualOutput Nothing Nothing []
        signatureSource (Just prepare) Nothing True Nothing attachBlock))

createFunctionWithEvaluatedTypes
  :: ScopedInterpreter
  -> (Scope -> [DependentDeclaration Expression Expression] -> Either InterpretingError Scope)
  -> (ScopedDependentDeclaration -> ResolutionStack -> ResolutionStack)
  -> (Scope -> String -> Either InterpretingError (Maybe ScopedDependentDeclaration))
  -> Maybe SelfClosureTarget
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> (Expression, Expression)
  -> PreparedFunctionSignature
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
createFunctionWithEvaluatedTypes evaluate installBody seedDeclaration selectCapture declarationSelf
    identity captured resolving annotatedSignature signature evaluatedBlock = do
  ResolvedExpressionBlock
    { resolvedBlockDeclarationsScope = bodyDeclsScope
    , resolvedBlockResultScope = bodyResultScope
    , resolvedBlockDeclarations = bindings
    , resolvedBlockYielded = result
    } <- resolveExpressionBlock (childEvaluationIdentity 7 identity) captured evaluatedBlock
  let schema = signatureParameterSchema signature
      domain = signatureOrdinaryDomain signature
      generics = signatureGenericBinders signature
      inferredGenericNames = argumentSchemaInferredGenericNames schema
  let parameters = parameterBindings schema
      names = map fst parameters
  case [ name
       | name <- names
       , length (filter (== name) names) > 1
       ] of
    name : _ -> Left (OverlappingBindings name)
    [] -> pure ()
  input <- parameterDomain schema
  output <- signatureStaticCodomain signature
  let (writtenDomain, writtenCodomain) = annotatedSignature
      writtenSignature = FunctionTypeExpression writtenDomain writtenCodomain
      prepareWith trusted argument = do
        (prepared, selectedBindings) <-
          overloadArgumentSchemaCompleteWithTrustedGenerics
          (inferGenericArgument evaluate captured resolving generics)
          trusted schema argument
        let trustedNames =
              [ name
              | binder <- generics
              , Just _ <- [lookup (genericBinderPosition binder) trusted]
              , let (name, _, _) = genericBinderParts binder
              ]
        _ <- validateGenericArgumentsExcept evaluate
          (trustedNames <> inferredGenericNames)
          captured resolving generics domain selectedBindings
        supplied <- if argumentSchemaHasInferredGenerics schema
          then argumentSchemaValidationArgument schema prepared
          else Right argument
        pure (PreparedFunctionArgument supplied prepared selectedBindings Nothing)
      prepare = prepareWith []
      evaluatePreparedBodyWith bodyResult invocationIdentity
          callerActivation preparedCall = do
        let argument = functionPreparedArgument preparedCall
            selectedBindings = functionPreparedBindings preparedCall
            callCaptured = captured
              { scopeActivation = callerActivation
              , scopeHandoff = Nothing
              }
            callBodyCaptured = bodyResultScope
              { scopeActivation = callerActivation
              , scopeHandoff = Nothing
              }
            bodyIdentity = childEvaluationIdentity 0 invocationIdentity
            bodySeed = enterScopeWithReceiver
              bodyIdentity callerActivation
              genericFunctionReturnHandoff callBodyCaptured
        validateGenericArgumentsExcept evaluate
          (map (genericNameRepresentative . genericBinderNames) generics)
          callCaptured resolving generics
          domain selectedBindings
        protectedDomain <- prepareProtectedDomain evaluate
          bodySeed callCaptured resolving generics
          domain selectedBindings
        let codomainScope = concat
              [ genericWitnessDeclarations binder value
              | binder <- generics
              , genericArgumentPolarity (genericBinderArgument binder) == GenericProduct
              , let (name, _, _) = genericBinderParts binder
              , Just value <- [lookup name protectedDomain]
              , not (valueIsScopeProtected value) ]
            bodyImported = protectedDomain <>
              [ (name, value)
              | (name, value) <- selectedBindings
              , name `notElem` map fst protectedDomain
              ]
            bodyArgument = protectWithPoliciesOf
              (scopeActivation bodySeed)
              (map snd bodyImported)
              argument
        let localDeclarations = genericDomainBindings generics bodyImported
            bodyBase = extendDependentDeclarations localDeclarations
              (extendConstantContextualScope
                ContextualIt bodyArgument bodySeed)
        bodyScope <- installBody bodyBase bindings
        value <- evaluate (childEvaluationIdentity 1 bodyIdentity)
          bodyScope [] bodyResult
        let escaped = value
            codomainIdentity = childEvaluationIdentity 1 invocationIdentity
            codomainEvaluationScope = enterScopeWithDeclarations codomainIdentity
              codomainScope genericContinuationHandoff callCaptured
        pure (bodyScope, escaped, codomainEvaluationScope)
      evaluatePreparedBody = evaluatePreparedBodyWith result
      invoke invocationIdentity callerActivation preparedCall = do
        (bodyScope, escaped, codomainEvaluationScope) <-
          evaluatePreparedBody invocationIdentity
            callerActivation preparedCall
        let handed = handoffScopeValue bodyScope escaped
        dynamicOutput <- evaluate
          (childEvaluationIdentity 2 invocationIdentity)
          codomainEvaluationScope resolving writtenCodomain
        let handedOutput = handoffScopeValue
              codomainEvaluationScope dynamicOutput
        specified <- contextuallySpecify handed handedOutput
        pure (EvaluatedFunctionInvocation specified (Just handedOutput))
  let fallbackExpression = FunctionApplication writtenSignature
        (MapSequence (map DeclarationExpression bindings <> [result]))
      signatureSource = makeFunctionSource
        (makeClosedExpression [] writtenSignature)
      resolve = scopeClosureResolver evaluate resolving seedDeclaration selectCapture
      closureOutcome = closeFunctionBlock FunctionClosureTarget
        { functionClosureSignatureResolver = resolve captured
        , functionClosureBlock = BlockClosureTarget
            { blockClosureDeclarationsResolver = resolve bodyDeclsScope
            , blockClosureResultResolver = resolve bodyResultScope
            , blockClosureDeclarations = bindings
            , blockClosureYielded = result
            }
        , functionClosureSelf = declarationSelf
        , functionClosureGenerics =
            [ (genericBinderNames binder, lookup (genericBinderPosition binder) (signatureUpperBounds signature))
            | binder <- generics
            ]
        , functionClosureParameters =
            [ (name, Just paramDomain)
            | (name, paramDomain) <- parameters
            ]
        , functionClosureDomain = writtenDomain
        , functionClosureCodomain = writtenCodomain
        }
  (retainedSource, retainedInputs) <- case closureOutcome of
    ClosedFunctionBlock closedSource evalInputs ->
      Right (closedSource, evalInputs)
    UnresolvedFunctionBlock selfRec ->
      Right (unresolvedFunctionSource selfRec fallbackExpression, [])
    UndecidableFunctionSelfRecursion offending ->
      Left (FunctionEvaluationFailed (UndecidableSelfRecursion offending))
  let implementation = EvaluatedFunction input output Nothing
        (Just retainedSource) retainedInputs signatureSource
        (Just prepare) (Just invoke) False Nothing Nothing
      functionValue = makeFunctionValue implementation
      validateExistentialPackage source = do
        rows <- argumentRows source
        tryPackageRows source Nothing rows
      tryPackageRows _ Nothing [] = Left (OverloadError OverloadNoMatch)
      tryPackageRows _ (Just failure) [] = Left failure
      tryPackageRows source previousFailure (row : remainingRows) =
        case splitExistentialRow generics row of
          Nothing -> tryPackageRows source previousFailure remainingRows
          Just (prefix, fibreSource) ->
            case validatePackageRow source prefix fibreSource of
              Right selected -> Right selected
              Left failure ->
                tryPackageRows source (Just failure) remainingRows
      validatePackageRow source prefix fibreMembers = do
        preparedCall <- prepare (makeAtlasMap 2 prefix)
        (bodyScope, protectedFibre, _) <- evaluatePreparedBody
          (childEvaluationIdentity 3 identity)
          (scopeActivation captured) preparedCall
        fibre <- case authorizeProtectedValue
            (scopeActivation bodyScope) protectedFibre of
          Right actual -> Right actual
          Left _ -> Left (OverloadError OverloadNoMatch)
        let fibreSource = makeAtlasMap 2 fibreMembers
        _ <- specifyValues fibreSource fibre
        pure source
      existentialView
        | any
            ((== GenericSum)
              . genericArgumentPolarity
              . genericBinderArgument)
            generics =
            Just (makeDependentSumValue input validateExistentialPackage)
        | otherwise = Nothing
      existentialFunction = maybe functionValue
        (`withDependentSumView` functionValue) existentialView
  reservationTarget <- case genericFamilyEnvelope generics result of
    Nothing -> Right Nothing
    Just envelopeResult ->
      case prepareWith (signatureUpperBounds signature) (makeAtlasMap 0 []) of
        Left _ -> Right Nothing
        Right preparedCall ->
          case evaluatePreparedBodyWith envelopeResult
              (childEvaluationIdentity 4 identity)
              (scopeActivation captured) preparedCall of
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
    (childEvaluationIdentity 5 identity)
    captured resolving generics prepareWith invoke
  let projectedFunction = maybe reservedFunction
        (`withCoalizedMapView` reservedFunction) coalizedMapView
      allBindings = parameterBindings schema
      inverseParameters =
        if length allBindings == length (signatureOrdinaryDomain signature)
          then allBindings
          else []
      inverseProof = deriveFunctionInverse evaluate bodyResultScope resolving
        (FunctionInsertionId identity) generics inverseParameters input output
        bindings result
        (\arg -> fst <$> applyFunction (childEvaluationIdentity 6 identity)
          (scopeActivation captured) projectedFunction arg)
      annotatedFunction = withFunctionInverse inverseProof projectedFunction
  pure (protectWithPoliciesOf
    (scopeActivation captured)
    (scopeProtectedValues captured <> scopeProtectedValues bodyResultScope)
    annotatedFunction)

-- | Convert a provisionally evaluated declaration body into a callable value
-- during cyclic signature or head resolution. Handles both host primitive
-- bodies and source @ExpressionBlock@ bodies through one authority.
seedCallableValue
  :: ScopedInterpreter
  -> Maybe (Scope -> [DependentDeclaration Expression Expression] -> Either InterpretingError Scope)
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
seedCallableValue evaluate installBody identity captured _resolving value
  | Just body <- interpretedFunctionBody value = Right (makeFunctionValue body)
  | Just block <- interpretedExpressionBlock value = do
      resolved <- resolveExpressionBlock (childEvaluationIdentity 7 identity) captured block
      let bodyResultScope = resolvedBlockResultScope resolved
          bindings = resolvedBlockDeclarations resolved
          result = resolvedBlockYielded resolved
          installDecls base decls = case installBody of
            Just install -> install base decls
            Nothing -> Right (installUncheckedDeclarationScope
              (childEvaluationIdentity 0 (scopeEvaluationIdentity base)) base decls)
          prepare arg = Right (PreparedFunctionArgument arg arg [] Nothing)
          invoke invocationIdentity callerActivation preparedCall = do
            let callBodyCaptured = bodyResultScope
                  { scopeActivation = callerActivation
                  , scopeHandoff = Nothing
                  }
                bodyIdentity = childEvaluationIdentity 0 invocationIdentity
                bodySeed = enterScopeWithReceiver
                  bodyIdentity callerActivation
                  genericFunctionReturnHandoff callBodyCaptured
                bodyBase = extendConstantContextualScope ContextualIt
                  (functionPreparedArgument preparedCall) bodySeed
            bodyScope <- installDecls bodyBase bindings
            val <- evaluate (childEvaluationIdentity 1 bodyIdentity) bodyScope [] result
            pure (EvaluatedFunctionInvocation (handoffScopeValue bodyScope val) Nothing)
      Right (makeFunctionValue (EvaluatedFunction
        anyTypeValue anyTypeValue Nothing Nothing []
        (makeFunctionSource (makeClosedExpression [] (FunctionTypeExpression AnyType AnyType)))
        (Just prepare) (Just invoke) False Nothing Nothing))
  | otherwise = Right value

applyFunction
  :: EvaluationIdentity
  -> ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError
      (InterpretedValue, Maybe InterpretedValue)
applyFunction _identity _activation callable input
  | Just sig <- interpretedFunction callable
  , isNothing (functionInvoke sig)
  , isNothing (functionSource sig)
  , Just attach <- functionAttachBlock sig
  , Just block <- interpretedExpressionBlock input = do
      attached <- attach block
      pure (attached, Just callable)
  | Just sig <- interpretedFunction callable
  , isNothing (functionInvoke sig)
  , isNothing (functionSource sig)
  , Just body <- interpretedFunctionBody input =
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
            , functionSource =
                applyFunctionSource (functionSignatureSource sig) <$> functionSource body
            , functionSourceInputs = functionSourceInputs body
            , functionSignatureSource = functionSignatureSource sig
            , functionPrepare = composedPrepare
            , functionInvoke = functionInvoke body
            , functionValidatesResult = True
            , functionDependentSum = maybe (functionDependentSum sig) Just (functionDependentSum body)
            , functionAttachBlock = Nothing
            }
          withInverse = maybe combined (`withFunctionInverse` combined)
            (interpretedFunctionInverse input)
      in Right (withInverse, Just callable)
applyFunction identity activation callable input =
  case selectFunctionCandidate preparations of
    Right (function, preparedCall)
      | Just invoke <- functionInvoke function -> do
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
          Right erased -> attempt erased
          Left _ -> Left original
      where
        attempt argument = case functionPrepare function of
          Just operation -> operation argument
          Nothing -> PreparedFunctionArgument argument argument [] Nothing
            <$ validateFunctionInput argument (functionDomain function)
