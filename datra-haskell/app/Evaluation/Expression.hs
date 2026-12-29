{-# LANGUAGE PatternSynonyms #-}

-- | Recursive interpretation of the parsed Datra AST.
--
-- This module owns the mutually recursive expression-evaluation knot wired into
-- opaque 'EvalM' via 'evalCapabilities'. Checked semantic operations and their
-- strongly typed failures remain in 'DatraTypes'; structural scope and closure
-- operations live in sibling Evaluation modules.
module Evaluation.Expression
  ( runEval
  , evaluateExpressionInScope
  , executeExpressionInScope
  , executeExpressionInScopeAt
  , evaluateWithExpression
  , dependentDeclarationFamilyValueForBindings
  , evaluateSingletonDeclarationValue
  , evaluateDeclarationScope
  , executeExpressionBlock
  , executeExpressionBlockAt
  ) where

import Control.Monad (foldM)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraTypes.Evaluation
import DatraTypes.Scope
import Evaluation.Declaration hiding (evaluateSingletonDeclarationValue)
import Evaluation.Declaration qualified as Declaration
import Evaluation.Declaration.Admission (declarationNameEvidenceFor, proveDeclarationNames)
import Evaluation.Declaration.Projection (captureDeclarationFamily)
import Evaluation.Expression.Block (BlockFrameMode (AdmittedBlockFrame), executeExpressionBlockM)
import Evaluation.Expression.Lookup (evaluateLookup)
import Evaluation.Expression.Map
import Evaluation.Expression.Protected
import Evaluation.Expression.Recursion
import Evaluation.Expression.StringTemplate
import Evaluation.Expression.With qualified as With
import Evaluation.Function
  ( createFunctionWithEvaluatedTypes
  , evaluateFunctionType
  , prepareFunctionSignature
  , seedCallableValue
  )
import Evaluation.Identifier (interpretIdentifierExpression)
import Evaluation.Identifier qualified as Identifier
import Evaluation.Scope
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.Frame (admitDeclarationFrame)
import Evaluation.Scope.Lookup
  ( resolveIdentifierAccess
  , selectLexicalDeclaration
  , selectUnprotectedDeclaration
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , attachedFunctionSignature
  , dependentDeclarationIsLet
  , functionTypeSignature
  , optionalIdentifierExpression
  , stringTemplateBodyFromSegments
  )
import DatraLanguage.DependentDeclaration (literalTemplateBranches)
import DatraLanguage.ContextualDeclaration
import DatraTypes
import Evaluation.Scope.GenericProtection
import Evaluation.Scope.Protection
import DatraOrdinal (isZeroOrdinal)

-- | Single private capability knot wiring expression evaluation, declaration
-- frame admission, and contextual @this@ installation into 'EvalM'.
evalCapabilities :: EvalCapabilities
evalCapabilities = makeEvalCapabilities
  evalExpressionM
  admitDeclarationScopeWithinM
  withBlockThisM

-- | Run an 'EvalM' computation at a concrete identity and scope with a fresh
-- 'ResolutionStack' and no active declaration owner.
runEval
  :: EvaluationIdentity
  -> Scope
  -> EvalM a
  -> Either InterpretingError a
runEval = runEvalM evalCapabilities

evaluateExpressionInScope
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateExpressionInScope scope expr =
  runEval rootEvaluationIdentity scope (evalExpression expr)

executeExpressionInScope
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
executeExpressionInScope = executeExpressionInScopeAt rootEvaluationIdentity

executeExpressionInScopeAt
  :: EvaluationIdentity
  -> Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
executeExpressionInScopeAt identity scope expressionValue =
  runEval identity scope $ do
    value <- evalExpression expressionValue
    block <- liftEitherEval $ maybe
      (Left (ExpectedExpressionBlock (interpretedValueKind value)))
      Right
      (interpretedExpressionBlock value)
    executeExpressionBlockM block

-- | Project ordinary declaration bindings through the same complete-family
-- machinery used by contextual @this@. Keeps the bindings spine lazy and
-- defers pairwise overlap checking to member demand.
dependentDeclarationFamilyValueForBindings
  :: EvaluationIdentity
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
dependentDeclarationFamilyValueForBindings identity bindings =
  runEval identity (isolatedScopeAt identity) $ do
    buildFamily <- captureDeclarationFamily
    pure (dependentDeclarationFamilyValue (buildFamily (uncheckedDeclarationGroup identity bindings)))

evalInContextualContinuationScopeM
  :: EvaluationIdentity
  -> ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Expression
  -> EvalM InterpretedValue
evalInContextualContinuationScopeM identity role contextualValue expressionValue = do
  parent <- askScope
  let child = extendContextualScope role contextualValue
        (enterScope identity genericContinuationHandoff parent)
      bodyId :& _ = forkIdentities identity
  result <- inEvalContext bodyId child (evalExpression expressionValue)
  pure (handoffScopeValue child result)

executeExpressionBlock
  :: Scope
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlock = executeExpressionBlockAt rootEvaluationIdentity

executeExpressionBlockAt
  :: EvaluationIdentity
  -> Scope
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlockAt identity scope block =
  runEval identity scope (executeExpressionBlockM block)

evaluateWithExpression
  :: Scope
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpression scope withExpr =
  runEval rootEvaluationIdentity scope (With.evaluateWithExpressionM withExpr)

evalExpressionM :: Expression -> EvalM InterpretedValue
evalExpressionM expressionValue = do
  owner <- askOwner
  identity <- askIdentity
  scope <- askScope
  let firstId :& secondId :& thirdId :& _ = forkIdentities identity
      protection = scopeActivation scope
      interpretFirst = withEvalIdentity firstId . evalExpression
      interpretSecond = withEvalIdentity secondId . evalExpression
      interpretOwnedFirst = withEvalIdentity firstId . evalPreservingOwner
      interpretOwnedSecond = withEvalIdentity secondId . evalPreservingOwner
      interpret = interpretFirst
      declarationSelf = do
        declaration <- owner
        if scopedDeclarationHasNoCaptures declaration
          then Just (scopedDeclarationOccurrence declaration)
          else Nothing
      captureSelectMember = do
        selectM <- captureEval (\(decl, adm, name) -> selectDependentDeclarationMember decl adm name)
        pure (\d a n -> selectM (d, a, n))
      constructFunction fnIdentity sigPair prepared block = do
        selectMember <- captureSelectMember
        withEvalIdentity fnIdentity $
          createFunctionWithEvaluatedTypes
            (selectLexicalDeclaration selectMember)
            declarationSelf
            sigPair
            prepared
            block
      seedValue seedIdentity val =
        withFreshResolution (withEvalIdentity seedIdentity (seedCallableValue AdmittedBlockFrame val))
      interpretSignatureWith sigId seedAction signature = case (attachedFunctionSignature expressionValue, owner) of
        (Just _, Just declaration) ->
          withDeclarationSeedM (scopedDeclarationOccurrence declaration) seedAction
            (withEvalIdentity sigId (evalExpression signature))
        _ -> withEvalIdentity sigId (evalExpression signature)
      interpretDependentArgumentName bindingKind nameExpr typeAnnotation =
        withEvalIdentity secondId $
          Identifier.interpretDependentArgumentName
            bindingKind
            (evalInContextualContinuationScopeM secondId ContextualIt)
            nameExpr
            typeAnnotation
      assignToDependentArgument name source target
        | Nothing <- identifierUnderlyingValue source =
            case evaluatedIdentifierNameAndUnderlying target of
              Just (targetNames, targetAnnotation) ->
                runProtected2M source targetAnnotation $ \actualSource actualAnnotation ->
                  liftEitherEval $ case assignIdentifierValues targetNames actualAnnotation actualSource of
                    Right assigned -> Right assigned
                    Left _ ->
                      specifyProtectedValues scope
                        (identifierTypeValue targetNames actualSource) target
              Nothing
                | isJust (identifierUnderlyingValue target) -> do
                    namedSource <- runProtected1M source
                      (interpretDependentArgumentName Identifier.ValueBinding name)
                    liftEitherEval (specifyProtectedValues scope namedSource target)
                | otherwise -> liftEitherEval (specifyProtectedValues scope source target)
        | otherwise = liftEitherEval (specifyProtectedValues scope source target)
      unary operation operand = do
        value <- interpret operand
        liftEitherEval (runProtected1 protection value operation)
      binary = binaryWith interpretFirst interpretSecond
      binaryWith evaluateLeft evaluateRight operation left right = do
        leftValue <- evaluateLeft left
        rightValue <- evaluateRight right
        liftEitherEval (runProtected2 protection leftValue rightValue operation)
      checkedConcatenation rejection comparison left right = do
        leftValue <- interpretFirst left
        rightValue <- interpretSecond right
        liftEitherEval $ runProtected2 protection leftValue rightValue $ \actualLeft actualRight -> do
          result <- concatenateValues actualLeft actualRight
          equivalent <-
            equalValues result (comparison actualLeft actualRight)
              >>= booleanCondition
          if equivalent then Left rejection else Right result
      checkedUnary operation operand = do
        value <- interpret operand
        liftEitherEval (checkedProtectedUnary protection operation value)
      checkedBinary operation left right = do
        leftValue <- interpretFirst left
        rightValue <- interpretSecond right
        liftEitherEval (checkedProtectedBinary protection operation leftValue rightValue)
      enterOpenedScope openedIdentity actual selectedBody = do
        let activated = enterScope openedIdentity genericContinuationHandoff scope
            child = openIsolatedProvider actual activated
            bodyId :& _ = forkIdentities openedIdentity
        value <- inEvalContext bodyId child (evalExpression selectedBody)
        pure (handoffScopeValue child value)
      interpretProtectedValues expressions operation = do
        values <- traverse
          (\(childId, expr) -> withEvalIdentity childId (evalExpression expr))
          (indexedEvaluationIdentities identity expressions)
        liftEitherEval (runProtectedOperation protection values operation)
      interpretProtectedAtlasMap buildMap expressions = do
        values <- traverse
          (\(childId, expr) -> withEvalIdentity childId (evalExpression expr))
          (indexedEvaluationIdentities identity expressions)
        liftEitherEval $ runProtectedOperation protection values $ \actuals ->
          Right (buildAtlasMapFromValues buildMap expressions actuals)
      binaryComparison predicate = checkedBinary $ \actualLeft actualRight ->
        booleanValue . predicate <$> compareIntegerLimitValues actualLeft actualRight
      liftMaybeResult result = case justUnderlying result of
        Just _ -> pure result
        Nothing ->
          if isNothingValue result
            then Right nothingValue
            else optionalValue result >>= contextuallySpecify result
      unconsList value = do
        let orderType = interpretedMapFinalOrderType (interpretedMap value)
        if isZeroOrdinal orderType
          then Right nothingValue
          else do
            headValue <- accessValues value (naturalValue 0)
            tailRange <- naturalRangeUpwardsValue 1
            tailValue <- accessValues value tailRange
            let pair = makeFlatAtlasMap
                  (map (coalizeMapMemberAt flatAtlasPages) [headValue, tailValue])
            optionalValue pair >>= contextuallySpecify pair
  case expressionValue of
    EllipsisLiteral -> pure (formulationValue naturalFormulationLevel)
    Skip -> pure skipValue
    StringTemplate parts ->
      withEvalIdentity firstId (evaluateStringTemplate parts)
    LiteralTemplate part -> case literalTemplateBranches part of
      [] -> pure neverValue
      branches -> do
        evaluated <- withEvalIdentity firstId $
          traverse (evaluateStringTemplate . stringTemplateBodyFromSegments . NonEmpty.toList) branches
        liftEitherEval $ case evaluated of
          [] -> Right neverValue
          firstVal : restVals -> foldM eitherValue firstVal restVals
    IdentifierExpression body ->
      withEvalIdentity firstId (interpretIdentifierExpression body)
    AtlasMap expressions ->
      interpretProtectedAtlasMap makeAtlasMap expressions
    ArgumentativeMap expressions ->
      interpretProtectedValues expressions makeArgumentativeMapPreservingSingleton
    SurfaceExpression _ -> throwEval OperationHasNoEffect
    MapExpansion left right ->
      interpretProtectedValues [left, right] (Right . buildAtlasExpansionFromValues)
    SuperEllipsisRange lower upper ->
      checkedBinary boundedRangeValue lower upper
    SuperEllipsisRangePlus lower ->
      checkedUnary openPlusRangeValue lower
    SuperEllipsisRangeMinus upper ->
      checkedUnary openMinusRangeValue upper
    EitherType left right -> binaryWith interpretOwnedFirst interpretOwnedSecond eitherValue left right
    OptionalType operand -> interpretOwnedFirst operand >>= liftEitherEval . optionalValue
    MaybeThen optional branch -> do
      optionalResult <- interpret optional >>= liftEitherEval . unconsList
      runProtected1M optionalResult $ \actualOptional ->
        case justUnderlying actualOptional of
          Just _ -> do
            result <- evalInContextualContinuationScopeM secondId ContextualIt (Right actualOptional) branch
            liftEitherEval (liftMaybeResult result)
          Nothing ->
            if isNothingValue actualOptional
              then pure nothingValue
              else throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Addition left right ->
      checkedBinary (addValues (canonicalValueTextInScope scope)) left right
    Subtraction left right ->
      checkedBinary (subtractValues (canonicalValueTextInScope scope)) left right
    Plus operand -> checkedUnary plusValue operand
    Minus operand -> checkedUnary minusValue operand
    Multiplication left right ->
      checkedBinary (multiplyValues (canonicalValueTextInScope scope)) left right
    Exponentiation base exponentValue ->
      checkedBinary exponentiateValues base exponentValue
    Equality left right -> checkedBinary equalValues left right
    Inequality left right ->
      checkedBinary
        (\actualLeft actualRight ->
          equalValues actualLeft actualRight >>= booleanNotValue)
        left right
    LessThan left right ->
      binaryComparison (== LT) left right
    LessThanOrEqual left right ->
      binaryComparison (/= GT) left right
    GreaterThan left right ->
      binaryComparison (== GT) left right
    GreaterThanOrEqual left right ->
      binaryComparison (/= LT) left right
    Coalization operand -> unary (Right . coalizeValue) operand
    Fun operand -> do
      selectMember <- captureSelectMember
      case recursiveCollection (selectUnprotectedDeclaration selectMember) scope operand of
        Just collection -> do
          let element = recursiveCollectionElement collection
          elementType <- interpret element
          liftEitherEval $ runProtected1 protection elementType $ \actualElement ->
            pure $ case collection of
              RecursiveList _ -> listTypeValue actualElement
              RecursiveStream _ -> streamTypeValue actualElement
        Nothing ->
          tieEvalKnot $ \recursive ->
            evalInContextualContinuationScopeM firstId ContextualThis recursive operand
    GenericIntroductionExpression introduction ->
      throwEval (GenericIntroductionOutsideFunctionType
        (case genericArgumentPolarity introduction of
          GenericProduct ->
            AST.operatorPreferredSymbol AST.GenericProductOperator
          GenericSum ->
            AST.operatorPreferredSymbol AST.ExponentiationOperator))
    FunctionTypeExpression domain codomain -> do
      prepared <- withEvalIdentity firstId (prepareFunctionSignature domain codomain)
      attach <- captureEval (constructFunction secondId (domain, codomain) prepared)
      liftEitherEval (evaluateFunctionType protection expressionValue prepared (Just attach))
    FunctionApplication function argument
      | Just (domain, codomain) <- functionTypeSignature function -> do
          let seedAction = interpretSecond argument >>= seedValue thirdId
              withOptionalSeed = case owner of
                Just declaration -> withDeclarationSeedM (scopedDeclarationOccurrence declaration) seedAction
                Nothing -> id
          prepared <- withOptionalSeed (withEvalIdentity firstId (prepareFunctionSignature domain codomain))
          argumentValue <- interpretSecond argument
          case interpretedExpressionBlock argumentValue of
            Just block ->
              constructFunction thirdId (domain, codomain) prepared block
            Nothing -> do
              callable <- liftEitherEval (evaluateFunctionType protection function prepared Nothing)
              liftEitherEval (applyDeclarationValue thirdId scope callable argumentValue)
    FunctionApplication function argument -> do
      supplied <- deferEval (interpretSecond argument)
      callable <- interpretFirst function
      case dependentDeclarationBranchApplication callable of
        Just (InvokeNativeDeclarationBranch _ _) ->
          throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        _ -> do
          argumentValue <- liftEitherEval $ maybe supplied Right
            (captureDeclarationArgument callable argument)
          liftEitherEval (applyDeclarationValue thirdId scope callable argumentValue)
    DeclarationBranchApplication reference [] ->
      withReferencedDeclarationBranch firstId reference $ \selected ->
        evaluateSelectedDeclarationBranch reference selected []
    DeclarationBranchApplication reference captures ->
      withReferencedDeclarationBranch firstId reference $ \selected ->
        withEvalIdentity secondId $
          invokeSelectedDeclarationApplication reference selected [] (map SourceCapture captures)
    DeclarationExpression _ -> throwEval OperationHasNoEffect
    IdentifierReference (SimpleIdentifierString name) -> do
      selectMember <- captureSelectMember
      liftEitherEval (resolveIdentifierAccess selectMember scope name)
    Lookup operand -> do
      selectMember <- captureSelectMember
      query <- interpret operand
      liftEitherEval (evaluateLookup selectMember scope query)
    MapConcatenation left right
      | AtlasMap [] <- right ->
          case left of
            -- The postfix comma in @A, B,@ delegates its diagnostic decision
            -- to the enclosed binary concatenation.
            MapConcatenation _ _ -> binary concatenateValues left right
            _ -> checkedConcatenation
              RedundantConcatenation
              (\actualLeft _ -> actualLeft)
              left
              right
      | otherwise -> checkedConcatenation
          RedundantConcatenation
          (\actualLeft actualRight ->
            buildAtlasMapFromValues
              makeAtlasMap
              [left, right]
              [actualLeft, actualRight])
          left
          right
    Overload defaults supplied ->
      binary overloadValues defaults supplied
    SafeOverload defaults supplied ->
      binary safeOverloadValues defaults supplied
    ScopedExpression operand body -> do
      source <- interpret operand
      runProtected1M source (\actual -> enterOpenedScope secondId actual body)
    MapAccess mapOperand insertionOperand -> do
      selectMember <- captureSelectMember
      case lazyRecursivePrefix (selectUnprotectedDeclaration selectMember) scope mapOperand of
        Just (captured, prefix) -> do
          insertion <- interpretSecond insertionOperand
          interpCaptured <- inEvalContext firstId captured captureInterpreter
          liftEitherEval (accessRepeatedPrefix interpCaptured prefix insertion)
        Nothing -> binary accessValues mapOperand insertionOperand
    optionalName
      | Just (present, missing) <-
          optionalIdentifierExpression optionalName -> do
            presentValue <- interpretFirst present
            missingValue <- interpretSecond missing
            liftEitherEval $ runProtected2 protection presentValue missingValue $ \actualPresent actualMissing -> do
              case identifierNameLang actualPresent of
                Just names -> requireNonPrivateOptionalName names
                Nothing -> Right ()
              eitherValue actualPresent actualMissing
    MapSpecification sourceOperand (DependentArgument name Nothing) -> do
      source <- interpret sourceOperand
      runProtected1M source (interpretDependentArgumentName Identifier.ValueBinding name)
    MapSpecification sourceOperand targetOperand@(DependentArgument name (Just _)) -> do
      source <- interpretFirst sourceOperand
      target <- interpretSignatureWith secondId (seedValue thirdId source) targetOperand
      assignToDependentArgument name source target
    MapSpecification sourceOperand targetOperand -> do
      source <- interpretFirst sourceOperand
      target <- interpretSignatureWith secondId (seedValue thirdId source) targetOperand
      liftEitherEval (specifyProtectedValues scope source target)
    DependentArgument _ Nothing -> throwEval OperationHasNoEffect
    DependentArgument nameExpression (Just typeAnnotationExpression) -> do
      typeAnnotation <- interpret typeAnnotationExpression
      interpretDependentArgumentName Identifier.TypedBinding nameExpression typeAnnotation

evaluateDeclarationScope
  :: EvaluationIdentity
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScope identity enclosing entries =
  runEval identity enclosing $
    snd <$> admitDeclarationScopeWithinM
      (enterScope identity genericContinuationHandoff enclosing)
      entries

captureBlockThis :: EvalM (DeclarationGroup -> Scope -> Scope)
captureBlockThis = do
  buildFamily <- captureDeclarationFamily
  pure (\declarations -> extendContextualScope ContextualThis
    (Right (dependentDeclarationFamilyValue (buildFamily declarations))))

withBlockThisM :: DeclarationGroup -> Scope -> EvalM Scope
withBlockThisM declarations targetScope = do
  installThis <- captureBlockThis
  pure (installThis declarations targetScope)

admitDeclarationScopeWithinM
  :: Scope
  -> [DependentDeclaration Expression Expression]
  -> EvalM (DeclarationGroup, Scope)
admitDeclarationScopeWithinM enclosing entries = do
  evalSchema <- captureEval (\(scoped, slot, expr) -> evaluateDeclarationSchemaFor scoped slot expr)
  attachCanonical <- captureEval (\(scoped, evidence) -> attachDeclarationCanonicalEvidence scoped evidence)
  withThis <- captureBlockThis
  let evalSchemaFor scoped slot expr = evalSchema (scoped, slot, expr)
      attach scoped evidence = either (Just . Left) id (attachCanonical (scoped, evidence))
  liftEitherEval $ admitDeclarationFrame withThis
    (proveDeclarationNames evalSchemaFor)
    (declarationNameEvidenceFor evalSchemaFor)
    attach
    enclosing
    [ (dependentDeclarationIsLet entry, sourceDependentDeclarationBinding entry)
    | entry <- entries
    ]

-- | Resolve the structural reference and prepare only its selected branch.
-- The declaration implementation is forced by the callable's consumer.
withReferencedDeclarationBranch
  :: EvaluationIdentity
  -> DeclarationBranchReference Expression
  -> (ScopedDependentDeclarationBranch -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
withReferencedDeclarationBranch branchId reference consume = do
  scope <- askScope
  let demand = maybe (throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)) consume
  case declarationReferenceProvider reference of
    Just (CallerProvider provider) -> do
      value <- withEvalIdentity branchId (evalExpression provider)
      runProtected1M value (\actual ->
        demand (scopedDeclarationGroupForValue actual >>= resolveDeclarationBranchInGroup reference))
    _ -> demand (resolveStaticDeclarationBranch reference scope)

-- | Demand a retained singleton literal declaration directly through the recursive evaluator.
evaluateSingletonDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Either InterpretingError (Maybe InterpretedValue)
evaluateSingletonDeclarationValue scoped admitted =
  runEval rootEvaluationIdentity (scopedDependentDeclarationScope scoped)
    (Declaration.evaluateSingletonDeclarationValue scoped admitted)
