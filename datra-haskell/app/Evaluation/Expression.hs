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
  , evaluateExpressionWithBindingsInScope
  , executeExpressionInScope
  , executeExpressionInScopeAt
  , evaluateWithExpression
  , dependentDeclarationFamilyValueForBindings
  , evaluateSingletonDeclarationValue
  , evaluateDeclarationScope
  , executeExpressionBlock
  , executeExpressionBlockAt
  , evaluateFixedPointCall
  , evaluateFixedPointTypeCall
  , unseededDeclarationEvidencePolicy
  ) where

import Control.Monad (foldM)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DeclarationBranchProvider (..)
  , DeclarationBranchReference (..)
  , DependentDeclaration
  , Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  , attachedFunctionSignature
  , branchCaptureExpressions
  , functionTypeSignature
  , stringTemplateBodyFromSegments
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.ContextualDeclaration
import DatraLanguage.DependentDeclaration
  ( BlockAdmission (AdmittedBlockEntry)
  , admitBlockDeclaration
  , literalTemplateBranches
  )
import DatraTypes
import DatraTypes.Evaluation
import DatraTypes.Scope
import Evaluation.Declaration
  ( applyDeclarationValue
  , attachDeclarationMemo
  , captureDeclarationArgument
  , evaluateDeclarationDefinitionActive
  , evaluateDeclarationSchemaFor
  )
import Evaluation.Declaration.Admission (declarationNameEvidenceFor, proveDeclarationNames)
import Evaluation.Declaration.Canonical
  ( attachDeclarationCanonicalEvidence
  , buildDeclarationCanonicalEvidence
  )
import Evaluation.Declaration.Invoke
  ( captureSelectMember
  , evaluateSelectedDeclarationBranch
  , invokeSelectedDeclarationApplication
  )
import Evaluation.Declaration.Invoke qualified as DeclarationInvoke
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
  , createPrimitiveFunctionWithEvaluatedTypes
  , evaluateFunctionType
  , prepareFunctionSignature
  , seedCallableValue
  )
import Evaluation.Identifier (interpretIdentifierExpression)
import Evaluation.Identifier qualified as Identifier
import Evaluation.Scope
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.Frame (admitDeclarationFrame)
import Evaluation.Scope.OpenFrame (contextualOpenFrame, decideOpenFrameDependency)
import Evaluation.Scope.Internal
  ( DeclarationEvidencePolicy
  , DependentDeclarationBinding (EvaluatedDeclarationBinding, SourceDeclarationBinding)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , applyDeclarationEvidencePolicy
  , makeDeclarationEvidencePolicy
  )
import StringInterpolation (CaptureSlot)
import Evaluation.Scope.Lookup
  ( resolveIdentifierAccess
  , selectUnprotectedDeclaration
  )
import Evaluation.Scope.Presentation (presentValueInScope)
import Evaluation.Scope.Refinement (refineValueInScope)

-- | Single private capability knot wiring expression evaluation, declaration
-- frame admission, and contextual @this@ installation into 'EvalM'.
evalCapabilities :: EvalCapabilities
evalCapabilities = makeEvalCapabilities
  evalExpressionM
  admitDeclarationScopeWithinM
  withBlockThisM

buildDeclarationEvidenceWith
  :: (ScopedDependentDeclaration -> CaptureSlot -> Interpreter)
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence -> Maybe (Either InterpretingError DeclarationCanonicalEvidence))
  -> (ScopedDependentDeclaration -> Maybe (Either InterpretingError InterpretedValue))
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
buildDeclarationEvidenceWith evalSchemaFor attachCanonical attachMemo scoped = finalized
  where
    raw = declarationNameEvidenceFor evalSchemaFor scoped
    finalized = withDeclarationDerivedEvidence
      (attachCanonical scoped finalized)
      (attachMemo scoped)
      raw

-- | Opaque lazy evidence policy installed on root scopes ('DatraHost' and
-- standalone families) and inherited automatically by all child scopes.
unseededDeclarationEvidencePolicy :: DeclarationEvidencePolicy
unseededDeclarationEvidencePolicy = makeDeclarationEvidencePolicy unseededEvidence
  where
    unseededEvidence scoped = case scopedDeclarationBinding scoped of
      SourceDeclarationBinding {} -> Just (buildUnseeded scoped)
      EvaluatedDeclarationBinding {} -> Just (buildUnseeded scoped)
      _ -> Nothing
    buildUnseeded scoped =
      let occId = occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped)
          evalSchemaFor decl slot expr =
            runEval (occurrenceEvaluationIdentity (scopedDeclarationOccurrence decl))
              (scopedDependentDeclarationFamilyScope decl)
              (evaluateDeclarationSchemaFor decl slot expr)
          attachCanonical decl evidence
            | declarationIsCanonicalValue decl =
                Just (runEval occId (scopedDependentDeclarationScope decl)
                  (buildDeclarationCanonicalEvidence decl evidence))
            | otherwise = Nothing
          attachMemo decl = case scopedDependentDeclarationSource decl of
            Just (_, impl) ->
              Just (runEval occId (scopedDependentDeclarationScope decl)
                (evaluateDeclarationDefinitionActive decl (scopedDependentDeclarationScope decl) impl))
            Nothing -> Nothing
      in buildDeclarationEvidenceWith evalSchemaFor attachCanonical attachMemo scoped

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

evaluateExpressionWithBindingsInScope
  :: Scope
  -> Expression
  -> Either InterpretingError (InterpretedValue, [(BinderName, InterpretedValue)])
evaluateExpressionWithBindingsInScope scope expr =
  runEval rootEvaluationIdentity scope (collectInlineBindingsM (evalExpression expr))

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
  let baseScope = withDeclarationEvidencePolicy unseededDeclarationEvidencePolicy
        (isolatedScopeAt identity)
  in runEval identity baseScope $ do
    buildFamily <- captureDeclarationFamily
    let group = uncheckedDeclarationGroupIn baseScope bindings
    pure (dependentDeclarationFamilyValue group (buildFamily group))

evalInContextualContinuationScopeM
  :: ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Expression
  -> EvalM InterpretedValue
evalInContextualContinuationScopeM role contextualValue expressionValue = do
  parent <- askScope
  child <- extendContextualScope role contextualValue <$> enterScopeM parent
  result <- withEvalScope child (evalExpression expressionValue)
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

-- | Shared evaluation of recursive list/stream functors without forcing tails.
evaluateRecursiveCollectionM :: RecursiveCollection -> EvalM InterpretedValue
evaluateRecursiveCollectionM collection = do
  scope <- askScope
  elementType <- evalExpression (recursiveCollectionElement collection)
  liftEitherEval $ withProtected1 (scopeActivation scope) elementType $ \actualElement ->
    pure $ case collection of
      RecursiveList _ -> listTypeValue actualElement
      RecursiveStream _ -> streamTypeValue actualElement

-- | Shared fixed-point evaluator backing both core 'Fun' and @Datra.fun_body@:
-- recognizes recursive list/stream functors without forcing their tails and
-- ties all other fixed points lazily over local 'ContextualThis'.
evaluateFixedPointM :: Expression -> EvalM InterpretedValue
evaluateFixedPointM operand =
  case recursiveCollection operand of
    Just collection -> evaluateRecursiveCollectionM collection
    Nothing ->
      tieEvalKnot $ \recursive ->
        evalInContextualContinuationScopeM ContextualThis recursive operand

-- | Non-forcing result-type computation backing @Datra.fun_type@: preserves
-- recursive collection types, attached function signatures (when independent
-- of @this@), and explicit specification targets (when independent of @this@),
-- falling back to @Any@ without double-evaluating bodies or diverging on
-- infinite knots.
evaluateFixedPointTypeM :: Expression -> EvalM InterpretedValue
evaluateFixedPointTypeM operand
  | Just collection <- recursiveCollection operand =
      evaluateRecursiveCollectionM collection
  | Just (domain, codomain) <- attachedFunctionSignature operand
  , independentOfThis domain
  , independentOfThis codomain =
      evalExpression (FunctionTypeExpression domain codomain)
  | MapSpecification _ target <- operand
  , independentOfThis target =
      evalExpression target
  | otherwise = pure anyTypeValue
  where
    independentOfThis =
      decisionRefuted . decideOpenFrameDependency (contextualOpenFrame ContextualThis)

-- | Entry point for @Datra.fun_body@, unpacking a captured @Datra.Expr@ and
-- evaluating its fixed point in its captured lexical origin scope.
evaluateFixedPointCall :: InterpretedValue -> EvalM InterpretedValue
evaluateFixedPointCall arg = case interpretedSyntaxExpression arg of
  Just captured ->
    withEvalScope (capturedSyntaxOrigin captured)
      (evaluateFixedPointM (capturedSyntaxExpression captured))
  Nothing -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Entry point for @Datra.fun_type@: computes the non-forcing result type for
-- a captured @Datra.Expr@ and returns @Any@ for abstract/open @Datra.Expr@.
evaluateFixedPointTypeCall :: InterpretedValue -> EvalM InterpretedValue
evaluateFixedPointTypeCall arg
  | Just captured <- interpretedSyntaxExpression arg =
      withEvalScope (capturedSyntaxOrigin captured)
        (evaluateFixedPointTypeM (capturedSyntaxExpression captured))
  | decisionProved (decideValueSubfederation arg (syntaxCategoryTypeValue ExpressionAST)) =
      pure anyTypeValue
  | otherwise = throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)

evalExpressionM :: Expression -> EvalM InterpretedValue
evalExpressionM expressionValue = do
  owner <- askOwner
  scope <- askScope
  let protection = scopeActivation scope
      declarationSelf = do
        declaration <- owner
        if scopedDeclarationHasNoCaptures declaration
          then Just (scopedDeclarationOccurrence declaration)
          else Nothing
      constructFunction sigPair prepared block = do
        select <- captureSelectMember
        createFunctionWithEvaluatedTypes select declarationSelf sigPair prepared block
      seedValue val = withFreshResolution (seedCallableValue AdmittedBlockFrame val)
      interpretSignatureWith seedAction signature = case (attachedFunctionSignature expressionValue, owner) of
        (Just _, Just declaration) ->
          withDeclarationSeedM (scopedDeclarationOccurrence declaration) seedAction
            (evalExpression signature)
        _ -> evalExpression signature
      binary = binaryWith evalExpression evalExpression
      binaryWith evaluateLeft evaluateRight operation left right = do
        leftValue <- evaluateLeft left
        rightValue <- evaluateRight right
        liftEitherEval (withProtected2 protection leftValue rightValue operation)
      checkedUnary operation operand = do
        value <- evalExpression operand
        liftEitherEval (checkedProtectedUnary protection operation value)
      checkedBinary operation left right = do
        leftValue <- evalExpression left
        rightValue <- evalExpression right
        liftEitherEval (checkedProtectedBinary protection operation leftValue rightValue)
      enterOpenedScope actual selectedBody = do
        child <- openIsolatedProvider actual <$> enterScopeM scope
        value <- withEvalScope child (evalExpression selectedBody)
        pure (handoffScopeValue child value)
      interpretProtectedValues expressions operation = do
        values <- traverse evalExpression expressions
        liftEitherEval (withProtected protection values operation)
      interpretProtectedAtlasMap buildMap expressions =
        interpretProtectedValues expressions (Right . buildAtlasMapFromValues buildMap expressions)
      checkedNumerical operation =
        checkedBinary (\actualLeft actualRight ->
          liftNumericalFailure (presentValueInScope scope) (operation actualLeft actualRight)
            >>= refineValueInScope scope)
  case expressionValue of
    EllipsisLiteral -> pure (formulationValue naturalFormulationLevel)
    Skip -> pure skipValue
    StringTemplate parts -> evaluateStringTemplate parts
    LiteralTemplate part -> case literalTemplateBranches part of
      [] -> pure neverValue
      branches -> do
        evaluated <- traverse
          (evaluateStringTemplate . stringTemplateBodyFromSegments . NonEmpty.toList)
          branches
        liftEitherEval $ case evaluated of
          [] -> Right neverValue
          firstVal : restVals -> foldM eitherValue firstVal restVals
    IdentifierExpression body -> interpretIdentifierExpression body
    AtlasMap expressions -> interpretProtectedAtlasMap makeAtlasMap expressions
    ArgumentativeMap expressions ->
      interpretProtectedValues expressions makeArgumentativeMapPreservingSingleton
    CoalizedMap expressions ->
      interpretProtectedValues expressions
        (Right . coalizeValue . buildAtlasMapFromValues makeAtlasMap expressions)
    SurfaceExpression _ -> throwEval OperationHasNoEffect
    MapExpansion left right ->
      interpretProtectedValues [left, right] (Right . buildAtlasExpansionFromValues)
    SuperEllipsisRange lower upper -> checkedBinary boundedRangeValue lower upper
    SuperEllipsisRangePlus lower -> checkedUnary openPlusRangeValue lower
    SuperEllipsisRangeMinus upper -> checkedUnary openMinusRangeValue upper
    EitherType left right -> binaryWith evalPreservingOwner evalPreservingOwner eitherValue left right
    OptionalType operand -> evalPreservingOwner operand >>= liftEitherEval . optionalValue
    MaybeThen optional branch -> do
      optionalResult <- evalExpression optional >>= liftEitherEval . unconsList
      withProtectedScope1 optionalResult $ \actualOptional ->
        case justUnderlying actualOptional of
          Just payload -> do
            result <- evalInContextualContinuationScopeM ContextualIt (Right payload) branch
            pure (liftMaybeResult result)
          Nothing ->
            if isNothingValue actualOptional
              then pure nothingValue
              else throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Addition left right -> checkedNumerical addValues left right
    Subtraction left right -> checkedNumerical subtractValues left right
    Plus operand -> checkedUnary plusValue operand
    Minus operand -> checkedUnary minusValue operand
    Multiplication left right -> checkedNumerical multiplyValues left right
    Exponentiation base exponentValue -> checkedBinary exponentiateValues base exponentValue
    Equality left right -> checkedBinary (\l r -> equalValues l r >>= refineValueInScope scope) left right
    Inequality left right ->
      checkedBinary
        (\actualLeft actualRight ->
          equalValues actualLeft actualRight >>= booleanNotValue >>= refineValueInScope scope)
        left right
    LessThan left right ->
      checkedBinary (\l r -> lessThanValues l r >>= refineValueInScope scope) left right
    LessThanOrEqual left right ->
      checkedBinary (\l r -> lessOrEqualValues l r >>= refineValueInScope scope) left right
    GreaterThan left right ->
      checkedBinary (\l r -> greaterThanValues l r >>= refineValueInScope scope) left right
    GreaterThanOrEqual left right ->
      checkedBinary (\l r -> greaterOrEqualValues l r >>= refineValueInScope scope) left right
    Fun operand -> evaluateFixedPointM operand
    GenericIntroductionExpression introduction -> do
      mWitness <- lookupActiveGenericM introduction
      case mWitness of
        Just witness -> pure witness
        Nothing ->
          throwEval (GenericIntroductionOutsideFunctionType
            (case genericArgumentPolarity introduction of
              GenericProduct -> AST.operatorPreferredSymbol AST.GenericProductOperator
              GenericSum -> AST.operatorPreferredSymbol AST.ExponentiationOperator))
    FunctionTypeExpression domain codomain -> do
      prepared <- withoutActiveGenericsM (prepareFunctionSignature domain codomain)
      attachBlock <- captureEval (constructFunction (domain, codomain) prepared)
      attachPrim <- captureEval (createPrimitiveFunctionWithEvaluatedTypes codomain prepared)
      liftEitherEval (evaluateFunctionType protection expressionValue prepared
        (Just (FunctionSignatureAttachment attachBlock attachPrim)))
    FunctionApplication function argument
      | Just (domain, codomain) <- functionTypeSignature function -> do
          let seedAction = evalExpression argument >>= seedValue
              withOptionalSeed = case owner of
                Just declaration -> withDeclarationSeedM (scopedDeclarationOccurrence declaration) seedAction
                Nothing -> id
          prepared <- withoutActiveGenericsM (withOptionalSeed (prepareFunctionSignature domain codomain))
          argumentValue <- evalExpression argument
          case interpretedExpressionBlock argumentValue of
            Just block -> constructFunction (domain, codomain) prepared block
            Nothing
              | Just _ <- interpretedFunctionBodyValue argumentValue ->
                  createPrimitiveFunctionWithEvaluatedTypes codomain prepared argumentValue
              | otherwise -> do
                  callable <- liftEitherEval (evaluateFunctionType protection function prepared Nothing)
                  applyDeclarationValue scope callable argumentValue
    FunctionApplication function argument -> do
      supplied <- deferEval (evalExpression argument)
      callable <- evalExpression function
      case interpretedNativeDeclarationHook callable of
        Just _ ->
          throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        Nothing -> do
          argumentValue <- liftEitherEval $ maybe supplied Right
            (captureDeclarationArgument callable argument)
          applyDeclarationValue scope callable argumentValue
    DeclarationBranchApplication reference [] ->
      withReferencedDeclarationBranch reference $ \selected ->
        evaluateSelectedDeclarationBranch reference selected []
    DeclarationBranchApplication reference captures ->
      withReferencedDeclarationBranch reference $ \selected ->
        invokeSelectedDeclarationApplication reference selected []
          (map SourceCapture (concatMap branchCaptureExpressions captures))
    DeclarationExpression declaration ->
      Identifier.evaluateStandaloneDeclaration
        (evalInContextualContinuationScopeM ContextualIt)
        declaration
    IdentifierReference (SimpleIdentifierString name) -> do
      selectMember <- captureSelectMember
      liftEitherEval (resolveIdentifierAccess selectMember scope name)
    Lookup operand -> do
      selectMember <- captureSelectMember
      query <- evalExpression operand
      liftEitherEval (evaluateLookup selectMember scope query)
    MapConcatenation left right -> binary (concatenateExpressionValues left right) left right
    Overload defaults supplied -> binary overloadValues defaults supplied
    SafeOverload defaults supplied -> binary safeOverloadValues defaults supplied
    ScopedExpression operand body -> do
      source <- evalExpression operand
      withProtectedScope1 source (`enterOpenedScope` body)
    MapAccess mapOperand insertionOperand -> do
      selectMember <- captureSelectMember
      case lazyRecursivePrefix (selectUnprotectedDeclaration selectMember) scope mapOperand of
        Just (captured, prefix) -> do
          insertion <- evalExpression insertionOperand
          interpCaptured <- withEvalScope captured captureInterpreter
          liftEitherEval (accessRepeatedPrefix interpCaptured prefix insertion)
        Nothing -> binary accessValues mapOperand insertionOperand
    MapSpecification sourceOperand targetOperand -> do
      source <- evalExpression sourceOperand
      target <- interpretSignatureWith (seedValue source) targetOperand
      liftEitherEval (specifyProtectedValues scope source target)

evaluateDeclarationScope
  :: EvaluationIdentity
  -> Scope
  -> [DependentDeclaration Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScope identity enclosing declarations = do
  entries <- traverse admit declarations
  runEval identity enclosing $
    enterScopeM enclosing >>= fmap snd . (`admitDeclarationScopeWithinM` entries)
  where
    admit decl = case admitBlockDeclaration decl of
      AdmittedBlockEntry entry -> Right entry
      _ -> Left OperationHasNoEffect

captureBlockThis :: EvalM (DeclarationGroup -> Scope -> Scope)
captureBlockThis = do
  buildFamily <- captureDeclarationFamily
  pure (\declarations -> extendContextualScope ContextualThis
    (Right (dependentDeclarationFamilyValue declarations (buildFamily declarations))))

withBlockThisM :: DeclarationGroup -> Scope -> EvalM Scope
withBlockThisM declarations targetScope = do
  installThis <- captureBlockThis
  pure (installThis declarations targetScope)

admitDeclarationScopeWithinM
  :: Scope
  -> [BlockEntry Expression]
  -> EvalM (DeclarationGroup, Scope)
admitDeclarationScopeWithinM enclosing entries = do
  unseeded <- isUnseededEval
  evalSchema <- captureEval (\(scoped, slot, expr) -> evaluateDeclarationSchemaFor scoped slot expr)
  attachCanonical <- captureEval (\(scoped, evidence) -> attachDeclarationCanonicalEvidence scoped evidence)
  attachMemo <- captureEval attachDeclarationMemo
  withThis <- captureBlockThis
  let evalSchemaFor scoped slot expr = evalSchema (scoped, slot, expr)
      finalizeEvidence scoped
        | unseeded
        , Just evidence <- applyDeclarationEvidencePolicy unseededDeclarationEvidencePolicy scoped =
            evidence
        | otherwise =
            buildDeclarationEvidenceWith
              evalSchemaFor
              (\decl ev -> either (Just . Left) id (attachCanonical (decl, ev)))
              (\decl -> either (Just . Left) id (attachMemo decl))
              scoped
  liftEitherEval $ admitDeclarationFrame withThis
    (proveDeclarationNames evalSchemaFor)
    finalizeEvidence
    enclosing
    [ (blockEntryIsBlockWide entry, blockEntryBinding entry)
    | entry <- entries
    ]

-- | Resolve the structural reference and prepare only its selected branch.
-- The declaration implementation is forced by the callable's consumer.
withReferencedDeclarationBranch
  :: DeclarationBranchReference Expression
  -> (ScopedDependentDeclarationBranch -> EvalM InterpretedValue)
  -> EvalM InterpretedValue
withReferencedDeclarationBranch reference consume = do
  scope <- askScope
  let demand = maybe (throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)) consume
  case declarationReferenceProvider reference of
    Just (CallerProvider provider) -> do
      value <- evalExpression provider
      withProtectedScope1 value (\actual ->
        demand (scopedDeclarationGroupForValue actual >>= resolveDeclarationBranchInGroup reference))
    _ -> demand (resolveStaticDeclarationBranch reference scope)

-- | Demand a retained singleton literal declaration directly through the recursive evaluator.
evaluateSingletonDeclarationValue
  :: ScopedDependentDeclaration
  -> Either InterpretingError (Maybe InterpretedValue)
evaluateSingletonDeclarationValue scoped =
  runEval rootEvaluationIdentity (scopedDependentDeclarationScope scoped)
    (DeclarationInvoke.evaluateSingletonDeclarationValue scoped)
