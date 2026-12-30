-- | Apply a declaration branch after lexical selection has happened.
module Evaluation.Declaration
  ( applyDeclarationValue
  , captureDeclarationArgument
  , invokeSelectedDeclarationApplication
  , evaluateSelectedDeclarationBranch
  , evaluateSingletonDeclarationValue
  , selectDependentDeclarationMember
  , captureSelectMember
  , captureStaticScopeContext
  , captureDeclarationSchema
  , prepareDependentDeclarationBranch
  , evaluateDeclarationValueMember
  , evaluatePreparedSourceBranch
  , evaluatePreparedValueBranch
  , attachDeclarationCanonicalEvidence
  , evaluateDeclarationSchemaFor
  ) where

import Data.Bifunctor (first)
import Data.Either (partitionEithers)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Maybe (isNothing, mapMaybe)
import DatraLanguage.AST
  ( BranchIndex, DeclarationBranchReference
  , Expression (..), StringTemplateInterpolation
  , attachedFunctionSignature
  )
import DatraLanguage.Scoping (declarationCaptureHeads)
import DatraLanguage.DependentDeclaration
  ( ShadowingProtection (..)
  , dependentDeclaration, dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  , foldBlockEntry
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt)
  )
import DatraLanguage.SlotIndex (atSlot, indexedSlots, zeroSlot, zipExact)
import DatraTypes
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , EvalM
  , Interpreter
  , askDeclarationSeed
  , askIdentity
  , askScope
  , captureEval
  , declarationCaptureExpression
  , deferEval
  , evalExpression
  , evalPreservingOwner
  , inEvalContext
  , isResolvingHeadM
  , isUnseededEval
  , liftEitherEval
  , throwEval
  , withDeclarationHeadResolutionM
  , withDeclarationOwner
  , withEvalIdentity
  , withFreshResolution
  )
import DatraTypes.Scope
  ( BlockDeclarationModifiers (..)
  , DependentDeclarationBinding
  , Scope
  , ScopedDependentDeclaration
  , protectionAnnotation
  , scopedDeclarationOccurrence
  , scopeActivation
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Static (StaticScopeContext (..))
import Evaluation.Declaration.Admission (admitSingleDeclaration)
import Evaluation.Declaration.Branch
  ( prepareDependentDeclarationBranchWith
  , prepareDependentDeclarationBranchWithSlots
  , prepareDependentSlotWith
  )
import Evaluation.Expression.Block (BlockFrameMode (UncheckedBlockFrame), constructExpressionBlock)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (runProtectedOperationM)
import Evaluation.Function (applyFunction, seedCallableValue)
import Evaluation.Inverse (prepareDeclarationCanonicalEvidence)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , bindParameterSlot
  , bindSyntaxSlot
  , cachedPreparedDeclarationBranch
  , contextualTargetName
  , declarationAcceptsName
  , declarationIsCanonicalValue
  , extendDependentDeclarations
  , occurrenceEvaluationIdentity
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationHead
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationSource
  , scopedIdentifierBranches
  )
import Evaluation.Scope.Contextual (evaluateContextualBinding, extendContextualScope)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Lookup
  ( SelectMember (..)
  , SelectedMember (..)
  , selectForwardedDeclarationSyntax
  , selectLexicalDeclaration
  )
import Evaluation.Scope.Protection (runProtected2WithContract)
import StringInterpolation (CaptureSlot)

-- | Internal demand mode distinguishing value evaluation from lazy @def@
-- shadowing-contract evaluation (which leaves the implementation unevaluated
-- whenever an explicit type annotation is present).
data MemberDemand
  = DemandMemberValue
  | DemandProtectionAnnotation
  deriving (Eq, Show)

declarationIdentities
  :: ScopedDependentDeclaration
  -> (EvaluationIdentity, EvaluationIdentity, EvaluationIdentity, EvaluationIdentity)
declarationIdentities scoped =
  let schemaId :& defId :& seedId :& applyId :& _ =
        forkIdentities (occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped))
  in (schemaId, defId, seedId, applyId)

-- | Evaluate a selected declaration with its prepared bindings. Its body and
-- any callable it returns use the same lexical invocation scope.
-- When @MemberDemand@ is 'DemandProtectionAnnotation' and the declaration
-- carries an explicit @def@ type annotation, only the annotation is demanded
-- (without forcing the implementation).
evaluateDeclarationPayload
  :: EvaluationIdentity
  -> MemberDemand
  -> ScopedDependentDeclaration
  -> Scope
  -> Maybe Expression
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(BinderName, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> CompiledTemplateResult InterpretedValue
  -> EvalM InterpretedValue
evaluateDeclarationPayload applyId demand scoped captured maybeAnnotation implementation
    captures values bindings syntaxBindings template =
  case (demand, maybeAnnotation) of
    (DemandProtectionAnnotation, Just annExpr) ->
      evaluateAnnotation annExpr
    _ -> do
      implementationValue <- evaluateDeclarationDefinitionActive scoped implementationScope implementation
      payload <- if null captures
        then pure implementationValue
        else liftEitherEval (applyDeclarationCallableToValues applyId implementationScope implementationValue values)
      case maybeAnnotation of
        Just annExpr -> do
          annVal <- evaluateAnnotation annExpr
          liftEitherEval (requireValueSubfederation payload annVal)
        Nothing -> pure ()
      pure (withFunctionSyntax template payload)
  where
    (_, defId, _, _) = declarationIdentities scoped
    annId :& _ = forkIdentities defId
    evaluateAnnotation annExpr = do
      annVal <- inEvalContext annId implementationScope (evalExpression annExpr)
      liftEitherEval (requireNonSingletonTypeAnnotation annVal)
      pure annVal
    implementationScope = extendDependentDeclarations
      ([bindParameterSlot name value | (name, value) <- bindings]
        <> syntaxBindings)
      contextualScope
    contextualScope
      | null captures = captured
      | otherwise = extendContextualScope ContextualIt contextualArgument captured
    contextualArgument = packPositionalAggregate <$> align captures values

    align cs vs = maybe (Left (OverloadError OverloadNoMatch))
      (traverse (uncurry contextualCapture)) (zipExact cs vs)

    contextualCapture capture value = case preparedDependentSlotName capture of
      Just name -> do
        let rawVal = snd (suppliedArgumentValue value)
        specified <- specifyCaptureSlot rawVal schema
        pure (namedSlotAssignedValue (requiredNamedSlotBinding name) schema rawVal specified)
      Nothing -> specifyCaptureSlot value schema
      where
        schema = preparedDependentSlotTarget capture

-- | Apply a declaration's callable payload to positional capture values.
-- Non-function payloads or zero-capture declarations pass through unchanged.
applyDeclarationCallableToValues
  :: EvaluationIdentity
  -> Scope
  -> InterpretedValue
  -> [InterpretedValue]
  -> Either InterpretingError InterpretedValue
applyDeclarationCallableToValues identity scope payload values
  | null values || not (isFunctionFamily payload) = Right payload
  | otherwise =
      applyDeclarationValue identity scope payload (packPositionalArguments values)

applyDeclarationValue
  :: EvaluationIdentity
  -> Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
applyDeclarationValue identity scope callable supplied =
  runProtected2WithContract
    protection genericOperationResultDecision contextuallySpecify
    implementation supplied $ \actualCallable actualSupplied -> do
      input <- functionArgumentValue actualSupplied
      applyFunction identity protection actualCallable input
  where
    protection = scopeActivation scope
    implementation = case dependentDeclarationBranchApplication callable of
      Just (ApplyInterpretedDeclarationBranch value) -> value
      _ -> callable

-- | Lazily lift a syntactically valid declaration argument to a
-- 'DeclarationExpressionForm' value when the callable's domain accepts
-- @Datra.DeclarationExpression@, avoiding eager evaluation of the declaration
-- body.
captureDeclarationArgument
  :: InterpretedValue
  -> Expression
  -> Maybe InterpretedValue
captureDeclarationArgument callable argument
  | acceptsDeclaration callable
  , Just decl <- dependentDeclaration argument =
      Just (makeDeclarationExpressionValue decl)
  | otherwise = Nothing
  where
    acceptsDeclaration value = any
      (isDeclarationExpressionTarget . functionDomain)
      (functionAlternatives (unwrapCallable value))
    unwrapCallable value = case dependentDeclarationBranchApplication value of
      Just (ApplyInterpretedDeclarationBranch inner) -> inner
      _ -> value

applyCallableToCaptures
  :: InterpretedValue
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
applyCallableToCaptures callable captures = do
  identity <- askIdentity
  caller <- askScope
  let capturesId :& applyId :& _ = forkIdentities identity
      apply = liftEitherEval . applyDeclarationValue applyId caller callable
      declarationCapture (ValueCapture _ value) = pure value
      declarationCapture capture =
        case captureDeclarationArgument callable (declarationCaptureExpression capture) of
          Just declValue -> pure declValue
          Nothing -> withEvalIdentity capturesId (evalExpression (declarationCaptureExpression capture))
      semanticCapture _ (ValueCapture _ value) = pure value
      semanticCapture captureId capture =
        withEvalIdentity captureId (evalExpression (declarationCaptureExpression capture))
  case captures of
    [] -> pure callable
    [capture] -> declarationCapture capture >>= apply
    _ -> do
      values <- traverse (uncurry semanticCapture) (indexedEvaluationIdentities capturesId captures)
      let expressions = map declarationCaptureExpression captures
      supplied <- runProtectedOperationM values
        (pure . buildAtlasMapFromValues makeAtlasMap expressions)
      apply supplied

invokeDeclarationBranch
  :: ForwardedSyntax
  -> StaticScopeContext
  -> InterpretedValue
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
invokeDeclarationBranch forward staticCtx callable captures = do
  caller <- askScope
  let nativeCapture slot capture = do
        prepared <- liftEitherEval (prepareStructuralDeclarationCapture forward caller slot capture)
        maybe noAlternative pure prepared
      invokeNative ExpressionBlockDeclarationHook prepared =
        constructExpressionBlock staticCtx prepared
      noAlternative = throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  case dependentDeclarationBranchApplication callable of
    Just (InvokeNativeDeclarationBranch slots hook)
      | Just pairs <- zipExact slots captures -> do
          prepared <- traverse (uncurry nativeCapture) pairs
          invokeNative hook prepared
      | otherwise -> noAlternative
    _ -> applyCallableToCaptures callable captures

captureStaticScopeContext :: EvalM StaticScopeContext
captureStaticScopeContext = do
  select <- captureSelectMember
  prepareBranch <- captureEval (`prepareSelectedDeclarationBranch` [])
  pure StaticScopeContext
    { staticSelectLexical = selectLexicalDeclaration select
    , staticPrepareBranch = prepareBranch
    }

type ForwardedSyntax = Expression -> Either InterpretingError (Maybe (Scope, Expression))

prepareStructuralDeclarationCapture
  :: ForwardedSyntax -> Scope -> PreparedDependentSlot -> DeclarationCapture
  -> Either InterpretingError (Maybe (Scope, Expression))
prepareStructuralDeclarationCapture forward caller slot capture = do
  forwardedSyntax <- forward expression
  case forwardedSyntax of
    Just (origin, forwarded) -> prepare origin forwarded
    Nothing -> case capture of
      SourceCapture _ -> prepare caller expression
      ValueCapture {} -> Right Nothing
  where
    expression = declarationCaptureExpression capture
    prepare origin source = case prepareSyntaxCapture (preparedDependentSlotTarget slot) source of
      SyntaxCaptureAccepted prepared -> Right (Just (origin, prepared))
      SyntaxCaptureNotApplicable -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      SyntaxCaptureRejected -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      NotSyntaxCapture -> Right Nothing

-- | Install a lazy provisional seed for a source declaration's occurrence while
-- evaluating its head capture targets, attached function signature, or
-- canonical evidence. The seed evaluates the underlying implementation body
-- under the unseeded resolution stack so ill-founded self-references fail
-- rather than blackholing.
withDeclarationProvisionalSeedM
  :: ScopedDependentDeclaration
  -> EvalM a
  -> EvalM a
withDeclarationProvisionalSeedM scoped action =
  case scopedDependentDeclarationImpl scoped of
    Nothing -> action
    Just implementation ->
      let captured = scopedDependentDeclarationScope scoped
          (_, _, seedId, _) = declarationIdentities scoped
          body = provisionalDeclarationBody implementation
          seedAction =
            evaluateDeclarationDefinitionActive scoped captured body
              >>= inEvalContext seedId captured . seedCallableValue UncheckedBlockFrame
      in withDeclarationHeadResolutionM (scopedDeclarationOccurrence scoped) seedAction action

provisionalDeclarationBody :: Expression -> Expression
provisionalDeclarationBody implementation = case implementation of
  FunctionApplication _ body | Just _ <- attachedFunctionSignature implementation -> body
  MapSpecification body _ | Just _ <- attachedFunctionSignature implementation -> body
  _ -> implementation

invokeSeededDeclarationBranch
  :: Either InterpretingError InterpretedValue
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
invokeSeededDeclarationBranch seed captures = do
  seeded <- liftEitherEval seed
  if null captures || not (isFunctionFamily seeded)
    then pure seeded
    else applyCallableToCaptures seeded captures

-- | Attach a lazy canonical-value injectivity proof thunk to admitted name
-- evidence for a @val@ declaration. Non-@val@ declarations carry 'Nothing'.
buildDeclarationCanonicalEvidence
  :: ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> EvalM DeclarationCanonicalEvidence
buildDeclarationCanonicalEvidence scoped nameEvidence = do
  staticCtx <- captureStaticScopeContext
  evalDef <- captureEval (\(scope, expr) -> evaluateDeclarationDefinitionActive scoped scope expr)
  evalWitness <- captureEval (evaluateCanonicalWitnessPayload scoped)
  liftEitherEval (prepareDeclarationCanonicalEvidence staticCtx (\s e -> evalDef (s, e)) evalWitness scoped nameEvidence)

attachDeclarationCanonicalEvidence
  :: ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> EvalM (Maybe (Either InterpretingError DeclarationCanonicalEvidence))
attachDeclarationCanonicalEvidence scoped nameEvidence
  | not (declarationIsCanonicalValue scoped) = pure Nothing
  | otherwise = Just <$> deferEval (buildDeclarationCanonicalEvidence scoped nameEvidence)

requireDeclarationCanonicalEvidence
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> EvalM DeclarationCanonicalEvidence
requireDeclarationCanonicalEvidence scoped admitted = do
  unseeded <- isUnseededEval
  case admitted >>= declarationCanonicalEvidence of
    Just evidenceEither | unseeded -> liftEitherEval evidenceEither
    _ -> do
      evalSchema <- captureDeclarationSchema scoped
      evidence <- liftEitherEval (admitSingleDeclaration evalSchema scoped)
      buildDeclarationCanonicalEvidence scoped evidence

evaluateSourceWitnessPayload
  :: MemberDemand
  -> ScopedDependentDeclaration
  -> Maybe Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [InterpretedValue]
  -> EvalM InterpretedValue
evaluateSourceWitnessPayload demand scoped maybeAnnotation implementation branch values = do
  let captures = preparedDeclarationCaptures branch
      template = preparedDeclarationTemplate branch
  prepared <- liftEitherEval (prepareDependentSlotWitnesses captures values)
  evaluateDependentDeclarationPayload
    demand scoped (scopedDependentDeclarationScope scoped) maybeAnnotation implementation captures
    (preparedDependentSlotValues prepared)
    (matchedNamedBindings (makeMatchedArgumentBindings Map.empty (preparedDependentSlotBindings prepared)))
    [] template

evaluateCanonicalWitnessPayload
  :: ScopedDependentDeclaration
  -> DeclarationSourceWitness
  -> EvalM InterpretedValue
evaluateCanonicalWitnessPayload scoped (DeclarationSourceWitness _ branch values) =
  case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue payload) ->
      let captured = scopedDependentDeclarationScope scoped
          (_, _, _, applyId) = declarationIdentities scoped
      in liftEitherEval (applyDeclarationCallableToValues applyId captured payload values)
    Just _ -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Nothing -> case scopedDependentDeclarationSource scoped of
      Nothing -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      Just (maybeAnn, impl) ->
        evaluateSourceWitnessPayload DemandMemberValue scoped maybeAnn impl branch values

-- | Single authority wrapping evaluated @val@ results with their canonical
-- witness and presentation after demanding the declaration's lazy proof.
-- A single-branch, 0-capture declaration maps the singleton source {()} to its
-- already-evaluated payload and is trivially injective without re-evaluating
-- the body.
attachCanonicalWitness
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationSourceWitness
  -> InterpretedValue
  -> EvalM InterpretedValue
attachCanonicalWitness scoped admitted witness payload
  | not (declarationIsCanonicalValue scoped) = pure payload
  | otherwise = do
      case (scopedIdentifierBranches scoped, sourceWitnessBranch witness, sourceWitnessValues witness) of
        ([_], LiteralDeclarationBranch _, []) -> pure ()
        _ -> () <$ requireDeclarationCanonicalEvidence scoped admitted
      let canonicalWitness = DeclarationCanonicalWitness
            (scopedDeclarationOccurrence scoped)
            witness
      pure (withCanonicalValueWitness canonicalWitness payload)

evaluateDeclarationDefinitionActive
  :: ScopedDependentDeclaration
  -> Scope
  -> Expression
  -> EvalM InterpretedValue
evaluateDeclarationDefinitionActive scoped captured expressionValue =
  let (_, defId, _, _) = declarationIdentities scoped
  in inEvalContext defId captured (withDeclarationOwner scoped (evalPreservingOwner expressionValue))

invokeSelectedDeclarationApplication
  :: DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
invokeSelectedDeclarationApplication reference selected targets captures = do
  identity <- askIdentity
  caller <- askScope
  let _ :& invokeId :& _ = forkIdentities identity
      scoped = scopedDependentDeclarationBranchDeclaration selected
  mSeed <- askDeclarationSeed (scopedDeclarationOccurrence scoped)
  case mSeed of
    Just seed -> withEvalIdentity invokeId (invokeSeededDeclarationBranch seed captures)
    Nothing -> do
      prepared <- prepareSelectedDeclarationBranch selected targets
      select <- captureSelectMember
      staticCtx <- captureStaticScopeContext
      let slots = preparedDeclarationCaptures prepared
          forward = selectForwardedDeclarationSyntax select caller
          apply remainingSlots bindings arguments = do
            callable <- selectedDeclarationBranchValue caller reference selected
              prepared remainingSlots bindings
            withEvalIdentity invokeId $
              invokeDeclarationBranch forward staticCtx callable arguments
      case scopedDependentDeclarationSource scoped of
        Just _ | Just pairs <- zipExact slots captures -> do
          classified <- liftEitherEval (traverse (uncurry (classifySlot forward caller)) pairs)
          let (structuralArguments, semanticArguments) = partitionEithers classified
          case structuralArguments of
            [] -> apply slots [] (map snd semanticArguments)
            _ -> do
              let syntaxBindings =
                    [ bindSyntaxSlot (preparedDependentSlotHead slot) name origin expressionValue
                    | (slot, origin, expressionValue) <- structuralArguments
                    , Just name <- [preparedDependentSlotName slot]
                    ]
              apply (map fst semanticArguments) syntaxBindings (map snd semanticArguments)
        _ -> apply slots [] captures
  where
    classifySlot forward caller slot capture = do
      mStructural <- prepareStructuralDeclarationCapture forward caller slot capture
      pure $ case mStructural of
        Just (_, expressionValue)
          | isDeclarationExpressionTarget (preparedDependentSlotTarget slot)
          , Just decl <- dependentDeclaration expressionValue ->
              Right (slot, ValueCapture expressionValue (makeDeclarationExpressionValue decl))
        Just (origin, expressionValue) ->
          Left (slot, origin, expressionValue)
        Nothing ->
          Right (slot, capture)

evaluateSelectedDeclarationBranch
  :: DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> EvalM InterpretedValue
evaluateSelectedDeclarationBranch reference selected targets = do
  let scoped = scopedDependentDeclarationBranchDeclaration selected
  mSeed <- askDeclarationSeed (scopedDeclarationOccurrence scoped)
  case mSeed of
    Just seed -> liftEitherEval seed
    Nothing -> do
      prepared <- prepareSelectedDeclarationBranch selected targets
      selectedDeclarationBranchValue (scopedDependentDeclarationScope scoped)
        reference selected prepared (preparedDeclarationCaptures prepared) []

prepareSelectedDeclarationBranch
  :: ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> EvalM PreparedDependentDeclaration
prepareSelectedDeclarationBranch selected targets = do
  unseeded <- isUnseededEval
  let scoped = scopedDependentDeclarationBranchDeclaration selected
  if unseeded && all isNothing targets
    then case cachedPreparedDeclarationBranch selected of
      Just cached -> liftEitherEval cached
      Nothing -> prepareFresh scoped
    else prepareFresh scoped
  where
    prepareFresh scoped = do
      evalSchema <- captureDeclarationSchema scoped
      liftEitherEval $ prepareDependentDeclarationBranchWithSlots
        (\slot descriptor -> case atSlot slot targets of
          Just (Just prepared) -> Right prepared
          _ -> prepareDependentSlotWith (evalSchema slot) descriptor)
        (dependentDeclarationBranchTemplate (scopedDependentDeclarationBranchValue selected))

selectedDeclarationBranchValue
  :: Scope
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> PreparedDependentDeclaration
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> EvalM InterpretedValue
selectedDeclarationBranchValue absentScope reference selected prepared remainingSlots syntaxBindings = do
  let scoped = scopedDependentDeclarationBranchDeclaration selected
      admitted = scopedDependentDeclarationBranchEvidence selected
      branchOrdinal =
        dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue selected)
  case scopedDependentDeclarationSource scoped of
    Just (maybeAnn, implementation) ->
      evaluatePreparedSourceBranch scoped admitted absentScope branchOrdinal
        maybeAnn
        implementation
        (DeclarationBranchApplication reference [])
        prepared
        remainingSlots
        syntaxBindings
    Nothing -> do
      implementation <- liftEitherEval $
        maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          Right (scopedDependentDeclarationEvaluatedImplementation scoped)
      evaluatePreparedValueBranch scoped admitted branchOrdinal prepared implementation

-- | Single shared branch evaluator for both direct selection and descriptor
-- projections: 0 remaining captures evaluate directly and attach canonical
-- witness; parameterized branches construct the family function.
evaluatePreparedSourceBranch
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Scope
  -> BranchIndex
  -> Maybe Expression
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> EvalM InterpretedValue
evaluatePreparedSourceBranch scoped admitted absentScope branchOrdinal
    maybeAnnotation implementation source prepared remainingSlots syntaxBindings =
  case (prepared, remainingSlots) of
    (_, []) -> do
      raw <- evaluateDependentDeclarationPayload DemandMemberValue scoped absentScope
        maybeAnnotation implementation [] [] [] syntaxBindings (preparedDeclarationTemplate prepared)
      attachCanonicalWitness scoped admitted
        (DeclarationSourceWitness branchOrdinal prepared []) raw
    (ParameterizedDeclarationBranch _ template, firstSlot : rest) ->
      makeDeclarationFamilyFunction scoped admitted absentScope branchOrdinal
        maybeAnnotation implementation source (ParameterizedDeclarationBranch (firstSlot :| rest) template) syntaxBindings
    (LiteralDeclarationBranch _, _) -> throwEval (OverloadError OverloadNoMatch)

evaluatePreparedValueBranch
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> BranchIndex
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> EvalM InterpretedValue
evaluatePreparedValueBranch scoped admitted branchOrdinal prepared implementation =
  case (prepared, implementation) of
    (LiteralDeclarationBranch _, InterpretedDependentDeclarationValue payload) ->
      attachCanonicalWitness scoped admitted
        (DeclarationSourceWitness branchOrdinal prepared []) payload
    _ -> pure (preparedDeclarationValue prepared implementation)

makeDeclarationFamilyFunction
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Scope
  -> BranchIndex
  -> Maybe Expression
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> EvalM InterpretedValue
makeDeclarationFamilyFunction scoped admitted absentScope branchOrdinal
    maybeAnnotation implementation source branch syntaxBindings = do
  let captures = preparedDeclarationCaptures branch
      schema = preparedDependentSlotsArgumentSchema captures
      template = preparedDeclarationTemplate branch
      prepare argument = first toCallPreparationFailure $ do
        prepared <- prepareDependentSlotApplication captures argument
        pure (PreparedFunctionArgument
          argument
          (preparedDependentSlotAggregate prepared)
          (makeMatchedArgumentBindings Map.empty (preparedDependentSlotBindings prepared)))
  invoke <- captureEval $ \prepared -> do
    let bindings = functionPreparedBindings prepared
        rawValues = matchedSlotValues bindings
        slotValues = zipWith wrapCapture captures rawValues
    raw <- evaluateDependentDeclarationPayload
      DemandMemberValue scoped absentScope
      maybeAnnotation implementation
      captures slotValues (matchedNamedBindings bindings) syntaxBindings template
    let witness = DeclarationSourceWitness branchOrdinal branch rawValues
    payload <- attachCanonicalWitness scoped admitted witness raw
    pure (EvaluatedFunctionInvocation payload Nothing)
  domain <- liftEitherEval (argumentSchemaDomain schema)
  lazyInverse <- if declarationIsCanonicalValue scoped
    then Just <$> deferEval (FunctionInverseProved . declarationCanonicalInverse
           <$> requireDeclarationCanonicalEvidence scoped admitted)
    else pure Nothing
  pure (makeTemplateCallableValue domain anyTypeValue (Just template) (Just prepare)
    (Just source) (\_ _ p -> invoke p) lazyInverse)
  where
    wrapCapture slot val = maybe val (`binderNameTypeValue` val) (preparedDependentSlotName slot)

selectEvaluatedDeclarationMember
  :: ScopedDependentDeclaration
  -> ShadowingProtection InterpretedValue
  -> EvaluatedDependentDeclarationImplementation
  -> Maybe DeclarationNameEvidence
  -> String
  -> EvalM (Maybe SelectedMember)
selectEvaluatedDeclarationMember scoped protection implementation admitted name = do
  selected <- selectDeclarationName admitted scoped name
  case selected of
    Nothing -> pure Nothing
    Just witness -> do
      valueDemand <- lazyMember <$> deferEval (concreteValue witness)
      let contractDemand = case protection of
            UnprotectedDeclaration -> Nothing
            ProtectedDeclaration Nothing -> Just valueDemand
            ProtectedDeclaration (Just annVal) ->
              Just (lazyMember (Right (NamedMember name annVal)))
      pure (Just (SelectedMember valueDemand contractDemand))
  where
    concreteValue witness@(DeclarationSourceWitness _ branch values) =
      case (implementation, values) of
        (InterpretedDependentDeclarationValue payload, _) -> do
          let captured = scopedDependentDeclarationScope scoped
              (_, _, _, applyId) = declarationIdentities scoped
          result <- liftEitherEval (applyDeclarationCallableToValues applyId captured payload values)
          NamedMember name <$> attachCanonicalWitness scoped admitted witness result
        (_, []) ->
          pure (NamedMember name (preparedDeclarationValue branch implementation))
        _ -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Demand a 0-capture singleton literal declaration directly at an explicit
-- runtime boundary (such as module preparation) without string re-lookup.
evaluateSingletonDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> EvalM (Maybe InterpretedValue)
evaluateSingletonDeclarationValue scoped admitted
  | not (scopedDeclarationHasNoCaptures scoped) = pure Nothing
  | otherwise = withFreshResolution $ case scopedIdentifierBranches scoped of
      [branch] -> do
        prepared <- case admitted >>= atSlot zeroSlot . declarationPreparedBranches of
          Just cached -> liftEitherEval cached
          Nothing -> prepareDependentDeclarationBranch scoped branch
        case prepared of
          LiteralDeclarationBranch _ -> case scopedDeclarationBinding scoped of
            BoundParameterBinding _ _ value -> pure (Just value)
            ContextualDeclarationBinding _ target chain ->
              Just <$> liftEitherEval (evaluateContextualBinding target chain)
            EvaluatedDeclarationBinding _ _ implementation ->
              Just <$> evaluatePreparedValueBranch scoped admitted zeroSlot prepared implementation
            SourceDeclarationBinding {} ->
              case scopedDependentDeclarationSource scoped of
                Just (maybeAnn, implementation) ->
                  Just <$> evaluatePreparedSourceBranch scoped admitted
                    (scopedDependentDeclarationScope scoped) zeroSlot
                    maybeAnn
                    implementation
                    (maybe (AtlasMap []) id (scopedDependentDeclarationHead scoped))
                    prepared [] []
                Nothing -> pure Nothing
            BoundSyntaxBinding writtenHead _ capturedSyntax implementation ->
              Just <$> evaluatePreparedSourceBranch scoped admitted
                capturedSyntax zeroSlot Nothing implementation
                (maybe (AtlasMap []) id writtenHead)
                prepared [] []
            CapturePlaceholderBinding {} -> pure Nothing
          ParameterizedDeclarationBranch {} -> pure Nothing
      _ -> pure Nothing

-- | Prepare a name match and retain both its value demand and optional @def@
-- shadowing-contract demand until the caller has resolved competing declarations.
selectDependentDeclarationMember
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> String
  -> EvalM (Maybe SelectedMember)
selectDependentDeclarationMember scoped admitted name =
  case scopedDeclarationBinding scoped of
    BoundParameterBinding _ binder value ->
      pure (if identifierMember name (binderNameLanguage binder)
        then Just (SelectedMember (lazyMember (Right (NamedMember name value))) Nothing)
        else Nothing)
    ContextualDeclarationBinding role target chain ->
      pure $ if name == contextualTargetName role target
        then Just (SelectedMember (lazyMember (NamedMember name <$> evaluateContextualBinding target chain)) Nothing)
        else Nothing
    BoundSyntaxBinding _ binder capturedSyntax implementation ->
      let (_, defId, _, _) = declarationIdentities scoped
      in if identifierMember name (binderNameLanguage binder)
          then do
            demand <- lazyMember <$> deferEval
              (NamedMember name <$> inEvalContext defId capturedSyntax (evalExpression implementation))
            pure (Just (SelectedMember demand Nothing))
          else pure Nothing
    EvaluatedDeclarationBinding _ mods implementation ->
      selectEvaluatedDeclarationMember scoped
        (declProtection mods) implementation admitted name
    SourceDeclarationBinding entry ->
      foldBlockEntry (\_ mods implementation -> do
        selected <- selectDeclarationName admitted scoped name
        case selected of
          Nothing -> pure Nothing
          Just witness -> do
            let maybeAnn = protectionAnnotation (declProtection mods)
            valueDemand <- lazyMember <$> deferEval
              (evaluateDependentDeclarationMember DemandMemberValue scoped admitted maybeAnn implementation witness name)
            contractDemand <- case declProtection mods of
              UnprotectedDeclaration -> pure Nothing
              ProtectedDeclaration Nothing -> pure (Just valueDemand)
              ProtectedDeclaration (Just annExpr) ->
                Just . lazyMember <$> deferEval
                  (evaluateDependentDeclarationMember DemandProtectionAnnotation scoped admitted (Just annExpr) implementation witness name)
            pure (Just (SelectedMember valueDemand contractDemand)))
        entry
    CapturePlaceholderBinding {} ->
      pure $ if maybe False (`declarationAcceptsName` scoped) (Strings.nonEmptyFromText name)
        then Just (SelectedMember (lazyMember (Left OperationHasNoEffect)) Nothing)
        else Nothing

-- | Select only a @def@ declaration's lazy shadowing-contract demand, skipping
-- unprotected declarations in O(1) without forcing their name schemas.
selectDependentDeclarationContract
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> String
  -> EvalM (Maybe LazyMember)
selectDependentDeclarationContract scoped admitted name =
  case scopedDeclarationBinding scoped of
    EvaluatedDeclarationBinding _ mods implementation ->
      case declProtection mods of
        UnprotectedDeclaration -> pure Nothing
        protection ->
          (>>= selectedMemberContract) <$>
            selectEvaluatedDeclarationMember scoped protection implementation admitted name
    SourceDeclarationBinding entry ->
      foldBlockEntry (\_ mods implementation ->
        case declProtection mods of
          UnprotectedDeclaration -> pure Nothing
          ProtectedDeclaration maybeAnn -> do
            selected <- selectDeclarationName admitted scoped name
            case selected of
              Nothing -> pure Nothing
              Just witness ->
                Just . lazyMember <$> deferEval
                  (evaluateDependentDeclarationMember DemandProtectionAnnotation scoped admitted maybeAnn implementation witness name))
        entry
    _ -> pure Nothing

captureSelectMember :: EvalM SelectMember
captureSelectMember = do
  selectVal <- captureEval (\(decl, adm, name) -> selectDependentDeclarationMember decl adm name)
  selectContract <- captureEval (\(decl, adm, name) -> selectDependentDeclarationContract decl adm name)
  pure SelectMember
    { selectMemberValue = \d a n -> selectVal (d, a, n)
    , selectProtectionContract = \d a n -> selectContract (d, a, n)
    }

captureDeclarationSchema :: ScopedDependentDeclaration -> EvalM (CaptureSlot -> Interpreter)
captureDeclarationSchema scoped = do
  evalSchema <- captureEval (\(slot, expr) -> evaluateDeclarationSchemaFor scoped slot expr)
  pure (\slot expr -> evalSchema (slot, expr))

prepareDependentDeclarationBranch
  :: ScopedDependentDeclaration
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> EvalM PreparedDependentDeclaration
prepareDependentDeclarationBranch scoped template = do
  evalSchema <- captureDeclarationSchema scoped
  liftEitherEval (prepareDependentDeclarationBranchWith evalSchema template)

evaluateDeclarationSchemaFor
  :: ScopedDependentDeclaration
  -> CaptureSlot
  -> Expression
  -> EvalM InterpretedValue
evaluateDeclarationSchemaFor scoped slot expr =
  let captured = scopedDependentDeclarationFamilyScope scoped
      (schemaId, _, _, _) = declarationIdentities scoped
  in withDeclarationProvisionalSeedM scoped $
       inEvalContext (slotEvaluationIdentity slot schemaId) captured (evalExpression expr)

selectDeclarationName
  :: Maybe DeclarationNameEvidence
  -> ScopedDependentDeclaration
  -> String
  -> EvalM (Maybe DeclarationSourceWitness)
selectDeclarationName admitted scoped name = do
  resolvingHead <- isResolvingHeadM (scopedDeclarationOccurrence scoped)
  if resolvingHead
    then pure Nothing
    else do
      evidence <- case admitted of
        Just existing -> pure existing
        Nothing -> do
          evalSchema <- captureDeclarationSchema scoped
          liftEitherEval (admitSingleDeclaration evalSchema scoped)
      liftEitherEval (declarationNameSelector evidence name)

evaluateDeclarationValueMember
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Maybe Expression
  -> Expression
  -> DeclarationSourceWitness
  -> String
  -> EvalM NamedMember
evaluateDeclarationValueMember = evaluateDependentDeclarationMember DemandMemberValue

evaluateDependentDeclarationMember
  :: MemberDemand
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Maybe Expression
  -> Expression
  -> DeclarationSourceWitness
  -> String
  -> EvalM NamedMember
evaluateDependentDeclarationMember demand scoped admitted maybeAnnotation implementation
    witness@(DeclarationSourceWitness _ branch values) name = do
  mSeed <- askDeclarationSeed (scopedDeclarationOccurrence scoped)
  case (demand, mSeed) of
    (DemandMemberValue, Just seed) -> do
      seeded <- liftEitherEval seed
      let captured = scopedDependentDeclarationScope scoped
          (_, _, _, applyId) = declarationIdentities scoped
      NamedMember name <$> liftEitherEval (applyDeclarationCallableToValues applyId captured seeded values)
    _ -> do
      raw <- evaluateSourceWitnessPayload demand scoped maybeAnnotation
        implementation branch values
      NamedMember name <$> case demand of
        DemandProtectionAnnotation -> pure raw
        DemandMemberValue -> attachCanonicalWitness scoped admitted witness raw

evaluateDependentDeclarationPayload
  :: MemberDemand
  -> ScopedDependentDeclaration
  -> Scope
  -> Maybe Expression
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(BinderName, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> CompiledTemplateResult InterpretedValue
  -> EvalM InterpretedValue
evaluateDependentDeclarationPayload demand scoped absentScope maybeAnnotation implementation
    captures values bindings syntaxBindings template = do
  absentBindings <- absentBranchCaptureBindings scoped absentScope captures syntaxBindings
  let (_, _, _, applyId) = declarationIdentities scoped
  evaluateDeclarationPayload applyId demand scoped
    (scopedDependentDeclarationScope scoped)
    maybeAnnotation implementation captures values bindings (syntaxBindings <> absentBindings) template

-- | Bind any named capture declared in another branch of the same declaration
-- head to @()@ (@AtlasMap []@) at @absentScope@ (the call site when invoked as
-- a syntax application, or the declaration's own scope otherwise) so both
-- syntax forwarding (e.g. @Datra@(do _b yield _e)@) and value evaluation see a
-- uniform, lexically-scoped absent binding.
absentBranchCaptureBindings
  :: ScopedDependentDeclaration
  -> Scope
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> EvalM [DependentDeclarationBinding]
absentBranchCaptureBindings scoped absentScope captures syntaxBindings =
  traverse bindAbsent (indexedSlots absentHeads)
  where
    presentHeads =
      mapMaybe preparedDependentSlotHead captures
        <> mapMaybe syntaxBindingHead syntaxBindings
    syntaxBindingHead (BoundSyntaxBinding writtenHead _ _ _) = writtenHead
    syntaxBindingHead _ = Nothing
    absentHeads =
      [ headExpr
      | Just ownerHead <- [scopedDependentDeclarationHead scoped]
      , headExpr <- declarationCaptureHeads ownerHead
      , headExpr `notElem` presentHeads
      ]
    bindAbsent (slot, headExpr) = do
      evalSlot <- captureEval (evaluateDeclarationSchemaFor scoped slot)
      mBinder <- liftEitherEval (evaluateStaticIdentifierName evalSlot headExpr)
      binder <- liftEitherEval (maybe (Left AmbiguousStringTemplate) Right mBinder)
      pure (bindSyntaxSlot (Just headExpr) binder absentScope (AtlasMap []))

preparedDeclarationValue
  :: PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> InterpretedValue
preparedDeclarationValue branch implementation =
  makeDependentDeclarationBranchValue
    (EvaluatedDependentDeclarationBranch
      (preparedDeclarationTemplate branch)
      (preparedDeclarationCaptures branch)
      implementation)
