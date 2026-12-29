-- | Apply a declaration branch after lexical selection has happened.
module Evaluation.Declaration
  ( applyDeclarationValue
  , captureDeclarationArgument
  , DeclarationInterpreter
  , invokeSelectedDeclarationApplication
  , evaluateSelectedDeclarationBranch
  , evaluateSingletonDeclarationValue
  , selectDependentDeclarationMember
  , prepareDependentDeclarationBranch
  , evaluateDependentDeclarationMember
  , evaluatePreparedSourceBranch
  , evaluatePreparedValueBranch
  , attachDeclarationCanonicalEvidence
  , evaluateDeclarationSchemaFor
  ) where

import Data.Either (partitionEithers)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe, isNothing, mapMaybe)
import DatraLanguage.AST
  ( DeclarationBranchReference, DependentDeclaration (..)
  , Expression (..), SimpleIdentifierString (..), StringTemplateInterpolation
  , attachedFunctionSignature, requiredIdentifierExpression
  )
import DatraLanguage.Scoping (declarationCaptureHeads)
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration, dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt)
  )
import DatraLanguage.SlotIndex (atSlot, indexedSlots, listSlotAt, zipExact)
import DatraTypes
import DatraTypes.Closure (Resolver)
import DatraTypes.Evaluation
  ( DeclarationCapture (..), Interpreter, ResolutionStack, ScopedInterpreter
  , declarationCaptureExpression, declarationOccurrenceSeed
  , emptyResolutionStack, isResolvingDeclarationHead, nullResolutionStack
  , withDeclarationHeadResolution )
import DatraTypes.Scope
  ( DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..), Scope, ScopedDependentDeclaration (..), scopeActivation )
import Evaluation.Closure.Resolver (scopeClosureResolver)
import Evaluation.Declaration.Admission (admitSingleDeclaration)
import Evaluation.Declaration.Branch
  ( prepareDependentDeclarationBranchWith
  , prepareDependentDeclarationBranchWithSlots
  , prepareDependentSlotWith
  )
import Evaluation.Expression.Block (BlockEntrySlot, constructExpressionBlock)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Function (applyFunction, seedCallableValue)
import Evaluation.Inverse (prepareDeclarationCanonicalEvidence)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , bindParameterSlot
  , bindSyntaxSlot
  , cachedPreparedDeclarationBranch
  , contextualTargetName
  , declarationIsCanonicalValue
  , extendDependentDeclarations
  , occurrenceEvaluationIdentity
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationValue
  , scopedIdentifierBranches
  )
import Evaluation.Scope.Contextual (evaluateContextualBinding, extendContextualScope)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Lookup (selectForwardedDeclarationSyntax, selectLexicalDeclaration)
import Evaluation.Scope.Protection
  ( runProtected2WithContract, runProtectedOperation )
import Numeric.Natural (Natural)
import StringInterpolation (CaptureSlot)

declarationIdentities
  :: ScopedDependentDeclaration
  -> (EvaluationIdentity, EvaluationIdentity, EvaluationIdentity, EvaluationIdentity)
declarationIdentities scoped =
  let schemaId :& defId :& seedId :& applyId :& _ =
        forkIdentities (occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped))
  in (schemaId, defId, seedId, applyId)

-- | Evaluate a selected declaration with its prepared bindings. Its body and
-- any callable it returns use the same lexical invocation scope.
evaluateDeclarationPayload
  :: EvaluationIdentity
  -> (Scope -> Interpreter)
  -> Scope
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [MatchedNamedBinding]
  -> [DependentDeclarationBinding]
  -> CompiledTemplateResult InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateDeclarationPayload applyId evaluateDefinition captured implementation
    captures values bindings syntaxBindings template = do
  implementationValue <- evaluateDefinition implementationScope implementation
  payload <- if null captures
    then Right implementationValue
    else applyDeclarationCallableToValues applyId implementationScope implementationValue values
  pure (withFunctionSyntax template payload)
  where
    implementationScope = extendDependentDeclarations
      ([bindParameterSlot (matchedBindingName binding) (matchedBindingValue binding) | binding <- bindings]
        <> syntaxBindings)
      contextualScope
    contextualScope
      | null captures = captured
      | otherwise = extendContextualScope ContextualIt contextualArgument captured
    contextualArgument = packPositionalAggregate <$> align captures values

    align cs vs = maybe (Left (OverloadError OverloadNoMatch))
      (traverse (uncurry contextualCapture)) (zipExact cs vs)

    contextualCapture capture value = case preparedDependentSlotName capture of
      Just name -> assignIdentifierValues (binderNameLanguage name) schema (snd (suppliedArgumentValue value))
      Nothing -> specifyValues value schema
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
  :: EvaluationIdentity
  -> Scope
  -> (EvaluationIdentity -> Interpreter)
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
applyCallableToCaptures identity caller interpretAt callable captures = case captures of
  [] -> Right callable
  [capture] -> declarationCapture capture >>= apply
  _ -> do
    values <- traverse (uncurry semanticCapture) (indexedEvaluationIdentities capturesId captures)
    let expressions = map declarationCaptureExpression captures
    supplied <- runProtectedOperation (scopeActivation caller) values
      (Right . buildAtlasMapFromValues makeAtlasMap expressions)
    apply supplied
  where
    capturesId :& applyId :& _ = forkIdentities identity
    apply = applyDeclarationValue applyId caller callable
    declarationCapture (ValueCapture _ value) = Right value
    declarationCapture capture =
      case captureDeclarationArgument callable (declarationCaptureExpression capture) of
        Just declValue -> Right declValue
        Nothing -> interpretAt capturesId (declarationCaptureExpression capture)
    semanticCapture _ (ValueCapture _ value) = Right value
    semanticCapture captureId capture =
      interpretAt captureId (declarationCaptureExpression capture)

invokeDeclarationBranch
  :: EvaluationIdentity
  -> Scope
  -> (EvaluationIdentity -> Interpreter)
  -> (BlockEntrySlot -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> ForwardedSyntax
  -> (Scope -> Resolver (Either InterpretingError))
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeDeclarationBranch identity caller interpretAt evaluateEntry forward resolve callable captures =
  case dependentDeclarationBranchApplication callable of
    Just (InvokeNativeDeclarationBranch slots hook)
      | Just pairs <- zipExact slots captures -> do
          prepared <- traverse (uncurry nativeCapture) pairs
          invokeNative hook prepared
      | otherwise -> noAlternative
    _ -> applyCallableToCaptures identity caller interpretAt callable captures
  where
    nativeCapture slot capture = do
      prepared <- prepareStructuralDeclarationCapture forward caller slot capture
      maybe noAlternative Right prepared
    invokeNative ExpressionBlockDeclarationHook prepared =
      constructExpressionBlock evaluateEntry resolve prepared
    noAlternative = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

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

-- | Recursive evaluation with the lexical declaration self, when present.
type DeclarationInterpreter = Maybe ScopedDependentDeclaration -> ScopedInterpreter

-- | Install a lazy provisional seed for a source declaration's occurrence while
-- evaluating its head capture targets, attached function signature, or
-- canonical evidence. The seed evaluates the underlying implementation body
-- under the unseeded resolution stack so ill-founded self-references fail
-- rather than blackholing.
withDeclarationProvisionalSeed
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> ResolutionStack
withDeclarationProvisionalSeed evaluate scoped resolving =
  case scopedDependentDeclarationValue scoped of
    Nothing -> resolving
    Just declaration ->
      let captured = scopedDependentDeclarationScope scoped
          (_, _, seedId, _) = declarationIdentities scoped
          body = provisionalDeclarationBody (dependentDeclarationImplementation declaration)
          seed = evaluateDeclarationDefinitionActive evaluate scoped captured resolving body
            >>= seedCallableValue (evaluate Nothing) Nothing seedId captured resolving
      in withDeclarationHeadResolution (scopedDeclarationOccurrence scoped) seed resolving

provisionalDeclarationBody :: Expression -> Expression
provisionalDeclarationBody implementation = case implementation of
  FunctionApplication _ body | Just _ <- attachedFunctionSignature implementation -> body
  MapSpecification body _ | Just _ <- attachedFunctionSignature implementation -> body
  _ -> implementation

invokeSeededDeclarationBranch
  :: EvaluationIdentity
  -> Scope
  -> (EvaluationIdentity -> Interpreter)
  -> Either InterpretingError InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeSeededDeclarationBranch identity caller interpretAt seed captures = do
  seeded <- seed
  if null captures || not (isFunctionFamily seeded)
    then Right seeded
    else applyCallableToCaptures identity caller interpretAt seeded captures

-- | Attach a lazy canonical-value injectivity proof thunk to admitted name
-- evidence for a @val@ declaration. Non-@val@ declarations carry 'Nothing'.
buildDeclarationCanonicalEvidence
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> Either InterpretingError DeclarationCanonicalEvidence
buildDeclarationCanonicalEvidence evaluate resolving scoped =
  prepareDeclarationCanonicalEvidence
    (\scope -> evaluateDeclarationDefinitionActive evaluate scoped scope resolving)
    (evaluateCanonicalWitnessPayload evaluate resolving scoped)
    scoped

attachDeclarationCanonicalEvidence
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> Maybe (Either InterpretingError DeclarationCanonicalEvidence)
attachDeclarationCanonicalEvidence evaluate resolving scoped nameEvidence
  | not (declarationIsCanonicalValue scoped) = Nothing
  | otherwise = Just (buildDeclarationCanonicalEvidence evaluate resolving scoped nameEvidence)

requireDeclarationCanonicalEvidence
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Either InterpretingError DeclarationCanonicalEvidence
requireDeclarationCanonicalEvidence evaluate resolving scoped admitted
  | nullResolutionStack resolving
  , Just evidenceEither <- admitted >>= declarationCanonicalEvidence = evidenceEither
  | otherwise =
      admitSingleDeclaration (evaluateDeclarationSchemaFor evaluate resolving scoped) scoped
        >>= buildDeclarationCanonicalEvidence evaluate resolving scoped

evaluateSourceWitnessPayload
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DependentDeclaration Expression Expression
  -> PreparedDependentDeclaration
  -> [InterpretedValue]
  -> Either InterpretingError InterpretedValue
evaluateSourceWitnessPayload evaluate resolving scoped declaration branch values = do
  let captures = preparedDeclarationCaptures branch
      template = preparedDeclarationTemplate branch
      implementation = dependentDeclarationImplementation declaration
  prepared <- prepareDependentSlotWitnesses captures values
  evaluateDependentDeclarationPayload evaluate
    scoped resolving (scopedDependentDeclarationScope scoped) implementation captures
    (preparedDependentSlotValues prepared)
    (preparedDependentSlotBindings prepared) [] template

evaluateCanonicalWitnessPayload
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DeclarationSourceWitness
  -> Either InterpretingError InterpretedValue
evaluateCanonicalWitnessPayload evaluate resolving scoped (DeclarationSourceWitness _ branch values) =
  case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue payload) ->
      let captured = scopedDependentDeclarationScope scoped
          (_, _, _, applyId) = declarationIdentities scoped
      in applyDeclarationCallableToValues applyId captured payload values
    Just _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Nothing -> case scopedDependentDeclarationValue scoped of
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      Just declaration ->
        evaluateSourceWitnessPayload evaluate resolving scoped declaration branch values

-- | Single authority wrapping evaluated @val@ results with their canonical
-- witness and presentation after demanding the declaration's lazy proof.
-- A single-branch, 0-capture declaration maps the singleton source {()} to its
-- already-evaluated payload and is trivially injective without re-evaluating
-- the body.
attachCanonicalWitness
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationSourceWitness
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
attachCanonicalWitness evaluate resolving scoped admitted witness payload
  | not (declarationIsCanonicalValue scoped) = Right payload
  | otherwise = do
      case (scopedIdentifierBranches scoped, sourceWitnessBranch witness, sourceWitnessValues witness) of
        ([_], LiteralDeclarationBranch _, []) -> pure ()
        _ -> () <$ requireDeclarationCanonicalEvidence evaluate resolving scoped admitted
      let canonicalWitness = DeclarationCanonicalWitness
            (scopedDeclarationOccurrence scoped)
            witness
            (SimpleIdentifierString <$> projectDeclarationSourceName witness)
      pure (withCanonicalValueWitness canonicalWitness payload)

evaluateDeclarationDefinitionActive
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> Scope
  -> ResolutionStack
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateDeclarationDefinitionActive evaluate scoped captured resolving expressionValue =
  let (_, defId, _, _) = declarationIdentities scoped
  in resolveInferredEitherAlias <$>
    evaluate (Just scoped) defId captured resolving expressionValue

resolveInferredEitherAlias :: InterpretedValue -> InterpretedValue
resolveInferredEitherAlias value =
  case stripOuterIdentifierValue value of
    Just underlying
      | interpretedValueKind underlying == EitherValueKind -> underlying
    _ -> value

invokeSelectedDeclarationApplication
  :: DeclarationInterpreter
  -> EvaluationIdentity
  -> ResolutionStack
  -> Scope
  -> (EvaluationIdentity -> Interpreter)
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeSelectedDeclarationApplication evaluate identity resolving caller interpretAt
    reference selected targets captures =
  case declarationOccurrenceSeed (scopedDeclarationOccurrence scoped) resolving of
    Just seed -> invokeSeededDeclarationBranch invokeId caller interpretAt seed captures
    Nothing -> do
      prepared <- prepareSelectedDeclarationBranch evaluate resolving selected targets
      let slots = preparedDeclarationCaptures prepared
          apply remainingSlots bindings arguments = do
            callable <- selectedDeclarationBranchValue evaluate resolving caller reference selected
              prepared remainingSlots bindings
            invokeDeclarationBranch invokeId caller interpretAt evaluateEntry forward resolve callable arguments
          evaluateEntry slot entryScope entry =
            evaluate Nothing (slotEvaluationIdentity slot entryId) entryScope resolving entry
          select = selectDependentDeclarationMember evaluate resolving
          resolve = scopeClosureResolver (evaluate Nothing) resolving (selectLexicalDeclaration select)
          forward = selectForwardedDeclarationSyntax select caller
      case scopedDependentDeclarationValue scoped of
        Just _ | Just pairs <- zipExact slots captures -> do
          classified <- traverse (uncurry (classifySlot forward)) pairs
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
    entryId :& invokeId :& _ = forkIdentities identity
    scoped = scopedDependentDeclarationBranchDeclaration selected
    classifySlot forward slot capture = do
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
  :: DeclarationInterpreter
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> Either InterpretingError InterpretedValue
evaluateSelectedDeclarationBranch evaluate resolving reference selected targets =
  case declarationOccurrenceSeed (scopedDeclarationOccurrence scoped) resolving of
    Just seed -> seed
    Nothing -> do
      prepared <- prepareSelectedDeclarationBranch evaluate resolving selected targets
      selectedDeclarationBranchValue evaluate resolving (scopedDependentDeclarationScope scoped)
        reference selected prepared (preparedDeclarationCaptures prepared) []
  where
    scoped = scopedDependentDeclarationBranchDeclaration selected

prepareSelectedDeclarationBranch
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> Either InterpretingError PreparedDependentDeclaration
prepareSelectedDeclarationBranch evaluate resolving selected targets
  | nullResolutionStack resolving
  , all isNothing targets
  , Just cached <- cachedPreparedDeclarationBranch selected = cached
  | otherwise =
      prepareDependentDeclarationBranchWithSlots
        (\slot descriptor -> case atSlot slot targets of
          Just (Just prepared) -> Right prepared
          _ -> prepareDependentSlotWith (evaluateDeclarationSchemaFor evaluate resolving scoped slot) descriptor)
        (dependentDeclarationBranchTemplate (scopedDependentDeclarationBranchValue selected))
  where
    scoped = scopedDependentDeclarationBranchDeclaration selected

selectedDeclarationBranchValue
  :: DeclarationInterpreter
  -> ResolutionStack
  -> Scope
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> PreparedDependentDeclaration
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
selectedDeclarationBranchValue evaluate resolving absentScope reference selected prepared remainingSlots syntaxBindings = do
  let scoped = scopedDependentDeclarationBranchDeclaration selected
      admitted = scopedDependentDeclarationBranchEvidence selected
      branchOrdinal = fromIntegral
        (dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue selected))
  case scopedDependentDeclarationValue scoped of
    Just declaration ->
      evaluatePreparedSourceBranch evaluate resolving scoped admitted absentScope branchOrdinal
        (dependentDeclarationImplementation declaration)
        (DeclarationBranchApplication reference [])
        prepared
        remainingSlots
        syntaxBindings
    Nothing -> do
      implementation <- maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right (scopedDependentDeclarationEvaluatedImplementation scoped)
      evaluatePreparedValueBranch evaluate resolving scoped admitted branchOrdinal
        prepared implementation

-- | Single shared branch evaluator for both direct selection and descriptor
-- projections: 0 remaining captures evaluate directly and attach canonical
-- witness; parameterized branches construct the family function.
evaluatePreparedSourceBranch
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Scope
  -> Natural
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
evaluatePreparedSourceBranch evaluate resolving scoped admitted absentScope branchOrdinal
    implementation source prepared remainingSlots syntaxBindings =
  case (prepared, remainingSlots) of
    (_, []) -> do
      raw <- evaluateDependentDeclarationPayload evaluate scoped resolving absentScope
        implementation [] [] [] syntaxBindings (preparedDeclarationTemplate prepared)
      attachCanonicalWitness evaluate resolving scoped admitted
        (DeclarationSourceWitness branchOrdinal prepared []) raw
    (ParameterizedDeclarationBranch _ template, first : rest) ->
      makeDeclarationFamilyFunction evaluate resolving scoped admitted absentScope branchOrdinal
        implementation source (ParameterizedDeclarationBranch (first :| rest) template) syntaxBindings
    (LiteralDeclarationBranch _, _) -> Left (OverloadError OverloadNoMatch)

evaluatePreparedValueBranch
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Natural
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> Either InterpretingError InterpretedValue
evaluatePreparedValueBranch evaluate resolving scoped admitted branchOrdinal prepared implementation =
  case (prepared, implementation) of
    (LiteralDeclarationBranch _, InterpretedDependentDeclarationValue payload) ->
      attachCanonicalWitness evaluate resolving scoped admitted
        (DeclarationSourceWitness branchOrdinal prepared []) payload
    _ -> pure (preparedDeclarationValue prepared implementation)

makeDeclarationFamilyFunction
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Scope
  -> Natural
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
makeDeclarationFamilyFunction evaluate resolving scoped admitted absentScope branchOrdinal
    implementation source branch syntaxBindings = do
  let captures = preparedDeclarationCaptures branch
      schema = preparedDependentSlotsArgumentSchema captures
      template = preparedDeclarationTemplate branch
      prepare argument = do
        prepared <- prepareDependentSlotApplication captures argument
        pure (PreparedFunctionArgument
          argument
          (preparedDependentSlotAggregate prepared)
          (MatchedArgumentBindings [] (preparedDependentSlotBindings prepared))
          (Just (preparedDependentSlotValues prepared)))
      unwrapSlot slot val = case preparedDependentSlotName slot of
        Just _ -> snd (suppliedArgumentValue val)
        Nothing -> val
      invoke _ _ prepared = do
        slotValues <- maybe
          (Left (OverloadError OverloadNoMatch))
          Right
          (functionPreparedSlotValues prepared)
        raw <- evaluateDependentDeclarationPayload evaluate
          scoped resolving absentScope
          implementation
          captures slotValues (matchedNamedBindings (functionPreparedBindings prepared)) syntaxBindings template
        let rawValues = zipWith unwrapSlot captures slotValues
            witness = DeclarationSourceWitness branchOrdinal branch rawValues
        payload <- attachCanonicalWitness evaluate resolving scoped admitted witness raw
        pure (EvaluatedFunctionInvocation payload Nothing)
  domain <- argumentSchemaDomain schema
  let lazyInverse
        | declarationIsCanonicalValue scoped = Just $ do
            canonical <- requireDeclarationCanonicalEvidence evaluate resolving scoped admitted
            pure (FunctionInverseProved (declarationCanonicalInverse canonical))
        | otherwise = Nothing
  pure (makeFunctionValue
    (EvaluatedFunction
      domain
      anyTypeValue
      (Just template)
      (Just prepare)
      (DeclarationTemplateCallable (Just source) invoke)
      Nothing
      lazyInverse))

selectEvaluatedDeclarationMember
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> Maybe DeclarationNameEvidence
  -> String
  -> Either InterpretingError (Maybe LazyMember)
selectEvaluatedDeclarationMember evaluate resolving scoped implementation admitted name =
  fmap (lazyMember . concreteMember) <$> selectDeclarationName evaluate resolving
    admitted scoped name
  where
    concreteMember witness@(DeclarationSourceWitness _ branch values) =
      case (implementation, values) of
        (InterpretedDependentDeclarationValue payload, _) -> do
          let captured = scopedDependentDeclarationScope scoped
              (_, _, _, applyId) = declarationIdentities scoped
          result <- applyDeclarationCallableToValues applyId captured payload values
          NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted witness result
        (_, []) ->
          pure (NamedMember name (preparedDeclarationValue branch implementation))
        _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Demand a 0-capture singleton literal declaration directly at an explicit
-- runtime boundary (such as module preparation) without string re-lookup.
evaluateSingletonDeclarationValue
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Either InterpretingError (Maybe InterpretedValue)
evaluateSingletonDeclarationValue evaluate scoped admitted
  | not (scopedDeclarationHasNoCaptures scoped) = Right Nothing
  | otherwise = case scopedIdentifierBranches scoped of
      [branch] -> do
        prepared <- case admitted >>= listSlotAt (0 :: Natural) . declarationPreparedBranches of
          Just cached -> cached
          Nothing -> prepareDependentDeclarationBranchWith
            (evaluateDeclarationSchemaFor evaluate emptyResolutionStack scoped)
            branch
        case prepared of
          LiteralDeclarationBranch _ -> case scopedDependentDeclarationImplementation scoped of
            BoundEvaluatedValue _ value -> Right (Just value)
            ContextualBinding _ target chain -> Just <$> evaluateContextualBinding target chain
            _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
              Just implementation ->
                Just <$> evaluatePreparedValueBranch evaluate emptyResolutionStack scoped admitted 0 prepared implementation
              Nothing -> case scopedDependentDeclarationValue scoped of
                Just declaration ->
                  Just <$> evaluatePreparedSourceBranch evaluate emptyResolutionStack scoped admitted
                    (scopedDependentDeclarationScope scoped) 0
                    (dependentDeclarationImplementation declaration)
                    (DeclarationExpression declaration)
                    prepared [] []
                Nothing -> Right Nothing
          ParameterizedDeclarationBranch {} -> Right Nothing
      _ -> Right Nothing

-- | Prepare a name match and retain its payload computation until the caller
-- has resolved competing declarations.
selectDependentDeclarationMember
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> String
  -> Either InterpretingError (Maybe LazyMember)
selectDependentDeclarationMember evaluate resolving scoped admitted name =
  case scopedDependentDeclarationImplementation scoped of
    BoundEvaluatedValue names value ->
      Right (if identifierMember name names then Just (lazyMember (Right (NamedMember name value))) else Nothing)
    ContextualBinding role target chain ->
      Right $ if name == contextualTargetName role target
        then Just (lazyMember (NamedMember name <$> evaluateContextualBinding target chain))
        else Nothing
    BoundDeclarationSyntax names capturedSyntax implementation ->
      let (_, defId, _, _) = declarationIdentities scoped
      in Right $ if identifierMember name names
        then Just (lazyMember (NamedMember name <$> evaluate Nothing defId capturedSyntax resolving implementation))
        else Nothing
    _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
      Just implementation ->
        selectEvaluatedDeclarationMember evaluate resolving scoped implementation admitted name
      Nothing -> case scopedDependentDeclarationValue scoped of
        Nothing -> Right Nothing
        Just declaration -> sourceMember declaration
  where
    sourceMember declaration = do
      selected <- selectDeclarationName evaluate resolving admitted scoped name
      pure (lazyMember . evaluateSelection declaration <$> selected)
    evaluateSelection declaration witness =
      evaluateDependentDeclarationMember evaluate
        scoped resolving admitted declaration witness name

prepareDependentDeclarationBranch
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranch evaluate scoped resolving =
  prepareDependentDeclarationBranchWith (evaluateDeclarationSchemaFor evaluate resolving scoped)

evaluateDeclarationSchemaFor
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> CaptureSlot
  -> Interpreter
evaluateDeclarationSchemaFor evaluate resolving scoped slot =
  let captured = scopedDependentDeclarationFamilyScope scoped
      (schemaId, _, _, _) = declarationIdentities scoped
      seeded = withDeclarationProvisionalSeed evaluate scoped resolving
  in evaluate Nothing (slotEvaluationIdentity slot schemaId) captured seeded

selectDeclarationName
  :: DeclarationInterpreter
  -> ResolutionStack
  -> Maybe DeclarationNameEvidence
  -> ScopedDependentDeclaration
  -> String
  -> Either InterpretingError (Maybe DeclarationSourceWitness)
selectDeclarationName evaluate resolving admitted scoped name
  | isResolvingDeclarationHead (scopedDeclarationOccurrence scoped) resolving =
      Right Nothing
  | otherwise = do
      evidence <- maybe
        (admitSingleDeclaration (evaluateDeclarationSchemaFor evaluate resolving scoped) scoped)
        Right admitted
      declarationNameSelector evidence name

evaluateDependentDeclarationMember
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> Maybe DeclarationNameEvidence
  -> DependentDeclaration Expression Expression
  -> DeclarationSourceWitness
  -> String
  -> Either InterpretingError NamedMember
evaluateDependentDeclarationMember evaluate scoped resolving admitted declaration
    witness@(DeclarationSourceWitness _ branch values) name =
  case declarationOccurrenceSeed (scopedDeclarationOccurrence scoped) resolving of
    Just seed -> do
      seeded <- seed
      let captured = scopedDependentDeclarationScope scoped
          (_, _, _, applyId) = declarationIdentities scoped
      NamedMember name <$> applyDeclarationCallableToValues applyId captured seeded values
    Nothing -> do
      raw <- evaluateSourceWitnessPayload evaluate resolving scoped declaration branch values
      NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted witness raw

evaluateDependentDeclarationPayload
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> Scope
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [MatchedNamedBinding]
  -> [DependentDeclarationBinding]
  -> CompiledTemplateResult InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateDependentDeclarationPayload evaluate scoped resolving absentScope implementation
    captures values bindings syntaxBindings template = do
  absentBindings <- absentBranchCaptureBindings evaluate resolving scoped absentScope captures syntaxBindings
  let (_, _, _, applyId) = declarationIdentities scoped
  evaluateDeclarationPayload applyId evaluateDefinition (scopedDependentDeclarationScope scoped)
    implementation captures values bindings (syntaxBindings <> absentBindings) template
  where
    evaluateDefinition scope = evaluateDeclarationDefinitionActive evaluate scoped scope resolving

-- | Bind any named capture declared in another branch of the same declaration
-- head to @()@ (@AtlasMap []@) at @absentScope@ (the call site when invoked as
-- a syntax application, or the declaration's own scope otherwise) so both
-- syntax forwarding (e.g. @Datra@(do _b yield _e)@) and value evaluation see a
-- uniform, lexically-scoped absent binding.
absentBranchCaptureBindings
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Scope
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> Either InterpretingError [DependentDeclarationBinding]
absentBranchCaptureBindings evaluate resolving scoped absentScope captures syntaxBindings =
  traverse bindAbsent (indexedSlots absentHeads)
  where
    presentHeads =
      mapMaybe preparedDependentSlotHead captures
        <> map dependentDeclarationBindingHead syntaxBindings
    absentHeads =
      [ headExpr
      | headExpr <- declarationCaptureHeads
          (dependentDeclarationBindingHead (scopedDeclarationBinding scoped))
      , headExpr `notElem` presentHeads
      ]
    bindAbsent (slot, headExpr) = do
      let stripped = fromMaybe headExpr (requiredIdentifierExpression headExpr)
      mBinder <- evaluateStaticIdentifierName
        (evaluateDeclarationSchemaFor evaluate resolving scoped slot)
        stripped
      binder <- maybe (Left AmbiguousStringTemplate) Right mBinder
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
