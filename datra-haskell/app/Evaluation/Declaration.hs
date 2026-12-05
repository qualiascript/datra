-- | Apply a declaration branch after lexical selection has happened.
module Evaluation.Declaration
  ( SyntaxEvaluator (..)
  , DeclarationCapture (..)
  , prepareDependentDeclarationBranchWith
  , declarationNameAlternatives
  , admitDeclarationNameAlternatives
  , prepareDeclarationNameImage
  , applyDeclarationValue
  , DeclarationInterpreter
  , invokeSelectedDeclarationApplication
  , evaluateSelectedDeclarationBranch
  , evaluateScopedDeclarationValue
  , selectDependentDeclarationMember
  , prepareDependentDeclaration
  , prepareDependentDeclarationBranches
  , evaluateDependentDeclarationMember
  , evaluateDependentDeclarationPayload
  , makeDeclarationFamilyFunction
  , evaluatedCanonicalValueName
  , selectedDeclarationMember
  , canonicalValueDeclarationName
  , requireImplementedDeclaration
  ) where

import Control.Monad (zipWithM)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DeclarationBranchReference, DeclarationModifier (DeclarationVal), DependentDeclaration (..)
  , Expression (..), SimpleIdentifierString (..), StringTemplateInterpolation (..)
  , attachedFunctionImplementation, literalIdentifierExpression, literalIdentifierName
  )
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration, dependentDeclarationBranchTemplate
  , dependentDeclarationIsCanonicalValue, identifierExpressionBranches )
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualIt))
import DatraTypes
import DatraTypes.Evaluation (Interpreter, ResolutionKey (..), ResolutionStack, ScopedInterpreter)
import DatraTypes.Scope
  ( DeclarationOccurrence, DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..), Scope, ScopedDependentDeclaration (..), scopeActivation )
import Evaluation.Closure (Resolver, closeExpressionBlockWith, closureResolver)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Expression.Template (requireNameWitness)
import Evaluation.Function (applyFunction)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , scopeChildEvaluationIdentity
  , dependentDeclarationSingletonName
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationValue
  , scopedIdentifierBranches
  )
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Lookup (selectClosureDeclaration, selectForwardedDeclarationSyntax)
import Evaluation.Scope.Protection
  ( runProtectedOperation, runProtectedOperationWithContract )
import Numeric.Natural (Natural)
import StringInterpolation (DependentSlot (..), captureDescriptor, declarationNameSegment)
import StringInterpolation.Exact (matchesExactSkeleton)

data SyntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression :: Scope -> Interpreter
  -- The current continuation and the declaration's lexical schema scope.
  , observeSyntaxTarget
      :: Scope -> Scope -> Natural -> Interpreter
  , invokeSyntaxBranch
      :: Scope
      -> ScopedDependentDeclarationBranch
      -> Expression
      -> [(Maybe InterpretedValue, DeclarationCapture)]
      -> Either InterpretingError InterpretedValue
  }

-- | Canonical input supplies source slots. Rewriting can supply the structural
-- result of matching or a semantic value already observed in the caller.
data DeclarationCapture
  = SourceCapture Expression
  | StructuralCapture Expression
  | ValueCapture Expression InterpretedValue

declarationCaptureExpression :: DeclarationCapture -> Expression
declarationCaptureExpression capture = case capture of
  SourceCapture expression -> expression
  StructuralCapture expression -> expression
  ValueCapture expression _ -> expression

-- | Evaluate a selected declaration with its prepared bindings. Its body and
-- any callable it returns use the same lexical invocation scope.
evaluateDeclarationPayload
  :: (Scope -> Interpreter)
  -> ReductionContext
  -> Scope
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(String, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateDeclarationPayload evaluateDefinition reduction captured implementation
    captures values bindings syntaxBindings template = do
  implementationValue <- evaluateDefinition implementationScope implementation
  payload <- if null captures || not (isFunctionFamily implementationValue)
    then Right implementationValue
    else do
      supplied <- makeArgumentativeMap values
      fst <$> applyFunction
        (scopeChildEvaluationIdentity 0 implementationScope)
        (scopeActivation implementationScope)
        reduction implementationValue supplied
  pure (withFunctionSyntax template payload)
  where
    implementationScope = extendDependentDeclarations
      ([evaluatedDependentDeclaration name value | (name, value) <- bindings] <> syntaxBindings)
      contextualScope
    contextualScope
      | null captures = captured
      | otherwise = extendContextualScope ContextualIt (const contextualArgument) captured
    contextualArgument = align captures values >>= makeArgumentativeMapPreservingSingleton

    align [] [] = Right []
    align (capture : remainingCaptures) (value : remainingValues) =
      (:) <$> contextualCapture capture value <*> align remainingCaptures remainingValues
    align _ _ = Left (OverloadError OverloadNoMatch)

    contextualCapture capture value = case preparedDependentSlotName capture of
      Just name -> assignIdentifierValues name schema (snd (suppliedArgumentValue value))
      Nothing -> specifyValues value schema
      where
        schema = preparedDependentSlotTarget capture

applyDeclarationValue
  :: EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
applyDeclarationValue identity reduction scope callable supplied =
  runProtectedOperationWithContract
    protection genericOperationResultDecision contextuallySpecify
    [implementation, supplied] $ \actuals -> case actuals of
      [actualCallable, actualSupplied] -> do
        input <- functionArgumentValue actualSupplied
        applyFunction identity protection reduction actualCallable input
      _ -> Right (neverValue, Nothing)
  where
    protection = scopeActivation scope
    implementation = case dependentDeclarationBranchApplication callable of
      Just (ApplyInterpretedDeclarationBranch value) -> value
      _ -> callable

invokeDeclarationBranch
  :: EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> Interpreter
  -> ForwardedSyntax
  -> (Scope -> Resolver (Either InterpretingError))
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeDeclarationBranch identity reduction caller interpret forward resolve callable captures =
  case dependentDeclarationBranchApplication callable of
    Just (InvokeNativeDeclarationBranch slots hook)
      | length slots == length captures -> do
          prepared <- zipWithM nativeCapture slots captures
          invokeNative hook prepared
      | otherwise -> noAlternative
    _ -> case captures of
      [] -> Right callable
      [capture] -> semanticCapture capture >>= apply
      _ -> do
        values <- traverse semanticCapture captures
        let expressions = map declarationCaptureExpression captures
        supplied <- runProtectedOperation (scopeActivation caller) values
          (Right . buildAtlasMapFromValues makeAtlasMap expressions)
        apply supplied
  where
    apply = applyDeclarationValue identity reduction caller callable
    semanticCapture (ValueCapture _ value) = Right value
    semanticCapture capture = interpret (declarationCaptureExpression capture)
    nativeCapture slot capture = do
      prepared <- prepareStructuralDeclarationCapture forward caller slot capture
      maybe noAlternative Right prepared
    invokeNative ExpressionBlockDeclarationHook prepared = do
      (declarationScope, declarations, resultScope, yielded) <- case prepared of
        [(resultScope, result)] -> Right (resultScope, [], resultScope, result)
        [(blockScope, block), (resultScope, result)] -> do
          declarations <- capturedBlockDeclarations block
          Right (blockScope, declarations, resultScope, result)
        _ -> noAlternative
      makeEvaluatedExpressionBlockValue <$>
        closeExpressionBlockWith (resolve declarationScope) (resolve resultScope)
          declarations yielded
    capturedBlockDeclarations block = case block of
      SyntaxBoundary inner -> capturedBlockDeclarations inner
      AtlasMap entries -> traverse capturedDeclaration entries
      MapSequence entries -> traverse capturedDeclaration entries
      entry -> pure <$> capturedDeclaration entry
    capturedDeclaration = maybe noAlternative Right . dependentDeclaration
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
      StructuralCapture _ -> Right (Just (caller, expression))
      SourceCapture _ -> prepare caller expression
      ValueCapture {} -> Right Nothing
  where
    expression = declarationCaptureExpression capture
    prepare origin source = case prepareSyntaxCapture (preparedDependentSlotTarget slot) source of
      SyntaxCaptureAccepted prepared -> Right (Just (origin, prepared))
      SyntaxCaptureRejected -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      NotSyntaxCapture -> Right Nothing

prepareDependentDeclarationBranchWith
  :: (Natural -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget parts = do
  (evaluatedCaptures, segments) <- prepareParts 0 parts
  let template = makeEvaluatedStringTemplate segments
  pure (PreparedDependentDeclaration evaluatedCaptures template)
  where
  prepareParts index
      (StringTemplateInterpolation value :| remaining) = do
    (capture, nextIndex, segment) <- preparePart index value
    (captures, segments) <- prepareRemaining nextIndex remaining
    pure (capture <> captures, segment :| segments)
  prepareRemaining _ [] = Right ([], [])
  prepareRemaining index
      (StringTemplateInterpolation value : remaining) = do
    (capture, nextIndex, segment) <- preparePart index value
    (captures, segments) <- prepareRemaining nextIndex remaining
    pure (capture <> captures, segment : segments)
  preparePart index value =
    case value of
      AsciiStringLiteral literal ->
        Right ([], index, EvaluatedStringTemplateLiteral literal)
      _ -> do
        capture <- evaluateCapture index (captureDescriptor value)
        pure
          ( [capture]
          , index + 1
          , EvaluatedStringTemplateCapture
              index
              (preparedDependentSlotTarget capture)
              (preparedDependentSlotPositionalDomain capture)
          )
  evaluateCapture index (DependentSlot name expressionValue) = do
    schema <- evaluateTarget index expressionValue
    pure (prepareDependentSlot
      (simpleIdentifierStringText <$> name)
      schema)

-- | Written alternatives and the evidence available when their lexical
-- schemas are demanded. The skeleton can exclude a match without evaluating
-- either the schema or the declaration implementation.
newtype DeclarationNameAlternatives = DeclarationNameAlternatives [DeclarationNameAlternative]

data DeclarationNameAlternative = DeclarationNameAlternative
  { writtenNameAlternative :: Expression
  , nameAlternativeSkeleton :: StringImage ()
  , preparedNameAlternative
      :: Either InterpretingError (PreparedDependentDeclaration, StringImage [InterpretedValue])
  }

declarationNameAlternatives
  :: (Natural -> Interpreter)
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> DeclarationNameAlternatives
declarationNameAlternatives evaluate = DeclarationNameAlternatives . map alternative
  where
    alternative parts = DeclarationNameAlternative
      (StringTemplate parts)
      (skeletonImage (NonEmpty.toList parts))
      (do
          branch <- prepareDependentDeclarationBranchWith evaluate parts
          (branch,) <$> prepareTemplateNameImage (preparedDeclarationTemplate branch))

-- | Compare the written alternatives within and across the declarations of
-- one frame. Preserve their lexical evaluators and source order.
admitDeclarationNameAlternatives
  :: [DeclarationNameAlternatives] -> Either InterpretingError [DeclarationNameSelector]
admitDeclarationNameAlternatives declarations = do
  requireDisjointAlternatives declarations
  pure (map selectAdmittedDeclarationName declarations)

requireDisjointAlternatives :: [DeclarationNameAlternatives] -> Either InterpretingError ()
requireDisjointAlternatives declarations =
  checkPairs
    [ alternative
    | DeclarationNameAlternatives alternatives <- declarations
    , alternative <- alternatives
    ]
  where
    checkPairs [] = Right ()
    checkPairs (first : remaining) = do
      mapM_ (checkNameAlternatives first) remaining
      checkPairs remaining

checkNameAlternatives :: DeclarationNameAlternative -> DeclarationNameAlternative -> Either InterpretingError ()
checkNameAlternatives left right =
  case decideStringImageOverlap (nameAlternativeSkeleton left) (nameAlternativeSkeleton right) of
    DecisionUndecidable -> refine
    decision -> requireDisjointDeclarationNames providers decision
  where
    providers = (writtenNameAlternative left, writtenNameAlternative right)
    refine = case preparedNameAlternative left of
      Right (_, leftImage)
        | DecisionRefuted <- decideStringImageOverlap leftImage (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameAlternative right of
            Right (_, rightImage) -> requireDisjointDeclarationNames providers
              (decideStringImageOverlap leftImage rightImage)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameAlternative right of
        Right (_, rightImage)
          | DecisionRefuted <- decideStringImageOverlap (nameAlternativeSkeleton left) rightImage ->
              Right ()
        Left rightFailure
          | InjectiveValueConstructionNotImplemented <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable InjectiveValueConstructionNotImplemented =
      requireDisjointDeclarationNames providers DecisionUndecidable
    unavailable failure = Left failure

skeletonImage :: [StringTemplateInterpolation Expression] -> StringImage ()
skeletonImage parts = StringImage
  (pure <$> exactName)
  (concat (leadingLiterals segments))
  (concat (reverse (leadingLiterals (reverse segments))))
  select
  where
    segments = map declarationNameSegment parts
    exactName = either (const Nothing) (Just . concat) (sequence segments)
    leadingLiterals (Right literal : rest) = literal : leadingLiterals rest
    leadingLiterals _ = []
    select key = case exactName of
      Just name | key == name -> DecisionProved ()
      Nothing | matchesExactSkeleton declarationNameSegment parts key -> DecisionUndecidable
      _ -> DecisionRefuted

-- | Require the same disjointness evidence as block admission, then expose
-- the inverse of the whole declaration. An exact query prepares only the
-- alternatives whose skeleton can accept that name.
prepareDeclarationNameImage
  :: DeclarationNameAlternatives
  -> Either InterpretingError DeclarationNameSelector
prepareDeclarationNameImage declaration = do
  requireDisjointAlternatives [declaration]
  pure (selectAdmittedDeclarationName declaration)

selectAdmittedDeclarationName :: DeclarationNameAlternatives -> DeclarationNameSelector
selectAdmittedDeclarationName (DeclarationNameAlternatives branches) key =
  recover DecisionRefuted branches
  where
    recover fallback [] = requireNameWitness fallback
    recover fallback (alternative : remaining)
      | DecisionRefuted <- selectStringImageMember (nameAlternativeSkeleton alternative) key =
          recover fallback remaining
      | otherwise = do
          (branch, image) <- preparedNameAlternative alternative
          case selectStringImageMember image key of
            DecisionProved values -> Right (Just (branch, values))
            DecisionRefuted -> recover fallback remaining
            DecisionUndecidable -> recover DecisionUndecidable remaining

requireDisjointDeclarationNames
  :: (Expression, Expression)
  -> Decision (String, left, right)
  -> Either InterpretingError ()
requireDisjointDeclarationNames providers decision =
  case decision of
    DecisionRefuted -> Right ()
    DecisionProved (key, _, _) -> conflict (Just key)
    DecisionUndecidable -> conflict Nothing
  where
    conflict witness = Left (OverlappingNames (NameOverlap witness (Just providers)))

-- | Recursive evaluation with the lexical declaration self, when present.
type DeclarationInterpreter = Maybe DeclarationOccurrence -> ScopedInterpreter

requireImplementedDeclaration
  :: DependentDeclaration Expression Expression
  -> Either InterpretingError ()
requireImplementedDeclaration declaration
  | dependentDeclarationIsCanonicalValue declaration
  , Nothing <- canonicalValueDeclarationName declaration =
      Left InjectiveValueConstructionNotImplemented
  | otherwise = Right ()

canonicalValueDeclarationName
  :: DependentDeclaration Expression Expression
  -> Maybe SimpleIdentifierString
canonicalValueDeclarationName declaration
  | dependentDeclarationIsCanonicalValue declaration =
      literalIdentifierName (dependentDeclarationHead declaration)
  | otherwise = Nothing

evaluateDeferredDeclarationWith
  :: DeclarationInterpreter
  -> ReductionContext
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> String
  -> Expression
  -> (Either InterpretingError InterpretedValue -> Either InterpretingError result)
  -> (ResolutionStack -> Either InterpretingError result)
  -> Either InterpretingError result
evaluateDeferredDeclarationWith evaluate reduction scoped resolving name expressionValue
    seedResult continue
  | resolutionKey `elem` resolving
  , Just implementation <- recursiveFunctionImplementation expressionValue =
      seedResult (selectSeed <$> evaluate (declarationFunctionSelf scoped)
        (scopeChildEvaluationIdentity 0 captured)
        reduction captured resolving implementation)
  | otherwise = continue (resolutionKey : resolving)
  where
    captured = scopedDependentDeclarationScope scoped
    resolutionKey = ResolutionKey (scopedDeclarationOccurrence scoped) name
    selectSeed seed = case interpretedFunctionBody seed of
      Just function -> makeFunctionValue function
      _ -> seed

declarationFunctionSelf :: ScopedDependentDeclaration -> Maybe DeclarationOccurrence
declarationFunctionSelf scoped =
  scopedDeclarationOccurrence scoped <$ dependentDeclarationSingletonName scoped

evaluateDeclarationDefinitionActive
  :: DeclarationInterpreter
  -> ReductionContext
  -> ScopedDependentDeclaration
  -> Scope
  -> ResolutionStack
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateDeclarationDefinitionActive evaluate reduction scoped captured resolving expressionValue =
  resolveInferredEitherAlias <$>
    evaluate (declarationFunctionSelf scoped)
      (scopeChildEvaluationIdentity 1 captured)
      reduction captured resolving expressionValue

resolveInferredEitherAlias :: InterpretedValue -> InterpretedValue
resolveInferredEitherAlias value =
  case stripOuterIdentifierType value of
    Right underlying
      | interpretedValueKind underlying == EitherValueKind -> underlying
    _ -> value

-- A recursive let-bound function can be used while its public signature is
-- being assembled. The unrefined implementation is the fixed-point seed;
-- once the surrounding definition finishes, normal signature validation
-- replaces it with the fully typed function value.
recursiveFunctionImplementation :: Expression -> Maybe Expression
recursiveFunctionImplementation expressionValue =
  case attachedFunctionImplementation expressionValue of
    Just implementation
      | not (sourceFunctionBody implementation) ->
      Just implementation
    _ -> case expressionValue of
      DeclarationExpression declaration -> recursiveFunctionImplementation
        (dependentDeclarationImplementation declaration)
      EitherType left right ->
        case recursiveFunctionImplementation left of
          Just implementation -> Just implementation
          Nothing -> recursiveFunctionImplementation right
      OptionalType operand -> recursiveFunctionImplementation operand
      _ -> Nothing
  where
    sourceFunctionBody FunctionBody {} = True
    sourceFunctionBody _ = False

invokeSelectedDeclarationApplication
  :: DeclarationInterpreter
  -> EvaluationIdentity
  -> ReductionContext
  -> ResolutionStack
  -> Scope
  -> Interpreter
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeSelectedDeclarationApplication evaluate identity reduction resolving caller interpret
    reference selected targets captures = do
  prepared <- prepareSelectedDeclarationBranch evaluate reduction resolving selected targets
  let scoped = scopedDependentDeclarationBranchDeclaration selected
      slots = preparedDeclarationCaptures prepared
      apply branch bindings arguments = do
        callable <- selectedDeclarationBranchValue evaluate reduction resolving reference scoped branch bindings
        invokeDeclarationBranch identity reduction caller interpret forward resolve callable arguments
      select = \active -> selectDependentDeclarationMember evaluate active resolving
      resolve = closureResolver (selectClosureDeclaration
        select reduction)
      forward = selectForwardedDeclarationSyntax select reduction caller
  case scopedDependentDeclarationValue scoped of
    Just _ | length slots == length captures -> do
      let capturedSlots = zip slots captures
      structural <- traverse (uncurry (prepareStructuralDeclarationCapture forward caller)) capturedSlots
      case [ (slot, origin, expressionValue)
           | ((slot, _), Just (origin, expressionValue)) <- zip capturedSlots structural
           ] of
        [] -> apply prepared [] captures
        structuralArguments -> do
          let semanticArguments =
                [ (slot, capture)
                | ((slot, capture), Nothing) <- zip capturedSlots structural ]
              branch = prepared { preparedDeclarationCaptures = map fst semanticArguments }
              syntaxBindings =
                [ DependentDeclarationBinding (literalIdentifierExpression (SimpleIdentifierString name))
                    [] (BoundDeclarationSyntax origin expressionValue)
                | (slot, origin, expressionValue) <- structuralArguments
                , Just name <- [preparedDependentSlotName slot]
                ]
          apply branch syntaxBindings (map snd semanticArguments)
    _ -> apply prepared [] captures

evaluateSelectedDeclarationBranch
  :: DeclarationInterpreter
  -> ReductionContext
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> Either InterpretingError InterpretedValue
evaluateSelectedDeclarationBranch evaluate reduction resolving reference selected targets = do
  prepared <- prepareSelectedDeclarationBranch evaluate reduction resolving selected targets
  selectedDeclarationBranchValue evaluate reduction resolving reference
    (scopedDependentDeclarationBranchDeclaration selected) prepared []

prepareSelectedDeclarationBranch
  :: DeclarationInterpreter
  -> ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> Either InterpretingError PreparedDependentDeclaration
prepareSelectedDeclarationBranch evaluate reduction resolving selected targets =
  prepareDependentDeclarationBranchWith
    (\index expression -> case drop (fromIntegral index) targets of
      Just target : _ -> Right target
      _ -> evaluate Nothing (scopeChildEvaluationIdentity index familyCaptured)
        reduction familyCaptured resolving expression)
    (dependentDeclarationBranchTemplate (scopedDependentDeclarationBranchValue selected))
  where
    familyCaptured = scopedDependentDeclarationFamilyScope
      (scopedDependentDeclarationBranchDeclaration selected)

selectedDeclarationBranchValue
  :: DeclarationInterpreter
  -> ReductionContext
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclaration
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
selectedDeclarationBranchValue evaluate reduction resolving reference scoped prepared syntaxBindings = do
  case scopedDependentDeclarationValue scoped of
    Just declaration -> do
      requireImplementedDeclaration declaration
      let implementation = dependentDeclarationImplementation declaration
          template = preparedDeclarationTemplate prepared
      if null (preparedDeclarationCaptures prepared)
        then evaluateDependentDeclarationPayload evaluate reduction scoped resolving
          implementation [] [] [] syntaxBindings template
        else makeDeclarationFamilyFunction evaluate scoped resolving implementation
          (DeclarationBranchExpression reference) prepared syntaxBindings
    Nothing -> do
      implementation <- maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right (scopedDependentDeclarationEvaluatedImplementation scoped)
      canonicalName <- evaluatedCanonicalValueName scoped implementation
      pure (preparedDeclarationValue canonicalName prepared implementation)

makeDeclarationFamilyFunction
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
makeDeclarationFamilyFunction evaluate scoped resolving implementation source branch syntaxBindings = do
  let captures = preparedDeclarationCaptures branch
      schema = preparedDependentSlotsArgumentSchema captures
      template = preparedDeclarationTemplate branch
      prepare argument = do
        prepared <- prepareDependentSlotApplication captures argument
        pure (PreparedFunctionArgument
          argument
          (preparedDependentSlotAggregate prepared)
          (preparedDependentSlotBindings prepared)
          (Just (preparedDependentSlotValues prepared)))
      evaluatePrepared activeReduction prepared = do
        values <- maybe
          (Left (OverloadError OverloadNoMatch))
          Right
          (functionPreparedSlotValues prepared)
        evaluateDependentDeclarationPayload evaluate
          activeReduction scoped resolving
          implementation
          captures values (functionPreparedBindings prepared) syntaxBindings template
      invoke _ _ activeReduction prepared = do
        payload <- evaluatePrepared activeReduction prepared
        pure (EvaluatedFunctionInvocation payload Nothing)
  domain <- argumentSchemaDomain schema
  pure (makeFunctionValue
        (EvaluatedFunction
          domain
          anyTypeValue
          (Just template)
          Nothing
          (makeFunctionSource (makeClosedExpression [] source))
          (Just prepare)
          (Just invoke)
          False))


selectEvaluatedDeclarationMember
  :: DeclarationInterpreter
  -> ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> Maybe DeclarationNameSelector
  -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectEvaluatedDeclarationMember evaluate reduction resolving scoped implementation admitted name =
  fmap concreteMember <$> selectDeclarationName evaluate
    reduction (scopedDependentDeclarationFamilyScope scoped) resolving
    admitted name (scopedIdentifierBranches scoped)
  where
    concreteMember (branch, values) = do
      canonicalName <- evaluatedCanonicalValueName scoped implementation
      case (implementation, values) of
        (_, []) -> pure (selectedDeclarationMember canonicalName name branch implementation)
        (InterpretedDependentDeclarationValue payload, _)
          | isFunctionFamily payload -> do
              let captured = scopedDependentDeclarationScope scoped
              supplied <- makeArgumentativeMap values
              result <- applyDeclarationValue (scopeChildEvaluationIdentity 0 captured)
                reduction captured payload supplied
              pure (NamedMember name result)
          | otherwise -> pure (NamedMember name payload)
        _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Demand one already selected declaration at an explicit runtime boundary.
-- Its original lexical scope still owns schema and implementation evaluation.
evaluateScopedDeclarationValue
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> String
  -> Either InterpretingError InterpretedValue
evaluateScopedDeclarationValue evaluate scoped name = do
  selection <- selectDependentDeclarationMember evaluate UnrestrictedReduction [] scoped Nothing name
  maybe (Left (UnknownIdentifier name)) (fmap namedMemberValue) selection

-- | Prepare a name match and retain its payload computation until the caller
-- has resolved competing declarations.
selectDependentDeclarationMember
  :: DeclarationInterpreter
  -> ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameSelector
  -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectDependentDeclarationMember evaluate reduction resolving scoped admitted name =
  case scopedDependentDeclarationImplementation scoped of
    BoundGenericWitness names witness ->
      Right (if genericNameMember name names then Just (Right (NamedMember name witness)) else Nothing)
    _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
      Just implementation ->
        selectEvaluatedDeclarationMember evaluate reduction resolving scoped implementation admitted name
      Nothing -> case scopedDependentDeclarationValue scoped of
        Nothing -> Right Nothing
        Just declaration -> sourceMember declaration
  where
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    sourceMember declaration = do
      requireImplementedDeclaration declaration
      let active = ResolutionKey (scopedDeclarationOccurrence scoped) name : resolving
      selected <- selectDeclarationName evaluate reduction familyCaptured active admitted name
        (scopedIdentifierBranches scoped)
      pure (uncurry (evaluateSelection declaration) <$> selected)
    evaluateSelection declaration branch =
      evaluateDependentDeclarationMember evaluate
        reduction scoped resolving declaration
        (preparedDeclarationCaptures branch)
        (preparedDeclarationTemplate branch)
        name

prepareDependentDeclaration
  :: DeclarationInterpreter
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> DependentDeclaration Expression Expression
  -> Either InterpretingError
      [PreparedDependentDeclaration]
prepareDependentDeclaration evaluate reduction captured resolving declaration =
  requireImplementedDeclaration declaration >>
    prepareDependentDeclarationBranches evaluate reduction captured resolving
      (identifierExpressionBranches (dependentDeclarationHead declaration))

evaluatedCanonicalValueName
  :: ScopedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> Either InterpretingError (Maybe SimpleIdentifierString)
evaluatedCanonicalValueName scoped implementation
  | DeclarationVal `elem` modifiers =
      case (literalIdentifierName headExpression, implementation) of
        (Just name, InterpretedDependentDeclarationValue _) -> Right (Just name)
        _ -> Left InjectiveValueConstructionNotImplemented
  | otherwise = Right Nothing
  where
    binding = scopedDeclarationBinding scoped
    headExpression = dependentDeclarationBindingHead binding
    modifiers = dependentDeclarationBindingModifiers binding

prepareDependentDeclarationBranches
  :: DeclarationInterpreter
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> Either InterpretingError
      [PreparedDependentDeclaration]
prepareDependentDeclarationBranches evaluate reduction captured resolving =
  traverse (prepareDependentDeclarationBranch evaluate reduction captured resolving)

prepareDependentDeclarationBranch
  :: DeclarationInterpreter
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranch evaluate reduction captured resolving =
  prepareDependentDeclarationBranchWith (evaluateDeclarationSchema evaluate reduction captured resolving)

evaluateDeclarationSchema :: DeclarationInterpreter -> ReductionContext -> Scope -> ResolutionStack -> Natural -> Interpreter
evaluateDeclarationSchema evaluate reduction captured resolving index =
  evaluate Nothing (scopeChildEvaluationIdentity index captured) reduction captured resolving

selectDeclarationName
  :: DeclarationInterpreter
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> Maybe DeclarationNameSelector
  -> String
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> Either InterpretingError
      (Maybe (PreparedDependentDeclaration, [InterpretedValue]))
selectDeclarationName evaluate reduction captured resolving admitted name branches = do
  recover <- maybe prepare Right admitted
  recover name
  where
    prepare = prepareDeclarationNameImage (declarationNameAlternatives
      (evaluateDeclarationSchema evaluate reduction captured resolving) branches)

evaluateDependentDeclarationMember
  :: DeclarationInterpreter
  -> ReductionContext
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> DependentDeclaration Expression Expression
  -> [PreparedDependentSlot]
  -> EvaluatedStringTemplate
  -> String
  -> [InterpretedValue]
  -> Either InterpretingError NamedMember
evaluateDependentDeclarationMember evaluate reduction scoped resolving declaration
    evaluatedCaptures template name values =
  evaluateDeferredDeclarationWith evaluate reduction scoped resolving name implementation seedMember $ \active -> do
    prepared <- prepareDependentSlotWitnesses evaluatedCaptures values
    payload <- evaluateDependentDeclarationPayload evaluate
      reduction scoped active implementation evaluatedCaptures
      (preparedDependentSlotValues prepared)
      (preparedDependentSlotBindings prepared) [] template
    pure (NamedMember name
      (applyCanonicalValueDeclaration declaration evaluatedCaptures payload))
  where
    implementation = dependentDeclarationImplementation declaration
    seedMember seed =
      NamedMember name . applyCanonicalValueDeclaration declaration evaluatedCaptures <$> seed

evaluateDependentDeclarationPayload
  :: DeclarationInterpreter
  -> ReductionContext
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(String, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateDependentDeclarationPayload evaluate reduction scoped resolving =
  evaluateDeclarationPayload evaluateDefinition reduction (scopedDependentDeclarationScope scoped)
  where
    evaluateDefinition scope = evaluateDeclarationDefinitionActive evaluate reduction scoped scope resolving

selectedDeclarationMember
  :: Maybe SimpleIdentifierString
  -> String
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> NamedMember
selectedDeclarationMember canonicalName name branch implementation =
  NamedMember name (preparedDeclarationValue canonicalName branch implementation)

preparedDeclarationValue
  :: Maybe SimpleIdentifierString
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> InterpretedValue
preparedDeclarationValue canonicalName branch implementation = value
  where
    captures = preparedDeclarationCaptures branch
    selected = case (captures, implementation) of
      ([], InterpretedDependentDeclarationValue payload) -> payload
      _ -> makeDependentDeclarationBranchValue
        (EvaluatedDependentDeclarationBranch
          (preparedDeclarationTemplate branch)
          captures
          implementation)
    value = case canonicalName of
      Just identifier -> withCanonicalValueName identifier selected
      Nothing -> selected

applyCanonicalValueDeclaration
  :: DependentDeclaration Expression Expression
  -> [PreparedDependentSlot]
  -> InterpretedValue
  -> InterpretedValue
applyCanonicalValueDeclaration declaration captures payload =
  case (canonicalValueDeclarationName declaration, captures) of
    (Just name, []) -> withCanonicalValueName name payload
    _ -> payload
