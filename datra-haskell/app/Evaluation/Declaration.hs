-- | Apply a declaration branch after lexical selection has happened.
module Evaluation.Declaration
  ( SyntaxEvaluator (..)
  , DeclarationCapture (..)
  , prepareDependentDeclarationBranchWith
  , declarationNameAlternatives
  , admitDeclarationNameAlternatives
  , applyDeclarationValue
  , captureDeclarationArgument
  , DeclarationInterpreter
  , invokeSelectedDeclarationApplication
  , evaluateSelectedDeclarationBranch
  , evaluateScopedDeclarationValue
  , selectDependentDeclarationMember
  , prepareDependentDeclarationBranches
  , evaluateDependentDeclarationMember
  , evaluateDependentDeclarationPayload
  , makeDeclarationFamilyFunction
  , selectedDeclarationMember
  , attachDeclarationCanonicalEvidence
  , attachCanonicalWitness
  , withDeclarationProvisionalSeed
  ) where

import Control.Applicative ((<|>))
import Control.Monad (zipWithM)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DeclarationBranchReference, DependentDeclaration (..)
  , Expression (..), SimpleIdentifierString (..), StringTemplateInterpolation (..)
  , attachedFunctionSignature, dependentDeclarationIsValid, literalIdentifierExpression
  )
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration, dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate )
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualIt))
import DatraTypes
import DatraTypes.Evaluation
  ( Interpreter, ResolutionStack, ScopedInterpreter
  , declarationOccurrenceSeed, withDeclarationSeed )
import DatraTypes.Scope
  ( DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..), Scope, ScopedDependentDeclaration (..), scopeActivation )
import Evaluation.Closure (Resolver, closeExpressionBlockWith, closureResolver)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Expression.Template (requireNameWitness)
import Evaluation.Function (applyFunction)
import Evaluation.Inverse (prepareDeclarationCanonicalEvidence)
import Evaluation.Scope
  ( DeclarationPublication (..)
  , ScopedDependentDeclarationBranch
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , frameLayerScopeAt
  , reserveDeclarationOccurrences
  , scopeChildEvaluationIdentity
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationIsCanonicalValue
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationValue
  , scopedIdentifierBranches
  , tieFrameDeclarations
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
  -- The current continuation and the owning declaration (whose lexical schema
  -- scope and provisional seed govern capture-target evaluation).
  , observeSyntaxTarget
      :: Scope -> ScopedDependentDeclaration -> Natural -> Interpreter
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
  -> Scope
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(String, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateDeclarationPayload evaluateDefinition captured implementation
    captures values bindings syntaxBindings template = do
  implementationValue <- evaluateDefinition implementationScope implementation
  payload <- if null captures || not (isFunctionFamily implementationValue)
    then Right implementationValue
    else do
      supplied <- makeArgumentativeMap values
      fst <$> applyFunction
        (scopeChildEvaluationIdentity 0 implementationScope)
        (scopeActivation implementationScope)
        implementationValue supplied
  pure (withFunctionSyntax template payload)
  where
    implementationScope = extendDependentDeclarations
      ([evaluatedDependentDeclaration name value | (name, value) <- bindings] <> syntaxBindings)
      contextualScope
    contextualScope
      | null captures = captured
      | otherwise = extendContextualScope ContextualIt contextualArgument captured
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
  -> Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
applyDeclarationValue identity scope callable supplied =
  runProtectedOperationWithContract
    protection genericOperationResultDecision contextuallySpecify
    [implementation, supplied] $ \actuals -> case actuals of
      [actualCallable, actualSupplied] -> do
        input <- functionArgumentValue actualSupplied
        applyFunction identity protection actualCallable input
      _ -> Right (neverValue, Nothing)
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
  -> Interpreter
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
applyCallableToCaptures identity caller interpret callable captures = case captures of
  [] -> Right callable
  [capture] -> declarationCapture capture >>= apply
  _ -> do
    values <- traverse semanticCapture captures
    let expressions = map declarationCaptureExpression captures
    supplied <- runProtectedOperation (scopeActivation caller) values
      (Right . buildAtlasMapFromValues makeAtlasMap expressions)
    apply supplied
  where
    apply = applyDeclarationValue identity caller callable
    declarationCapture (ValueCapture _ value) = Right value
    declarationCapture capture =
      case captureDeclarationArgument callable (declarationCaptureExpression capture) of
        Just declValue -> Right declValue
        Nothing -> interpret (declarationCaptureExpression capture)
    semanticCapture (ValueCapture _ value) = Right value
    semanticCapture capture = interpret (declarationCaptureExpression capture)

invokeDeclarationBranch
  :: EvaluationIdentity
  -> Scope
  -> Interpreter
  -> (Natural -> Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> ForwardedSyntax
  -> (Scope -> Resolver (Either InterpretingError))
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeDeclarationBranch identity caller interpret evaluateEntry forward resolve callable captures =
  case dependentDeclarationBranchApplication callable of
    Just (InvokeNativeDeclarationBranch slots hook)
      | length slots == length captures -> do
          prepared <- zipWithM nativeCapture slots captures
          invokeNative hook prepared
      | otherwise -> noAlternative
    _ -> applyCallableToCaptures identity caller interpret callable captures
  where
    nativeCapture slot capture = do
      prepared <- prepareStructuralDeclarationCapture forward caller slot capture
      maybe noAlternative Right prepared
    invokeNative ExpressionBlockDeclarationHook prepared = do
      (declarationScope, declarations, resultScope, yielded) <- case prepared of
        [(resultScope, result)] -> Right (resultScope, [], resultScope, result)
        [(blockScope, block), (resultScope, result)] -> do
          declarations <- capturedBlockDeclarations blockScope block
          Right (blockScope, declarations, resultScope, result)
        _ -> noAlternative
      makeEvaluatedExpressionBlockValue <$>
        closeExpressionBlockWith (resolve declarationScope) (resolve resultScope)
          declarations yielded
    capturedBlockDeclarations blockScope block = do
      let entries = blockEntries block
          (allocated, occurrenceAt) = reserveDeclarationOccurrences (length entries) blockScope
      initial <- zipWithM classify [0 ..] (zip entries (map occurrenceAt [0 ..]))
      resolveAll allocated initial
      where
        classify index (entry, occ) = case dependentDeclaration entry of
          Just decl
            | dependentDeclarationIsValid decl ->
                Right (Right (DeclarationPublication occ decl))
            | otherwise -> Left OperationHasNoEffect
          Nothing -> Right (Left (index, entry, occ))

        resolveAll baseScope slots
          | null [() | Left _ <- slots] =
              pure [publicationDeclaration pub | Right pub <- slots]
          | otherwise = do
              let resolvedPubs = [pub | Right pub <- slots]
                  tied = tieFrameDeclarations baseScope resolvedPubs
              (progressed, firstErr, nextSlots) <- pass baseScope [] tied slots
              if progressed
                then resolveAll baseScope nextSlots
                else maybe (Left OperationHasNoEffect) Left firstErr

        pass _ _ _ [] = Right (False, Nothing, [])
        pass baseScope seenRev remTied (slot : rest) = case slot of
          Right pub ->
            let (seenRev', remTied') = case remTied of
                  entry : remaining -> (entry : seenRev, remaining)
                  [] -> (seenRev, [])
            in do
              (progressed, firstErr, restSlots) <- pass baseScope seenRev' remTied' rest
              Right (progressed, firstErr, Right pub : restSlots)
          Left (index, entry, occ) ->
            let slotScope = frameLayerScopeAt baseScope seenRev remTied
            in case evaluateEntry index slotScope entry of
              Right value -> case interpretedDeclarationExpression value of
                Just decl | dependentDeclarationIsValid decl -> do
                  let pub = DeclarationPublication occ decl
                  (_, firstErr, restSlots) <- pass baseScope seenRev remTied rest
                  Right (True, firstErr, Right pub : restSlots)
                _ -> Left OperationHasNoEffect
              Left err -> do
                (progressed, restErr, restSlots) <- pass baseScope seenRev remTied rest
                Right (progressed, Just err <|> restErr, Left (index, entry, occ) : restSlots)
    blockEntries (SyntaxBoundary inner) = blockEntries inner
    blockEntries (AtlasMap entries) = entries
    blockEntries (MapSequence entries) = entries
    blockEntries entry = [entry]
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
  , preparedNameBranch :: Either InterpretingError PreparedDependentDeclaration
  , preparedNameImage :: Either InterpretingError (StringImage [InterpretedValue])
  }

declarationNameAlternatives
  :: (Natural -> Interpreter)
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> DeclarationNameAlternatives
declarationNameAlternatives evaluate = DeclarationNameAlternatives . map alternative
  where
    alternative parts =
      let prepared = prepareDependentDeclarationBranchWith evaluate parts
      in DeclarationNameAlternative
        (StringTemplate parts)
        (skeletonImage (NonEmpty.toList parts))
        prepared
        (prepared >>= prepareTemplateNameImage . preparedDeclarationTemplate)

-- | Compare the written alternatives within and across the declarations of
-- one frame. Preserve their lexical evaluators and source order.
admitDeclarationNameAlternatives
  :: [DeclarationNameAlternatives] -> Either InterpretingError [DeclarationNameEvidence]
admitDeclarationNameAlternatives declarations = do
  requireDisjointAlternatives declarations
  pure (map admittedDeclarationNameEvidence declarations)

admittedDeclarationNameEvidence :: DeclarationNameAlternatives -> DeclarationNameEvidence
admittedDeclarationNameEvidence declaration@(DeclarationNameAlternatives branches) =
  DeclarationNameEvidence (selectAdmittedDeclarationName declaration)
    (traverse preparedNameBranch branches)
    Nothing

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
    refine = case preparedNameImage left of
      Right leftImage
        | DecisionRefuted <- decideStringImageOverlap leftImage (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameImage right of
            Right rightImage -> requireDisjointDeclarationNames providers
              (decideStringImageOverlap leftImage rightImage)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameImage right of
        Right rightImage
          | DecisionRefuted <- decideStringImageOverlap (nameAlternativeSkeleton left) rightImage ->
              Right ()
        Left rightFailure
          | AmbiguousStringTemplate <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable AmbiguousStringTemplate =
      requireDisjointDeclarationNames providers DecisionUndecidable
    unavailable failure = Left failure

skeletonImage :: [StringTemplateInterpolation Expression] -> StringImage ()
skeletonImage parts = StringImage
  (pure <$> exactName)
  (concat (leadingLiterals segments))
  (concat (reverse (leadingLiterals (reverse segments))))
  [literal | Right literal <- segments, not (null literal)]
  Nothing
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
  recover DecisionRefuted (zip [0 ..] branches)
  where
    recover fallback [] = requireNameWitness fallback
    recover fallback ((branchOrdinal, alternative) : remaining)
      | DecisionRefuted <- selectStringImageMember (nameAlternativeSkeleton alternative) key =
          recover fallback remaining
      | otherwise = do
          image <- preparedNameImage alternative
          case selectStringImageMember image key of
            DecisionProved values -> do
              branch <- preparedNameBranch alternative
              pure (Just (DeclarationSourceWitness branchOrdinal branch values))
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
          body = provisionalDeclarationBody (dependentDeclarationImplementation declaration)
          seed = evaluateDeclarationDefinitionActive evaluate scoped captured resolving body
      in withDeclarationSeed (scopedDeclarationOccurrence scoped) seed resolving

provisionalDeclarationBody :: Expression -> Expression
provisionalDeclarationBody implementation = case implementation of
  FunctionApplication _ body | Just _ <- attachedFunctionSignature implementation -> body
  MapSpecification body _ | Just _ <- attachedFunctionSignature implementation -> body
  _ -> implementation

selectSeededValue :: InterpretedValue -> InterpretedValue
selectSeededValue seed = maybe seed makeFunctionValue (interpretedFunctionBody seed)

invokeSeededDeclarationBranch
  :: EvaluationIdentity
  -> Scope
  -> Interpreter
  -> Either InterpretingError InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeSeededDeclarationBranch identity caller interpret seed captures = do
  seeded <- selectSeededValue <$> seed
  if null captures || not (isFunctionFamily seeded)
    then Right seeded
    else applyCallableToCaptures identity caller interpret seeded captures

-- | Attach a lazy canonical-value injectivity proof thunk to admitted name
-- evidence for a @val@ declaration. Non-@val@ declarations carry 'Nothing'.
attachDeclarationCanonicalEvidence
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> Maybe (Either InterpretingError DeclarationCanonicalEvidence)
attachDeclarationCanonicalEvidence evaluate resolving scoped nameEvidence
  | not (scopedDependentDeclarationIsCanonicalValue scoped) = Nothing
  | otherwise = Just (prepareDeclarationCanonicalEvidence
      (\scope -> evaluateDeclarationDefinitionActive evaluate scoped scope resolving)
      (evaluateCanonicalWitnessPayload evaluate resolving scoped)
      scoped
      nameEvidence)

requireDeclarationCanonicalEvidence
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Either InterpretingError DeclarationCanonicalEvidence
requireDeclarationCanonicalEvidence evaluate resolving scoped admitted
  | null resolving
  , Just evidenceEither <- admitted >>= declarationCanonicalEvidence = evidenceEither
  | otherwise = do
      let familyCaptured = scopedDependentDeclarationFamilyScope scoped
          seededResolving = withDeclarationProvisionalSeed evaluate scoped resolving
          alternatives = declarationNameAlternatives
            (evaluateDeclarationSchema evaluate familyCaptured seededResolving)
            (scopedIdentifierBranches scoped)
      requireDisjointAlternatives [alternatives]
      let freshEvidence = admittedDeclarationNameEvidence alternatives
      prepareDeclarationCanonicalEvidence
        (\scope -> evaluateDeclarationDefinitionActive evaluate scoped scope resolving)
        (evaluateCanonicalWitnessPayload evaluate resolving scoped)
        scoped
        freshEvidence

evaluateCanonicalWitnessPayload
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DeclarationSourceWitness
  -> Either InterpretingError InterpretedValue
evaluateCanonicalWitnessPayload evaluate resolving scoped (DeclarationSourceWitness _ branch values) =
  case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue payload) ->
      case values of
        [] -> Right payload
        _ | isFunctionFamily payload -> do
              let captured = scopedDependentDeclarationScope scoped
              supplied <- makeArgumentativeMap values
              applyDeclarationValue (scopeChildEvaluationIdentity 0 captured)
                captured payload supplied
          | otherwise -> Right payload
    Just _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Nothing -> case scopedDependentDeclarationValue scoped of
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      Just declaration -> do
        let captures = preparedDeclarationCaptures branch
            template = preparedDeclarationTemplate branch
            implementation = dependentDeclarationImplementation declaration
        prepared <- prepareDependentSlotWitnesses captures values
        evaluateDependentDeclarationPayload evaluate
          scoped resolving
          implementation captures
          (preparedDependentSlotValues prepared)
          (preparedDependentSlotBindings prepared) [] template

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
  | not (scopedDependentDeclarationIsCanonicalValue scoped) = Right payload
  | [_] <- scopedIdentifierBranches scoped
  , null (preparedDeclarationCaptures (sourceWitnessBranch witness))
  , null (sourceWitnessValues witness) = do
      name <- projectDeclarationSourceName witness
      let canonicalWitness = DeclarationCanonicalWitness
            (scopedDeclarationOccurrence scoped)
            witness
            (SimpleIdentifierString name)
      pure (withCanonicalValueWitness canonicalWitness payload)
  | otherwise = do
      canonical <- requireDeclarationCanonicalEvidence evaluate resolving scoped admitted
      name <- canonicalProjectName canonical witness
      let canonicalWitness = DeclarationCanonicalWitness
            (scopedDeclarationOccurrence scoped)
            witness
            (SimpleIdentifierString name)
      pure (withCanonicalValueWitness canonicalWitness payload)

evaluateDeclarationDefinitionActive
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> Scope
  -> ResolutionStack
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateDeclarationDefinitionActive evaluate scoped captured resolving expressionValue =
  resolveInferredEitherAlias <$>
    evaluate (Just scoped)
      (scopeChildEvaluationIdentity 1 captured)
      captured resolving expressionValue

resolveInferredEitherAlias :: InterpretedValue -> InterpretedValue
resolveInferredEitherAlias value =
  case stripOuterIdentifierType value of
    Right underlying
      | interpretedValueKind underlying == EitherValueKind -> underlying
    _ -> value

invokeSelectedDeclarationApplication
  :: DeclarationInterpreter
  -> EvaluationIdentity
  -> ResolutionStack
  -> Scope
  -> Interpreter
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeSelectedDeclarationApplication evaluate identity resolving caller interpret
    reference selected targets captures =
  case declarationOccurrenceSeed (scopedDeclarationOccurrence scoped) resolving of
    Just seed -> invokeSeededDeclarationBranch identity caller interpret seed captures
    Nothing -> do
      let seededResolving = withDeclarationProvisionalSeed evaluate scoped resolving
      prepared <- prepareSelectedDeclarationBranch evaluate seededResolving selected targets
      let slots = preparedDeclarationCaptures prepared
          apply branch bindings arguments = do
            callable <- selectedDeclarationBranchValue evaluate resolving reference selected branch bindings
            invokeDeclarationBranch identity caller interpret evaluateEntry forward resolve callable arguments
          evaluateEntry index entryScope entry =
            evaluate Nothing (childEvaluationIdentity index identity) entryScope resolving entry
          select = selectDependentDeclarationMember evaluate resolving
          resolve = closureResolver (selectClosureDeclaration select)
          forward = selectForwardedDeclarationSyntax select caller
      case scopedDependentDeclarationValue scoped of
        Just _ | length slots == length captures -> do
          let capturedSlots = zip slots captures
          structural <- traverse (uncurry (prepareStructuralDeclarationCapture forward caller)) capturedSlots
          let classify ((slot, capture), mStructural) = case mStructural of
                Just (_, expressionValue)
                  | isDeclarationExpressionTarget (preparedDependentSlotTarget slot)
                  , Just decl <- dependentDeclaration expressionValue ->
                      Right (slot, ValueCapture expressionValue (makeDeclarationExpressionValue decl))
                Just (origin, expressionValue) ->
                  Left (slot, origin, expressionValue)
                Nothing ->
                  Right (slot, capture)
              classified = map classify (zip capturedSlots structural)
              structuralArguments = [entry | Left entry <- classified]
              semanticArguments = [entry | Right entry <- classified]
          case structuralArguments of
            [] -> apply prepared [] (map snd semanticArguments)
            _ -> do
              let branch = prepared { preparedDeclarationCaptures = map fst semanticArguments }
                  syntaxBindings =
                    [ DependentDeclarationBinding (literalIdentifierExpression (SimpleIdentifierString name))
                        [] (BoundDeclarationSyntax origin expressionValue)
                    | (slot, origin, expressionValue) <- structuralArguments
                    , Just name <- [preparedDependentSlotName slot]
                    ]
              apply branch syntaxBindings (map snd semanticArguments)
        _ -> apply prepared [] captures
  where
    scoped = scopedDependentDeclarationBranchDeclaration selected

evaluateSelectedDeclarationBranch
  :: DeclarationInterpreter
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> Either InterpretingError InterpretedValue
evaluateSelectedDeclarationBranch evaluate resolving reference selected targets =
  case declarationOccurrenceSeed (scopedDeclarationOccurrence scoped) resolving of
    Just seed -> selectSeededValue <$> seed
    Nothing -> do
      let seededResolving = withDeclarationProvisionalSeed evaluate scoped resolving
      prepared <- prepareSelectedDeclarationBranch evaluate seededResolving selected targets
      selectedDeclarationBranchValue evaluate resolving reference selected prepared []
  where
    scoped = scopedDependentDeclarationBranchDeclaration selected

prepareSelectedDeclarationBranch
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> Either InterpretingError PreparedDependentDeclaration
prepareSelectedDeclarationBranch evaluate resolving selected targets =
  prepareDependentDeclarationBranchWith
    (\index expression -> case drop (fromIntegral index) targets of
      Just target : _ -> Right target
      _ -> evaluate Nothing (scopeChildEvaluationIdentity index familyCaptured)
        familyCaptured resolving expression)
    (dependentDeclarationBranchTemplate (scopedDependentDeclarationBranchValue selected))
  where
    familyCaptured = scopedDependentDeclarationFamilyScope
      (scopedDependentDeclarationBranchDeclaration selected)

selectedDeclarationBranchValue
  :: DeclarationInterpreter
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
selectedDeclarationBranchValue evaluate resolving reference selected prepared syntaxBindings = do
  let scoped = scopedDependentDeclarationBranchDeclaration selected
      admitted = scopedDependentDeclarationBranchEvidence selected
      branchOrdinal = fromIntegral
        (dependentDeclarationBranchOrdinal (scopedDependentDeclarationBranchValue selected))
  case scopedDependentDeclarationValue scoped of
    Just declaration -> do
      let implementation = dependentDeclarationImplementation declaration
          template = preparedDeclarationTemplate prepared
      if null (preparedDeclarationCaptures prepared)
        then do
          raw <- evaluateDependentDeclarationPayload evaluate scoped resolving
            implementation [] [] [] syntaxBindings template
          attachCanonicalWitness evaluate resolving scoped admitted
            (DeclarationSourceWitness branchOrdinal prepared []) raw
        else makeDeclarationFamilyFunction evaluate resolving scoped admitted branchOrdinal
          implementation (DeclarationBranchExpression reference) prepared syntaxBindings
    Nothing -> do
      implementation <- maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right (scopedDependentDeclarationEvaluatedImplementation scoped)
      case (preparedDeclarationCaptures prepared, implementation) of
        ([], InterpretedDependentDeclarationValue payload) ->
          attachCanonicalWitness evaluate resolving scoped admitted
            (DeclarationSourceWitness branchOrdinal prepared []) payload
        _ -> pure (preparedDeclarationValue prepared implementation)

makeDeclarationFamilyFunction
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Natural
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
makeDeclarationFamilyFunction evaluate resolving scoped admitted branchOrdinal
    implementation source branch syntaxBindings = do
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
      unwrapSlot slot val = case preparedDependentSlotName slot of
        Just _ -> snd (suppliedArgumentValue val)
        Nothing -> val
      invoke _ _ prepared = do
        slotValues <- maybe
          (Left (OverloadError OverloadNoMatch))
          Right
          (functionPreparedSlotValues prepared)
        raw <- evaluateDependentDeclarationPayload evaluate
          scoped resolving
          implementation
          captures slotValues (functionPreparedBindings prepared) syntaxBindings template
        let rawValues = zipWith unwrapSlot captures slotValues
            witness = DeclarationSourceWitness branchOrdinal branch rawValues
        payload <- attachCanonicalWitness evaluate resolving scoped admitted witness raw
        pure (EvaluatedFunctionInvocation payload Nothing)
  domain <- argumentSchemaDomain schema
  let fnVal = makeFunctionValue
        (EvaluatedFunction
          domain
          anyTypeValue
          (Just template)
          Nothing
          (makeFunctionSource (makeClosedExpression [] source))
          (Just prepare)
          (Just invoke)
          False)
  if scopedDependentDeclarationIsCanonicalValue scoped
    then
      let lazyProof = do
            canonical <- requireDeclarationCanonicalEvidence evaluate resolving scoped admitted
            pure (FunctionInverseProved
              (declarationCanonicalInverse (scopedDeclarationOccurrence scoped) canonical
                (evaluateCanonicalWitnessPayload evaluate resolving scoped)))
      in pure (withFunctionInverse lazyProof fnVal)
    else pure fnVal

selectEvaluatedDeclarationMember
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> Maybe DeclarationNameEvidence
  -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectEvaluatedDeclarationMember evaluate resolving scoped implementation admitted name =
  fmap concreteMember <$> selectDeclarationName evaluate
    (scopedDependentDeclarationFamilyScope scoped) resolving
    admitted name (scopedIdentifierBranches scoped)
  where
    concreteMember witness@(DeclarationSourceWitness _ branch values) =
      case (implementation, values) of
        (InterpretedDependentDeclarationValue payload, []) ->
          NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted witness payload
        (_, []) ->
          pure (selectedDeclarationMember name branch implementation)
        (InterpretedDependentDeclarationValue payload, _)
          | isFunctionFamily payload -> do
              let captured = scopedDependentDeclarationScope scoped
              supplied <- makeArgumentativeMap values
              result <- applyDeclarationValue (scopeChildEvaluationIdentity 0 captured)
                captured payload supplied
              NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted witness result
          | otherwise ->
              NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted witness payload
        _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Demand one already selected declaration at an explicit runtime boundary.
-- Its original lexical scope still owns schema and implementation evaluation.
evaluateScopedDeclarationValue
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> String
  -> Either InterpretingError InterpretedValue
evaluateScopedDeclarationValue evaluate scoped name = do
  selection <- selectDependentDeclarationMember evaluate [] scoped Nothing name
  maybe (Left (UnknownIdentifier name)) (fmap namedMemberValue) selection

-- | Prepare a name match and retain its payload computation until the caller
-- has resolved competing declarations.
selectDependentDeclarationMember
  :: DeclarationInterpreter
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectDependentDeclarationMember evaluate resolving scoped admitted name =
  case scopedDependentDeclarationImplementation scoped of
    BoundGenericWitness names witness ->
      Right (if genericNameMember name names then Just (Right (NamedMember name witness)) else Nothing)
    _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
      Just implementation ->
        selectEvaluatedDeclarationMember evaluate resolving scoped implementation admitted name
      Nothing -> case scopedDependentDeclarationValue scoped of
        Nothing -> Right Nothing
        Just declaration -> sourceMember declaration
  where
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    sourceMember declaration = do
      let seeded = withDeclarationProvisionalSeed evaluate scoped resolving
      selected <- selectDeclarationName evaluate familyCaptured seeded admitted name
        (scopedIdentifierBranches scoped)
      pure (evaluateSelection declaration <$> selected)
    evaluateSelection declaration witness =
      evaluateDependentDeclarationMember evaluate
        scoped resolving admitted declaration witness name

prepareDependentDeclarationBranches
  :: DeclarationInterpreter
  -> Scope
  -> ResolutionStack
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> Either InterpretingError
      [PreparedDependentDeclaration]
prepareDependentDeclarationBranches evaluate captured resolving =
  traverse (prepareDependentDeclarationBranch evaluate captured resolving)

prepareDependentDeclarationBranch
  :: DeclarationInterpreter
  -> Scope
  -> ResolutionStack
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranch evaluate captured resolving =
  prepareDependentDeclarationBranchWith (evaluateDeclarationSchema evaluate captured resolving)

evaluateDeclarationSchema :: DeclarationInterpreter -> Scope -> ResolutionStack -> Natural -> Interpreter
evaluateDeclarationSchema evaluate captured resolving index =
  evaluate Nothing (scopeChildEvaluationIdentity index captured) captured resolving

selectDeclarationName
  :: DeclarationInterpreter
  -> Scope
  -> ResolutionStack
  -> Maybe DeclarationNameEvidence
  -> String
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> Either InterpretingError (Maybe DeclarationSourceWitness)
selectDeclarationName evaluate captured resolving admitted name branches = do
  recover <- maybe prepare (Right . declarationNameSelector) admitted
  recover name
  where
    prepare = prepareDeclarationNameImage (declarationNameAlternatives
      (evaluateDeclarationSchema evaluate captured resolving) branches)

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
      seeded <- selectSeededValue <$> seed
      if null values || not (isFunctionFamily seeded)
        then Right (NamedMember name seeded)
        else do
          let captured = scopedDependentDeclarationScope scoped
          supplied <- makeArgumentativeMap values
          NamedMember name <$> applyDeclarationValue (scopeChildEvaluationIdentity 0 captured)
            captured seeded supplied
    Nothing -> do
      prepared <- prepareDependentSlotWitnesses evaluatedCaptures values
      raw <- evaluateDependentDeclarationPayload evaluate
        scoped resolving implementation evaluatedCaptures
        (preparedDependentSlotValues prepared)
        (preparedDependentSlotBindings prepared) [] template
      NamedMember name <$> attachCanonicalWitness evaluate resolving scoped admitted witness raw
  where
    evaluatedCaptures = preparedDeclarationCaptures branch
    template = preparedDeclarationTemplate branch
    implementation = dependentDeclarationImplementation declaration

evaluateDependentDeclarationPayload
  :: DeclarationInterpreter
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(String, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateDependentDeclarationPayload evaluate scoped resolving =
  evaluateDeclarationPayload evaluateDefinition (scopedDependentDeclarationScope scoped)
  where
    evaluateDefinition scope = evaluateDeclarationDefinitionActive evaluate scoped scope resolving

selectedDeclarationMember
  :: String
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> NamedMember
selectedDeclarationMember name branch implementation =
  NamedMember name (preparedDeclarationValue branch implementation)

preparedDeclarationValue
  :: PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> InterpretedValue
preparedDeclarationValue branch implementation =
  case (captures, implementation) of
    ([], InterpretedDependentDeclarationValue payload) -> payload
    _ -> makeDependentDeclarationBranchValue
      (EvaluatedDependentDeclarationBranch
        (preparedDeclarationTemplate branch)
        captures
        implementation)
  where
    captures = preparedDeclarationCaptures branch
