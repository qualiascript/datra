-- | Branch invocation, declaration-family callable construction, and lexical
-- member selection over 'EvalM' with strictly non-empty lookup keys.
module Evaluation.Declaration.Invoke
  ( invokeSelectedDeclarationApplication
  , evaluateSelectedDeclarationBranch
  , evaluatePreparedSourceBranch
  , evaluatePreparedValueBranch
  , evaluateSingletonDeclarationValue
  , selectDependentDeclarationMember
  , selectDependentDeclarationContract
  , captureSelectMember
  , evaluateDeclarationValueMember
  ) where

import Control.Monad.Trans.State.Strict (StateT (..), runStateT)
import Data.Bifunctor (first)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import DatraLanguage.AST
  ( BranchIndex
  , DeclarationBranchReference
  , Expression (..)
  )
import DatraLanguage.DependentDeclaration
  ( BranchCaptureGroup
  , DependentDeclarationBranch
  , ShadowingProtection (..)
  , dependentDeclaration
  , dependentDeclarationBranchOrdinal
  , foldBlockEntry
  , traverseBranchCaptureGroupWith
  )
import DatraLanguage.SlotIndex (atSlot, zeroSlot, zipExact)
import DatraTypes
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , EvalM
  , askDeclarationSeed
  , askScope
  , captureEval
  , collectInlineBindingsM
  , declarationCaptureExpression
  , deferEval
  , evalExpression
  , isResolvingHeadM
  , liftEitherEval
  , throwEval
  , withEvalIdentity
  , withEvalScope
  , withFreshResolution
  )
import DatraTypes.Scope
  ( BlockDeclarationModifiers (..)
  , DependentDeclarationBinding
  , Scope
  , ScopedDependentDeclaration
  , protectionAnnotation
  , scopedDeclarationEvidence
  , scopedDeclarationOccurrence
  )
import Evaluation.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration
  ( MemberDemand (..)
  , PayloadCaptureEntry
  , applyDeclarationCallableToValues
  , applyDeclarationValue
  , branchPayloadInput
  , captureDeclarationArgument
  , captureDeclarationSchema
  , emptyPayloadInput
  , evaluateDeclarationPayload
  , evaluateSourceWitnessPayload
  , groupedPayloadInput
  , payloadSourceWitness
  , prepareDependentDeclarationBranch
  , prepareSelectedDeclarationBranch
  , preparedDeclarationValue
  , semanticPayloadEntry
  , syntaxPayloadEntry
  )
import Evaluation.Declaration.Admission (admitSingleDeclaration)
import Evaluation.Declaration.Canonical
  ( attachCanonicalWitness
  , requireDeclarationCanonicalEvidence
  )
import Evaluation.Expression.Block (constructExpressionBlock)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (withProtectedScope, withProtectedScopeContainer)
import Evaluation.Expression.Recursion (staticDeclarationPrimitiveBodyKind)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , bindSyntaxSlot
  , contextualTargetNonEmpty
  , declarationIsCanonicalValue
  , extendParameterBindings
  , occurrenceEvaluationIdentity
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationHead
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationSource
  , scopedIdentifierBranches
  )
import Evaluation.Scope.Contextual (evaluateContextualBinding)
import Evaluation.Scope.Lookup
  ( SelectMember (..)
  , SelectedMember (..)
  , selectForwardedDeclarationSyntax
  )
import Evaluation.Scope.Refinement (evaluateShortCircuitBoolCaptures)

type ForwardedSyntax = Expression -> Either InterpretingError (Maybe (Scope, Expression))

applyCallableToCaptures
  :: InterpretedValue
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
applyCallableToCaptures callable captures = do
  caller <- askScope
  let apply = applyDeclarationValue caller callable
      declarationCapture (ValueCapture _ value) = pure value
      declarationCapture capture =
        case captureDeclarationArgument callable (declarationCaptureExpression capture) of
          Just declValue -> pure declValue
          Nothing -> evalExpression (declarationCaptureExpression capture)
      semanticCapture (ValueCapture _ value) = pure value
      semanticCapture capture = evalExpression (declarationCaptureExpression capture)
  case captures of
    [] -> pure callable
    [capture] -> declarationCapture capture >>= apply
    _ -> do
      values <- traverse semanticCapture captures
      let expressions = map declarationCaptureExpression captures
      supplied <- withProtectedScope values
        (pure . buildAtlasMapFromValues makeAtlasMap expressions)
      apply supplied

invokeDeclarationBranch
  :: ForwardedSyntax
  -> SelectMember
  -> InterpretedValue
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
invokeDeclarationBranch forward select callable captures = do
  caller <- askScope
  let nativeCapture slot capture = do
        prepared <- liftEitherEval (prepareStructuralDeclarationCapture forward caller slot capture)
        maybe noAlternative pure prepared
      invokeNative ExpressionBlockDeclarationHook prepared =
        constructExpressionBlock select prepared
      noAlternative = throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  case interpretedNativeDeclarationHook callable of
    Just (slots, hook)
      | Just pairs <- zipExact slots captures -> do
          prepared <- traverse (uncurry nativeCapture) pairs
          invokeNative hook prepared
      | otherwise -> noAlternative
    Nothing -> applyCallableToCaptures callable captures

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

invokeSeededDeclarationBranch
  :: Either InterpretingError InterpretedValue
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
invokeSeededDeclarationBranch seed captures = do
  seeded <- liftEitherEval seed
  if null captures || not (isFunctionFamily seeded)
    then pure seeded
    else applyCallableToCaptures seeded captures

data DirectBranchArg
  = DirectSemanticArg !PreparedDependentSlot !InterpretedValue
  | DirectSyntaxArg !PreparedDependentSlot !InterpretedValue

directArgValue :: DirectBranchArg -> InterpretedValue
directArgValue (DirectSemanticArg _ val) = val
directArgValue (DirectSyntaxArg _ val) = val

withDirectArgValue :: DirectBranchArg -> InterpretedValue -> DirectBranchArg
withDirectArgValue (DirectSemanticArg slot _) val = DirectSemanticArg slot val
withDirectArgValue (DirectSyntaxArg slot _) val = DirectSyntaxArg slot val

prepareDirectArg
  :: DirectBranchArg
  -> Either InterpretingError PayloadCaptureEntry
prepareDirectArg (DirectSemanticArg slot val) =
  semanticPayloadEntry <$> prepareDependentSlotCapture slot val
prepareDirectArg (DirectSyntaxArg slot val) =
  syntaxPayloadEntry <$> prepareDependentSlotWitness slot val

invokeSelectedDeclarationApplication
  :: DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe PreparedDependentSlot]
  -> [DeclarationCapture]
  -> EvalM InterpretedValue
invokeSelectedDeclarationApplication reference selected targets captures = do
  caller <- askScope
  let scoped = scopedDependentDeclarationBranchDeclaration selected
      branch = scopedDependentDeclarationBranchValue selected
  mSeed <- askDeclarationSeed (scopedDeclarationOccurrence scoped)
  case mSeed of
    Just seed -> invokeSeededDeclarationBranch seed captures
    Nothing -> case (staticDeclarationPrimitiveBodyKind scoped, captures) of
      (Just ShortCircuitAndBody, [leftCap, rightCap]) ->
        evaluateShortCircuitBoolCaptures AssumeTrue leftCap rightCap
      (Just ShortCircuitOrBody, [leftCap, rightCap]) ->
        evaluateShortCircuitBoolCaptures AssumeFalse leftCap rightCap
      _ -> do
        prepared <- prepareSelectedDeclarationBranch selected targets
        select <- captureSelectMember
        let slots = preparedDeclarationCaptures prepared
            forward = selectForwardedDeclarationSyntax select caller
        case scopedDependentDeclarationSource scoped of
          Just (maybeAnn, implementation) | Just pairs <- zipExact slots captures -> do
            ((syntaxBindings, groupedArgs), _) <- runStateT
              (traverseBranchCaptureGroupWith (classifyLeaf forward caller) isolateSiblings branch pairs)
              []
            evaluateDirectBranchApplication scoped
              caller (dependentDeclarationBranchOrdinal branch)
              maybeAnn implementation prepared syntaxBindings groupedArgs
          _ -> do
            callable <- selectedDeclarationBranchValue caller reference selected prepared slots []
            invokeDeclarationBranch forward select callable captures
  where
    isolateSiblings members = StateT $ \entryBindings -> do
      results <- traverse (\member -> fst <$> runStateT member entryBindings) members
      pure (results, entryBindings)

    classifyLeaf forward caller (slot, capture) = StateT $ \ambientBindings -> do
      let activeCaller = extendParameterBindings ambientBindings caller
          target = preparedDependentSlotTarget slot
      case syntaxCaptureCategory target of
        Just cat -> do
          mStructural <- liftEitherEval
            (prepareStructuralDeclarationCapture forward activeCaller slot capture)
          case mStructural of
            Just (origin, expressionValue) ->
              let origin' = extendParameterBindings ambientBindings origin
                  synBinding =
                    [ bindSyntaxSlot (preparedDependentSlotHead slot) name origin' expressionValue
                    | Just name <- [preparedDependentSlotName slot]
                    ]
                  positional = case cat of
                    ExpressionAST ->
                      Just (DirectSyntaxArg slot (makeSyntaxExpressionValue origin' expressionValue))
                    _ -> Nothing
              in pure ((synBinding, positional), ambientBindings)
            Nothing -> evalSemanticLeaf activeCaller ambientBindings slot capture
        Nothing
          | Just elemTarget <- syntaxListElement target
          , syntaxCaptureCategory elemTarget == Just ExpressionAST -> do
              mStructural <- liftEitherEval
                (prepareStructuralDeclarationCapture forward activeCaller slot capture)
              case mStructural of
                Just (origin, expressionValue) ->
                  let origin' = extendParameterBindings ambientBindings origin
                      packed = packSyntaxExpressionList origin' expressionValue
                  in pure (([], Just (DirectSyntaxArg slot packed)), ambientBindings)
                Nothing -> evalSemanticLeaf activeCaller ambientBindings slot capture
          | isDeclarationExpressionTarget target -> do
              mStructural <- liftEitherEval
                (prepareStructuralDeclarationCapture forward activeCaller slot capture)
              case mStructural of
                Just (_, expressionValue)
                  | Just decl <- dependentDeclaration expressionValue ->
                      pure
                        ( ([], Just (DirectSemanticArg slot (makeDeclarationExpressionValue decl)))
                        , ambientBindings
                        )
                _ -> evalSemanticLeaf activeCaller ambientBindings slot capture
          | otherwise -> evalSemanticLeaf activeCaller ambientBindings slot capture

    packSyntaxExpressionList origin expressionValue =
      let rawItems = extractListItems expressionValue
          wrapped = map (makeSyntaxExpressionValue origin) rawItems
      in coalizeValue (buildAtlasMapFromValues makeAtlasMap rawItems wrapped)
      where
        extractListItems (CoalizedMap items) = items
        extractListItems (AtlasMap items) = items
        extractListItems (MapConcatenation left right) =
          extractListItems left <> extractListItems right
        extractListItems single = [single]

    evalSemanticLeaf activeCaller ambientBindings slot capture = do
      (val, collected) <- case capture of
        ValueCapture _ value -> pure (value, [])
        SourceCapture expr -> withEvalScope activeCaller
          (collectInlineBindingsM (evalExpression expr))
      pure (([], Just (DirectSemanticArg slot val)), ambientBindings <> collected)

-- | Validate, scope-authorize, and evaluate a source declaration branch over
-- its opaque 'BranchCaptureGroup' arguments without constructing a throwaway
-- closure or re-aligning masks.
evaluateDirectBranchApplication
  :: ScopedDependentDeclaration
  -> Scope
  -> BranchIndex
  -> Maybe Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> BranchCaptureGroup DirectBranchArg
  -> EvalM InterpretedValue
evaluateDirectBranchApplication scoped caller branchOrdinal
    maybeAnn implementation prepared syntaxBindings groupedArgs =
  withProtectedScopeContainer directArgValue withDirectArgValue groupedArgs $ \authorized -> do
    preparedGroup <- liftEitherEval (traverse prepareDirectArg authorized)
    let payloadInput = groupedPayloadInput preparedGroup syntaxBindings
    raw <- evaluateDeclarationPayload DemandMemberValue scoped (Just caller)
      maybeAnn implementation payloadInput (preparedDeclarationTemplate prepared)
    attachCanonicalWitness scoped
      (payloadSourceWitness branchOrdinal prepared payloadInput) raw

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
      branch = scopedDependentDeclarationBranchValue selected
      branchOrdinal = dependentDeclarationBranchOrdinal branch
  case scopedDependentDeclarationSource scoped of
    Just (maybeAnn, implementation) ->
      evaluatePreparedSourceBranchWithGroup scoped absentScope branchOrdinal
        (Just branch) maybeAnn implementation
        (DeclarationBranchApplication reference [])
        prepared remainingSlots syntaxBindings
    Nothing -> do
      implementation <- liftEitherEval $
        maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          Right (scopedDependentDeclarationEvaluatedImplementation scoped)
      evaluatePreparedValueBranch scoped branchOrdinal prepared implementation

-- | Single shared branch evaluator for both direct selection and descriptor
-- projections: 0 remaining captures evaluate directly and attach canonical
-- witness; parameterized branches construct the family function.
evaluatePreparedSourceBranch
  :: ScopedDependentDeclaration
  -> Scope
  -> BranchIndex
  -> Maybe Expression
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> EvalM InterpretedValue
evaluatePreparedSourceBranch scoped absentScope branchOrdinal
    maybeAnnotation implementation source prepared remainingSlots syntaxBindings =
  evaluatePreparedSourceBranchWithGroup scoped absentScope branchOrdinal
    Nothing maybeAnnotation implementation source prepared remainingSlots syntaxBindings

evaluatePreparedSourceBranchWithGroup
  :: ScopedDependentDeclaration
  -> Scope
  -> BranchIndex
  -> Maybe DependentDeclarationBranch
  -> Maybe Expression
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [PreparedDependentSlot]
  -> [DependentDeclarationBinding]
  -> EvalM InterpretedValue
evaluatePreparedSourceBranchWithGroup scoped absentScope branchOrdinal
    maybeBranch maybeAnnotation implementation source prepared remainingSlots syntaxBindings =
  case (prepared, remainingSlots) of
    (_, []) -> do
      raw <- evaluateDeclarationPayload DemandMemberValue scoped (Just absentScope)
        maybeAnnotation implementation
        (emptyPayloadInput syntaxBindings)
        (preparedDeclarationTemplate prepared)
      attachCanonicalWitness scoped
        (DeclarationSourceWitness branchOrdinal prepared []) raw
    (ParameterizedDeclarationBranch _ template, firstSlot : rest) ->
      makeDeclarationFamilyFunction scoped absentScope branchOrdinal maybeBranch
        maybeAnnotation implementation source (ParameterizedDeclarationBranch (firstSlot :| rest) template)
        syntaxBindings
    (LiteralDeclarationBranch _, _) -> throwEval (OverloadError OverloadNoMatch)

evaluatePreparedValueBranch
  :: ScopedDependentDeclaration
  -> BranchIndex
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> EvalM InterpretedValue
evaluatePreparedValueBranch scoped branchOrdinal prepared implementation =
  case (prepared, implementation) of
    (LiteralDeclarationBranch _, InterpretedDependentDeclarationValue payload) ->
      attachCanonicalWitness scoped
        (DeclarationSourceWitness branchOrdinal prepared []) payload
    _ -> pure (preparedDeclarationValue prepared implementation)

makeDeclarationFamilyFunction
  :: ScopedDependentDeclaration
  -> Scope
  -> BranchIndex
  -> Maybe DependentDeclarationBranch
  -> Maybe Expression
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> EvalM InterpretedValue
makeDeclarationFamilyFunction scoped absentScope branchOrdinal maybeBranch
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
  invoke <- captureEval $ \(callId, prepared) -> withEvalIdentity callId $ do
    let rawValues = matchedSlotValues (functionPreparedBindings prepared)
    preparedCaps <- liftEitherEval (prepareDependentSlotWitnessCaptures captures rawValues)
    raw <- evaluateDeclarationPayload
      DemandMemberValue scoped (Just absentScope)
      maybeAnnotation implementation
      (branchPayloadInput maybeBranch preparedCaps syntaxBindings)
      template
    let witness = DeclarationSourceWitness branchOrdinal branch rawValues
    payload <- attachCanonicalWitness scoped witness raw
    pure (EvaluatedFunctionInvocation payload Nothing)
  domain <- liftEitherEval (argumentSchemaDomain schema)
  lazyInverse <- if declarationIsCanonicalValue scoped
    then Just <$> deferEval (FunctionInverseProved . declarationCanonicalInverse
           <$> requireDeclarationCanonicalEvidence scoped)
    else pure Nothing
  pure (makeTemplateCallableValue domain anyTypeValue (Just template) (Just prepare)
    (Just source) (\callId _ p -> invoke (callId, p)) lazyInverse)

selectEvaluatedDeclarationMember
  :: ScopedDependentDeclaration
  -> ShadowingProtection InterpretedValue
  -> EvaluatedDependentDeclarationImplementation
  -> Strings.NonEmptyDatraString
  -> EvalM (Maybe SelectedMember)
selectEvaluatedDeclarationMember scoped protection implementation name = do
  selected <- selectDeclarationName scoped name
  case selected of
    Nothing -> pure Nothing
    Just witness -> do
      let label = Strings.nonEmptyStringToText name
      valueDemand <- lazyMember <$> deferEval (concreteValue label witness)
      let contractDemand = case protection of
            UnprotectedDeclaration -> Nothing
            ProtectedDeclaration Nothing -> Just valueDemand
            ProtectedDeclaration (Just annVal) ->
              Just (lazyMember (Right (NamedMember label annVal)))
      pure (Just (SelectedMember valueDemand contractDemand))
  where
    concreteValue label witness@(DeclarationSourceWitness _ branch values) =
      case (implementation, values) of
        (InterpretedDependentDeclarationValue payload, _) -> do
          result <- applyDeclarationCallableToValues
            (scopedDependentDeclarationScope scoped) payload values
          NamedMember label <$> attachCanonicalWitness scoped witness result
        (_, []) ->
          pure (NamedMember label (preparedDeclarationValue branch implementation))
        _ -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Demand a 0-capture singleton literal declaration directly at an explicit
-- runtime boundary (such as module preparation) without string re-lookup.
evaluateSingletonDeclarationValue
  :: ScopedDependentDeclaration
  -> EvalM (Maybe InterpretedValue)
evaluateSingletonDeclarationValue scoped
  | not (scopedDeclarationHasNoCaptures scoped) = pure Nothing
  | otherwise = withFreshResolution $ case scopedIdentifierBranches scoped of
      [branch] -> do
        prepared <- case scopedDeclarationEvidence scoped >>= atSlot zeroSlot . declarationPreparedBranches of
          Just cached -> liftEitherEval cached
          Nothing -> prepareDependentDeclarationBranch scoped branch
        case prepared of
          LiteralDeclarationBranch _ -> case scopedDeclarationBinding scoped of
            BoundParameterBinding _ _ value -> pure (Just value)
            ContextualDeclarationBinding _ target chain ->
              Just <$> liftEitherEval (evaluateContextualBinding target chain)
            EvaluatedDeclarationBinding _ _ implementation ->
              Just <$> evaluatePreparedValueBranch scoped zeroSlot prepared implementation
            SourceDeclarationBinding {} ->
              case scopedDependentDeclarationSource scoped of
                Just (maybeAnn, implementation) ->
                  Just <$> evaluatePreparedSourceBranch scoped
                    (scopedDependentDeclarationScope scoped) zeroSlot
                    maybeAnn
                    implementation
                    (maybe (AtlasMap []) id (scopedDependentDeclarationHead scoped))
                    prepared [] []
                Nothing -> pure Nothing
            BoundSyntaxBinding writtenHead _ capturedSyntax implementation ->
              Just <$> evaluatePreparedSourceBranch scoped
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
  -> Strings.NonEmptyDatraString
  -> EvalM (Maybe SelectedMember)
selectDependentDeclarationMember scoped name =
  withEvalIdentity (occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped)) $
    let label = Strings.nonEmptyStringToText name
    in case scopedDeclarationBinding scoped of
      BoundParameterBinding _ binder value ->
        pure (if identifierMember label (binderNameLanguage binder)
          then Just (SelectedMember (lazyMember (Right (NamedMember label value))) Nothing)
          else Nothing)
      ContextualDeclarationBinding role target chain ->
        pure $ if name == contextualTargetNonEmpty role target
          then Just (SelectedMember (lazyMember (NamedMember label <$> evaluateContextualBinding target chain)) Nothing)
          else Nothing
      BoundSyntaxBinding _ binder capturedSyntax implementation ->
        if identifierMember label (binderNameLanguage binder)
          then do
            demand <- lazyMember <$> deferEval
              (NamedMember label <$> withEvalScope capturedSyntax (evalExpression implementation))
            pure (Just (SelectedMember demand Nothing))
          else pure Nothing
      EvaluatedDeclarationBinding _ mods implementation ->
        selectEvaluatedDeclarationMember scoped
          (declProtection mods) implementation name
      SourceDeclarationBinding entry ->
        foldBlockEntry (\_ mods implementation -> do
          selected <- selectDeclarationName scoped name
          case selected of
            Nothing -> pure Nothing
            Just witness -> do
              let maybeAnn = protectionAnnotation (declProtection mods)
              valueDemand <- lazyMember <$> deferEval
                (evaluateDependentDeclarationMember DemandMemberValue scoped maybeAnn implementation witness label)
              contractDemand <- case declProtection mods of
                UnprotectedDeclaration -> pure Nothing
                ProtectedDeclaration Nothing -> pure (Just valueDemand)
                ProtectedDeclaration (Just annExpr) ->
                  Just . lazyMember <$> deferEval
                    (evaluateDependentDeclarationMember DemandProtectionAnnotation scoped (Just annExpr) implementation witness label)
              pure (Just (SelectedMember valueDemand contractDemand)))
          entry
      CapturePlaceholderBinding {} -> pure Nothing

-- | Select only a @def@ declaration's lazy shadowing-contract demand, skipping
-- unprotected declarations in O(1) without forcing their name schemas.
selectDependentDeclarationContract
  :: ScopedDependentDeclaration
  -> Strings.NonEmptyDatraString
  -> EvalM (Maybe LazyMember)
selectDependentDeclarationContract scoped name =
  withEvalIdentity (occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped)) $
    case scopedDeclarationBinding scoped of
      EvaluatedDeclarationBinding _ mods implementation ->
        case declProtection mods of
          UnprotectedDeclaration -> pure Nothing
          protection ->
            (>>= selectedMemberContract) <$>
              selectEvaluatedDeclarationMember scoped protection implementation name
      SourceDeclarationBinding entry ->
        foldBlockEntry (\_ mods implementation ->
          case declProtection mods of
            UnprotectedDeclaration -> pure Nothing
            ProtectedDeclaration maybeAnn -> do
              selected <- selectDeclarationName scoped name
              case selected of
                Nothing -> pure Nothing
                Just witness ->
                  Just . lazyMember <$> deferEval
                    (evaluateDependentDeclarationMember DemandProtectionAnnotation scoped maybeAnn implementation witness (Strings.nonEmptyStringToText name)))
          entry
      _ -> pure Nothing

captureSelectMember :: EvalM SelectMember
captureSelectMember = do
  selectVal <- captureEval (uncurry selectDependentDeclarationMember)
  selectContract <- captureEval (uncurry selectDependentDeclarationContract)
  pure SelectMember
    { selectMemberValue = curry selectVal
    , selectProtectionContract = curry selectContract
    }

selectDeclarationName
  :: ScopedDependentDeclaration
  -> Strings.NonEmptyDatraString
  -> EvalM (Maybe DeclarationSourceWitness)
selectDeclarationName scoped name = do
  resolvingHead <- isResolvingHeadM (scopedDeclarationOccurrence scoped)
  if resolvingHead
    then pure Nothing
    else do
      evidence <- case scopedDeclarationEvidence scoped of
        Just existing -> pure existing
        Nothing -> do
          evalSchema <- captureDeclarationSchema scoped
          liftEitherEval (admitSingleDeclaration evalSchema scoped)
      liftEitherEval (declarationNameSelector evidence (Strings.nonEmptyStringToText name))

evaluateDeclarationValueMember
  :: ScopedDependentDeclaration
  -> Maybe Expression
  -> Expression
  -> DeclarationSourceWitness
  -> String
  -> EvalM NamedMember
evaluateDeclarationValueMember = evaluateDependentDeclarationMember DemandMemberValue

evaluateDependentDeclarationMember
  :: MemberDemand
  -> ScopedDependentDeclaration
  -> Maybe Expression
  -> Expression
  -> DeclarationSourceWitness
  -> String
  -> EvalM NamedMember
evaluateDependentDeclarationMember demand scoped maybeAnnotation implementation
    witness@(DeclarationSourceWitness _ branch values) name = do
  mSeed <- askDeclarationSeed (scopedDeclarationOccurrence scoped)
  case (demand, mSeed) of
    (DemandMemberValue, Just seed) -> do
      seeded <- liftEitherEval seed
      NamedMember name <$> applyDeclarationCallableToValues
        (scopedDependentDeclarationScope scoped) seeded values
    _ -> do
      raw <- evaluateSourceWitnessPayload demand scoped maybeAnnotation
        implementation branch values
      NamedMember name <$> case demand of
        DemandProtectionAnnotation -> pure raw
        DemandMemberValue -> attachCanonicalWitness scoped witness raw
