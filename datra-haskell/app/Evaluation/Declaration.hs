-- | Core declaration payload evaluation, schema preparation, provisional
-- cyclic seeding, and callable application over 'EvalM'.
module Evaluation.Declaration
  ( MemberDemand (..)
  , PayloadCaptureEntry
  , semanticPayloadEntry
  , syntaxPayloadEntry
  , DeclarationPayloadInput
  , emptyPayloadInput
  , groupedPayloadInput
  , branchPayloadInput
  , payloadSourceWitness
  , attachDeclarationMemo
  , evaluateDeclarationDefinitionActive
  , evaluateDeclarationSchemaFor
  , captureDeclarationSchema
  , prepareDependentDeclarationBranch
  , prepareSelectedDeclarationBranch
  , evaluateDeclarationPayload
  , evaluateSourceWitnessPayload
  , evaluateCanonicalWitnessPayload
  , applyDeclarationValue
  , applyDeclarationCallableToValues
  , captureDeclarationArgument
  , withDeclarationProvisionalSeedM
  , preparedDeclarationValue
  ) where

import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe, isNothing, mapMaybe)
import DatraLanguage.AST
  ( BranchIndex
  , Expression (..)
  , StringTemplateInterpolation
  , attachedFunctionSignature
  )
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualIt))
import DatraLanguage.DependentDeclaration
  ( BranchCaptureGroup
  , DependentDeclarationBranch
  , branchCaptureGroup
  , dependentDeclaration
  , dependentDeclarationBranchTemplate
  , emptyBranchCaptureGroup
  , flatBranchCaptureGroup
  , foldBranchCaptureGroup
  )
import DatraLanguage.Scoping (declarationCaptureHeads)
import DatraLanguage.SlotIndex (atSlot, indexedSlots)
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , Interpreter
  , captureEval
  , deferEval
  , evalExpression
  , evalPreservingOwner
  , freshEvalIdentity
  , inEvalContext
  , isUnseededEval
  , liftEitherEval
  , throwEval
  , withDeclarationHeadResolutionM
  , withDeclarationOwner
  , withEvalIdentity
  , withEvalScope
  )
import DatraTypes.Scope
  ( DependentDeclarationBinding
  , Scope
  , ScopedDependentDeclaration
  , scopeActivation
  , scopedDeclarationOccurrence
  )
import Evaluation.Declaration.Branch
  ( prepareDependentDeclarationBranchWith
  , prepareDependentDeclarationBranchWithSlots
  , prepareDependentSlotWith
  )
import Evaluation.Expression.Block (BlockFrameMode (UncheckedBlockFrame))
import Evaluation.Function (applyFunction, seedCallableValue)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , bindSyntaxSlot
  , cachedPreparedDeclarationBranch
  , extendDependentDeclarations
  , extendParameterBindings
  , occurrenceEvaluationIdentity
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationHead
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationSource
  , syntaxBindingBinder
  , syntaxBindingHead
  )
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.OpenFrame (OpenFrame, captureOpenFrame, decideOpenFrameDependency)
import StringInterpolation (CaptureSlot)

-- | Internal demand mode distinguishing value evaluation from lazy @def@
-- shadowing-contract evaluation (which leaves the implementation unevaluated
-- whenever an explicit type annotation is present).
data MemberDemand
  = DemandMemberValue
  | DemandProtectionAnnotation
  deriving (Eq, Show)

-- | Attach a strictly lazy pre-application implementation memo thunk for an
-- admitted source declaration when evaluated in an unseeded 'EvalM' context.
-- Never forces the implementation or capture schemas at admission time.
attachDeclarationMemo
  :: ScopedDependentDeclaration
  -> EvalM (Maybe (Either InterpretingError InterpretedValue))
attachDeclarationMemo scoped = do
  unseeded <- isUnseededEval
  if not unseeded
    then pure Nothing
    else case scopedDependentDeclarationSource scoped of
      Just (_, impl) ->
        Just <$> deferEval
          (withEvalIdentity (occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped))
            (evaluateDeclarationDefinitionActive scoped (scopedDependentDeclarationScope scoped) impl))
      Nothing -> pure Nothing

-- | Evaluate a declaration's RHS expression in @captured@ with @scoped@ set as
-- the active declaration owner.
evaluateDeclarationDefinitionActive
  :: ScopedDependentDeclaration
  -> Scope
  -> Expression
  -> EvalM InterpretedValue
evaluateDeclarationDefinitionActive scoped captured expressionValue =
  withEvalScope captured (withDeclarationOwner scoped (evalPreservingOwner expressionValue))

-- | Install a lazy provisional seed for a source declaration's occurrence while
-- evaluating its head capture targets, attached function signature, or
-- canonical evidence.
withDeclarationProvisionalSeedM
  :: ScopedDependentDeclaration
  -> EvalM a
  -> EvalM a
withDeclarationProvisionalSeedM scoped action =
  case scopedDependentDeclarationImpl scoped of
    Nothing -> action
    Just implementation ->
      let captured = scopedDependentDeclarationScope scoped
          body = provisionalDeclarationBody implementation
          seedAction =
            evaluateDeclarationDefinitionActive scoped captured body
              >>= withEvalScope captured . seedCallableValue UncheckedBlockFrame
      in withDeclarationHeadResolutionM (scopedDeclarationOccurrence scoped) seedAction action

provisionalDeclarationBody :: Expression -> Expression
provisionalDeclarationBody implementation = case implementation of
  FunctionApplication _ body | Just _ <- attachedFunctionSignature implementation -> body
  MapSpecification body _ | Just _ <- attachedFunctionSignature implementation -> body
  _ -> implementation

-- | Evaluate a single capture-slot target schema expression in the owning
-- declaration's family scope under its provisional seed.
evaluateDeclarationSchemaFor
  :: ScopedDependentDeclaration
  -> CaptureSlot
  -> Expression
  -> EvalM InterpretedValue
evaluateDeclarationSchemaFor scoped slot expr =
  let captured = scopedDependentDeclarationFamilyScope scoped
      slotId = slotEvaluationIdentity slot (occurrenceEvaluationIdentity (scopedDeclarationOccurrence scoped))
  in withDeclarationProvisionalSeedM scoped $
       inEvalContext slotId captured (evalExpression expr)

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

-- | Opaque validated capture entry for 'evaluateDeclarationPayload'.
-- Semantic entries expose their slot's name as a lexical parameter binding;
-- syntax entries leave lexical binding ownership to 'BoundSyntaxBinding'.
data PayloadCaptureEntry
  = SemanticPayloadEntry !PreparedDependentSlotCapture
  | SyntaxPayloadEntry !PreparedDependentSlotCapture

semanticPayloadEntry :: PreparedDependentSlotCapture -> PayloadCaptureEntry
semanticPayloadEntry = SemanticPayloadEntry

syntaxPayloadEntry :: PreparedDependentSlotCapture -> PayloadCaptureEntry
syntaxPayloadEntry = SyntaxPayloadEntry

entryCapture :: PayloadCaptureEntry -> PreparedDependentSlotCapture
entryCapture (SemanticPayloadEntry cap) = cap
entryCapture (SyntaxPayloadEntry cap) = cap

entryNamedBinding :: PayloadCaptureEntry -> Maybe (BinderName, InterpretedValue)
entryNamedBinding (SyntaxPayloadEntry _) = Nothing
entryNamedBinding (SemanticPayloadEntry cap) =
  (, preparedCaptureRawValue cap) <$> preparedDependentSlotName (preparedCaptureSlot cap)

-- | Opaque structured input to 'evaluateDeclarationPayload', keeping grouped
-- positional captures and lexical syntax bindings together.
data DeclarationPayloadInput = DeclarationPayloadInput
  { payloadCaptureGroup :: !(BranchCaptureGroup PayloadCaptureEntry)
  , payloadSyntaxBindings :: ![DependentDeclarationBinding]
  }

emptyPayloadInput :: [DependentDeclarationBinding] -> DeclarationPayloadInput
emptyPayloadInput = DeclarationPayloadInput emptyBranchCaptureGroup

groupedPayloadInput
  :: BranchCaptureGroup PayloadCaptureEntry
  -> [DependentDeclarationBinding]
  -> DeclarationPayloadInput
groupedPayloadInput = DeclarationPayloadInput

branchPayloadInput
  :: Maybe DependentDeclarationBranch
  -> [PreparedDependentSlotCapture]
  -> [DependentDeclarationBinding]
  -> DeclarationPayloadInput
branchPayloadInput maybeBranch captures =
  DeclarationPayloadInput
    (maybe flatBranchCaptureGroup branchCaptureGroup maybeBranch (map semanticPayloadEntry captures))

payloadHasCaptures :: DeclarationPayloadInput -> Bool
payloadHasCaptures = not . null . payloadCaptureGroup

payloadNamedBindings :: DeclarationPayloadInput -> [(BinderName, InterpretedValue)]
payloadNamedBindings = mapMaybe entryNamedBinding . toList . payloadCaptureGroup

payloadCallableValues :: DeclarationPayloadInput -> [InterpretedValue]
payloadCallableValues =
  foldBranchCaptureGroup packCoalizedCaptureGroup
    . fmap (preparedCaptureSlotValue . entryCapture)
    . payloadCaptureGroup

-- | Build the canonical 'DeclarationSourceWitness' directly from an opaque
-- 'DeclarationPayloadInput' without unpacking raw capture lists at call sites.
payloadSourceWitness
  :: BranchIndex
  -> PreparedDependentDeclaration
  -> DeclarationPayloadInput
  -> DeclarationSourceWitness
payloadSourceWitness branchOrdinal prepared input =
  let entries = map entryCapture (toList (payloadCaptureGroup input))
      witnessBranch = case (prepared, map preparedCaptureSlot entries) of
        (ParameterizedDeclarationBranch _ rawTemplate, firstSlot : restSlots) ->
          ParameterizedDeclarationBranch (firstSlot :| restSlots) rawTemplate
        _ -> prepared
  in DeclarationSourceWitness branchOrdinal witnessBranch (map preparedCaptureRawValue entries)

packCoalizedCaptureGroup :: NonEmpty [InterpretedValue] -> InterpretedValue
packCoalizedCaptureGroup =
  coalizeValue . makeFlatAtlasMap . map makeFlatAtlasMap . NonEmpty.toList

data InstalledPayloadScope = InstalledPayloadScope
  { installedImplementationScope :: !Scope
  , installedScopeIsEmpty :: !Bool
  , installedOpenFrame :: OpenFrame ()
  }

canUseMemoizedImplementation :: Bool -> InstalledPayloadScope -> Expression -> Bool
canUseMemoizedImplementation unseeded installed implementation =
  unseeded
    && (installedScopeIsEmpty installed
        || decisionRefuted (decideOpenFrameDependency (installedOpenFrame installed) implementation))

installPayloadScope
  :: ScopedDependentDeclaration
  -> Scope
  -> Scope
  -> DeclarationPayloadInput
  -> EvalM InstalledPayloadScope
installPayloadScope scoped captured absentScope input = do
  let entries = toList (payloadCaptureGroup input)
      captures = map (preparedCaptureSlot . entryCapture) entries
      syntaxBindings = payloadSyntaxBindings input
      namedBindings = payloadNamedBindings input
      contextualScope
        | null entries = captured
        | otherwise = extendContextualScope ContextualIt contextualArgument captured
      contextualArgument = packPositionalAggregate <$> traverse contextualCapture entries
  absentBindings <- absentBranchCaptureBindings scoped absentScope captures syntaxBindings
  let allSyntaxBindings = syntaxBindings <> absentBindings
      implementationScope = extendDependentDeclarations allSyntaxBindings
        (extendParameterBindings namedBindings contextualScope)
      frameBinders =
        map fst namedBindings <> mapMaybe syntaxBindingBinder allSyntaxBindings
  pure InstalledPayloadScope
    { installedImplementationScope = implementationScope
    , installedScopeIsEmpty = null entries && null allSyntaxBindings
    , installedOpenFrame = captureOpenFrame [(binder, ()) | binder <- frameBinders] ()
    }
  where
    contextualCapture entry =
      let cap = entryCapture entry
          slot = preparedCaptureSlot cap
          rawVal = preparedCaptureRawValue cap
          schema = preparedDependentSlotTarget slot
      in case preparedDependentSlotName slot of
          Just name -> do
            specified <- specifyCaptureSlot rawVal schema
            pure (namedSlotAssignedValue (requiredNamedSlotBinding name) schema rawVal specified)
          Nothing -> specifyCaptureSlot (preparedCaptureSlotValue cap) schema

-- | Evaluate a selected declaration with its prepared bindings (installing
-- absent-branch syntax defaults at @absentScope@). When 'MemberDemand' is
-- 'DemandProtectionAnnotation' and the declaration carries an explicit @def@
-- type annotation, only the annotation is demanded (without forcing the
-- implementation).
evaluateDeclarationPayload
  :: MemberDemand
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Maybe Scope
  -> Maybe Expression
  -> Expression
  -> DeclarationPayloadInput
  -> CompiledTemplateResult InterpretedValue
  -> EvalM InterpretedValue
evaluateDeclarationPayload demand scoped admitted mAbsentScope maybeAnnotation implementation
    input template = do
  let absentScope = fromMaybe captured mAbsentScope
  installed <- installPayloadScope scoped captured absentScope input
  let implementationScope = installedImplementationScope installed
      evaluateAnnotation annExpr = do
        annVal <- withEvalScope implementationScope (evalExpression annExpr)
        liftEitherEval (requireNonSingletonTypeAnnotation annVal)
        pure annVal
  case (demand, maybeAnnotation) of
    (DemandProtectionAnnotation, Just annExpr) ->
      evaluateAnnotation annExpr
    _ -> do
      unseeded <- isUnseededEval
      implementationValue <- case admitted >>= declarationMemoizedImplementation of
        Just memoized | canUseMemoizedImplementation unseeded installed implementation ->
          liftEitherEval memoized
        _ -> evaluateDeclarationDefinitionActive scoped implementationScope implementation
      payload <- if not (payloadHasCaptures input)
        then pure implementationValue
        else applyDeclarationCallableToValues implementationScope implementationValue
          (payloadCallableValues input)
      case maybeAnnotation of
        Just annExpr -> do
          annVal <- evaluateAnnotation annExpr
          liftEitherEval (requireValueSubfederation payload annVal)
        Nothing -> pure ()
      pure (withFunctionSyntax template payload)
  where
    captured = scopedDependentDeclarationScope scoped

-- | Bind any named capture declared in another branch of the same declaration
-- head to @()@ (@AtlasMap []@) at @absentScope@ so both syntax forwarding and
-- value evaluation see a uniform, lexically-scoped absent binding.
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

evaluateSourceWitnessPayload
  :: MemberDemand
  -> ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Maybe Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [InterpretedValue]
  -> EvalM InterpretedValue
evaluateSourceWitnessPayload demand scoped admitted maybeAnnotation implementation branch values = do
  let captures = preparedDeclarationCaptures branch
      template = preparedDeclarationTemplate branch
  prepared <- liftEitherEval (prepareDependentSlotWitnessCaptures captures values)
  evaluateDeclarationPayload
    demand scoped admitted Nothing maybeAnnotation implementation
    (branchPayloadInput Nothing prepared [])
    template

evaluateCanonicalWitnessPayload
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationSourceWitness
  -> EvalM InterpretedValue
evaluateCanonicalWitnessPayload scoped admitted (DeclarationSourceWitness _ branch values) =
  case scopedDependentDeclarationEvaluatedImplementation scoped of
    Just (InterpretedDependentDeclarationValue payload) ->
      applyDeclarationCallableToValues (scopedDependentDeclarationScope scoped) payload values
    Just _ -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Nothing -> case scopedDependentDeclarationSource scoped of
      Nothing -> throwEval (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      Just (maybeAnn, impl) ->
        evaluateSourceWitnessPayload DemandMemberValue scoped admitted maybeAnn impl branch values

-- | Apply a declaration's callable payload to positional capture values using
-- a fresh per-call 'EvaluationIdentity'. Non-function payloads or zero-capture
-- declarations pass through unchanged.
applyDeclarationCallableToValues
  :: Scope
  -> InterpretedValue
  -> [InterpretedValue]
  -> EvalM InterpretedValue
applyDeclarationCallableToValues scope payload values
  | null values || not (isFunctionFamily payload) = pure payload
  | otherwise = applyDeclarationValue scope payload (packPositionalArguments values)

applyDeclarationValue
  :: Scope
  -> InterpretedValue
  -> InterpretedValue
  -> EvalM InterpretedValue
applyDeclarationValue scope callable supplied = do
  callId <- freshEvalIdentity
  liftEitherEval $
    withCheckedProtected2 protection callable supplied $ \actualCallable actualSupplied -> do
      input <- functionArgumentValue actualSupplied
      (val, mContract) <- applyFunction callId protection actualCallable input
      pure (maybe (KeepProtected val) (DischargeIfClosed val) mContract)
  where
    protection = scopeActivation scope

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
      (functionAlternatives value)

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
