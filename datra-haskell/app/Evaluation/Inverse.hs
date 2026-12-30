-- | Shared lazy inverse-proof construction for source functions and canonical
-- @val@ declarations.
--
-- Functions own their own lazy 'FunctionInverseProof'. Dependent @val@ branches
-- whose RHS is a capture-free uncoalized function delegate directly to that
-- function's inverse proof; expression bodies referencing captures or @it@ use
-- the exact same structural + common-sense numeric + finite-exhaustion builder.
module Evaluation.Inverse
  ( deriveFunctionInverse
  , prepareDeclarationCanonicalEvidence
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.List (find)
import Data.List.NonEmpty qualified as NonEmpty
import DatraTypes.Strings qualified as Strings
import DatraLanguage.AST
  ( BranchIndex
  , DeclarationBranchReference (..)
  , DependentDeclarationBody (..)
  , Expression (..)
  , StringTemplateInterpolation (..)
  , staticStringTemplate
  , stringTemplateBodySegments
  , unmodifiedDeclaration
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt)
  , contextualSurfaceIdentifier
  , isContextualAccessOf
  )
import DatraLanguage.Scoping (decideScopedReference)
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes
import DatraTypes.Evaluation (EvalM, askScope, captureInterpreter, liftEitherEval)
import DatraTypes.FunctionType (GenericBinder)
import DatraTypes.Scope
  ( BlockEntry
  , DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( resolveStaticDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationHead
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Presentation (presentValueInScope)
import Numeric.Natural (Natural)

-- | Build a lazy 'FunctionInverseProof' for a source function block.
-- Ordinary non-@val@ functions never force this computation.
deriveFunctionInverse
  :: InsertionIdentity
  -> [GenericBinder a]
  -> [(BinderName, InterpretedValue)]
  -> InterpretedValue
  -> InterpretedValue
  -> [BlockEntry Expression]
  -> Expression
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> EvalM FunctionInverseProof
deriveFunctionInverse insertionId generics parameters
    inputDomain codomain bindings result applyInput
  | not (null generics) = pure FunctionInverseUndecidable
  | not (null bindings) =
      liftEitherEval (finiteExhaustiveFunctionInverse insertionId inputDomain codomain applyInput)
  | otherwise = do
      captured <- askScope
      evaluateStatic <- captureInterpreter
      let slots = case parameters of
            [] -> [prepareDependentSlot Nothing UnnamedSlot inputDomain]
            _ -> [prepareDependentSlot Nothing (requiredSlotBinding (Just name)) domain | (name, domain) <- parameters]
      liftEitherEval $ do
        analyzed <- analyzeExpressionInverter captured slots evaluateStatic
          (resolveBranchInverse Nothing captured) result
        case analyzed of
          Just inverter -> do
            proof <- finalizeFunctionSlotInverter insertionId slots inverter applyInput
            case proof of
              FunctionInverseUndecidable ->
                finiteExhaustiveFunctionInverse insertionId inputDomain codomain applyInput
              other -> Right other
          Nothing ->
            finiteExhaustiveFunctionInverse insertionId inputDomain codomain applyInput

-- | Build a lazy 'DeclarationCanonicalEvidence' for a @val@ declaration from
-- its prepared name evidence and operational branch evaluator.
prepareDeclarationCanonicalEvidence
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> (DeclarationSourceWitness -> Either InterpretingError InterpretedValue)
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> Either InterpretingError DeclarationCanonicalEvidence
prepareDeclarationCanonicalEvidence evaluateStaticInScope evaluateWitness scoped nameEvidence = do
  branches <- sequence (declarationPreparedBranches nameEvidence)
  let occurrence = scopedDeclarationOccurrence scoped
      captured = scopedDependentDeclarationScope scoped
      writtenHead = maybe (AtlasMap []) id (scopedDependentDeclarationHead scoped)
      evaluateBranchTuple branchOrdinal branch values =
        evaluateWitness (DeclarationSourceWitness branchOrdinal branch values)
  candidates <- traverse
    (\(branchSlot, branch) ->
      proveBranch occurrence captured writtenHead evaluateStaticInScope
        (evaluateBranchTuple branchSlot branch)
        scoped branchSlot branch)
    (indexedSlots branches)
  combined <- sumValueImages candidates
  valueImage <- case combined of
    Right proved -> Right proved
    Left (providers, decision) ->
      requireProvedValueImage (presentValueInScope captured) providers decision
  pure (makeDeclarationCanonicalEvidence occurrence nameEvidence valueImage evaluateWitness)

proveBranch
  :: DeclarationOccurrence
  -> Scope
  -> Expression
  -> (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> ScopedDependentDeclaration
  -> BranchIndex
  -> PreparedDependentDeclaration
  -> Either InterpretingError BranchImageCandidate
proveBranch occurrence captured writtenHead evaluateStaticInScope evaluateTuple scoped branchOrdinal branch = do
  let providers = Just (writtenHead, writtenHead)
  decision <- case captures of
    -- Unified 0-capture path: singleton source C = {()}.
    [] -> do
      value <- evaluateTuple []
      Right (ValueImageProved (singletonValueImage (DeclarationSourceWitness branchOrdinal branch []) value))
    _ -> case scopedDeclarationBinding scoped of
      EvaluatedDeclarationBinding _ _ (InterpretedDependentDeclarationValue payload) ->
        proveEvaluatedPayload payload
      EvaluatedDeclarationBinding {} ->
        Right ValueImageUndecided
      BoundParameterBinding _ _ payload ->
        proveEvaluatedPayload payload
      SourceDeclarationBinding {} ->
        maybe (Right ValueImageUndecided) proveSourceExpression (scopedDependentDeclarationImpl scoped)
      BoundSyntaxBinding _ _ _ impl ->
        proveSourceExpression impl
      CapturePlaceholderBinding {} ->
        Right ValueImageUndecided
      ContextualDeclarationBinding {} ->
        Right ValueImageUndecided
  image <- requireProvedValueImage (presentValueInScope captured) providers decision
  pure (BranchImageCandidate (Just writtenHead) image)
  where
    captures = preparedDeclarationCaptures branch
    captureNames = slotNameBinders captures
    evaluateStatic = evaluateStaticInScope captured

    proveEvaluatedPayload payload
      | isFunctionFamily payload =
          case interpretedFunctionInverse payload of
            Just proofEither -> do
              proof <- proofEither
              decision <- functionInverseAsBranchProof branchOrdinal branch proof evaluateTuple
              case decision of
                ValueImageUndecided ->
                  finiteExhaustiveValueImage branchOrdinal branch evaluateTuple
                other -> Right other
            Nothing ->
              finiteExhaustiveValueImage branchOrdinal branch evaluateTuple
      | otherwise =
          finalizeBranchSlotInverter branchOrdinal branch
            (constantSlotInverter payload) evaluateTuple

    proveSourceExpression impl
      | exprIndependentOfCaptures captureNames impl = do
          rhsVal <- evaluateStatic impl
          proveEvaluatedPayload rhsVal
      | otherwise = do
          analyzed <- analyzeExpressionInverter captured captures evaluateStatic
            (resolveBranchInverse (Just occurrence) captured) impl
          case analyzed of
            Just inverter -> do
              decision <- finalizeBranchSlotInverter branchOrdinal branch inverter evaluateTuple
              case decision of
                ValueImageUndecided ->
                  finiteExhaustiveValueImage branchOrdinal branch evaluateTuple
                other -> Right other
            Nothing ->
              finiteExhaustiveValueImage branchOrdinal branch evaluateTuple

--------------------------------------------------------------------------------
-- Shared structural + common-sense numeric inverter
--------------------------------------------------------------------------------

analyzeExpressionInverter
  :: Scope
  -> [PreparedDependentSlot]
  -> (Expression -> Either InterpretingError InterpretedValue)
  -> (DeclarationBranchReference Expression -> Either InterpretingError (Maybe FunctionInverseEvidence))
  -> Expression
  -> Either InterpretingError (Maybe BranchSlotInverter)
analyzeExpressionInverter captured slots evaluateStatic resolveBranch = runMaybeT . go
  where
    captureNames = slotNameBinders slots
    indexedNamedSlots :: [(Natural, BinderName, PreparedDependentSlot)]
    indexedNamedSlots =
      [ (slotOffset slotIdx, name, slot)
      | (slotIdx, slot) <- indexedSlots slots
      , Just name <- [preparedDependentSlotName slot]
      ]
    findSlotFor name =
      (\(idx, _, slot) -> (idx, slot))
        <$> find (\(_, binderName, _) -> binderNameMatchesReference binderName name) indexedNamedSlots
    itSurface = contextualSurfaceIdentifier ContextualIt
    isStatic = exprIndependentOfCaptures captureNames
    hoistMaybe = MaybeT . pure
    invertTagged nameExpr operand
      | isStatic nameExpr = do
          tag <- MaybeT (evaluateStaticIdentifierName evaluateStatic nameExpr)
          assignmentSlotInverter tag <$> go operand
      | otherwise = hoistMaybe Nothing

    go :: Expression -> MaybeT (Either InterpretingError) BranchSlotInverter
    go current
      | isContextualAccessOf ContextualIt current =
          lift (contextualItSlotInverter slots)
    go current
      | isStatic current =
          constantSlotInverter <$> lift (evaluateStatic current)
    go (IdentifierReference refName)
      -- Named capture slots shadow contextual @it@ when a capture is named @it@.
      | Just (idx, slot) <- findSlotFor refName =
          pure (captureSlotInverter idx (preparedDependentSlotPositionalDomain slot))
      | refName == itSurface =
          lift (contextualItSlotInverter slots)
      | otherwise = hoistMaybe Nothing
    go (DeclarationExpression declaration)
      | Just (headExpr, body) <- unmodifiedDeclaration declaration =
          case body of
            DeclaredValue sourceOperand -> invertTagged headExpr sourceOperand
            DeclaredType typeExpr -> invertTagged headExpr typeExpr
            DeclaredTypedValue _ _ -> hoistMaybe Nothing
    go (MapSpecification sourceOperand targetOperand)
      | isStatic targetOperand = do
          targetVal <- lift (evaluateStatic targetOperand)
          (`specificationSlotInverter` targetVal) <$> go sourceOperand
      | otherwise = hoistMaybe Nothing
    go (Coalization inner) =
      coalizationSlotInverter <$> go inner
    go (ArgumentativeMap entries) =
      traverse go entries >>= lift . argumentativeProductSlotInverter
    go (AtlasMap entries) =
      orderedProductSlotInverter <$> traverse go entries
    go (StringTemplate body) =
      case staticStringTemplate body of
        Just literal ->
          pure (constantSlotInverter (Strings.maybeStringValue literal))
        Nothing -> do
          pieces <- traverse resolveTemplatePart (stringTemplateBodySegments body)
          nonEmptyPieces <- hoistMaybe (NonEmpty.nonEmpty pieces)
          compiled <- lift (Strings.compileStringTemplate pure nonEmptyPieces)
          lift (stringTemplateSlotInverter compiled)
      where
        resolveTemplatePart (TemplateLiteral lit) =
          pure (Strings.TemplateLiteralPiece (Just lit))
        resolveTemplatePart (TemplateInterpolation inner) = do
          inv <- go inner
          pure (Strings.TemplateCapturePiece inv inv)
    -- Temporary primitive-insertion bridge for ad-hoc super-ellipsis ranges.
    go (SuperEllipsisRange lower upper) = do
      invLower <- go lower
      invUpper <- go upper
      let packed = orderedProductSlotInverter [invLower, invUpper]
          rangeInv = superEllipsisRangeInverse ClippableConcreteRange BoundedSuperEllipsisRange
      pure (composeInverseSlotInverter rangeInv packed)
    go (SuperEllipsisRangePlus lower) = do
      invLower <- go lower
      let rangeInv = superEllipsisRangeInverse ClippableConcreteRange PlusSuperEllipsisRange
      pure (composeInverseSlotInverter rangeInv invLower)
    go (SuperEllipsisRangeMinus upper) = do
      invUpper <- go upper
      let rangeInv = superEllipsisRangeInverse ClippableConcreteRange MinusSuperEllipsisRange
      pure (composeInverseSlotInverter rangeInv invUpper)
    -- Unified constant-operand numerical rules (delegated to Evaluation.Numerical).
    go (Plus inner) = go inner
    go (Minus inner) = applyNumericOp NumericalNegateOp inner
    go (Addition left right)
      | isStatic left = applyNumericConstOp NumericalAddConstant left right
      | isStatic right = applyNumericConstOp NumericalAddConstant right left
      | otherwise = hoistMaybe Nothing
    go (Subtraction left right)
      | isStatic right = applyNumericConstOp NumericalSubtractConstant right left
      | isStatic left = applyNumericConstOp NumericalSubtractFromConstant left right
      | otherwise = hoistMaybe Nothing
    go (Multiplication left right)
      | isStatic left = applyNumericConstOp NumericalMultiplyConstant left right
      | isStatic right = applyNumericConstOp NumericalMultiplyConstant right left
      | otherwise = hoistMaybe Nothing
    go (Exponentiation baseExpr expExpr)
      | isStatic expExpr = do
          expVal <- lift (evaluateStatic expExpr)
          n <- hoistMaybe (either (const Nothing) Just (requireNaturalExponent expVal))
          applyNumericOp (NumericalExponentConstant n) baseExpr
      | otherwise = hoistMaybe Nothing
    -- Composition with a callable carrying FunctionInverseEvidence.
    go (FunctionApplication fnExpr argExpr)
      | isStatic fnExpr = do
          fnVal <- lift (evaluateStatic fnExpr)
          proofEither <- hoistMaybe (interpretedFunctionInverse fnVal)
          proof <- lift proofEither
          case proof of
            FunctionInverseProved inv -> composeInverseSlotInverter inv <$> go argExpr
            _ -> hoistMaybe Nothing
      | otherwise = hoistMaybe Nothing
    go (DeclarationBranchApplication ref captureExprs) = do
      inv <- MaybeT (resolveBranch ref)
      resolved <- traverse go captureExprs
      pure (composeInverseSlotInverter inv (orderedProductSlotInverter resolved))
    go _ = hoistMaybe Nothing

    applyNumericOp op innerExpr = do
      innerInv <- go innerExpr
      MaybeT (liftNumericalFailure (presentValueInScope captured) (numericalSlotInverter op innerInv))

    applyNumericConstOp mkOp constExpr innerExpr = do
      constVal <- lift (evaluateStatic constExpr)
      applyNumericOp (mkOp constVal) innerExpr

resolveBranchInverse
  :: Maybe DeclarationOccurrence
  -> Scope
  -> DeclarationBranchReference Expression
  -> Either InterpretingError (Maybe FunctionInverseEvidence)
resolveBranchInverse activeOccurrence scope reference =
  case resolveTarget of
    Nothing -> Right Nothing
    Just selected ->
      let targetScoped = scopedDependentDeclarationBranchDeclaration selected
          targetOcc = scopedDeclarationOccurrence targetScoped
      in if Just targetOcc == activeOccurrence
          then Right Nothing
          else case scopedDependentDeclarationBranchEvidence selected >>= declarationCanonicalEvidence of
            Nothing -> Right Nothing
            Just evidenceEither -> Just . declarationCanonicalInverse <$> evidenceEither
  where
    resolveTarget = resolveStaticDeclarationBranch reference scope

slotNameBinders :: [PreparedDependentSlot] -> [BinderName]
slotNameBinders slots =
  [name | slot <- slots, Just name <- [preparedDependentSlotName slot]]

-- | Whether an expression is proved independent of all capture slots and @it@
-- from the enclosing declaration scope, delegating to the single three-valued
-- authority in 'DatraLanguage.Scoping.decideScopedReference'.
exprIndependentOfCaptures :: [BinderName] -> Expression -> Bool
exprIndependentOfCaptures captureBinders =
  (== DecisionRefuted) . decideScopedReference (\refName -> any (`binderNameMatchesReference` refName) captureBinders)
