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
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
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
  , isContextualAccessOf
  )
import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes
import DatraTypes.Evaluation (EvalM, askScope, captureInterpreter, liftEitherEval)
import DatraTypes.FunctionType (GenericBinder)
import DatraTypes.Scope
  ( BlockEntry
  , ContextualEntry (contextualEntryOccurrence)
  , ContextualTarget (ContextualSurface)
  , DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( binderPlaceholderBinding
  , extendDependentDeclarationsWithMembers
  , resolveStaticDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationHead
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Contextual (extendAbstractContextualScope)
import Evaluation.Scope.Dependency
  ( decideContextualDependency
  , decideOccurrenceDependency
  )
import Evaluation.Scope.Presentation (presentValueInScope)
import Evaluation.Scope.Static (StaticScopeContext (staticSelectLexical))
import Numeric.Natural (Natural)

-- | Abstract static-analysis scope for inverting a branch or function body:
-- layers an abstract 'ContextualIt' frame underneath binder-placeholder slots
-- so dependency analysis and identifier resolution share 'Scope'\'s exact
-- shadowing and non-singleton 'BinderName' rules.
data InverterTargets = InverterTargets
  { inverterTargetScope :: !Scope
  , inverterItOccurrence :: !DeclarationOccurrence
  , inverterSlotOccurrences :: !(Map DeclarationOccurrence (Natural, PreparedDependentSlot))
  , inverterAllOccurrences :: !(Set DeclarationOccurrence)
  }

buildInverterTargets :: Scope -> [PreparedDependentSlot] -> InverterTargets
buildInverterTargets captured slots = InverterTargets
  { inverterTargetScope = targetScope
  , inverterItOccurrence = itOcc
  , inverterSlotOccurrences = slotOccMap
  , inverterAllOccurrences = Set.insert itOcc (Map.keysSet slotOccMap)
  }
  where
    (scopeWithIt, itOcc) = extendAbstractContextualScope ContextualIt captured
    namedSlots =
      [ (slotOffset slotIdx, name, slot)
      | (slotIdx, slot) <- indexedSlots slots
      , Just name <- [preparedDependentSlotName slot]
      ]
    (targetScope, members) = extendDependentDeclarationsWithMembers
      [binderPlaceholderBinding name | (_, name, _) <- namedSlots]
      scopeWithIt
    slotOccMap = Map.fromList
      [ (scopedDeclarationOccurrence member, (idx, slot))
      | (member, (idx, _, slot)) <- zip members namedSlots
      ]

-- | Build a lazy 'FunctionInverseProof' for a source function block.
-- Ordinary non-@val@ functions never force this computation.
deriveFunctionInverse
  :: StaticScopeContext
  -> InsertionIdentity
  -> [GenericBinder a]
  -> [(BinderName, InterpretedValue)]
  -> InterpretedValue
  -> InterpretedValue
  -> [BlockEntry Expression]
  -> Expression
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> EvalM FunctionInverseProof
deriveFunctionInverse staticCtx insertionId generics parameters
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
          targets = buildInverterTargets captured slots
      liftEitherEval $ do
        analyzed <- analyzeExpressionInverter staticCtx captured targets slots evaluateStatic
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
  :: StaticScopeContext
  -> (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> (DeclarationSourceWitness -> Either InterpretingError InterpretedValue)
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> Either InterpretingError DeclarationCanonicalEvidence
prepareDeclarationCanonicalEvidence staticCtx evaluateStaticInScope evaluateWitness scoped nameEvidence = do
  branches <- sequence (declarationPreparedBranches nameEvidence)
  let occurrence = scopedDeclarationOccurrence scoped
      captured = scopedDependentDeclarationScope scoped
      writtenHead = maybe (AtlasMap []) id (scopedDependentDeclarationHead scoped)
      evaluateBranchTuple branchOrdinal branch values =
        evaluateWitness (DeclarationSourceWitness branchOrdinal branch values)
  candidates <- traverse
    (\(branchSlot, branch) ->
      proveBranch staticCtx occurrence captured writtenHead evaluateStaticInScope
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
  :: StaticScopeContext
  -> DeclarationOccurrence
  -> Scope
  -> Expression
  -> (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> ([InterpretedValue] -> Either InterpretingError InterpretedValue)
  -> ScopedDependentDeclaration
  -> BranchIndex
  -> PreparedDependentDeclaration
  -> Either InterpretingError BranchImageCandidate
proveBranch staticCtx occurrence captured writtenHead evaluateStaticInScope evaluateTuple scoped branchOrdinal branch = do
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
      | decideOccurrenceDependency staticCtx (inverterTargetScope targets) (inverterAllOccurrences targets) impl
          == DecisionRefuted = do
          rhsVal <- evaluateStatic impl
          proveEvaluatedPayload rhsVal
      | otherwise = do
          analyzed <- analyzeExpressionInverter staticCtx captured targets captures evaluateStatic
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
      where
        targets = buildInverterTargets captured captures

--------------------------------------------------------------------------------
-- Shared structural + common-sense numeric inverter
--------------------------------------------------------------------------------

analyzeExpressionInverter
  :: StaticScopeContext
  -> Scope
  -> InverterTargets
  -> [PreparedDependentSlot]
  -> (Expression -> Either InterpretingError InterpretedValue)
  -> (DeclarationBranchReference Expression -> Either InterpretingError (Maybe FunctionInverseEvidence))
  -> Expression
  -> Either InterpretingError (Maybe BranchSlotInverter)
analyzeExpressionInverter staticCtx captured targets slots evaluateStatic resolveBranch = runMaybeT . go
  where
    isStatic expr =
      decideOccurrenceDependency staticCtx (inverterTargetScope targets) (inverterAllOccurrences targets) expr
        == DecisionRefuted
    hoistMaybe = MaybeT . pure
    invertTagged nameExpr operand
      | isStatic nameExpr
      , decideContextualDependency staticCtx (inverterTargetScope targets) ContextualIt operand
          == DecisionRefuted = do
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
    go (IdentifierReference refName) = do
      mScoped <- lift (staticSelectLexical staticCtx (inverterTargetScope targets) refName)
      case mScoped of
        Just scoped
          | Just (idx, slot) <-
              Map.lookup (scopedDeclarationOccurrence scoped) (inverterSlotOccurrences targets) ->
              pure (captureSlotInverter idx (preparedDependentSlotPositionalDomain slot))
          | ContextualDeclarationBinding _ ContextualSurface chain <- scopedDeclarationBinding scoped
          , contextualEntryOccurrence (NonEmpty.head chain) == inverterItOccurrence targets ->
              lift (contextualItSlotInverter slots)
        _ -> hoistMaybe Nothing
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
