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

import Data.Functor.Const (Const (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Monoid (Any (..))
import Data.Set (Set)
import Data.Set qualified as Set
import DatraTypes.Strings qualified as Strings
import DatraLanguage.AST
  ( BranchIndex
  , DeclarationBranchReference (..)
  , DependentDeclaration
  , Expression (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString
  , StringTemplateInterpolation (..)
  , identifierExpressionExpression
  , staticStringTemplate
  , stringTemplateBodySegments
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualDepth
  , ContextualRole (ContextualIt)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceIdentifier
  , isContextualAccessOf
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , traverseScopedExpressionChildren
  )
import DatraLanguage.SlotIndex (advanceSlot, indexedSlots, slotOffset, zeroSlot)
import DatraTypes
import DatraTypes.Evaluation (EvalM, askScope, captureInterpreter, liftEitherEval)
import DatraTypes.FunctionType (GenericBinder)
import DatraTypes.Scope
  ( DeclarationOccurrence
  , DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..)
  , Scope
  , ScopedDependentDeclaration (..)
  )
import Evaluation.Scope
  ( resolveStaticDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Numeric.Natural (Natural)

-- | Build a lazy 'FunctionInverseProof' for a source function block.
-- Ordinary non-@val@ functions never force this computation.
deriveFunctionInverse
  :: InsertionIdentity
  -> [GenericBinder a]
  -> [(BinderName, InterpretedValue)]
  -> InterpretedValue
  -> InterpretedValue
  -> [DependentDeclaration Expression]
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
      writtenHead = dependentDeclarationBindingHead (scopedDeclarationBinding scoped)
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
    Left (providers, decision) -> requireProvedValueImage providers decision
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
    _ -> case scopedDependentDeclarationImplementation scoped of
      EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue payload) ->
        proveEvaluatedPayload payload
      EvaluatedDependentDeclarationImplementation _ ->
        Right ValueImageUndecided
      BoundEvaluatedValue _ payload ->
        proveEvaluatedPayload payload
      SourceDependentDeclarationImplementation impl ->
        proveSourceExpression impl
      BoundDeclarationSyntax _ _ impl ->
        proveSourceExpression impl
      DeclarationCaptureParameter ->
        Right ValueImageUndecided
      ContextualBinding {} ->
        Right ValueImageUndecided
  image <- requireProvedValueImage providers decision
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
      | not (exprReferencesCaptures captureNames impl) = do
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
analyzeExpressionInverter captured slots evaluateStatic resolveBranch expr = go expr
  where
    captureNames = slotNameBinders slots
    indexedNamedSlots :: [(Natural, BinderName, PreparedDependentSlot)]
    indexedNamedSlots =
      [ (slotOffset slotIdx, name, slot)
      | (slotIdx, slot) <- indexedSlots slots
      , Just name <- [preparedDependentSlotName slot]
      ]
    findSlotFor name = case
        [ (idx, slot)
        | (idx, binderName, slot) <- indexedNamedSlots
        , binderNameMatchesReference binderName name
        ] of
      hit : _ -> Just hit
      [] -> Nothing
    itSurface = contextualSurfaceIdentifier ContextualIt
    invertTagged nameExpr operand
      | not (exprReferencesCaptures captureNames nameExpr) = do
          mTag <- evaluateStaticIdentifierName evaluateStatic nameExpr
          case mTag of
            Just tag -> fmap (assignmentSlotInverter tag) <$> go operand
            Nothing -> Right Nothing
      | otherwise = Right Nothing
    invertOrdered entries =
      fmap orderedProductSlotInverter . sequence <$> traverse go entries

    go current
      | isContextualAccessOf ContextualIt current = Just <$> contextualItSlotInverter slots
    go current
      | not (exprReferencesCaptures captureNames current) = do
          value <- evaluateStatic current
          Right (Just (constantSlotInverter value))
    go (IdentifierReference refName)
      | refName == itSurface = Just <$> contextualItSlotInverter slots
      | Just (idx, slot) <- findSlotFor refName =
          Right (Just (captureSlotInverter idx (preparedDependentSlotPositionalDomain slot)))
      | otherwise = Right Nothing
    go (DeclarationExpression declaration)
      | null (dependentDeclarationModifierApplications declaration) =
          case dependentDeclarationBody declaration of
            DeclaredValue sourceOperand -> invertTagged (dependentDeclarationHead declaration) sourceOperand
            DeclaredType typeExpr -> invertTagged (dependentDeclarationHead declaration) typeExpr
            DeclaredTypedValue _ _ -> Right Nothing
    go (MapSpecification sourceOperand targetOperand)
      | not (exprReferencesCaptures captureNames targetOperand) = do
          targetVal <- evaluateStatic targetOperand
          fmap (`specificationSlotInverter` targetVal) <$> go sourceOperand
      | otherwise = Right Nothing
    go (Coalization inner) =
      fmap coalizationSlotInverter <$> go inner
    go (ArgumentativeMap entries) = do
      invs <- traverse go entries
      case sequence invs of
        Nothing -> Right Nothing
        Just resolved -> Just <$> argumentativeProductSlotInverter resolved
    go (AtlasMap entries) = invertOrdered entries
    go (StringTemplate body) =
      case staticStringTemplate body of
        Just literal ->
          Right (Just (constantSlotInverter (Strings.maybeStringValue literal)))
        Nothing -> do
          resolved <- traverse resolveTemplatePart (stringTemplateBodySegments body)
          case sequence resolved >>= NonEmpty.nonEmpty of
            Nothing -> Right Nothing
            Just nonEmptyPieces -> do
              compiled <- Strings.compileStringTemplate pure nonEmptyPieces
              Just <$> stringTemplateSlotInverter compiled
      where
        resolveTemplatePart (TemplateLiteral lit) =
          Right (Just (Strings.TemplateLiteralPiece (Just lit)))
        resolveTemplatePart (TemplateInterpolation inner) =
          fmap (\inv -> Strings.TemplateCapturePiece inv inv) <$> go inner
    -- Temporary primitive-insertion bridge for ad-hoc super-ellipsis ranges.
    go (SuperEllipsisRange lower upper) = do
      mLower <- go lower
      mUpper <- go upper
      case (mLower, mUpper) of
        (Just invLower, Just invUpper) ->
          let packed = orderedProductSlotInverter [invLower, invUpper]
              rangeInv = superEllipsisRangeInverse ClippableConcreteRange BoundedSuperEllipsisRange
          in Right (Just (composeInverseSlotInverter rangeInv packed))
        _ -> Right Nothing
    go (SuperEllipsisRangePlus lower) = do
      mLower <- go lower
      let rangeInv = superEllipsisRangeInverse ClippableConcreteRange PlusSuperEllipsisRange
      pure (composeInverseSlotInverter rangeInv <$> mLower)
    go (SuperEllipsisRangeMinus upper) = do
      mUpper <- go upper
      let rangeInv = superEllipsisRangeInverse ClippableConcreteRange MinusSuperEllipsisRange
      pure (composeInverseSlotInverter rangeInv <$> mUpper)
    -- Unified constant-operand numerical rules (delegated to Evaluation.Numerical).
    go (Plus inner) = go inner
    go (Minus inner) = applyNumericOp NumericalNegateOp inner
    go (Addition left right)
      | not (exprReferencesCaptures captureNames left) =
          applyNumericConstOp NumericalAddConstant left right
      | not (exprReferencesCaptures captureNames right) =
          applyNumericConstOp NumericalAddConstant right left
      | otherwise = Right Nothing
    go (Subtraction left right)
      | not (exprReferencesCaptures captureNames right) =
          applyNumericConstOp NumericalSubtractConstant right left
      | not (exprReferencesCaptures captureNames left) =
          applyNumericConstOp NumericalSubtractFromConstant left right
      | otherwise = Right Nothing
    go (Multiplication left right)
      | not (exprReferencesCaptures captureNames left) =
          applyNumericConstOp NumericalMultiplyConstant left right
      | not (exprReferencesCaptures captureNames right) =
          applyNumericConstOp NumericalMultiplyConstant right left
      | otherwise = Right Nothing
    go (Exponentiation baseExpr expExpr)
      | not (exprReferencesCaptures captureNames expExpr) = do
          expVal <- evaluateStatic expExpr
          case requireNaturalExponent expVal of
            Right n -> applyNumericOp (NumericalExponentConstant n) baseExpr
            Left _ -> Right Nothing
      | otherwise = Right Nothing
    -- Composition with a callable carrying FunctionInverseEvidence.
    go (FunctionApplication fnExpr argExpr)
      | not (exprReferencesCaptures captureNames fnExpr) = do
          fnVal <- evaluateStatic fnExpr
          case interpretedFunctionInverse fnVal of
            Just proofEither -> do
              proof <- proofEither
              case proof of
                FunctionInverseProved inv ->
                  fmap (composeInverseSlotInverter inv) <$> go argExpr
                _ -> Right Nothing
            Nothing -> Right Nothing
      | otherwise = Right Nothing
    go (DeclarationBranchApplication ref captureExprs) = do
      mInv <- resolveBranch ref
      case mInv of
        Nothing -> Right Nothing
        Just inv -> do
          invs <- traverse go captureExprs
          case sequence invs of
            Nothing -> Right Nothing
            Just resolved ->
              Right (Just (composeInverseSlotInverter inv (orderedProductSlotInverter resolved)))
    go _ = Right Nothing

    applyNumericOp op innerExpr = do
      mInner <- go innerExpr
      case mInner of
        Nothing -> Right Nothing
        Just innerInv -> numericalSlotInverter (canonicalValueTextInScope captured) op innerInv

    applyNumericConstOp mkOp constExpr innerExpr = do
      constVal <- evaluateStatic constExpr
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

-- | Exhaustively check whether an expression mentions any capture slot or @it@
-- from the enclosing declaration scope, delegating all lexical and contextual
-- scope transitions to 'DatraLanguage.Scoping.traverseScopedExpressionChildren'.
exprReferencesCaptures :: [BinderName] -> Expression -> Bool
exprReferencesCaptures captureBinders = go zeroSlot Set.empty
  where
    itSurface = contextualSurfaceIdentifier ContextualIt

    go :: ContextualDepth -> Set SimpleIdentifierString -> Expression -> Bool
    go itDepth shadowed expr
      | Just (ContextualIt, accessArg) <- contextualAccessRole expr =
          case accessArg of
            ContextualZeroDepth -> itDepth == zeroSlot
            ContextualDynamicDepth -> True
      | otherwise = case expr of
          GenericIntroductionExpression _ -> True
          IdentifierReference refName
            | Set.member refName shadowed -> False
            | refName == itSurface -> itDepth == zeroSlot
            | contextualRoleForIdentifier refName == Just ContextualIt -> True
            | otherwise -> any (`binderNameMatchesReference` refName) captureBinders
          _ -> getAny . getConst $ traverseScopedExpressionChildren visitChild expr
      where
        visitChild scope child = Const . Any $
          let nextShadowed = Set.union shadowed (Set.fromList (childScopeLexicalNames scope))
              itDelta = length (filter (== ContextualIt) (childScopeContextualRoles scope))
          in go (advanceSlot itDelta itDepth) nextShadowed child
