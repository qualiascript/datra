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

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (..)
  , DependentDeclaration (..)
  , Expression (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , expressionChildren
  , functionTypeSignature
  , literalIdentifierName
  , stripSyntaxBoundary
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt)
  , contextualAccessRole
  , contextualPrivateName
  , contextualRoleNames
  , contextualSurfaceName
  , isContextualAccessOf
  )
import DatraLanguage.DependentDeclaration (bindingNames)
import DatraTypes
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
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
import Numeric.Natural (Natural)

-- | Build a lazy 'FunctionInverseProof' for a source function block.
-- Ordinary non-@val@ functions never force this computation.
deriveFunctionInverse
  :: ScopedInterpreter
  -> Scope
  -> ResolutionStack
  -> InsertionIdentity
  -> [GenericBinder a]
  -> [(String, InterpretedValue)]
  -> InterpretedValue
  -> InterpretedValue
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError FunctionInverseProof
deriveFunctionInverse evaluate captured resolving insertionId generics parameters
    inputDomain codomain bindings result applyInput
  | not (null generics) = Right FunctionInverseUndecidable
  | not (null bindings) =
      finiteExhaustiveFunctionInverse insertionId inputDomain codomain applyInput
  | otherwise = do
      let slots = case parameters of
            [] -> [prepareDependentSlot Nothing inputDomain]
            _ -> [prepareDependentSlot (Just name) domain | (name, domain) <- parameters]
          evaluateStatic = evaluate (scopeChildIdentity 0) captured resolving
      analyzed <- analyzeExpressionInverter slots evaluateStatic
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
  where
    scopeChildIdentity idx = childEvaluationIdentity idx rootEvaluationIdentity

-- | Build a lazy 'DeclarationCanonicalEvidence' for a @val@ declaration from
-- its prepared name evidence and operational branch evaluator.
prepareDeclarationCanonicalEvidence
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> (DeclarationSourceWitness -> Either InterpretingError InterpretedValue)
  -> ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> Either InterpretingError DeclarationCanonicalEvidence
prepareDeclarationCanonicalEvidence evaluateStaticInScope evaluateWitness scoped nameEvidence = do
  branches <- declarationPreparedBranches nameEvidence
  let occurrence = scopedDeclarationOccurrence scoped
      captured = scopedDependentDeclarationScope scoped
      writtenHead = case dependentDeclarationBindingHead (scopedDeclarationBinding scoped) of
        IdentifierExpressionBody expr -> expr
      evaluateBranchTuple branchOrdinal branch values =
        evaluateWitness (DeclarationSourceWitness branchOrdinal branch values)
  candidates <- traverse
    (\(branchOrdinal, branch) ->
      proveBranch occurrence captured writtenHead evaluateStaticInScope
        (evaluateBranchTuple branchOrdinal branch)
        scoped branchOrdinal branch)
    (zip [0 ..] branches)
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
  -> Natural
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
      SourceDependentDeclarationImplementation impl ->
        proveSourceExpression impl
      BoundDeclarationSyntax _ impl ->
        proveSourceExpression impl
      DeclarationCaptureParameter ->
        Right ValueImageUndecided
      BoundGenericWitness {} ->
        Right ValueImageUndecided
  image <- requireProvedValueImage providers decision
  pure (BranchImageCandidate (Just writtenHead) image)
  where
    captures = preparedDeclarationCaptures branch
    captureNames = slotNameSet captures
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
          analyzed <- analyzeExpressionInverter captures evaluateStatic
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
  :: [PreparedDependentSlot]
  -> (Expression -> Either InterpretingError InterpretedValue)
  -> (DeclarationBranchReference Expression -> Either InterpretingError (Maybe FunctionInverseEvidence))
  -> Expression
  -> Either InterpretingError (Maybe BranchSlotInverter)
analyzeExpressionInverter slots evaluateStatic resolveBranch expr = go expr
  where
    captureNames = slotNameSet slots
    slotByName :: Map String (Natural, PreparedDependentSlot)
    slotByName = Map.fromList
      [ (name, (idx, slot))
      | (idx, slot) <- zip [0 ..] slots
      , Just name <- [preparedDependentSlotName slot]
      ]
    itName = contextualSurfaceName ContextualIt

    go (SyntaxBoundary inner) = go inner
    go current
      | isContextualAccessOf ContextualIt current = Just <$> contextualItSlotInverter slots
    go current
      | not (exprReferencesCaptures captureNames current) = do
          value <- evaluateStatic current
          Right (Just (constantSlotInverter value))
    go (IdentifierReference (SimpleIdentifierString name))
      | name == itName = Just <$> contextualItSlotInverter slots
      | Just (idx, slot) <- Map.lookup name slotByName =
          Right (Just (captureSlotInverter idx (preparedDependentSlotPositionalDomain slot)))
      | otherwise = Right Nothing
    go (MapSpecification sourceOperand (DependentArgument nameExpr Nothing))
      | Just (SimpleIdentifierString tag) <- literalIdentifierName nameExpr =
          fmap (assignmentSlotInverter tag) <$> go sourceOperand
      | otherwise = Right Nothing
    go (ReverseMapSpecification target source) =
      go (MapSpecification source target)
    go (MapSpecification sourceOperand targetOperand)
      | not (exprReferencesCaptures captureNames targetOperand) = do
          targetVal <- evaluateStatic targetOperand
          fmap (`specificationSlotInverter` targetVal) <$> go sourceOperand
      | otherwise = Right Nothing
    go (DependentArgument nameExpr (Just typeExpr))
      | Just (SimpleIdentifierString tag) <- literalIdentifierName nameExpr =
          fmap (dependentArgumentSlotInverter tag) <$> go typeExpr
      | otherwise = Right Nothing
    go (Coalization inner) =
      fmap coalizationSlotInverter <$> go inner
    go (ArgumentativeMap entries) = do
      invs <- traverse go entries
      case sequence invs of
        Nothing -> Right Nothing
        Just resolved -> Just <$> argumentativeProductSlotInverter resolved
    go (AtlasMap entries) = do
      invs <- traverse go entries
      pure (orderedProductSlotInverter <$> sequence invs)
    go (MapSequence entries) = do
      invs <- traverse go entries
      pure (orderedProductSlotInverter <$> sequence invs)
    go (StringTemplate parts) = do
      resolved <- traverse resolveTemplatePart parts
      case sequence resolved of
        Nothing -> Right Nothing
        Just nonEmptyParts -> Just <$> stringTemplateSlotInverter nonEmptyParts
      where
        resolveTemplatePart (StringTemplateInterpolation (AsciiStringLiteral lit)) =
          Right (Just (Left lit))
        resolveTemplatePart (StringTemplateInterpolation inner) =
          fmap Right <$> go inner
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
        Just innerInv -> numericalSlotInverter op innerInv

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
            Just evidenceEither -> do
              canonical <- evidenceEither
              let evalWitness witness = do
                    name <- projectDeclarationSourceName witness
                    recovered <- canonicalRecoverValue canonical name
                    case recovered of
                      DecisionProved val -> Right val
                      _ -> Left (NonInjectiveDeclaration (DeclarationInjectivityUndecidable Nothing))
              Right (Just (declarationCanonicalInverse targetOcc canonical evalWitness))
  where
    resolveTarget = resolveStaticDeclarationBranch reference scope

slotNameSet :: [PreparedDependentSlot] -> Set String
slotNameSet slots =
  Set.fromList
    (contextualRoleNames ContextualIt
      <> [name | slot <- slots, Just name <- [preparedDependentSlotName slot]])

-- | Exhaustively check whether an expression mentions any capture slot or @it@
-- from the enclosing declaration scope, accounting for inner constructs that
-- bind their own @ContextualIt@ (function bodies, @MaybeThen@ right branches,
-- and @DependentArgument@ heads).
exprReferencesCaptures :: Set String -> Expression -> Bool
exprReferencesCaptures names = go 0 names
  where
    itSurface = contextualSurfaceName ContextualIt
    itPrivate = contextualPrivateName ContextualIt

    go :: Natural -> Set String -> Expression -> Bool
    go itDepth active expr
      | Just (ContextualIt, depth) <- contextualAccessRole expr =
          depth >= itDepth
      | otherwise = case expr of
          EllipsisNatural _ -> False
          EllipsisLiteral -> False
          Skip -> False
          AsciiStringLiteral _ -> False
          NothingLiteral -> False
          StringTemplate parts -> any (goInterp itDepth active) parts
          IdentifierExpression inner -> go itDepth active inner
          AtlasMap items -> any (go itDepth active) items
          ArgumentativeMap items -> any (go itDepth active) items
          MapSequence items -> any (go itDepth active) items
          SyntaxBoundary inner -> go itDepth active inner
          UnresolvedApplication items -> any (go itDepth active) items
          MapExpansion left right -> go itDepth active left || go itDepth active right
          SuperEllipsisRange left right -> go itDepth active left || go itDepth active right
          SuperEllipsisRangePlus inner -> go itDepth active inner
          SuperEllipsisRangeMinus inner -> go itDepth active inner
          AnyType -> False
          NaturalType -> False
          IntegerType -> False
          BooleanLiteral _ -> False
          BooleanType -> False
          EitherType left right -> go itDepth active left || go itDepth active right
          OptionalType inner -> go itDepth active inner
          MaybeThen left right ->
            go itDepth active left || go (itDepth + 1) active right
          Conditional cond t f ->
            go itDepth active cond || go itDepth active t || go itDepth active f
          Addition left right -> go itDepth active left || go itDepth active right
          Subtraction left right -> go itDepth active left || go itDepth active right
          Plus inner -> go itDepth active inner
          Minus inner -> go itDepth active inner
          Equality left right -> go itDepth active left || go itDepth active right
          Inequality left right -> go itDepth active left || go itDepth active right
          LessThan left right -> go itDepth active left || go itDepth active right
          LessThanOrEqual left right -> go itDepth active left || go itDepth active right
          GreaterThan left right -> go itDepth active left || go itDepth active right
          GreaterThanOrEqual left right -> go itDepth active left || go itDepth active right
          Coalization inner -> go itDepth active inner
          Fun inner -> go itDepth active inner
          GenericIntroductionExpression _ -> True
          FunctionTypeExpression left right ->
            go itDepth active left || go itDepth active right
          FunctionApplication left right
            | Just (domain, codomain) <- functionTypeSignature left ->
                let shadowed = Set.fromList (parameterNamesFrom domain)
                    innerActive = Set.difference active shadowed
                    bodyReferenced = case stripSyntaxBoundary right of
                      IdentifierReference {} -> go itDepth active right
                      _ -> go (itDepth + 1) innerActive right
                in go itDepth active domain
                    || go itDepth innerActive codomain
                    || bodyReferenced
            | otherwise -> go itDepth active left || go itDepth active right
          DeclarationExpression decl -> goDecl itDepth active decl
          DeclarationBranchExpression ref -> goRef itDepth active ref
          DeclarationBranchApplication ref args ->
            goRef itDepth active ref || any (go itDepth active) args
          IdentifierReference (SimpleIdentifierString name)
            | name == itSurface -> itDepth == 0 && Set.member name active
            | name == itPrivate -> Set.member name active
            | otherwise -> Set.member name active
          LineBreak -> False
          UnresolvedSyntaxLiteral _ -> False
          Lookup inner -> go itDepth active inner
          Multiplication left right -> go itDepth active left || go itDepth active right
          Exponentiation left right -> go itDepth active left || go itDepth active right
          MapConcatenation left right -> go itDepth active left || go itDepth active right
          ScopedExpression left right -> go itDepth active left || go itDepth active right
          ProviderQualifiedExpression left right -> go itDepth active left || go itDepth active right
          MapAccess left right -> go itDepth active left || go itDepth active right
          MapSpecification left right -> go itDepth active left || go itDepth active right
          Overload left right -> go itDepth active left || go itDepth active right
          SafeOverload left right -> go itDepth active left || go itDepth active right
          ReverseMapSpecification left right -> go itDepth active left || go itDepth active right
          ReverseOverload left right -> go itDepth active left || go itDepth active right
          ReverseSafeOverload left right -> go itDepth active left || go itDepth active right
          DependentArgument (IdentifierExpressionBody headExpr) mAnn ->
            go (itDepth + 1) active headExpr || maybe False (go itDepth active) mAnn

    goInterp itDepth active (StringTemplateInterpolation inner) = go itDepth active inner
    goDecl itDepth active decl =
      let IdentifierExpressionBody headExpr = dependentDeclarationHead decl
      in go itDepth active headExpr || go itDepth active (dependentDeclarationImplementation decl)
    goRef itDepth active ref = case declarationReferenceProvider ref of
      Just (CallerProvider expr) -> go itDepth active expr
      _ -> False
    parameterNamesFrom expr = case expr of
      DependentArgument {} -> bindingNames expr
      MapSpecification _ (DependentArgument {}) -> bindingNames expr
      _ -> concatMap parameterNamesFrom (expressionChildren expr)
