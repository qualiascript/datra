-- | Shared lazy inverse-proof construction for source functions and canonical
-- @val@ declarations.
--
-- Functions own their own lazy 'FunctionInverseProof'. Dependent @val@ branches
-- whose RHS is a capture-free uncoalized function delegate directly to that
-- function's inverse proof; expression bodies referencing captures or @it@ use
-- the exact same structural + common-sense numeric + finite-exhaustion builder.
module Evaluation.Inverse
  ( CaptureDependency (..)
  , mayDependOnCaptures
  , analyzeCaptureDependency
  , deriveFunctionInverse
  , prepareDeclarationCanonicalEvidence
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (evalStateT, execState, modify', runState, state)
import Data.Functor.Const (Const (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (..)
  , DependentDeclaration (..)
  , Expression (..)
  , GenericArgument (genericArgumentName)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , dependentDeclarationIsLet
  , literalIdentifierName
  , simpleIdentifierStringText
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt)
  , contextualAccessRole
  , contextualPrivateName
  , contextualSurfaceName
  , isContextualAccessOf
  )
import DatraLanguage.DependentDeclaration (identifierExpressionBranches)
import DatraLanguage.Scoping
  ( ChildScope (..)
  , declarationStaticNames
  , dependentArgumentParts
  , staticIdentifierNames
  , traverseScopedExpressionChildren
  )
import DatraTypes
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.FunctionType
  ( GenericBinder
  , functionTypeIdentifiers
  , traverseFunctionTypeGenerics
  )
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
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationScope
  )
import Numeric.Natural (Natural)

-- | Whether an expression may depend on enclosing declaration captures or @it@.
data CaptureDependency
  = CaptureIndependent
  | UsesCaptures
  | CaptureDependencyUnknown
  deriving (Eq, Show)

mayDependOnCaptures :: CaptureDependency -> Bool
mayDependOnCaptures CaptureIndependent = False
mayDependOnCaptures UsesCaptures = True
mayDependOnCaptures CaptureDependencyUnknown = True

newtype CaptureDependencyMonoid = CaptureDependencyMonoid
  { getCaptureDependency :: CaptureDependency }

instance Semigroup CaptureDependencyMonoid where
  CaptureDependencyMonoid left <> CaptureDependencyMonoid right =
    CaptureDependencyMonoid (combineCaptureDependency left right)

instance Monoid CaptureDependencyMonoid where
  mempty = CaptureDependencyMonoid CaptureIndependent

combineCaptureDependency :: CaptureDependency -> CaptureDependency -> CaptureDependency
combineCaptureDependency UsesCaptures _ = UsesCaptures
combineCaptureDependency _ UsesCaptures = UsesCaptures
combineCaptureDependency CaptureDependencyUnknown _ = CaptureDependencyUnknown
combineCaptureDependency _ CaptureDependencyUnknown = CaptureDependencyUnknown
combineCaptureDependency CaptureIndependent CaptureIndependent = CaptureIndependent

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
  provedCandidates <- evalStateT (traverse proveNext branches) (0 :: Natural)
  combined <- sumValueImages provedCandidates
  valueImage <- case combined of
    Right proved -> Right proved
    Left (providers, decision) -> requireProvedValueImage providers decision
  pure (makeDeclarationCanonicalEvidence occurrence nameEvidence valueImage evaluateWitness)
  where
    occurrence = scopedDeclarationOccurrence scoped
    captured = scopedDependentDeclarationScope scoped
    writtenHead = case dependentDeclarationBindingHead (scopedDeclarationBinding scoped) of
      IdentifierExpressionBody expr -> expr
    evaluateBranchTuple branchOrdinal branch values =
      evaluateWitness (DeclarationSourceWitness branchOrdinal branch values)
    proveNext branch = do
      branchOrdinal <- state (\idx -> (idx, idx + 1))
      lift (proveBranch occurrence captured writtenHead evaluateStaticInScope
        (evaluateBranchTuple branchOrdinal branch)
        scoped branchOrdinal branch)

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
      | not (mayDependOnCaptures (analyzeCaptureDependency captured captureNames impl)) = do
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
    captureNames = slotNameSet slots
    slotByName :: Map String (Natural, PreparedDependentSlot)
    slotByName = snd $ execState (mapM_ registerSlot slots) (0, Map.empty)
      where
        registerSlot slot = modify' $ \(idx, acc) ->
          let nextAcc = case preparedDependentSlotName slot of
                Just name -> Map.insert name (idx, slot) acc
                Nothing -> acc
          in (idx + 1, nextAcc)
    itName = contextualSurfaceName ContextualIt
    isIndependent = not . mayDependOnCaptures . analyzeCaptureDependency captured captureNames

    go (SyntaxBoundary inner) = go inner
    go current
      | isContextualAccessOf ContextualIt current = Just <$> contextualItSlotInverter slots
    go current
      | isIndependent current = do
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
      | isIndependent targetOperand = do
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
      | isIndependent left = applyNumericConstOp NumericalAddConstant left right
      | isIndependent right = applyNumericConstOp NumericalAddConstant right left
      | otherwise = Right Nothing
    go (Subtraction left right)
      | isIndependent right = applyNumericConstOp NumericalSubtractConstant right left
      | isIndependent left = applyNumericConstOp NumericalSubtractFromConstant left right
      | otherwise = Right Nothing
    go (Multiplication left right)
      | isIndependent left = applyNumericConstOp NumericalMultiplyConstant left right
      | isIndependent right = applyNumericConstOp NumericalMultiplyConstant right left
      | otherwise = Right Nothing
    go (Exponentiation baseExpr expExpr)
      | isIndependent expExpr = do
          expVal <- evaluateStatic expExpr
          case requireNaturalExponent expVal of
            Right n -> applyNumericOp (NumericalExponentConstant n) baseExpr
            Left _ -> Right Nothing
      | otherwise = Right Nothing
    -- Composition with a callable carrying FunctionInverseEvidence.
    go (FunctionApplication fnExpr argExpr)
      | isIndependent fnExpr = do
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
    [ name
    | slot <- slots
    , Just name <- [preparedDependentSlotName slot]
    ]

-- | Analyze whether an expression depends on enclosing declaration capture
-- slots or @it@, using 'NameDomain' for dynamic 'Lookup' and branch heads,
-- checking bare/dynamic @_it@, and delegating function-type telescopes and
-- nested @do@ blocks semantically.
analyzeCaptureDependency :: Scope -> Set String -> Expression -> CaptureDependency
analyzeCaptureDependency scope captureNames = go 0 initialActive
  where
    itSurface = contextualSurfaceName ContextualIt
    itPrivate = contextualPrivateName ContextualIt
    initialActive = Set.insert itSurface captureNames

    isBarePrivateIt (SyntaxBoundary inner) = isBarePrivateIt inner
    isBarePrivateIt (IdentifierReference (SimpleIdentifierString name)) = name == itPrivate
    isBarePrivateIt _ = False

    activeNameDomain itDepth active =
      let activeNames =
            [ name
            | name <- Set.toList active
            , name /= itSurface || itDepth == 0
            ]
            <> [itPrivate | itDepth == 0]
      in foldr (unionNameDomain . literalNameDomain) emptyNameDomain activeNames

    isExpressionBlockRef ref = case resolveStaticDeclarationBranch ref scope of
      Just branch ->
        case scopedDependentDeclarationEvaluatedImplementation
               (scopedDependentDeclarationBranchDeclaration branch) of
          Just (NativeDependentDeclarationHook ExpressionBlockDeclarationHook) -> True
          _ -> False
      Nothing -> False

    go :: Natural -> Set String -> Expression -> CaptureDependency
    go itDepth active expr
      | Just (ContextualIt, depth) <- contextualAccessRole expr =
          case compare depth itDepth of
            LT -> CaptureIndependent
            EQ -> UsesCaptures
            GT -> CaptureDependencyUnknown
      | FunctionApplication fn arg <- expr
      , isBarePrivateIt fn =
          combineCaptureDependency (go itDepth active arg) CaptureDependencyUnknown
      | isBarePrivateIt expr =
          if itDepth == 0 then UsesCaptures else CaptureDependencyUnknown
      | FunctionApplication sigExpr (DeclarationBranchApplication ref captures) <- expr
      , Just (domain, codomain) <- unwrapFunctionType sigExpr
      , isExpressionBlockRef ref =
          let (sigDep, genericNames) = analyzeFunctionType itDepth active domain codomain
              paramNames = Set.fromList
                [ simpleIdentifierStringText s
                | paramExpr <- functionTypeIdentifiers domain
                , Just (headExpr, _, _, _) <- [dependentArgumentParts paramExpr]
                , s <- staticIdentifierNames headExpr
                ]
              bodyActive = Set.difference (Set.difference active genericNames) paramNames
              refDep = analyzeBranchHead itDepth active ref
              capturesDep = analyzeBlockCaptures (itDepth + 1) bodyActive captures
          in foldr combineCaptureDependency CaptureIndependent [sigDep, refDep, capturesDep]
      | FunctionTypeExpression domain codomain <- expr =
          fst (analyzeFunctionType itDepth active domain codomain)
      | otherwise = case expr of
          GenericIntroductionExpression _ -> CaptureDependencyUnknown
          IdentifierReference (SimpleIdentifierString name)
            | name == itSurface ->
                if itDepth == 0 && Set.member name active
                  then UsesCaptures
                  else CaptureIndependent
            | otherwise ->
                if Set.member name active then UsesCaptures else CaptureIndependent
          Lookup operand ->
            let operandDep = go itDepth active operand
                queryDomain = staticExpressionNameDomain operand
                overlapDep = case decideNameDomainOverlap queryDomain (activeNameDomain itDepth active) of
                  DecisionRefuted -> CaptureIndependent
                  DecisionProved _ -> UsesCaptures
                  DecisionUndecidable -> CaptureDependencyUnknown
            in combineCaptureDependency operandDep overlapDep
          DeclarationBranchExpression ref ->
            analyzeBranchHead itDepth active ref
          DeclarationBranchApplication ref captures ->
            foldr combineCaptureDependency
              (analyzeBranchHead itDepth active ref)
              (map (go itDepth active) captures)
          _ -> getCaptureDependency . getConst $ traverseScopedExpressionChildren visitChild expr
      where
        visitChild childScope child = Const . CaptureDependencyMonoid $
          let shadowed = Set.fromList (map simpleIdentifierStringText (childScopeLexicalNames childScope))
              nextActive = Set.difference active shadowed
              itDelta = fromIntegral (length (filter (== ContextualIt) (childScopeContextualRoles childScope)))
          in go (itDepth + itDelta) nextActive child

    analyzeBranchHead itDepth active ref =
      let providerDep = case declarationReferenceProvider ref of
            Just (CallerProvider source) -> go itDepth active source
            _ -> CaptureIndependent
          targetDomain = activeNameDomain itDepth active
          headDep = foldr combineCaptureDependency CaptureIndependent
            [ case decideNameDomainOverlap (skeletonNameDomain (NonEmpty.toList parts)) targetDomain of
                DecisionRefuted -> CaptureIndependent
                DecisionProved _ -> UsesCaptures
                DecisionUndecidable -> CaptureDependencyUnknown
            | parts <- identifierExpressionBranches (declarationReferenceHead ref)
            ]
      in combineCaptureDependency providerDep headDep

    analyzeFunctionType itDepth active domain codomain =
      let ((_, _, (_, finalActive)), dep) =
            runState
              (traverseFunctionTypeGenerics
                extendGeneric
                applyChild
                visitExpr
                (itDepth, active)
                domain
                codomain)
              CaptureIndependent
          addedNames = Set.difference active finalActive
      in (dep, addedNames)
      where
        extendGeneric arg (d, act) =
          let names = Set.fromList (map simpleIdentifierStringText (staticIdentifierNames (genericArgumentName arg)))
          in pure (d, Set.difference act names)
        applyChild childScope (d, act) =
          let shadowed = Set.fromList (map simpleIdentifierStringText (childScopeLexicalNames childScope))
              itDelta = fromIntegral (length (filter (== ContextualIt) (childScopeContextualRoles childScope)))
          in (d + itDelta, Set.difference act shadowed)
        visitExpr (d, act) e = do
          modify' (combineCaptureDependency (go d act e))
          pure e

    analyzeBlockCaptures itDepth active captures = case captures of
      [blockCapture, yieldCapture] ->
        let (blockDep, introduced) = analyzeBlockCapture itDepth active blockCapture
            yieldDep = go itDepth (Set.difference active introduced) yieldCapture
        in combineCaptureDependency blockDep yieldDep
      _ -> foldr combineCaptureDependency CaptureIndependent (map (go itDepth active) captures)

    analyzeBlockCapture itDepth active capture = case capture of
      SyntaxBoundary inner -> analyzeBlockCapture itDepth active inner
      DeclarationExpression decl ->
        analyzeBlockItems itDepth active [Left decl]
      MapSequence entries ->
        analyzeBlockItems itDepth active (map toItem entries)
      AtlasMap entries ->
        analyzeBlockItems itDepth active (map toItem entries)
      _ -> (go itDepth active capture, Set.empty)
      where
        toItem (DeclarationExpression decl) = Left decl
        toItem e = Right e

    analyzeBlockItems itDepth active items =
      let letShadowed = Set.fromList
            [ simpleIdentifierStringText name
            | Left decl <- items
            , dependentDeclarationIsLet decl
            , name <- declarationStaticNames decl
            ]
          step acc _ [] = (CaptureIndependent, acc)
          step acc curActive (item : rest) = case item of
            Left decl ->
              let declDep = go itDepth curActive (DeclarationExpression decl)
                  added = if dependentDeclarationIsLet decl
                    then Set.empty
                    else Set.fromList (map simpleIdentifierStringText (declarationStaticNames decl))
                  (restDep, finalAcc) = step (Set.union acc added) (Set.difference curActive added) rest
              in (combineCaptureDependency declDep restDep, finalAcc)
            Right e ->
              let eDep = go itDepth curActive e
                  (restDep, finalAcc) = step acc curActive rest
              in (combineCaptureDependency eDep restDep, finalAcc)
      in step letShadowed (Set.difference active letShadowed) items

staticExpressionNameDomain :: Expression -> NameDomain
staticExpressionNameDomain expr = case expr of
  SyntaxBoundary inner -> staticExpressionNameDomain inner
  AsciiStringLiteral literal -> literalNameDomain literal
  StringTemplate parts ->
    foldr (concatNameDomain . partDomain) (literalNameDomain "") (NonEmpty.toList parts)
    where
      partDomain (StringTemplateInterpolation inner) = staticExpressionNameDomain inner
  MapConcatenation left right ->
    concatNameDomain (staticExpressionNameDomain left) (staticExpressionNameDomain right)
  EitherType left right ->
    unionNameDomain (staticExpressionNameDomain left) (staticExpressionNameDomain right)
  Conditional _ consequent alternative ->
    unionNameDomain (staticExpressionNameDomain consequent) (staticExpressionNameDomain alternative)
  _ -> unknownNameDomain

unwrapFunctionType :: Expression -> Maybe (Expression, Expression)
unwrapFunctionType (FunctionTypeExpression domain codomain) = Just (domain, codomain)
unwrapFunctionType (SyntaxBoundary inner) = unwrapFunctionType inner
unwrapFunctionType _ = Nothing
