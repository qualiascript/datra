{-# LANGUAGE PatternSynonyms #-}

-- | Recursive interpretation of the parsed Datra AST.
--
-- This module owns the mutually recursive expression-evaluation knot. Checked
-- semantic operations and their strongly typed failures remain in 'DatraTypes';
-- structural scope and closure operations live in sibling Evaluation modules.
module Evaluation.Expression
  ( evaluateExpressionInScope
  , executeExpressionInScope
  , executeExpressionInScopeAt
  , evalInScopeWith
  , evalWithDeclarationOwner
  , evaluateWithExpression
  , dependentDeclarationFamilyValueForBindings
  , evaluateSingletonDeclarationValue
  , evaluateDeclarationScope
  , executeExpressionBlock
  , executeExpressionBlockAt
  ) where

import Control.Monad (foldM)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraTypes.Evaluation
import DatraTypes.Scope
import Evaluation.Declaration hiding (evaluateSingletonDeclarationValue)
import Evaluation.Declaration qualified as Declaration
import Evaluation.Declaration.Admission (declarationNameEvidenceFor, proveDeclarationNames)
import Evaluation.Declaration.Projection
import Evaluation.Expression.Block qualified as Block
import Evaluation.Expression.Lookup (evaluateLookup)
import Evaluation.Expression.Map
import Evaluation.Expression.Protected
import Evaluation.Expression.Recursion
import Evaluation.Expression.StringTemplate
import Evaluation.Expression.With qualified as With
import Evaluation.Function
  ( createFunctionWithEvaluatedTypes
  , evaluateFunctionType
  , prepareFunctionSignature
  , seedCallableValue
  )
import Evaluation.Identifier (interpretIdentifierExpression)
import Evaluation.Identifier qualified as Identifier
import Evaluation.Scope
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.Frame (admitDeclarationFrame)
import Evaluation.Scope.Lookup
  ( resolveIdentifierAccess
  , selectLexicalDeclaration
  , selectUnprotectedDeclaration
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , SimpleIdentifierString (..)
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , attachedFunctionSignature
  , dependentDeclarationIsLet
  , functionTypeSignature
  , optionalIdentifierExpression
  , stringTemplateBodyFromSegments
  )
import DatraLanguage.DependentDeclaration (literalTemplateBranches)
import DatraLanguage.ContextualDeclaration
import DatraTypes
import Evaluation.Scope.GenericProtection
import Evaluation.Scope.Protection
import DatraLanguage.Application (applicationFrom)
import DatraOrdinal
  ( isZeroOrdinal
  )

evaluateExpressionInScope
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateExpressionInScope scope =
  evalInScopeWith rootEvaluationIdentity scope emptyResolutionStack

executeExpressionInScope
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
executeExpressionInScope = executeExpressionInScopeAt rootEvaluationIdentity

executeExpressionInScopeAt
  :: EvaluationIdentity
  -> Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
executeExpressionInScopeAt identity scope expressionValue = do
  value <- evalInScopeWith identity scope emptyResolutionStack expressionValue
  block <- maybe
    (Left (ExpectedExpressionBlock (interpretedValueKind value)))
    Right
    (interpretedExpressionBlock value)
  executeExpressionBlockAt identity scope block

dependentDeclarationFamilyForScope
  :: ResolutionStack
  -> DeclarationGroup
  -> DependentDeclarationFamily
dependentDeclarationFamilyForScope resolving =
  declarationFamily (selectDependentDeclarationMember evalWithDeclarationOwner resolving)
    (dependentDeclarationProjections evalWithDeclarationOwner resolving)

-- | Project ordinary declaration bindings through the same complete-family
-- machinery used by contextual @this@. Keeps the bindings spine lazy and
-- defers pairwise overlap checking to member demand.
dependentDeclarationFamilyValueForBindings
  :: EvaluationIdentity
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
dependentDeclarationFamilyValueForBindings identity bindings =
  Right (dependentDeclarationFamilyValue
    (dependentDeclarationFamilyForScope emptyResolutionStack (uncheckedDeclarationGroup identity bindings)))

evalInContextualContinuationScopeWith
  :: EvaluationIdentity
  -> ContextualRole
  -> Either InterpretingError InterpretedValue
  -> Scope
  -> ResolutionStack
  -> Interpreter
evalInContextualContinuationScopeWith
    identity role contextualValue parent resolving
    expressionValue = do
  let child = extendContextualScope role contextualValue
        (enterScope identity genericContinuationHandoff parent)
      bodyId :& _ = forkIdentities identity
  result <- evalInScopeWith bodyId child resolving expressionValue
  pure (handoffScopeValue child result)

executeExpressionBlock
  :: Scope
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlock = executeExpressionBlockAt rootEvaluationIdentity

executeExpressionBlockAt
  :: EvaluationIdentity
  -> Scope
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlockAt identity scope =
  executeExpressionBlockWith identity scope emptyResolutionStack

executeExpressionBlockWith
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlockWith identity scope resolving =
  Block.executeExpressionBlockAt
    evalInScopeWith
    (blockFrameAdmitter resolving)
    identity
    scope
    resolving

evaluateWithExpression
  :: Scope
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpression scope =
  evaluateWithExpressionAt rootEvaluationIdentity scope emptyResolutionStack

evaluateWithExpressionAt
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpressionAt = With.evaluateWithExpressionAt
  evalInScopeWith executeExpressionBlockWith

evalInScopeWith :: ScopedInterpreter
evalInScopeWith = evalWithDeclarationOwner Nothing

evalWithDeclarationOwner :: DeclarationInterpreter
evalWithDeclarationOwner owner identity scope resolving expressionValue =
  case expressionValue of
    EllipsisNatural value -> Right (naturalValue value)
    EllipsisLiteral -> Right (formulationValue naturalFormulationLevel)
    Skip -> Right skipValue
    StringTemplate parts ->
      evaluateStringTemplate protection interpret parts
    LiteralTemplate part ->
      case literalTemplateBranches part of
        [] -> Right neverValue
        branches -> do
          evaluated <- traverse (evaluateLiteralBranch . NonEmpty.toList) branches
          case evaluated of
            [] -> Right neverValue
            firstVal : restVals -> foldM eitherValue firstVal restVals
      where
        evaluateLiteralBranch segments =
          evaluateStringTemplate protection interpret (stringTemplateBodyFromSegments segments)
    IdentifierExpression body -> interpretIdentifierExpression interpret body
    AtlasMap expressions ->
      interpretProtectedAtlasMap makeAtlasMap expressions
    ArgumentativeMap expressions ->
      interpretProtectedValues expressions makeArgumentativeMapPreservingSingleton
    MapSequence expressions ->
      interpretProtectedAtlasMap makeAtlasMap expressions
    SyntaxBoundary inner ->
      evalWithDeclarationOwner owner identity scope resolving inner
    UnresolvedApplication expressions ->
      interpretOwnedFirst (applicationFrom expressions)
    ReverseMapSpecification target source ->
      interpretOwnedFirst (MapSpecification source target)
    ReverseOverload supplied defaults ->
      interpret (Overload defaults supplied)
    ReverseSafeOverload supplied defaults ->
      interpret (SafeOverload defaults supplied)
    MapExpansion left right ->
      interpretProtectedValues [left, right] (Right . buildAtlasExpansionFromValues)
    SuperEllipsisRange lower upper ->
      checkedBinary boundedRangeValue lower upper
    SuperEllipsisRangePlus lower ->
      checkedUnary openPlusRangeValue lower
    SuperEllipsisRangeMinus upper ->
      checkedUnary openMinusRangeValue upper
    EitherType left right -> binaryWith interpretOwnedFirst interpretOwnedSecond eitherValue left right
    OptionalType operand -> interpretOwnedFirst operand >>= optionalValue
    MaybeThen optional branch -> do
      optionalResult <- interpret optional >>= unconsList
      runProtected1 protection optionalResult $ \actualOptional ->
        case justUnderlying actualOptional of
          Just _ -> do
            result <- evalInContextualContinuationScopeWith
              secondId
              ContextualIt (Right actualOptional)
              scope resolving branch
            liftMaybeResult result
          Nothing ->
            if isNothingValue actualOptional
              then Right nothingValue
              else Left (FunctionEvaluationFailed
                NoApplicableFunctionAlternative)
    Addition left right ->
      checkedBinary (addValues (canonicalValueTextInScope scope)) left right
    Subtraction left right ->
      checkedBinary (subtractValues (canonicalValueTextInScope scope)) left right
    Plus operand -> checkedUnary plusValue operand
    Minus operand -> checkedUnary minusValue operand
    Multiplication left right ->
      checkedBinary (multiplyValues (canonicalValueTextInScope scope)) left right
    Exponentiation base exponentValue ->
      checkedBinary exponentiateValues base exponentValue
    Equality left right -> checkedBinary equalValues left right
    Inequality left right ->
      checkedBinary
        (\actualLeft actualRight ->
          equalValues actualLeft actualRight >>= booleanNotValue)
        left right
    LessThan left right ->
      binaryComparison (== LT) left right
    LessThanOrEqual left right ->
      binaryComparison (/= GT) left right
    GreaterThan left right ->
      binaryComparison (== GT) left right
    GreaterThanOrEqual left right ->
      binaryComparison (/= LT) left right
    Coalization operand -> unary (Right . coalizeValue) operand
    Fun operand ->
      case recursiveCollection recursiveDeclaration scope operand of
        Just collection -> do
          let element = recursiveCollectionElement collection
          elementType <- interpret element
          runProtected1 protection elementType $ \actualElement ->
            pure $ case collection of
              RecursiveList _ -> listTypeValue actualElement
              RecursiveStream _ -> streamTypeValue actualElement
        Nothing -> recursive
      where
        recursive = do
          evalInContextualContinuationScopeWith
            firstId
            ContextualThis
            recursive scope resolving operand
    GenericIntroductionExpression introduction ->
      Left (GenericIntroductionOutsideFunctionType
        (case genericArgumentPolarity introduction of
          GenericProduct ->
            AST.operatorPreferredSymbol AST.GenericProductOperator
          GenericSum ->
            AST.operatorPreferredSymbol AST.ExponentiationOperator))
    FunctionTypeExpression domain codomain -> do
      prepared <- prepareFunctionSignature evalInScopeWith firstId scope resolving
        domain codomain
      evaluateFunctionType protection expressionValue prepared
        (Just (constructFunction secondId (domain, codomain) prepared))
    FunctionApplication function argument
      | Just (domain, codomain) <- functionTypeSignature function -> do
          let seed = interpretSecond argument >>= seedValue thirdId
              signatureResolving = maybe resolving
                (\declaration -> withDeclarationSeed
                  (scopedDeclarationOccurrence declaration)
                  seed
                  resolving)
                owner
          prepared <- prepareFunctionSignature evalInScopeWith firstId scope signatureResolving
            domain codomain
          argumentValue <- interpretSecond argument
          case interpretedExpressionBlock argumentValue of
            Just block ->
              constructFunction thirdId (domain, codomain) prepared block
            Nothing -> do
              callable <- evaluateFunctionType protection function prepared Nothing
              applyDeclarationValue thirdId scope callable argumentValue
    FunctionApplication function argument -> do
      let supplied = interpretSecond argument
      callable <- interpretFirst function
      case dependentDeclarationBranchApplication callable of
        Just (InvokeNativeDeclarationBranch _ _) ->
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        _ ->
          let argumentValue = maybe supplied Right
                (captureDeclarationArgument callable argument)
          in argumentValue >>= applyDeclarationValue thirdId scope callable
    DeclarationBranchApplication reference captures ->
      withReferencedDeclarationBranch firstId scope resolving reference $ \selected ->
        invokeSelectedDeclarationApplication evalWithDeclarationOwner secondId
          resolving scope (\childId -> evalInScopeWith childId scope resolving)
          reference selected [] (map SourceCapture captures)
    DeclarationExpression _ -> Left OperationHasNoEffect
    DeclarationBranchExpression reference ->
      withReferencedDeclarationBranch firstId scope resolving reference $ \selected ->
        evaluateSelectedDeclarationBranch evalWithDeclarationOwner resolving reference selected []
    LineBreak -> Left OperationHasNoEffect
    UnresolvedSyntaxLiteral _ -> Left OperationHasNoEffect
    ProviderQualifiedExpression _ _ -> Left OperationHasNoEffect
    IdentifierReference (SimpleIdentifierString name) ->
      resolveIdentifierAccess selectLexicalMember scope name
    Lookup operand ->
      interpret operand >>= evaluateLookup selectLexicalMember scope
    MapConcatenation left right
      | AtlasMap [] <- right ->
          case left of
            -- The postfix comma in @A, B,@ delegates its diagnostic decision
            -- to the enclosed binary concatenation.
            MapConcatenation _ _ -> binary concatenateValues left right
            _ -> checkedConcatenation
              RedundantConcatenation
              (\actualLeft _ -> actualLeft)
              left
              right
      | otherwise -> checkedConcatenation
          RedundantConcatenation
          (\actualLeft actualRight ->
            buildAtlasMapFromValues
              makeAtlasMap
              [left, right]
              [actualLeft, actualRight])
          left
          right
    Overload defaults supplied ->
      binary overloadValues defaults supplied
    SafeOverload defaults supplied ->
      binary safeOverloadValues defaults supplied
    ScopedExpression operand body -> do
      source <- interpret operand
      runProtected1 protection source $ \actual ->
        enterOpenedScope secondId actual body
    MapAccess mapOperand insertionOperand ->
      case lazyRecursivePrefix recursiveDeclaration scope mapOperand of
        Just (captured, prefix) -> do
          insertion <- interpretSecond insertionOperand
          accessRepeatedPrefix
            (evalInScopeWith firstId captured resolving) prefix insertion
        Nothing -> binary accessValues mapOperand insertionOperand
    optionalName
      | Just (present, missing) <-
          optionalIdentifierExpression optionalName -> do
            presentValue <- interpretFirst present
            missingValue <- interpretSecond missing
            runProtected2 protection presentValue missingValue $ \actualPresent actualMissing -> do
              case identifierNameLang actualPresent of
                Just names -> requireNonPrivateOptionalName names
                Nothing -> Right ()
              eitherValue actualPresent actualMissing
    MapSpecification sourceOperand (DependentArgument name Nothing) -> do
      source <- interpret sourceOperand
      runProtected1 protection source $ \actualSource ->
        interpretDependentArgumentName Identifier.ValueBinding name actualSource
    MapSpecification sourceOperand targetOperand@(DependentArgument name (Just _)) -> do
      source <- interpretFirst sourceOperand
      target <- interpretSignatureWith secondId (seedValue thirdId source) targetOperand
      assignToDependentArgument name source target
    MapSpecification sourceOperand targetOperand -> do
      source <- interpretFirst sourceOperand
      target <- interpretSignatureWith secondId (seedValue thirdId source) targetOperand
      specifyProtectedValues scope source target
    DependentArgument _ Nothing -> Left OperationHasNoEffect
    DependentArgument nameExpression (Just typeAnnotationExpression) -> do
      typeAnnotation <- interpret typeAnnotationExpression
      interpretDependentArgumentName Identifier.TypedBinding nameExpression typeAnnotation

  where
    firstId :& secondId :& thirdId :& _ = forkIdentities identity
    selectLexicalMember = selectDependentDeclarationMember evalWithDeclarationOwner resolving
    recursiveDeclaration = selectUnprotectedDeclaration selectLexicalMember
    protection = scopeActivation scope
    interpret = interpretFirst
    constructFunction fnIdentity = createFunctionWithEvaluatedTypes evalInScopeWith
      (blockFrameAdmitter emptyResolutionStack)
      (selectLexicalDeclaration selectLexicalMember)
      declarationSelf fnIdentity scope resolving
    seedValue seedIdentity = seedCallableValue evalInScopeWith
      (Just (blockFrameAdmitter emptyResolutionStack))
      seedIdentity scope resolving
    declarationSelf = do
      declaration <- owner
      if scopedDeclarationHasNoCaptures declaration
        then Just (scopedDeclarationOccurrence declaration)
        else Nothing
    interpretFirst = evalInScopeWith firstId scope resolving
    interpretSecond = evalInScopeWith secondId scope resolving
    interpretOwnedFirst = evalWithDeclarationOwner owner firstId scope resolving
    interpretOwnedSecond = evalWithDeclarationOwner owner secondId scope resolving
    interpretSignatureWith sigId seed signature
      | Just _ <- attachedFunctionSignature expressionValue
      , Just declaration <- owner = evalInScopeWith sigId
          scope (withDeclarationSeed (scopedDeclarationOccurrence declaration) seed resolving) signature
      | otherwise = evalInScopeWith sigId scope resolving signature
    interpretDependentArgumentName bindingKind =
      Identifier.interpretDependentArgumentName
        bindingKind
        protection
        interpretSecond
        (\supplied -> evalInContextualContinuationScopeWith
          secondId
          ContextualIt supplied
          scope resolving)
    assignToDependentArgument name source target
      | Nothing <- identifierUnderlyingValue source =
          case evaluatedIdentifierNameAndUnderlying target of
            Just (targetNames, targetAnnotation) ->
              runProtected2 protection source targetAnnotation $ \actualSource actualAnnotation ->
                case assignIdentifierValues targetNames actualAnnotation actualSource of
                  Right assigned -> Right assigned
                  Left _ ->
                    specifyProtectedValues scope
                      (identifierTypeValue targetNames actualSource) target
            Nothing
              | isJust (identifierUnderlyingValue target) -> do
                  namedSource <- runProtected1 protection source
                    (interpretDependentArgumentName Identifier.ValueBinding name)
                  specifyProtectedValues scope namedSource target
              | otherwise -> specifyProtectedValues scope source target
      | otherwise = specifyProtectedValues scope source target
    unary operation operand = do
      value <- interpret operand
      runProtected1 protection value operation
    binary = binaryWith interpretFirst interpretSecond
    binaryWith evaluateLeft evaluateRight operation left right = do
      leftValue <- evaluateLeft left
      rightValue <- evaluateRight right
      runProtected2 protection leftValue rightValue operation
    checkedConcatenation rejection comparison left right = do
      leftValue <- interpretFirst left
      rightValue <- interpretSecond right
      runProtected2 protection leftValue rightValue $ \actualLeft actualRight -> do
        result <- concatenateValues actualLeft actualRight
        equivalent <-
          equalValues result (comparison actualLeft actualRight)
            >>= booleanCondition
        if equivalent then Left rejection else Right result
    checkedUnary operation operand = do
      value <- interpret operand
      checkedProtectedUnary protection operation value
    checkedBinary operation left right = do
      leftValue <- interpretFirst left
      rightValue <- interpretSecond right
      checkedProtectedBinary protection operation leftValue rightValue
    enterOpenedScope openedIdentity actual selectedBody = do
      let activated = enterScope openedIdentity genericContinuationHandoff scope
          child = openIsolatedProvider actual activated
          bodyId :& _ = forkIdentities openedIdentity
      value <- evalInScopeWith bodyId child resolving selectedBody
      pure (handoffScopeValue child value)
    interpretProtectedValues expressions operation = do
      values <- traverse
        (\(childId, expr) -> evalInScopeWith childId scope resolving expr)
        (indexedEvaluationIdentities identity expressions)
      runProtectedOperation protection values operation
    interpretProtectedAtlasMap buildMap expressions = do
      values <- traverse
        (\(childId, expr) -> evalInScopeWith childId scope resolving expr)
        (indexedEvaluationIdentities identity expressions)
      runProtectedOperation protection values $ \actuals ->
        Right (buildAtlasMapFromValues buildMap expressions actuals)
    binaryComparison predicate = checkedBinary $ \actualLeft actualRight ->
      booleanValue . predicate <$> compareIntegerLimitValues actualLeft actualRight
    liftMaybeResult result = case justUnderlying result of
      Just _ -> pure result
      Nothing ->
        if isNothingValue result
          then Right nothingValue
          else optionalValue result >>= contextuallySpecify result
    unconsList value = do
      let orderType = interpretedMapFinalOrderType (interpretedMap value)
      if isZeroOrdinal orderType
        then Right nothingValue
        else do
          headValue <- accessValues value (naturalValue 0)
          tailRange <- naturalRangeUpwardsValue 1
          tailValue <- accessValues value tailRange
          let pair = makeFlatAtlasMap
                (map (coalizeMapMemberAt flatAtlasPages) [headValue, tailValue])
          optionalValue pair >>= contextuallySpecify pair
evaluateDeclarationScope
  :: EvaluationIdentity
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScope identity enclosing =
  evaluateDeclarationScopeWith identity enclosing emptyResolutionStack

evaluateDeclarationScopeWith
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScopeWith identity enclosing resolving entries =
  snd <$> admitDeclarationScopeWithin
    (enterScope identity genericContinuationHandoff enclosing)
    resolving
    entries

withBlockThis :: ResolutionStack -> DeclarationGroup -> Scope -> Scope
withBlockThis resolving declarations = extendContextualScope ContextualThis
  (Right (dependentDeclarationFamilyValue (dependentDeclarationFamilyForScope resolving declarations)))

blockFrameAdmitter :: ResolutionStack -> Block.BlockFrameAdmitter
blockFrameAdmitter resolving = Block.BlockFrameAdmitter
  { Block.admitBlockFrame = \base entries -> admitDeclarationScopeWithin base resolving entries
  , Block.installBlockThis = withBlockThis resolving
  }

admitDeclarationScopeWithin
  :: Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError (DeclarationGroup, Scope)
admitDeclarationScopeWithin enclosing resolving entries =
  admitDeclarationFrame (withBlockThis resolving)
    (proveDeclarationNames evalSchema)
    (declarationNameEvidenceFor evalSchema)
    (attachDeclarationCanonicalEvidence evalWithDeclarationOwner resolving)
    enclosing
    [ (dependentDeclarationIsLet entry, sourceDependentDeclarationBinding entry)
    | entry <- entries
    ]
  where
    evalSchema = evaluateDeclarationSchemaFor evalWithDeclarationOwner resolving

-- | Resolve the structural reference and prepare only its selected branch.
-- The declaration implementation is forced by the callable's consumer.
withReferencedDeclarationBranch
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> (ScopedDependentDeclarationBranch -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
withReferencedDeclarationBranch identity scope resolving reference consume =
  case declarationReferenceProvider reference of
    Just (CallerProvider provider) -> do
      value <- evalInScopeWith identity scope resolving provider
      runProtected1 (scopeActivation scope) value $ \actual ->
        demand (scopedDeclarationGroupForValue actual >>= resolveDeclarationBranchInGroup reference)
    _ -> demand (resolveStaticDeclarationBranch reference scope)
  where
    demand = maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)) consume


-- | Demand a retained singleton literal declaration directly through the recursive evaluator.
evaluateSingletonDeclarationValue
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> Either InterpretingError (Maybe InterpretedValue)
evaluateSingletonDeclarationValue = Declaration.evaluateSingletonDeclarationValue evalWithDeclarationOwner
