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
  , evaluateWithExpression
  , dependentDeclarationFamilyValueForBindings
  , evaluateScopedDeclarationValue
  , executeExpressionBlock
  , executeExpressionBlockAt
  -- Stateless evaluation capabilities used while source rewriting derives
  -- syntax visibility directly from Scope.
  , syntaxExpressionType
  , syntaxEvaluator
  ) where

import DatraTypes.Contextual (RecursiveCollection (..))
import DatraTypes.Evaluation
import DatraTypes.Scope
import Evaluation.Declaration hiding (evaluateScopedDeclarationValue)
import Evaluation.Declaration qualified as Declaration
import Evaluation.Declaration.Projection
import Evaluation.Expression.Block qualified as Block
import Evaluation.Expression.Lookup (evaluateLookup)
import Evaluation.Expression.Map
import Evaluation.Expression.Protected
import Evaluation.Expression.Recursion
import Evaluation.Expression.StringTemplate
import Evaluation.Function
  ( PreparedFunctionSignature (..)
  , createFunctionWithEvaluatedTypes
  , evaluateFunctionType
  , prepareFunctionSignature
  )
import Evaluation.Identifier
import Evaluation.Scope
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.DependentDeclarations
  ( admitDeclarationNames
  , buildDeclarationScope
  , dependentDeclarationFamilyValue
  , dependentDeclarationsForValue
  , openDeclarationProvider
  )
import Evaluation.Scope.Lookup
  ( resolveIdentifierAccess
  , scopeNameExists
  , selectClosureDeclaration
  , selectRecursiveDeclaration
  )
import DatraLanguage.Identifier
  ( isIdentifierValue
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , attachedFunctionSignature
  , literalIdentifierName
  , optionalIdentifierExpression
  )
import DatraLanguage.ContextualDeclaration
import DatraTypes
import Evaluation.Scope.GenericProtection
import Evaluation.Scope.Protection
import DatraLanguage.Application (applicationFrom)
import DatraOrdinal
  ( finiteOrdinal
  )

evaluateExpressionInScope
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateExpressionInScope scope =
  evalInScopeWith rootEvaluationIdentity scope []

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
  value <- evalInScopeWith identity scope [] expressionValue
  block <- maybe
    (Left (ExpectedExpressionBlock (interpretedValueKind value)))
    Right
    (interpretedExpressionBlock value)
  blockExecutionValue <$>
    executeExpressionBlockAt identity
      scope [] block

syntaxExpressionType
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
syntaxExpressionType scope expressionValue =
  evaluateExpressionInScope scope
    (maybe expressionValue id (comparisonType expressionValue))

comparisonType :: Expression -> Maybe Expression
comparisonType expressionValue = case expressionValue of
  Equality {} -> Just BooleanType
  Inequality {} -> Just BooleanType
  LessThan {} -> Just BooleanType
  LessThanOrEqual {} -> Just BooleanType
  GreaterThan {} -> Just BooleanType
  GreaterThanOrEqual {} -> Just BooleanType
  _ -> Nothing

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression = syntaxExpressionType
  , observeSyntaxTarget = \_ captured index ->
      evalInScopeWith (scopeChildEvaluationIdentity index captured)
        captured []
  , invokeSyntaxBranch = invokeSelectedSyntax
  }

invokeSelectedSyntax
  :: Scope
  -> ScopedDependentDeclarationBranch
  -> Expression
  -> [(Maybe InterpretedValue, DeclarationCapture)]
  -> Either InterpretingError InterpretedValue
invokeSelectedSyntax caller selected expressionValue captures =
  case expressionValue of
    DeclarationBranchExpression reference -> invoke reference
    DeclarationBranchApplication reference _ -> invoke reference
    -- Identifier application still uses ordinary lexical access, with its
    -- strict-import and protected-shadowing checks.
    _ -> syntaxExpressionType caller expressionValue
  where
    invoke reference = invokeSelectedDeclarationApplication evalWithDeclarationOwner
        (childEvaluationIdentity 2 rootEvaluationIdentity) []
        caller (evaluateExpressionInScope caller) reference selected (map fst captures)
        (map (invocationCapture . snd) captures)
    -- A comparison's rewrite observation supplies its type. A declaration
    -- implementation that takes its result still needs the concrete value.
    invocationCapture (ValueCapture source _)
      | Just _ <- comparisonType source = SourceCapture source
    invocationCapture capture = capture

dependentDeclarationFamilyForScope
  :: ResolutionStack
  -> DeclarationGroup
  -> DependentDeclarationFamily
dependentDeclarationFamilyForScope resolving =
  declarationFamily (selectDependentDeclarationMember evalWithDeclarationOwner resolving)
    (dependentDeclarationProjections evalWithDeclarationOwner resolving)

-- | Project ordinary declaration bindings through the same complete-family
-- machinery used by contextual @this@. Bootstrap hosts use this boundary so
-- they do not construct a parallel named namespace or reproduce declaration
-- selection semantics.
dependentDeclarationFamilyValueForBindings
  :: EvaluationIdentity
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
dependentDeclarationFamilyValueForBindings identity bindings =
  dependentDeclarationFamilyValue
    (dependentDeclarationFamilyForScope [] scoped)
  where
    scope = enterScopeWithDeclarations identity bindings
      genericContinuationHandoff rootScope
    scoped = case scopeDependentDeclarationLayers scope of
      layer : _ -> dependentDeclarationLayerGroup layer
      [] -> UncheckedDeclarations []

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
  result <- evalInScopeWith
    (childEvaluationIdentity 0 identity)
    child resolving expressionValue
  pure (handoffScopeValue child result)

executeExpressionBlock
  :: Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError BlockExecutionResult
executeExpressionBlock = executeExpressionBlockAt rootEvaluationIdentity

executeExpressionBlockAt
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError BlockExecutionResult
executeExpressionBlockAt = Block.executeExpressionBlockAt
  evalInScopeWith
  evaluateDeclarationScopeWithoutContextualThis
  evaluateDeclarationScope

evaluateWithExpression
  :: Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpression = evaluateWithExpressionAt rootEvaluationIdentity

evaluateWithExpressionAt
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpressionAt = Block.evaluateWithExpressionAt
  evalInScopeWith executeExpressionBlockAt

evalInScopeWith :: ScopedInterpreter
evalInScopeWith = evalWithDeclarationOwner Nothing

evalWithDeclarationOwner :: DeclarationInterpreter
evalWithDeclarationOwner owner identity scope resolving expressionValue =
  case expressionValue of
    EllipsisNatural value -> Right (naturalValue value)
    EllipsisLiteral -> Right (formulationValue 1)
    Skip -> Right skipValue
    AsciiStringLiteral value -> asciiStringValue value
    NothingLiteral -> Right nothingValue
    StringTemplate parts ->
      evaluateStringTemplate protection interpret parts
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
      interpretOwnedAt 0 (applicationFrom expressions)
    ReverseMapSpecification target source ->
      interpretOwnedAt 0 (MapSpecification source target)
    ReverseOverload supplied defaults ->
      interpret (Overload defaults supplied)
    ReverseSafeOverload supplied defaults ->
      interpret (SafeOverload defaults supplied)
    MapExpansion left right ->
      interpretProtectedAtlasMap
        makeAtlasExpansion
        [ensureMapLevel left, ensureMapLevel right]
    SuperEllipsisRange lower upper ->
      checkedBinary boundedRangeValue lower upper
    SuperEllipsisRangePlus lower ->
      checkedUnary openPlusRangeValue lower
    SuperEllipsisRangeMinus upper ->
      checkedUnary openMinusRangeValue upper
    NaturalRange origin target -> naturalRangeValue origin target
    NaturalRangeUpwards origin -> naturalRangeUpwardsValue origin
    ValuedNaturalRange origin target ->
      withValuePresentation (ASTPresentation expressionValue)
        <$> valuedNaturalRangeValue origin target
    ValuedNaturalRangeUpwards origin -> valuedNaturalRangeUpwardsValue origin
    AnyType -> Right anyTypeValue
    NaturalType -> naturalTypeValue
    IntegerRange origin target -> integerRangeValue origin target
    IntegerRangeUpwards origin -> integerRangeUpwardsValue origin
    IntegerRangeDownwards origin -> integerRangeDownwardsValue origin
    ValuedIntegerRange origin target -> valuedIntegerRangeValue origin target
    ValuedIntegerRangeUpwards origin -> valuedIntegerRangeUpwardsValue origin
    ValuedIntegerRangeDownwards origin -> valuedIntegerRangeDownwardsValue origin
    IntegerType -> integerTypeValue
    BooleanLiteral value -> Right (booleanValue value)
    BooleanType -> booleanTypeValue
    EitherType left right -> binaryWith interpretOwnedAt eitherValue left right
    OptionalType operand -> interpretOwnedAt 0 operand >>= optionalValue
    MaybeThen optional branch -> do
      optionalResult <- interpret optional >>= unconsList
      runProtectedOperation protection [optionalResult] $ \actuals ->
        case actuals of
          [actualOptional] ->
            case justUnderlying actualOptional of
              Just _ -> do
                result <- evalInContextualContinuationScopeWith
                  (childEvaluationIdentity 1 identity)
                  ContextualIt (Right actualOptional)
                  scope resolving branch
                liftMaybeResult result
              Nothing ->
                if isNothingValue actualOptional
                  then Right nothingValue
                  else Left (FunctionEvaluationFailed
                  NoApplicableFunctionAlternative)
          _ -> Right neverValue
    Conditional condition consequent alternative -> do
      conditionValue <- interpret condition
      runProtectedOperation protection [conditionValue] $ \actuals ->
        case actuals of
          [actualCondition] -> do
            conditionFlag <- booleanCondition actualCondition
            interpret (if conditionFlag then consequent else alternative)
          _ -> Right neverValue
    Addition left right ->
      checkedBinary addValues left right
    Subtraction left right ->
      checkedBinary subtractValues left right
    Plus operand -> checkedUnary plusValue operand
    Minus operand -> checkedUnary minusValue operand
    Multiplication left right ->
      checkedBinary multiplyValues left right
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
          runProtectedOperation protection [elementType] $ \actuals ->
            case actuals of
              [actualElement] -> pure $ case collection of
                RecursiveList _ -> listTypeValue actualElement
                RecursiveStream _ -> streamTypeValue actualElement
              _ -> Right neverValue
        Nothing -> recursive
      where
        recursive = do
          evalInContextualContinuationScopeWith
            (childEvaluationIdentity 0 identity)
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
      prepared <- prepareFunctionSignature evalInScopeWith identity scope resolving
        domain codomain
      evaluateFunctionType protection expressionValue prepared
    FunctionBody bindings result ->
      constructFunction Nothing
        PreparedFunctionSignature
          { signatureParameterSchema = argumentSchemaFromValue anyTypeValue
          , signatureGenericBinders = []
          , signatureOrdinaryDomain = []
          , signatureUpperBounds = []
          , signatureStaticCodomain = Right anyTypeValue
          }
        bindings result
    FunctionApplication
        signature@(FunctionTypeExpression domain codomain)
        (FunctionBody bindings result) -> do
      prepared <- prepareFunctionSignature evalInScopeWith identity scope resolving
        domain codomain
      constructFunction (Just (signature, codomain)) prepared
        bindings result
    FunctionApplication function argument -> do
      let supplied = interpretAt 1 argument
      callable <- interpretSignatureWith 0 supplied function
      case dependentDeclarationBranchApplication callable of
        Just (InvokeNativeDeclarationBranch _ _) ->
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        _ -> supplied >>= applyDeclarationValue (childEvaluationIdentity 2 identity)
          scope callable
    DeclarationBranchApplication reference captures ->
      withReferencedDeclarationBranch scope resolving reference $ \selected ->
        invokeSelectedDeclarationApplication evalWithDeclarationOwner (childEvaluationIdentity 2 identity)
          resolving scope interpret reference selected [] (map SourceCapture captures)
    DeclarationExpression _ -> Left OperationHasNoEffect
    DeclarationBranchExpression reference ->
      withReferencedDeclarationBranch scope resolving reference $ \selected ->
        evaluateSelectedDeclarationBranch evalWithDeclarationOwner resolving reference selected []
    LineBreak -> Left OperationHasNoEffect
    UnresolvedSyntaxLiteral _ -> Left OperationHasNoEffect
    ProviderQualifiedExpression _ _ -> Left OperationHasNoEffect
    IdentifierReference (SimpleIdentifierString name) ->
      resolveIdentifierAccess selectLexicalMember scope name
    Lookup operand -> do
      query <- interpret operand
      evaluateLookup
        (scopeNameExists selectLexicalMember scope)
        (resolveIdentifierAccess selectLexicalMember scope)
        scope
        query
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
      runProtectedOperation protection [source] $ \actuals ->
        case actuals of
          [actual] -> enterOpenedScope
            (childEvaluationIdentity 1 identity) actual body
          _ -> Right neverValue
    MapAccess mapOperand insertionOperand ->
      case lazyRecursivePrefix recursiveDeclaration scope mapOperand of
        Just (captured, prefix) -> do
          insertion <- interpret insertionOperand
          accessRepeatedPrefix
            (evalInScopeWith (childEvaluationIdentity 0 identity)
              captured resolving) prefix insertion
        Nothing -> binary accessValues mapOperand insertionOperand
    optionalName
      | Just (present, missing) <-
          optionalIdentifierExpression optionalName ->
            binary eitherValue present missing
    MapSpecification sourceOperand (DependentArgument name Nothing) -> do
      source <- interpret sourceOperand
      runProtectedOperation protection [source] $ \actuals ->
        case actuals of
          [actualSource] -> do
            target <- interpretDependentArgumentName name actualSource
            specifyValues actualSource target
          _ -> Right neverValue
    MapSpecification sourceOperand targetOperand -> do
      source <- interpretAt 0 sourceOperand
      target <- interpretSignatureWith 1 (Right source) targetOperand
      interpretSpecificationWith protection source target
    DependentArgument _ Nothing -> Left OperationHasNoEffect
    DependentArgument nameExpression (Just typeAnnotationExpression) -> do
      typeAnnotation <- interpret typeAnnotationExpression
      interpretDependentArgumentName nameExpression typeAnnotation

  where
    selectLexicalMember = selectDependentDeclarationMember evalWithDeclarationOwner resolving
    recursiveDeclaration = selectRecursiveDeclaration selectLexicalMember
    protection = scopeActivation scope
    interpret = interpretAt 0
    constructFunction = createFunctionWithEvaluatedTypes evalInScopeWith
      (\body -> evaluateDeclarationScopeWithin body [])
      (selectClosureDeclaration selectLexicalMember)
      declarationSelf identity scope resolving
    declarationSelf = do
      declaration <- owner
      scopedDeclarationOccurrence declaration <$ dependentDeclarationSingletonName declaration
    interpretAt occurrence = evalInScopeWith
      (childEvaluationIdentity occurrence identity)
      scope resolving
    interpretOwnedAt occurrence = evalWithDeclarationOwner owner
      (childEvaluationIdentity occurrence identity)
      scope resolving
    interpretSignatureWith occurrence seed signature
      | Just _ <- attachedFunctionSignature expressionValue
      , Just declaration <- owner = evalInScopeWith (childEvaluationIdentity occurrence identity)
          scope (withDeclarationSeed (scopedDeclarationOccurrence declaration) seed resolving) signature
      | otherwise = interpretAt occurrence signature
    interpretDependentArgumentName nameExpression typeAnnotation =
      case literalIdentifierName nameExpression of
        Just (SimpleIdentifierString identifierString) ->
            interpretSimpleDependentArgument protection
              identifierString typeAnnotation
        Nothing -> case nameExpression of
          IdentifierExpressionBody body ->
            interpretDependentArgumentNameFamily body
      where
        interpretDependentArgumentNameFamily body = do
          let nameFamily supplied = do
                evalInContextualContinuationScopeWith
                  (childEvaluationIdentity 0 identity)
                  ContextualIt (Right supplied)
                  scope resolving body
          identifier <- nameFamily typeAnnotation
          case (identifierNameRuleEvidence body, interpretedSemanticResult identifier) of
            (Just (_, False), CanonicalAsciiString identifierString)
              | isIdentifierValue identifierString ->
              interpretSimpleDependentArgument protection
                identifierString typeAnnotation
            (Just (_, False), _) ->
              Right (identifierTemplateTypeValue identifier typeAnnotation)
            (evidence, _) ->
              Right (dependentArgumentTemplateTypeValue
                (fst <$> evidence) identifier nameFamily typeAnnotation)
    unary operation operand = do
      value <- interpret operand
      runProtectedOperation protection [value] $ \actuals ->
        case actuals of
          [actual] -> operation actual
          _ -> Right neverValue
    binary = binaryWith interpretAt
    binaryWith evaluate operation left right = do
      leftValue <- evaluate 0 left
      rightValue <- evaluate 1 right
      runProtectedOperation protection [leftValue, rightValue] $ \actuals ->
        case actuals of
          [actualLeft, actualRight] -> operation actualLeft actualRight
          _ -> Right neverValue
    checkedConcatenation rejection comparison left right = do
      leftValue <- interpretAt 0 left
      rightValue <- interpretAt 1 right
      runProtectedOperation protection [leftValue, rightValue] $ \actuals ->
        case actuals of
          [actualLeft, actualRight] -> do
            (result, equivalenceView) <-
              concatenateValuesWithEquivalenceView actualLeft actualRight
            equivalent <-
              equalValues
                equivalenceView
                (comparison actualLeft actualRight)
                >>= booleanCondition
            if equivalent then Left rejection else Right result
          _ -> Right neverValue
    checkedUnary operation operand = do
      value <- interpret operand
      checkedProtectedUnary protection operation value
    checkedBinary operation left right = do
      leftValue <- interpret left
      rightValue <- interpret right
      checkedProtectedBinary protection operation leftValue rightValue
    enterOpenedScope openedIdentity actual selectedBody = do
      let activated = enterScope openedIdentity genericContinuationHandoff scope
      child <- openDeclarationProvider actual activated
      value <- evalInScopeWith (childEvaluationIdentity 0 openedIdentity)
        child resolving selectedBody
      pure (handoffScopeValue child value)
    interpretProtectedValues expressions operation = do
      values <- traverse interpret expressions
      runProtectedOperation protection values operation
    interpretProtectedAtlasMap buildMap expressions = do
      values <- traverse interpret expressions
      runProtectedOperation protection values $ \actuals ->
        Right (buildAtlasMapFromValues buildMap expressions actuals)
    binaryComparison predicate left right = do
      leftValue <- interpretAt 0 left
      rightValue <- interpretAt 1 right
      runProtectedOperationWithContract
        protection
        genericOperationResultDecision
        contextuallySpecify
        [leftValue, rightValue] $ \actuals ->
          case actuals of
            [actualLeft, actualRight] -> checkedResult $ do
              ordering <- compareIntegerLimitValues actualLeft actualRight
              pure (booleanValue (predicate ordering))
            _ -> Right (neverValue, Nothing)
    liftMaybeResult result = case justUnderlying result of
      Just _ -> pure result
      Nothing ->
        if isNothingValue result
          then Right nothingValue
          else optionalValue result >>= contextuallySpecify result
    unconsList value = do
      let orderType = interpretedMapFinalOrderType (interpretedMap value)
      if orderType == finiteOrdinal 0
        then Right nothingValue
        else do
          headValue <- accessValues value (naturalValue 0)
          tailRange <- naturalRangeUpwardsValue 1
          tailValue <- accessValues value tailRange
          let pair = makeAtlasMap 2
                (map (coalizeMapMemberAt 2) [headValue, tailValue])
          optionalValue pair >>= contextuallySpecify pair
evaluateDeclarationScope
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScope identity enclosing =
  evaluateDeclarationScopeWithin
    (enterScope identity genericContinuationHandoff enclosing)

evaluateDeclarationScopeWithoutContextualThis
  :: EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScopeWithoutContextualThis identity enclosing _ =
  buildDeclarationScope (const id) Nothing
    (enterScope identity genericContinuationHandoff enclosing)

evaluateDeclarationScopeWithin
  :: Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScopeWithin enclosing resolving =
  buildDeclarationScope withThis
    (Just (admitDeclarationNames (\declaration index ->
      let captured = scopedDependentDeclarationFamilyScope declaration
      in evalInScopeWith (scopeChildEvaluationIdentity index captured)
        captured resolving)))
    enclosing
  where
    withThis declarations = extendContextualScope ContextualThis
      (dependentDeclarationFamilyValue (dependentDeclarationFamilyForScope resolving declarations))

-- | Resolve the structural reference and prepare only its selected branch.
-- The declaration implementation is forced by the callable's consumer.
withReferencedDeclarationBranch
  :: Scope
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> (ScopedDependentDeclarationBranch -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
withReferencedDeclarationBranch scope resolving reference consume =
  case declarationReferenceProvider reference of
    Nothing -> demand (resolveDeclarationBranchReference reference scope)
    Just (EnclosingProvider depth) -> demand $ do
      opened <- openedDeclarationProviderAt depth scope
      resolveDeclarationBranchInGroup reference (openedDeclarationProviderGroup opened)
    Just (CallerProvider provider) -> do
      let providerIdentity = scopeChildEvaluationIdentity 0 scope
      value <- evalInScopeWith providerIdentity scope resolving provider
      runProtectedOperation (scopeActivation scope) [value] $ \actuals -> case actuals of
        [actual] -> dependentDeclarationsForValue actual
          >>= demand . resolveDeclarationBranchInGroup reference
        _ -> Right neverValue
  where
    demand = maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)) consume

interpretSpecificationWith
  :: ScopeActivation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretSpecificationWith protection source target =
  case operation of
    Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSpecificationHasNoMatchingMember) ->
      case identifierValueMismatch identifierGivenValue source target of
        Just (expected, given) -> Left
          (GivenValueOutsideTypeAnnotation
            { expectedTypeAnnotation = expected
            , givenValue = given
            })
        Nothing -> operation
    Left
        (AtlasMapFederationOperationRefuted
          AtlasMapFederationSubfederationHasMissingMember) ->
      case identifierValueMismatch identifierIntermediateValue source target of
        Just (expected, given) -> Left
          (IntermediateTypeAnnotationOutsideTarget
            { expectedTargetTypeAnnotation = expected
            , givenIntermediateTypeAnnotation = given
            })
        Nothing -> operation
    result -> result
  where
    operation = runProtectedOperation protection [source, target] $ \actuals ->
      case actuals of
        [actualSource, actualTarget] -> specifyValues actualSource actualTarget
        _ -> Right neverValue

identifierValueMismatch
  :: (InterpretedValue -> Maybe (String, InterpretedValue))
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (String, String)
identifierValueMismatch givenValueFor source target =
  case (givenValueFor source, identifierExpectedValue target) of
    (Just (givenString, givenValue), Just (expectedString, expectedValue))
      | givenString == expectedString ->
          case (canonicalValueText expectedValue, canonicalValueText givenValue) of
            (Right expected, Right given) -> Just (expected, given)
            _ -> Nothing
    _ -> Nothing

identifierGivenValue
  :: InterpretedValue
  -> Maybe (String, InterpretedValue)
identifierGivenValue value =
  case interpretedAssignmentValues value of
    Just (given, target) -> do
      name <- simpleIdentifierName target
      pure (name, given)
    Nothing -> case interpretedSpecificationValues value of
      Just (source, _) -> identifierGivenValue source
      Nothing -> (,) <$> simpleIdentifierName value
        <*> identifierUnderlyingValue value

identifierExpectedValue
  :: InterpretedValue
  -> Maybe (String, InterpretedValue)
identifierExpectedValue value =
  case interpretedAssignmentValues value of
    Just (_, target) -> identifierExpectedValue target
    Nothing -> case interpretedSpecificationValues value of
      Just (_, target) -> identifierExpectedValue target
      Nothing -> (,) <$> simpleIdentifierName value
        <*> identifierUnderlyingValue value

identifierIntermediateValue
  :: InterpretedValue
  -> Maybe (String, InterpretedValue)
identifierIntermediateValue value =
  case interpretedAssignmentValues value of
    Just (_, target) -> identifierExpectedValue target
    Nothing -> case interpretedSpecificationValues value of
      Just (_, intermediate) -> identifierExpectedValue intermediate
      Nothing -> Nothing

-- | Demand a retained declaration through the recursive evaluator.
evaluateScopedDeclarationValue :: ScopedDependentDeclaration -> String -> Either InterpretingError InterpretedValue
evaluateScopedDeclarationValue = Declaration.evaluateScopedDeclarationValue evalWithDeclarationOwner
