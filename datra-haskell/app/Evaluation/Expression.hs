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

import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.DependentDeclaration
import DatraTypes.Contextual (RecursiveCollection (..))
import DatraTypes.Declaration
import DatraTypes.Evaluation
import DatraTypes.Scope
import Evaluation.Closure
import Evaluation.Declaration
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
  , canonicalValueDeclarationName
  , dependentDeclarationFamilyValue
  , openDeclarationProvider
  , requireImplementedDeclaration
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
  ( Expression (..)
  , GenericArgument (genericArgumentPolarity)
  , GenericPolarity (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , DeclarationBranchReference (..)
  , attachedFunctionImplementation
  , literalIdentifierExpression
  , literalIdentifierName
  , optionalIdentifierExpression
  )
import DatraLanguage.ContextualDeclaration
import DatraTypes
import Evaluation.Scope.GenericProtection
import Evaluation.Scope.Protection
import Numeric.Natural (Natural)
import DatraLanguage.Application (applicationFrom)
import DatraOrdinal
  ( finiteOrdinal
  )

evaluateExpressionInScope
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateExpressionInScope scope =
  evalInScopeWith rootEvaluationIdentity UnrestrictedReduction scope []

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
  value <- evalInScopeWith identity UnrestrictedReduction scope [] expressionValue
  block <- maybe
    (Left (ExpectedExpressionBlock (interpretedValueKind value)))
    Right
    (interpretedExpressionBlock value)
  blockExecutionValue <$>
    executeExpressionBlockAt identity
      UnrestrictedReduction scope [] block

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
        UnrestrictedReduction captured []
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
    invoke reference = invokeSelectedDeclarationApplication
        (childEvaluationIdentity 2 rootEvaluationIdentity) UnrestrictedReduction []
        caller (evaluateExpressionInScope caller) reference selected (map fst captures)
        (map (invocationCapture . snd) captures)
    -- A comparison's rewrite observation supplies its type. A declaration
    -- implementation that takes its result still needs the concrete value.
    invocationCapture (ValueCapture source _)
      | Just _ <- comparisonType source = SourceCapture source
    invocationCapture capture = capture

dependentDeclarationFamilyForScope
  :: ReductionContext
  -> ResolutionStack
  -> [ScopedDependentDeclaration]
  -> DependentDeclarationFamily
dependentDeclarationFamilyForScope reduction resolving =
  declarationFamily (selectDependentDeclarationMember reduction resolving)
    (dependentDeclarationProjections reduction resolving)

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
    (dependentDeclarationFamilyForScope UnrestrictedReduction [] scoped)
  where
    scope = enterScopeWithDeclarations identity bindings
      genericContinuationHandoff rootScope
    scoped = case scopeDependentDeclarationLayers scope of
      layer : _ -> dependentDeclarationLayerMembers layer
      [] -> []

evalInScopeWith :: ScopedInterpreter
evalInContextualContinuationScopeWith
  :: EvaluationIdentity
  -> ReductionContext
  -> ContextualRole
  -> (ReductionContext -> Either InterpretingError InterpretedValue)
  -> Scope
  -> ResolutionStack
  -> Interpreter
evalInContextualContinuationScopeWith
    identity reduction role contextualValue parent resolving
    expressionValue = do
  let child = extendContextualScope role contextualValue
        (enterScope identity genericContinuationHandoff parent)
  result <- evalInScopeWith
    (childEvaluationIdentity 0 identity)
    reduction child resolving expressionValue
  pure (handoffScopeValue child result)

executeExpressionBlock
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError BlockExecutionResult
executeExpressionBlock = executeExpressionBlockAt rootEvaluationIdentity

executeExpressionBlockAt
  :: EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError BlockExecutionResult
executeExpressionBlockAt = Block.executeExpressionBlockAt
  evalInScopeWith
  evaluateDeclarationScopeWithoutContextualThis
  evaluateDeclarationScope

evaluateWithExpression
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpression = evaluateWithExpressionAt rootEvaluationIdentity

evaluateWithExpressionAt
  :: EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpressionAt = Block.evaluateWithExpressionAt
  evalInScopeWith executeExpressionBlockAt

evalInScopeWith = evalWithDeclarationSelf Nothing

evalWithDeclarationSelf :: Maybe DeclarationOccurrence -> ScopedInterpreter
evalWithDeclarationSelf declarationSelf identity reduction scope resolving expressionValue =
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
      evalWithDeclarationSelf declarationSelf identity reduction scope resolving inner
    UnresolvedApplication expressions ->
      interpret (applicationFrom expressions)
    ReverseMapSpecification target source ->
      interpret (MapSpecification source target)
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
    EitherType left right -> binary eitherValue left right
    OptionalType operand -> interpret operand >>= optionalValue
    MaybeThen optional branch -> do
      optionalResult <- interpret optional >>= unconsList
      runProtectedOperation protection [optionalResult] $ \actuals ->
        case actuals of
          [actualOptional] ->
            case justUnderlying actualOptional of
              Just _ -> do
                result <- evalInContextualContinuationScopeWith
                  (childEvaluationIdentity 1 identity) reduction
                  ContextualIt (const (Right actualOptional))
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
        Nothing -> recursive reduction
      where
        recursive activeReduction = do
          evalInContextualContinuationScopeWith
            (childEvaluationIdentity 0 identity) activeReduction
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
      prepared <- prepareFunctionSignature evalInScopeWith identity reduction scope resolving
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
      prepared <- prepareFunctionSignature evalInScopeWith identity reduction scope resolving
        domain codomain
      constructFunction (Just (signature, codomain)) prepared
        bindings result
    FunctionApplication function argument -> do
      callable <- interpret function
      case dependentDeclarationBranchApplication callable of
        Just (InvokeNativeDeclarationBranch _ _) ->
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        _ -> interpret argument >>= applyDeclarationValue (childEvaluationIdentity 2 identity)
          reduction scope callable
    DeclarationBranchApplication reference captures ->
      withReferencedDeclarationBranch reduction scope resolving reference $ \selected ->
        invokeSelectedDeclarationApplication (childEvaluationIdentity 2 identity)
          reduction resolving scope interpret reference selected [] (map SourceCapture captures)
    DeclarationExpression _ -> Left OperationHasNoEffect
    DeclarationBranchExpression reference ->
      withReferencedDeclarationBranch reduction scope resolving reference $ \selected ->
        evaluateSelectedDeclarationBranch reduction resolving reference selected []
    LineBreak -> Left OperationHasNoEffect
    UnresolvedSyntaxLiteral _ -> Left OperationHasNoEffect
    ProviderQualifiedExpression _ _ -> Left OperationHasNoEffect
    IdentifierReference (SimpleIdentifierString name) ->
      resolveIdentifierAccess selectLexicalMember reduction scope name
    Lookup operand -> do
      query <- interpret operand
      evaluateLookup
        (scopeNameExists selectLexicalMember reduction scope)
        (resolveIdentifierAccess selectLexicalMember reduction scope)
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
            (childEvaluationIdentity 1 identity)
            operand actual body
          _ -> Right neverValue
    MapAccess mapOperand insertionOperand ->
      case lazyRecursivePrefix recursiveDeclaration scope mapOperand of
        Just (captured, prefix) -> do
          insertion <- interpret insertionOperand
          accessRepeatedPrefix
            (evalInScopeWith (childEvaluationIdentity 0 identity)
              UnrestrictedReduction captured resolving) prefix insertion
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
    MapSpecification sourceOperand targetOperand ->
      interpretSpecificationWith protection interpret sourceOperand targetOperand
    DependentArgument _ Nothing -> Left OperationHasNoEffect
    DependentArgument nameExpression (Just typeAnnotationExpression) -> do
      typeAnnotation <- interpret typeAnnotationExpression
      interpretDependentArgumentName nameExpression typeAnnotation

  where
    selectLexicalMember active = selectDependentDeclarationMember active resolving
    recursiveDeclaration = selectRecursiveDeclaration selectLexicalMember reduction
    protection = scopeActivation scope
    interpret = interpretAt 0
    constructFunction = createFunctionWithEvaluatedTypes evalInScopeWith
      (\body -> evaluateDeclarationScopeWithin body [])
      (selectClosureDeclaration selectLexicalMember reduction)
      declarationSelf identity reduction scope resolving
    interpretAt occurrence = evalInScopeWith
      (childEvaluationIdentity occurrence identity)
      reduction scope resolving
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
                  (childEvaluationIdentity 0 identity) reduction
                  ContextualIt (const (Right supplied))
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
    binary operation left right = do
      leftValue <- interpretAt 0 left
      rightValue <- interpretAt 1 right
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
    enterOpenedScope openedIdentity operand actual selectedBody = do
      let activated = enterScope openedIdentity genericContinuationHandoff scope
      child <- openDeclarationProvider operand actual activated
      value <- evalInScopeWith (childEvaluationIdentity 0 openedIdentity)
        reduction child resolving selectedBody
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
evaluateDeferredDeclarationWith
  :: ReductionContext
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> String
  -> Expression
  -> (Either InterpretingError InterpretedValue -> Either InterpretingError result)
  -> (ResolutionStack -> Either InterpretingError result)
  -> Either InterpretingError result
evaluateDeferredDeclarationWith reduction scoped resolving name expressionValue
    seedResult evaluate
  | resolutionKey `elem` resolving
  , Just implementation <- recursiveFunctionImplementation expressionValue =
      seedResult (selectSeed <$> evalWithDeclarationSelf (declarationFunctionSelf scoped)
        (scopeChildEvaluationIdentity 0 captured)
        reduction captured resolving implementation)
  | otherwise = evaluate (resolutionKey : resolving)
  where
    captured = scopedDependentDeclarationScope scoped
    resolutionKey = ResolutionKey (scopedDeclarationOccurrence scoped) name
    selectSeed seed = case interpretedFunctionBody seed of
      Just function -> makeFunctionValue function
      _ -> seed

declarationFunctionSelf :: ScopedDependentDeclaration -> Maybe DeclarationOccurrence
declarationFunctionSelf scoped =
  scopedDeclarationOccurrence scoped <$ dependentDeclarationSingletonName scoped

evaluateDeclarationDefinitionActive
  :: ReductionContext
  -> ScopedDependentDeclaration
  -> Scope
  -> ResolutionStack
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateDeclarationDefinitionActive reduction scoped captured resolving expressionValue =
  resolveInferredEitherAlias <$>
    evalWithDeclarationSelf (declarationFunctionSelf scoped)
      (scopeChildEvaluationIdentity 1 captured)
      reduction captured resolving expressionValue

resolveInferredEitherAlias :: InterpretedValue -> InterpretedValue
resolveInferredEitherAlias value =
  case stripOuterIdentifierType value of
    Right underlying
      | interpretedValueKind underlying == EitherValueKind -> underlying
    _ -> value

-- A recursive let-bound function can be used while its public signature is
-- being assembled. The unrefined implementation is the fixed-point seed;
-- once the surrounding definition finishes, normal signature validation
-- replaces it with the fully typed function value.
recursiveFunctionImplementation :: Expression -> Maybe Expression
recursiveFunctionImplementation expressionValue =
  case attachedFunctionImplementation expressionValue of
    Just implementation
      | not (sourceFunctionBody implementation) ->
      Just implementation
    _ -> case expressionValue of
      DeclarationExpression declaration -> recursiveFunctionImplementation
        (dependentDeclarationImplementation declaration)
      EitherType left right ->
        case recursiveFunctionImplementation left of
          Just implementation -> Just implementation
          Nothing -> recursiveFunctionImplementation right
      OptionalType operand -> recursiveFunctionImplementation operand
      _ -> Nothing
  where
    sourceFunctionBody FunctionBody {} = True
    sourceFunctionBody _ = False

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
  buildDeclarationScope (const id) (const (Right ()))
    (enterScope identity genericContinuationHandoff enclosing)

evaluateDeclarationScopeWithin
  :: Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
evaluateDeclarationScopeWithin enclosing resolving =
  buildDeclarationScope withThis
    (admitDeclarationNames (\declaration index ->
      let captured = scopedDependentDeclarationFamilyScope declaration
      in evalInScopeWith (scopeChildEvaluationIdentity index captured)
        UnrestrictedReduction captured resolving))
    enclosing
  where
    withThis declarations = extendContextualScope ContextualThis
      (\reduction -> dependentDeclarationFamilyValue
        (dependentDeclarationFamilyForScope reduction resolving declarations))

dependentDeclarationProjections
  :: ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> DeclarationProjections
dependentDeclarationProjections reduction resolving scoped =
  case scopedDependentDeclarationImplementation scoped of
    EvaluatedDependentDeclarationImplementation implementation ->
      let descriptors = do
            canonicalName <- evaluatedCanonicalValueName scoped implementation
            branches <- prepareDependentDeclarationBranches reduction familyCaptured resolving
              (scopedIdentifierBranches scoped)
            pure (declarationDescriptorProjection branches (\name branch ->
              Right (selectedDeclarationMember canonicalName name branch implementation)))
      in DeclarationProjections descriptors (NamedMapOrdinalAvailable <$> descriptors)
    SourceDependentDeclarationImplementation implementation -> sourceProjections implementation
    BoundDeclarationSyntax _ implementation -> sourceProjections implementation
    DeclarationCaptureParameter -> DeclarationProjections unavailable unavailable
    BoundGenericWitness {} -> DeclarationProjections unavailable unavailable
  where
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    unavailable = Left AmbiguousStringTemplate

    sourceProjections implementation = sourceDeclarationProjections
      (dependentDeclarationIsCanonicalValue declaration)
      (prepareDependentDeclaration reduction familyCaptured resolving declaration)
      describe evaluateMember
      where
        declaration = sourceDeclarationFromBinding (scopedDeclarationBinding scoped) implementation
        describe name branch = do
          payload <- case preparedDeclarationCaptures branch of
            [] -> evaluateDependentDeclarationPayload reduction scoped resolving
              implementation [] [] [] [] (preparedDeclarationTemplate branch)
            _ -> makeDeclarationFamilyFunction scoped resolving implementation
              (IdentifierReference (SimpleIdentifierString name)) branch []
          pure (selectedDeclarationMember (canonicalValueDeclarationName declaration)
            name branch (InterpretedDependentDeclarationValue payload))
        evaluateMember name branch = evaluateDependentDeclarationMember
          reduction scoped resolving declaration
          (preparedDeclarationCaptures branch) (preparedDeclarationTemplate branch) name

-- | Resolve the structural reference and prepare only its selected branch.
-- The declaration implementation is forced by the callable's consumer.
withReferencedDeclarationBranch
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> (ScopedDependentDeclarationBranch -> Either InterpretingError InterpretedValue)
  -> Either InterpretingError InterpretedValue
withReferencedDeclarationBranch reduction scope resolving reference consume =
  case resolveDeclarationBranchReference reference scope of
    Just branch -> consume branch
    Nothing | Just provider <- declarationReferenceProvider reference -> do
      let providerIdentity = scopeChildEvaluationIdentity 0 scope
      value <- evalInScopeWith providerIdentity reduction scope resolving provider
      runProtectedOperation (scopeActivation scope) [value] $ \actuals -> case actuals of
        [actual] -> do
          opened <- openDeclarationProvider provider actual
            (enterScope providerIdentity genericContinuationHandoff scope)
          maybe unavailable consume (resolveDeclarationBranchReference reference opened)
        _ -> Right neverValue
    Nothing -> unavailable
  where
    unavailable = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

invokeSelectedDeclarationApplication
  :: EvaluationIdentity
  -> ReductionContext
  -> ResolutionStack
  -> Scope
  -> Interpreter
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeSelectedDeclarationApplication identity reduction resolving caller interpret
    reference selected targets captures = do
  prepared <- prepareSelectedDeclarationBranch reduction resolving selected targets
  let scoped = scopedDependentDeclarationBranchDeclaration selected
      slots = preparedDeclarationCaptures prepared
      apply branch bindings arguments = do
        callable <- selectedDeclarationBranchValue reduction resolving reference scoped branch bindings
        invokeDeclarationBranch identity reduction caller interpret resolve callable arguments
      resolve = closureResolver (selectClosureDeclaration
        (\active -> selectDependentDeclarationMember active resolving) reduction)
  case scopedDependentDeclarationValue scoped of
    Just _ | length slots == length captures -> do
      let capturedSlots = zip slots captures
      structural <- traverse (uncurry (prepareStructuralDeclarationCapture caller)) capturedSlots
      case [ (slot, origin, expressionValue)
           | ((slot, _), Just (origin, expressionValue)) <- zip capturedSlots structural
           ] of
        [] -> apply prepared [] captures
        structuralArguments -> do
          let semanticArguments =
                [ (slot, capture)
                | ((slot, capture), Nothing) <- zip capturedSlots structural ]
              branch = prepared { preparedDeclarationCaptures = map fst semanticArguments }
              syntaxBindings =
                [ DependentDeclarationBinding (literalIdentifierExpression (SimpleIdentifierString name))
                    [] (BoundDeclarationSyntax origin expressionValue)
                | (slot, origin, expressionValue) <- structuralArguments
                , Just name <- [preparedDependentSlotName slot]
                ]
          apply branch syntaxBindings (map snd semanticArguments)
    _ -> apply prepared [] captures

evaluateSelectedDeclarationBranch
  :: ReductionContext
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> Either InterpretingError InterpretedValue
evaluateSelectedDeclarationBranch reduction resolving reference selected targets = do
  prepared <- prepareSelectedDeclarationBranch reduction resolving selected targets
  selectedDeclarationBranchValue reduction resolving reference
    (scopedDependentDeclarationBranchDeclaration selected) prepared []

prepareSelectedDeclarationBranch
  :: ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclarationBranch
  -> [Maybe InterpretedValue]
  -> Either InterpretingError PreparedDependentDeclaration
prepareSelectedDeclarationBranch reduction resolving selected targets =
  prepareDependentDeclarationBranchWith
    (\index expression -> case drop (fromIntegral index) targets of
      Just target : _ -> Right target
      _ -> evalInScopeWith (scopeChildEvaluationIdentity index familyCaptured)
        reduction familyCaptured resolving expression)
    (dependentDeclarationBranchTemplate (scopedDependentDeclarationBranchValue selected))
  where
    familyCaptured = scopedDependentDeclarationFamilyScope
      (scopedDependentDeclarationBranchDeclaration selected)

selectedDeclarationBranchValue
  :: ReductionContext
  -> ResolutionStack
  -> DeclarationBranchReference Expression
  -> ScopedDependentDeclaration
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
selectedDeclarationBranchValue reduction resolving reference scoped prepared syntaxBindings = do
  case scopedDependentDeclarationValue scoped of
    Just declaration -> do
      requireImplementedDeclaration declaration
      let implementation = dependentDeclarationImplementation declaration
          template = preparedDeclarationTemplate prepared
      if null (preparedDeclarationCaptures prepared)
        then evaluateDependentDeclarationPayload reduction scoped resolving
          implementation [] [] [] syntaxBindings template
        else makeDeclarationFamilyFunction scoped resolving implementation
          (DeclarationBranchExpression reference) prepared syntaxBindings
    Nothing -> do
      implementation <- maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right (scopedDependentDeclarationEvaluatedImplementation scoped)
      canonicalName <- evaluatedCanonicalValueName scoped implementation
      pure (preparedDeclarationValue canonicalName prepared implementation)

makeDeclarationFamilyFunction
  :: ScopedDependentDeclaration
  -> ResolutionStack
  -> Expression
  -> Expression
  -> PreparedDependentDeclaration
  -> [DependentDeclarationBinding]
  -> Either InterpretingError InterpretedValue
makeDeclarationFamilyFunction scoped resolving implementation source branch syntaxBindings = do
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
      evaluatePrepared activeReduction prepared = do
        values <- maybe
          (Left (OverloadError OverloadNoMatch))
          Right
          (functionPreparedSlotValues prepared)
        evaluateDependentDeclarationPayload
          activeReduction scoped resolving
          implementation
          captures values (functionPreparedBindings prepared) syntaxBindings template
      invoke _ _ activeReduction prepared = do
        payload <- evaluatePrepared activeReduction prepared
        pure (EvaluatedFunctionInvocation payload Nothing)
  domain <- argumentSchemaDomain schema
  pure (makeFunctionValue
        (EvaluatedFunction
          domain
          anyTypeValue
          (Just template)
          Nothing
          (makeFunctionSource (makeClosedExpression [] source))
          (Just prepare)
          (Just invoke)
          False))


selectEvaluatedDeclarationMember
  :: ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectEvaluatedDeclarationMember reduction resolving scoped implementation name =
  fmap concreteMember <$> selectDeclarationName
    reduction (scopedDependentDeclarationFamilyScope scoped) resolving
    name (scopedIdentifierBranches scoped)
  where
    concreteMember (branch, values) = do
      canonicalName <- evaluatedCanonicalValueName scoped implementation
      case (implementation, values) of
        (_, []) -> pure (selectedDeclarationMember canonicalName name branch implementation)
        (InterpretedDependentDeclarationValue payload, _)
          | isFunctionFamily payload -> do
              let captured = scopedDependentDeclarationScope scoped
              supplied <- makeArgumentativeMap values
              result <- applyDeclarationValue (scopeChildEvaluationIdentity 0 captured)
                reduction captured payload supplied
              pure (NamedMember name result)
          | otherwise -> pure (NamedMember name payload)
        _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Demand one already selected declaration at an explicit runtime boundary.
-- Its original lexical scope still owns schema and implementation evaluation.
evaluateScopedDeclarationValue
  :: ScopedDependentDeclaration
  -> String
  -> Either InterpretingError InterpretedValue
evaluateScopedDeclarationValue scoped name = do
  selection <- selectDependentDeclarationMember UnrestrictedReduction [] scoped name
  maybe (Left (UnknownIdentifier name)) (fmap namedMemberValue) selection

-- | Prepare a name match and retain its payload computation until the caller
-- has resolved competing declarations.
selectDependentDeclarationMember
  :: ReductionContext
  -> ResolutionStack
  -> ScopedDependentDeclaration
  -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectDependentDeclarationMember reduction resolving scoped name =
  case scopedDependentDeclarationImplementation scoped of
    BoundGenericWitness names witness ->
      Right (if genericNameMember name names then Just (Right (NamedMember name witness)) else Nothing)
    _ -> case scopedDependentDeclarationEvaluatedImplementation scoped of
      Just implementation ->
        selectEvaluatedDeclarationMember reduction resolving scoped implementation name
      Nothing -> case scopedDependentDeclarationValue scoped of
        Nothing -> Right Nothing
        Just declaration -> sourceMember declaration
  where
    familyCaptured = scopedDependentDeclarationFamilyScope scoped
    sourceMember declaration = do
      requireImplementedDeclaration declaration
      let active = ResolutionKey (scopedDeclarationOccurrence scoped) name : resolving
      selected <- selectDeclarationName reduction familyCaptured active name
        (scopedIdentifierBranches scoped)
      pure (uncurry (evaluateSelection declaration) <$> selected)
    evaluateSelection declaration branch =
      evaluateDependentDeclarationMember
        reduction scoped resolving declaration
        (preparedDeclarationCaptures branch)
        (preparedDeclarationTemplate branch)
        name

prepareDependentDeclaration
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> DependentDeclaration Expression Expression
  -> Either InterpretingError
      [PreparedDependentDeclaration]
prepareDependentDeclaration reduction captured resolving declaration =
  requireImplementedDeclaration declaration >>
    prepareDependentDeclarationBranches reduction captured resolving
      (identifierExpressionBranches (dependentDeclarationHead declaration))

evaluatedCanonicalValueName
  :: ScopedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> Either InterpretingError (Maybe SimpleIdentifierString)
evaluatedCanonicalValueName scoped implementation
  | DeclarationVal `elem` modifiers =
      case (literalIdentifierName headExpression, implementation) of
        (Just name, InterpretedDependentDeclarationValue _) -> Right (Just name)
        _ -> Left InjectiveValueConstructionNotImplemented
  | otherwise = Right Nothing
  where
    binding = scopedDeclarationBinding scoped
    headExpression = dependentDeclarationBindingHead binding
    modifiers = dependentDeclarationBindingModifiers binding

prepareDependentDeclarationBranches
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> Either InterpretingError
      [PreparedDependentDeclaration]
prepareDependentDeclarationBranches reduction captured resolving =
  traverse (prepareDependentDeclarationBranch reduction captured resolving)

prepareDependentDeclarationBranch
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranch reduction captured resolving =
  prepareDependentDeclarationBranchWith (evaluateDeclarationSchema reduction captured resolving)

evaluateDeclarationSchema :: ReductionContext -> Scope -> ResolutionStack -> Natural -> Interpreter
evaluateDeclarationSchema reduction captured resolving index =
  evalInScopeWith (scopeChildEvaluationIdentity index captured) reduction captured resolving

selectDeclarationName
  :: ReductionContext
  -> Scope
  -> ResolutionStack
  -> String
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> Either InterpretingError
      (Maybe (PreparedDependentDeclaration, [InterpretedValue]))
selectDeclarationName reduction captured resolving name branches = do
  recover <- prepareDeclarationNameImage (declarationNameAlternatives
    (evaluateDeclarationSchema reduction captured resolving) branches)
  recover name

evaluateDependentDeclarationMember
  :: ReductionContext
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> DependentDeclaration Expression Expression
  -> [PreparedDependentSlot]
  -> EvaluatedStringTemplate
  -> String
  -> [InterpretedValue]
  -> Either InterpretingError NamedMember
evaluateDependentDeclarationMember reduction scoped resolving declaration
    evaluatedCaptures template name values =
  evaluateDeferredDeclarationWith reduction scoped resolving name implementation seedMember $ \active -> do
    prepared <- prepareDependentSlotWitnesses evaluatedCaptures values
    payload <- evaluateDependentDeclarationPayload
      reduction scoped active implementation evaluatedCaptures
      (preparedDependentSlotValues prepared)
      (preparedDependentSlotBindings prepared) [] template
    pure (NamedMember name
      (applyCanonicalValueDeclaration declaration evaluatedCaptures payload))
  where
    implementation = dependentDeclarationImplementation declaration
    seedMember seed =
      NamedMember name . applyCanonicalValueDeclaration declaration evaluatedCaptures <$> seed

evaluateDependentDeclarationPayload
  :: ReductionContext
  -> ScopedDependentDeclaration
  -> ResolutionStack
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(String, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateDependentDeclarationPayload reduction scoped resolving =
  evaluateDeclarationPayload evaluateDefinition reduction (scopedDependentDeclarationScope scoped)
  where
    evaluateDefinition scope = evaluateDeclarationDefinitionActive reduction scoped scope resolving

selectedDeclarationMember
  :: Maybe SimpleIdentifierString
  -> String
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> NamedMember
selectedDeclarationMember canonicalName name branch implementation =
  NamedMember name (preparedDeclarationValue canonicalName branch implementation)

preparedDeclarationValue
  :: Maybe SimpleIdentifierString
  -> PreparedDependentDeclaration
  -> EvaluatedDependentDeclarationImplementation
  -> InterpretedValue
preparedDeclarationValue canonicalName branch implementation = value
  where
    captures = preparedDeclarationCaptures branch
    selected = case (captures, implementation) of
      ([], InterpretedDependentDeclarationValue payload) -> payload
      _ -> makeDependentDeclarationBranchValue
        (EvaluatedDependentDeclarationBranch
          (preparedDeclarationTemplate branch)
          captures
          implementation)
    value = case canonicalName of
      Just identifier -> withCanonicalValueName identifier selected
      Nothing -> selected

applyCanonicalValueDeclaration
  :: DependentDeclaration Expression Expression
  -> [PreparedDependentSlot]
  -> InterpretedValue
  -> InterpretedValue
applyCanonicalValueDeclaration declaration captures payload =
  case (canonicalValueDeclarationName declaration, captures) of
    (Just name, []) -> withCanonicalValueName name payload
    _ -> payload

interpretSpecificationWith
  :: ScopeActivation
  -> Interpreter
  -> Expression
  -> Expression
  -> Either InterpretingError InterpretedValue
interpretSpecificationWith protection interpret sourceExpression targetExpression = do
  source <- interpret sourceExpression
  target <- interpret targetExpression
  let operation = runProtectedOperation protection [source, target] $ \actuals ->
        case actuals of
          [actualSource, actualTarget] ->
            specifyValues actualSource actualTarget
          _ -> Right neverValue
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
