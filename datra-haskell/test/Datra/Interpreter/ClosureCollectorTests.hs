module Datra.Interpreter.ClosureCollectorTests (closureCollectorTests) where

import Control.Monad (forM_)
import Datra.TestSupport
  ( blockEntryHead
  , blockEntryImpl
  , evaluatedDependentDeclaration
  , hostDoExpression
  , hostScope
  , sourceDeclarationBinding
  , templateLiteral
  , testAnyExpr
  , testBlockEntry
  , testConditional
  , testFalseExpr
  , testStringTemplate
  )
import Datra.TestSyntax
  ( asciiString
  , contextualAccessAt
  , dependentArgumentType
  , ident
  , natural
  , optionalDependentType
  )
import DatraLanguage.AST
import DatraLanguage.SlotIndex (zeroSlot)
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualThis, ContextualIt)
  , contextualAccess
  )
import DatraTypes
  ( Decision (..)
  , ExpressionBlock
  , InterpretedValue
  , InterpretingError (TemporaryCanonicalPresentationUnavailable, UnknownIdentifier)
  , accessValues
  , IdentityFork ((:&))
  , canonicalValueText
  , contextualSpecificationValue
  , decideValueSubfederation
  , decisionProved
  , forkIdentities
  , moduleEvaluationIdentity
  , neverValue
  , rootEvaluationIdentity
  , evaluatedExpressionBlockSource
  , expressionBlockBodyDeclarations
  , expressionBlockCapturedDeclarations
  , expressionBlockResultExpression
  , functionClosedBlock
  , functionHasEqualityEvidence
  , integerTypeValue
  , interpretedExpressionBlock
  , interpretedFunction
  , interpretedInteger
  , isEmptyMap
  , justUnderlying
  , makeClosedExpressionBlock
  , makeExpressionBlock
  , naturalTypeValue
  , naturalValue
  , valuedNaturalRangeValue
  , valuesProveEqual
  )
import DatraTypes.Scope
  ( Scope
  , scopedDeclarationOccurrence
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression
  ( evaluateDeclarationScope
  , evaluateExpressionInScope
  , executeExpressionBlock
  , executeExpressionInScope
  )
import Evaluation.Scope
  ( extendDependentDeclarations
  , scopeLocalDeclarationMembers
  , scopedDependentDeclarationHead
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import Evaluation.Scope.OpenFrame
  ( contextualOpenFrame
  , decideOpenFrameDependency
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit

closureCollectorTests :: TestTree
closureCollectorTests = testGroup "structural closure collection"
  [ testCase "capture-free expressions ignore ambient declarations"
      testCaptureFree
  , testCase "captures retain first-reference order"
      testCaptureOrder
  , testCase "qualified paths capture one root without rewriting the path"
      testQualifiedRoot
  , testCase "two members of one root capture that root once"
      testSharedRoot
  , testCase "identical declarations in distinct scopes retain distinct identity"
      testDistinctScopes
  , testCase "identical declarations in one activation keep their installed slots"
      testDistinctSlots
  , testCase "captured implementations close transitively"
      testTransitiveCapture
  , testCase "recursive self edge terminates without rewriting written reference"
      testRecursiveSelf
  , testCase "block locals remain local instead of becoming captures"
      testBlockLocal
  , testCase "an earlier local captures an ambient name before a later ordinary declaration"
      testSourceOrderedCapture
  , testCase "an outer declaration with the same name is not a recursive tail"
      testShadowedRecursiveTail
  , testCase "the evaluator captures a later block-wide let by its root"
      testEvaluatedBlockWideLet
  , testCase "mutual recursion retains one peer and keeps back edge verbatim"
      testEvaluatedMutualRecursion
  , testCase "an equal function implementation cannot impersonate the selected declaration"
      testEqualFunctionImplementations
  , testCase "contextual surface and private names share one local owner"
      testContextualNamePairs
  , testCase "contextual selectors remain structural"
      testContextualSelector
  , testCase "do function bodies retain closed block source with transitive captures"
      testDoBodyRetainsClosedSource
  , testCase "function source captures the proved declaration through layers"
      testFunctionCaptureUsesNameEvidence
  , testCase "function construction leaves a body's capture schema deferred"
      testFunctionCaptureSchemaIsDeferred
  , testCase "capture-free do function bodies prove structural equality"
      testCaptureFreeBodyEquality
  , testCase "outer variable shadowed by a function parameter preserves equality"
      testOuterShadowedParameterEquality
  , testCase "first-class block variables and signature variables compose as functions"
      testFirstClassBlockAndSignature
  , testCase "nested do block inside a captured peer retains closure and executes"
      testNestedDoInCapturedPeer
  , testCase "cyclic let declaration seeded from a do expression block evaluates"
      testCyclicBlockSeededFunction
  , testCase "identical capture-free functions at top level and inside do compare equal"
      testCaptureFreeTopLevelVsNestedEquality
  , testCase "recursive self-call with literal 0 preserves its argument"
      testRecursiveSelfPreservesArgument
  , testCase "closures referencing outer _this 1, _it 1, or outer_self := this do not falsely compare equal"
      testOuterContextualRefsPreventFalseEquality
  , testCase "MaybeThen binds local it without capturing outer it while _it 1 escapes"
      testMaybeThenBindsLocalIt
  , testCase "user-authored this := 23 without contextual this is captured normally"
      testUserAuthoredThisInResource
  , testCase "explicit _it 0 is recognized by function inverse derivation"
      testInverseRecognizesExplicitItZero
  , testCase "multi-branch literal declarations work across lookup, closure equality, and lazy self-recursion"
      testMultiBranchLiteralDeclarationScoping
  , testCase "inverse derivation respects local declaration captures and MaybeThen local it"
      testInverseRespectsLocalDeclarationAndMaybeThenScopes
  , testCase "ScopedExpression isolates body from ambient captures"
      testScopedExpressionIsolatesBody
  , testCase "codomain captures outer name even when a parameter shares that name"
      testCodomainDoesNotBindOrdinaryParameter
  , testCase "subtype-shadowed def declarations are captured lexically"
      testShadowedDefCapturedLexically
  , testCase "bare _this/_it and dynamic Lookup degrade to opaque while static Lookup captures"
      testBareContextualAndLookupClosure
  , testCase "ambient DeclarationBranchApplication rule is captured"
      testAmbientBranchApplicationCaptured
  , testCase "closing a block referencing recursive Fun this does not diverge"
      testRecursiveFunThisDoesNotDiverge
  , testCase "PR 1D: open-frame dependency analysis handles this, it, aliases, lookup, and BlockBranchCapture"
      testOpenFrameDependencyAnalysis
  , testCase "PR 1D: val inverse with capture named it and non-singleton capture head"
      testInverseCaptureShadowingAndNonSingleton
  , testCase "PR 1D: recursive Fun direct this, alias chains, and outer this isolation"
      testRecursiveFunDirectThisAndAliases
  , testCase "PR 1D: lookup rejects empty/nullable strings and yields empty map on Never"
      testLookupNonEmptyInvariant
  , testCase "PR 2B: lazy implementation memoization makes deep let DAGs linear and preserves capture-dependent and lazy def semantics"
      testLazyImplementationMemoization
  ]

testDoBodyRetainsClosedSource :: Assertion
testDoBodyRetainsClosedSource = do
  let helper = declaration "_helper" (ref "_private")
      private = declaration "_private" (natural 11)
  scope <- withHostScope (extendDependentDeclarations
    (map sourceDeclarationBinding [private, helper]) hostScope)
  let signature = FunctionTypeExpression testAnyExpr testAnyExpr
      attached = FunctionApplication signature (hostDoExpression [] (ref "_helper"))
      refined = MapSpecification attached signature
      evaluate expression = either (fail . show) pure
        (evaluateExpressionInScope scope expression)
  value <- evaluate attached
  (_, closedBlock) <- requireClosedBlockFunctionSource value
  assertEqual "the private transitive dependency survives"
    [dependentDeclarationHead helper, dependentDeclarationHead private]
    (map blockEntryHead (expressionBlockCapturedDeclarations closedBlock))
  mapM_ (\expression -> do
    callable <- evaluate expression
    assertBool "an unrepresentable capture does not produce an open presentation"
      (case canonicalValueText callable of
        Left TemporaryCanonicalPresentationUnavailable {} -> True
        _ -> False)
    result <- evaluate (FunctionApplication expression (AtlasMap []))
    assertEqual "ordinary application still uses the live lexical capture"
      (Just 11) (interpretedInteger result))
    [attached, refined]

testCaptureFreeBodyEquality :: Assertion
testCaptureFreeBodyEquality = do
  scope <- withHostScope hostScope
  let body = functionExpression (natural 12)
      evaluate expression = either (fail . show) pure
        (evaluateExpressionInScope scope expression)
  firstValue <- evaluate body
  secondValue <- evaluate body
  (_, closedBlock) <- requireClosedBlockFunctionSource firstValue
  assertEqual "capture-free body has no captures" []
    (expressionBlockCapturedDeclarations closedBlock)
  assertBool "two capture-free do functions compare equal"
    (valuesProveEqual firstValue secondValue)
  result <- evaluate (FunctionApplication body (AtlasMap []))
  assertEqual "the capture-free body returns the original result"
    (Just 12) (interpretedInteger result)

testFunctionCaptureUsesNameEvidence :: Assertion
testFunctionCaptureUsesNameEvidence = do
  range13 <- either (fail . show) pure (valuedNaturalRangeValue 1 3)
  let name = "item 9"
      visible = declaration name (natural 9)
      excludes = captureTemplate (ref "range_1_3")
  scope <- withHostScope (addDeclaration excludes
    (addDeclaration visible
      (extendDependentDeclarations [evaluatedDependentDeclaration "range_1_3" range13] hostScope)))
  let body = functionExpression (ref name)
      evaluate = evaluateExpressionInScope scope
  value <- either (fail . show) pure (evaluate body)
  (_, closedBlock) <- requireClosedBlockFunctionSource value
  assertEqual "the retained source owns the concrete name"
    [dependentDeclarationHead visible]
    (map blockEntryHead (expressionBlockCapturedDeclarations closedBlock))
  result <- either (fail . show) pure
    (evaluate (FunctionApplication body (AtlasMap [])))
  assertEqual "ordinary invocation selects the same declaration" (Just 9) (interpretedInteger result)

testFunctionCaptureSchemaIsDeferred :: Assertion
testFunctionCaptureSchemaIsDeferred = do
  let missing = "missing_capture_schema"
  scope <- withHostScope (addDeclaration (captureTemplate (ref missing)) hostScope)
  let evaluate = evaluateExpressionInScope scope
      reference = ref "item 9"
      body = functionExpression (testConditional testFalseExpr reference (natural 12))
  value <- either (fail . show) pure (evaluate body)
  assertBool "the live body remains callable" (maybe False (const True) (interpretedFunction value))
  result <- either (fail . show) pure
    (evaluate (FunctionApplication body (AtlasMap [])))
  assertEqual "an unused reference leaves its schema deferred" (Just 12) (interpretedInteger result)
  case canonicalValueText value of
    Left TemporaryCanonicalPresentationUnavailable {} -> pure ()
    _ -> assertFailure "presentation succeeded without the capture evidence"
  case evaluate (FunctionApplication (functionExpression reference) (AtlasMap [])) of
    Left failure -> assertEqual "the live reference reports the schema error"
      (UnknownIdentifier missing) failure
    _ -> assertFailure "the selected body did not demand the capture schema"

captureTemplate :: Expression -> DependentDeclaration Expression
captureTemplate domain = declareValue
  (IdentifierExpression (testStringTemplate
      [templateLiteral "item ", TemplateInterpolation domain]))
  (natural 1)

addDeclaration :: DependentDeclaration Expression -> Scope -> Scope
addDeclaration entry = extendDependentDeclarations [sourceDeclarationBinding entry]

testCaptureFree :: Assertion
testCaptureFree = do
  let unused = declaration "unused" (natural 9)
      scope = addDeclaration unused hostScope
      body = AtlasMap [natural 1, natural 2]
  (_, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertEqual "unused ambient declaration is absent" []
    (expressionBlockCapturedDeclarations closed)
  assertEqual "capture-free body is unchanged" body
    (expressionBlockResultExpression closed)

testContextualSelector :: Assertion
testContextualSelector = do
  let selector = declaration "selector" (natural 1)
      scope = addDeclaration selector hostScope
      body = MapAccess (contextualAccess ContextualThis) (ref "selector")
  (_, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertBool "the contextual access is not evaluated or reconstructed"
    (containsExpression body (expressionBlockResultExpression closed))
  assertEqual "the selector dependency is still collected"
    [testBlockEntry selector] (expressionBlockCapturedDeclarations closed)

testCaptureOrder :: Assertion
testCaptureOrder = do
  let first = declaration "first" (natural 1)
      second = declaration "second" (natural 2)
      scope = addDeclaration second (addDeclaration first hostScope)
  (_, closed) <- evaluatedFunctionSourceIn scope
    (functionExpression (AtlasMap [ref "second", ref "first", ref "second"]))
  assertEqual "capture order follows the first written reference"
    (map testBlockEntry [second, first]) (expressionBlockCapturedDeclarations closed)

testQualifiedRoot :: Assertion
testQualifiedRoot = do
  let root = declaration "Std" (ref "family")
      scope = addDeclaration root hostScope
      body = qualified "Std" "Int"
  (_, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertBool "written qualified reference"
    (containsExpression body (expressionBlockResultExpression closed))
  assertEqual "complete root declaration" [testBlockEntry root]
    (expressionBlockCapturedDeclarations closed)

testSharedRoot :: Assertion
testSharedRoot = do
  let root = declaration "Std" (ref "family")
      scope = addDeclaration root hostScope
      body = AtlasMap [qualified "Std" "Int", qualified "Std" "Bool"]
  (_, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertEqual "one captured declaration" [testBlockEntry root]
    (expressionBlockCapturedDeclarations closed)
  assertBool "both paths remain written"
    (containsExpression body (expressionBlockResultExpression closed))

testDistinctScopes :: Assertion
testDistinctScopes = do
  let same = declaration "same" (natural 1)
      left = declaration "left" (ref "same")
      outerId :& innerId :& _ = forkIdentities rootEvaluationIdentity
  outer <- either (assertFailure . show) pure
    (evaluateDeclarationScope outerId hostScope [same, left])
  inner <- either (assertFailure . show) pure
    (evaluateDeclarationScope innerId outer [same])
  (_, closed) <- evaluatedFunctionSourceIn inner
    (functionExpression (AtlasMap [ref "left", ref "same"]))
  assertEqual "scope identity prevents accidental deduplication"
    (map testBlockEntry [left, same, same]) (expressionBlockCapturedDeclarations closed)

testDistinctSlots :: Assertion
testDistinctSlots = do
  let same = declaration "same" (natural 1)
      binding = sourceDeclarationBinding same
      scope = extendDependentDeclarations [binding, binding] hostScope
  case filter ((== Just (dependentDeclarationHead same)) . scopedDependentDeclarationHead)
         (scopeLocalDeclarationMembers scope) of
    [left, right] ->
      assertBool "both source slots receive distinct occurrences"
        (scopedDeclarationOccurrence left /= scopedDeclarationOccurrence right)
    _ -> assertFailure "expected two installed declarations"

testTransitiveCapture :: Assertion
testTransitiveCapture = do
  let inner = declaration "inner" (natural 2)
      outer = declaration "outer" (ref "inner")
      scope = addDeclaration outer (addDeclaration inner hostScope)
  (_, closed) <- evaluatedFunctionSourceIn scope (functionExpression (ref "outer"))
  assertEqual "root followed by its private dependency"
    (map testBlockEntry [outer, inner]) (expressionBlockCapturedDeclarations closed)

testRecursiveSelf :: Assertion
testRecursiveSelf = do
  let definition = functionExpression (FunctionApplication (ref "self") (natural 1))
      selfDecl = addDeclarationModifier DeclarationLet (declaration "self" definition)
  (_, closed) <- evaluatedFunctionInBlock [selfDecl] (ref "self")
  assertEqual "recursive body has no capture"
    [] (expressionBlockCapturedDeclarations closed)
  assertEqual "recursive self reference stays verbatim"
    (FunctionApplication (ref "self") (natural 1))
    (expressionBlockResultExpression closed)

testBlockLocal :: Assertion
testBlockLocal = do
  let local = declaration "local" (natural 1)
  block <- evaluatedBlockSourceIn hostScope [local] (ref "local")
  assertEqual "no local capture" []
    (expressionBlockCapturedDeclarations block)
  assertEqual "body declaration is unchanged" [testBlockEntry local]
    (expressionBlockBodyDeclarations block)
  assertEqual "yield remains local" (ref "local")
    (expressionBlockResultExpression block)

testSourceOrderedCapture :: Assertion
testSourceOrderedCapture = do
  let ambientValue = declaration "x" (natural 1)
      later = declaration "x" (natural 2)
      first = declaration "first" (ref "x")
      scope = addDeclaration ambientValue hostScope
      laterLet = addDeclarationModifier DeclarationLet later
  ordinaryBlock <- evaluatedBlockSourceIn scope [first, later] (ref "first")
  letBlock <- evaluatedBlockSourceIn scope [first, laterLet] (ref "first")
  assertEqual "a later ordinary declaration does not bind an earlier use"
    [testBlockEntry ambientValue] (expressionBlockCapturedDeclarations ordinaryBlock)
  assertEqual "a later let binds the same earlier use"
    [] (expressionBlockCapturedDeclarations letBlock)

testShadowedRecursiveTail :: Assertion
testShadowedRecursiveTail = do
  let outer = declaration "items" (AtlasMap [natural 10, natural 20])
      inner = declaration "items"
        (MapConcatenation (AtlasMap [natural 1]) (ref "items"))
      block = makeExpressionBlock [testBlockEntry outer] [testBlockEntry inner]
        (MapAccess (ref "items") (natural 2))
  case executeExpressionBlock hostScope
      (makeClosedExpressionBlock block (scopeLocalDeclarationMembers hostScope) []) of
    Left failure -> assertFailure (show failure)
    Right result -> assertEqual "the tail comes from the outer lexical slot"
      (Just 20) (interpretedInteger result)

testEvaluatedBlockWideLet :: Assertion
testEvaluatedBlockWideLet = do
  let function = functionExpression (qualified "Std" "Int")
      std = addDeclarationModifier DeclarationLet (declaration "Std" (ref "family"))
  (_, closed) <- evaluatedFunctionInBlock [declaration "f" function, std] (ref "f")
  assertBool "captured root declaration is present"
    (any ((== literalIdentifierExpression (ident "Std"))
      . blockEntryHead)
      (expressionBlockCapturedDeclarations closed))
  assertBool "qualified use remains written in the function body"
    (containsExpression (qualified "Std" "Int")
      (expressionBlockResultExpression closed))

testEvaluatedMutualRecursion :: Assertion
testEvaluatedMutualRecursion = do
  let evenFunction = functionExpression (ref "odd")
      oddFunction = functionExpression (ref "even")
      recursive name implementation =
        addDeclarationModifier DeclarationLet (declaration name implementation)
  (_, closed) <- evaluatedFunctionInBlock
    [ recursive "even" evenFunction
    , recursive "odd" oddFunction
    ]
    (ref "even")
  case expressionBlockCapturedDeclarations closed of
    [peer] -> do
      assertEqual "the peer declaration is retained"
        (literalIdentifierExpression (ident "odd"))
        (blockEntryHead peer)
      assertBool "the peer's back edge preserves its lexical reference"
        (containsExpression (ref "even") (blockEntryImpl peer))
      assertBool "the call to the peer keeps its lexical name"
        (containsExpression (ref "odd") (expressionBlockResultExpression closed))
    _ -> assertFailure "expected a single captured peer"

testEqualFunctionImplementations :: Assertion
testEqualFunctionImplementations = do
  let implementation = functionExpression (ref "first")
      first = addDeclarationModifier DeclarationLet (declaration "first" implementation)
  (_, closed) <- evaluatedFunctionInBlock
    [first, declaration "selected" implementation]
    (ref "selected")
  assertEqual "the selected function captures the actual referenced slot"
    [literalIdentifierExpression (ident "first")]
    (map blockEntryHead (expressionBlockCapturedDeclarations closed))
  assertBool "the reference stays lexical in the selected function"
    (containsExpression (ref "first") (expressionBlockResultExpression closed))

testContextualNamePairs :: Assertion
testContextualNamePairs = do
  outerThis <- either (assertFailure . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity hostScope [declaration "marker" (natural 1)])
  let scope = extendConstantContextualScope ContextualIt (naturalValue 2) outerThis
      body = AtlasMap
        [ ref "this", contextualAccess ContextualThis
        , ref "it", contextualAccess ContextualIt
        ]
      source = functionExpression body
  (_, closed) <- evaluatedFunctionSourceIn scope source
  assertEqual "local contextual names never capture an outer surface alias" []
    (expressionBlockCapturedDeclarations closed)
  assertEqual "both surface aliases and private accessors stay local" body
    (expressionBlockResultExpression closed)

testOuterShadowedParameterEquality :: Assertion
testOuterShadowedParameterEquality = do
  let param = optionalDependentType "x" (ref "Nat")
      fnExpr = FunctionApplication
        (FunctionTypeExpression param (ref "Nat"))
        (hostDoExpression [] (ref "x"))
  scope1 <- withHostScope (addDeclaration (declaration "x" (natural 1)) hostScope)
  scope2 <- withHostScope (addDeclaration (declaration "x" (natural 2)) hostScope)
  f1 <- either (fail . show) pure (evaluateExpressionInScope scope1 fnExpr)
  f2 <- either (fail . show) pure (evaluateExpressionInScope scope2 fnExpr)
  (_, closed1) <- requireClosedBlockFunctionSource f1
  assertEqual "shadowed outer x is not captured" [] (expressionBlockCapturedDeclarations closed1)
  assertBool "functions shadowing distinct outer variables compare equal" (valuesProveEqual f1 f2)
  r1 <- either (fail . show) pure (evaluateExpressionInScope scope1 (FunctionApplication fnExpr (natural 7)))
  r2 <- either (fail . show) pure (evaluateExpressionInScope scope2 (FunctionApplication fnExpr (natural 7)))
  assertEqual "first function returns its parameter" (Just 7) (interpretedInteger r1)
  assertEqual "second function returns its parameter" (Just 7) (interpretedInteger r2)

testFirstClassBlockAndSignature :: Assertion
testFirstClassBlockAndSignature = do
  scope <- withHostScope hostScope
  let param = optionalDependentType "x" (ref "Nat")
      sigExpr = FunctionTypeExpression param (ref "Nat")
      blockVarDecl = declaration "b" (hostDoExpression [declaration "y" (natural 4)] (Addition (ref "x") (ref "y")))
      sigVarDecl = declaration "Sig" sigExpr
      runWith decls expr = either (fail . show) pure
        (executeExpressionInScope scope (hostDoExpression decls expr))
  fromBlockVar <- runWith [blockVarDecl]
    (FunctionApplication (FunctionApplication sigExpr (ref "b")) (natural 3))
  assertEqual "first-class block variable attaches to a signature" (Just 7) (interpretedInteger fromBlockVar)
  fromSigVar <- runWith [sigVarDecl]
    (FunctionApplication (FunctionApplication (ref "Sig") (hostDoExpression [] (Addition (ref "x") (natural 1)))) (natural 5))
  assertEqual "first-class signature variable attaches to a do block" (Just 6) (interpretedInteger fromSigVar)

testNestedDoInCapturedPeer :: Assertion
testNestedDoInCapturedPeer = do
  scope <- withHostScope hostScope
  let peerDecl = declaration "peer" (hostDoExpression [declaration "a" (natural 10)] (Addition (ref "a") (natural 1)))
      fnDecl = declaration "f" (functionExpression (ref "peer"))
  fnVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [peerDecl, fnDecl] (ref "f")))
  (_, closed) <- requireClosedBlockFunctionSource fnVal
  assertEqual "captured peer declaration is retained"
    [literalIdentifierExpression (ident "peer")]
    (map blockEntryHead (expressionBlockCapturedDeclarations closed))
  blockResult <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [peerDecl, fnDecl] (FunctionApplication (ref "f") (AtlasMap []))))
  nestedBlock <- maybe (fail "expected nested ExpressionBlock from f ()") pure (interpretedExpressionBlock blockResult)
  executed <- either (fail . show) pure (executeExpressionBlock hostScope nestedBlock)
  assertEqual "nested do block returned through captured peer executes" (Just 11) (interpretedInteger executed)

testCyclicBlockSeededFunction :: Assertion
testCyclicBlockSeededFunction = do
  scope <- withHostScope hostScope
  let param = optionalDependentType "n" (ref "Int")
      body = testConditional
        (Equality (ref "n") (natural 0))
        (natural 1)
        (Multiplication (ref "n") (FunctionApplication (ref "fact") (Subtraction (ref "n") (natural 1))))
      factDecl = addDeclarationModifier DeclarationLet
        (declaration "fact" (FunctionApplication (FunctionTypeExpression param (ref "Int")) (hostDoExpression [] body)))
  result <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [factDecl] (FunctionApplication (ref "fact") (natural 5))))
  assertEqual "cyclic let seeded from an EvaluatedExpressionBlock computes factorial 5"
    (Just 120) (interpretedInteger result)

testCaptureFreeTopLevelVsNestedEquality :: Assertion
testCaptureFreeTopLevelVsNestedEquality = do
  scope <- withHostScope hostScope
  let fnExpr = FunctionApplication
        (FunctionTypeExpression (ref "Nat") (ref "Nat"))
        (hostDoExpression [] (Addition (ref "it") (natural 1)))
  topFn <- either (fail . show) pure (evaluateExpressionInScope scope fnExpr)
  nestedFn <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [declaration "marker" (natural 1)] fnExpr))
  (_, topClosed) <- requireClosedBlockFunctionSource topFn
  (_, nestedClosed) <- requireClosedBlockFunctionSource nestedFn
  assertEqual "top-level function has no captures" [] (expressionBlockCapturedDeclarations topClosed)
  assertEqual "nested function has no captures" [] (expressionBlockCapturedDeclarations nestedClosed)
  assertBool "identical capture-free functions at top level and inside do compare equal"
    (valuesProveEqual topFn nestedFn)

testRecursiveSelfPreservesArgument :: Assertion
testRecursiveSelfPreservesArgument = do
  let definition = functionExpression (FunctionApplication (ref "self") (natural 0))
      selfDecl = (declaration "self" definition)
        { dependentDeclarationModifierApplications = [DeclarationLet] }
  (_, closed) <- evaluatedFunctionInBlock [selfDecl] (ref "self")
  assertEqual "recursive self 0 preserves its written self call and literal 0 argument"
    (FunctionApplication (ref "self") (natural 0))
    (expressionBlockResultExpression closed)

testOuterContextualRefsPreventFalseEquality :: Assertion
testOuterContextualRefsPreventFalseEquality = do
  let mkOuterScope markerVal itVal = do
        base <- withHostScope hostScope
        thisScope <- either (fail . show) pure
          (evaluateDeclarationScope (moduleEvaluationIdentity ("outer-" <> show markerVal)) base
            [ declaration "marker" (natural (fromInteger markerVal))
            , declaration "outer_self" (ref "this")
            ])
        pure (extendConstantContextualScope ContextualIt (naturalValue itVal) thisScope)
  outer1 <- mkOuterScope 1 10
  outer2 <- mkOuterScope 2 20
  let checkPair label expr expected1 expected2 = do
        f1 <- either (fail . show) pure (evaluateExpressionInScope outer1 expr)
        f2 <- either (fail . show) pure (evaluateExpressionInScope outer2 expr)
        assertBool (label <> ": functions with distinct outer contextual values do not compare equal")
          (not (valuesProveEqual f1 f2))
        assertBool (label <> ": outer contextual reference has no closed equality evidence")
          (maybe False (not . functionHasEqualityEvidence) (interpretedFunction f1))
        r1 <- either (fail . show) pure (evaluateExpressionInScope outer1 (FunctionApplication expr (AtlasMap [])))
        r2 <- either (fail . show) pure (evaluateExpressionInScope outer2 (FunctionApplication expr (AtlasMap [])))
        assertEqual (label <> ": first live call") (Just expected1) (interpretedInteger r1)
        assertEqual (label <> ": second live call") (Just expected2) (interpretedInteger r2)
  checkPair "outer _this 1"
    (functionExpression (ScopedExpression (contextualAccessAt ContextualThis 1) (ref "marker")))
    1 2
  checkPair "outer _it 1"
    (functionExpression (contextualAccessAt ContextualIt 1))
    10 20
  checkPair "outer_self := this"
    (functionExpression (ScopedExpression (ref "outer_self") (ref "marker")))
    1 2

testMaybeThenBindsLocalIt :: Assertion
testMaybeThenBindsLocalIt = do
  base <- withHostScope hostScope
  let scope = extendConstantContextualScope ContextualIt (naturalValue 99) base
      sampleList = AtlasMap [natural 1, natural 2]
      localExpr = hostDoExpression [] (MaybeThen sampleList (ref "it"))
      escapedExpr = hostDoExpression [] (MaybeThen sampleList (contextualAccessAt ContextualIt 1))
  localVal <- either (fail . show) pure (evaluateExpressionInScope scope localExpr)
  localBlock <- maybe (fail "expected block") pure (interpretedExpressionBlock localVal)
  localClosed <- maybe (fail "MaybeThen local it should remain closed") pure
    (evaluatedExpressionBlockSource localBlock)
  assertEqual "MaybeThen local it needs no captures" [] (expressionBlockCapturedDeclarations localClosed)
  localRes <- either (fail . show) pure (executeExpressionBlock hostScope localBlock)
  localPair <- maybe (fail "expected Just uncons pair from MaybeThen") pure (justUnderlying localRes)
  localHead <- either (fail . show) pure (accessValues localPair (naturalValue 0))
  assertEqual "MaybeThen binds local it to the unconsed left operand" (Just 1) (interpretedInteger localHead)
  escapedVal <- either (fail . show) pure (evaluateExpressionInScope scope escapedExpr)
  escapedBlock <- maybe (fail "expected escaped block") pure (interpretedExpressionBlock escapedVal)
  assertEqual "MaybeThen _it 1 escapes to outer it and has no closed source"
    Nothing (evaluatedExpressionBlockSource escapedBlock)
  escapedRes <- either (fail . show) pure (executeExpressionBlock scope escapedBlock)
  escapedUnderlying <- maybe (fail "expected Just outer it value from MaybeThen") pure (justUnderlying escapedRes)
  assertEqual "MaybeThen _it 1 still executes in live scope" (Just 99) (interpretedInteger escapedUnderlying)

testUserAuthoredThisInResource :: Assertion
testUserAuthoredThisInResource = do
  let userThis = declaration "this" (natural 23)
  scope <- withHostScope (addDeclaration userThis hostScope)
  let fnExpr = FunctionApplication
        (FunctionTypeExpression (ref "this") (ref "Nat"))
        (hostDoExpression [] (ref "it"))
  val <- either (fail . show) pure (evaluateExpressionInScope scope fnExpr)
  (_, closed) <- requireClosedBlockFunctionSource val
  assertEqual "user-authored this := 23 without contextual this is captured from signature"
    [testBlockEntry userThis] (expressionBlockCapturedDeclarations closed)
  res <- either (fail . show) pure (evaluateExpressionInScope scope (FunctionApplication fnExpr (natural 23)))
  assertEqual "calling function with captured user-authored this domain returns 23"
    (Just 23) (interpretedInteger res)

testInverseRecognizesExplicitItZero :: Assertion
testInverseRecognizesExplicitItZero = do
  scope <- withHostScope hostScope
  let headExpr = IdentifierExpression (testStringTemplate
        [templateLiteral "mirror ", TemplateInterpolation (ref "Int")])
      directHead = IdentifierExpression (testStringTemplate
        [templateLiteral "direct ", TemplateInterpolation (ref "Int")])
      mirrorFn = FunctionApplication
        (FunctionTypeExpression (ref "Int") (ref "Int"))
        (hostDoExpression [] (contextualAccessAt ContextualIt 0))
      mirrorDecl = declareValue headExpr mirrorFn
      directDecl = declareValue directHead (contextualAccessAt ContextualIt 0)
  val <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [mirrorDecl] (ref "mirror 42")))
  assertEqual "mirror 42 evaluates to 42" (Just 42) (interpretedInteger val)
  assertEqual "explicit _it 0 in function body proves injective and retains canonical presentation"
    (Right "mirror 42") (canonicalValueText val)
  directVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [directDecl] (ref "direct 42")))
  directElem <- either (fail . show) pure (accessValues directVal (naturalValue 0))
  directUnwrapped <- either (fail . show) pure (contextualSpecificationValue directElem)
  assertEqual "direct 42 evaluates to tuple carrying 42 ~> Int"
    (Just 42)
    (interpretedInteger directUnwrapped)
  assertEqual "explicit _it 0 on declaration RHS proves injective and retains canonical presentation"
    (Right "direct 42") (canonicalValueText directVal)

testMultiBranchLiteralDeclarationScoping :: Assertion
testMultiBranchLiteralDeclarationScoping = do
  base <- withHostScope hostScope
  let multiHead a b = IdentifierExpression
        (EitherType (asciiString a) (asciiString b))
      multiDecl value = addDeclarationModifier DeclarationRule (declareValue (multiHead "first" "second") (natural value))
      scopeA = extendDependentDeclarations [sourceDeclarationBinding (multiDecl 7)] base
      scopeB = extendDependentDeclarations [sourceDeclarationBinding (multiDecl 7)] base
      scopeC = extendDependentDeclarations [sourceDeclarationBinding (multiDecl 8)] base
  -- 1. Direct reference resolves every static literal branch, while ~ lookup excludes rules.
  forM_ ["first", "second"] $ \branchName -> do
    direct <- either (fail . show) pure (evaluateExpressionInScope scopeA (ref branchName))
    assertEqual ("direct reference finds multi-branch literal rule " <> branchName) (Just 7)
      (interpretedInteger direct)
    looked <- either (fail . show) pure (evaluateExpressionInScope scopeA
      (Lookup (asciiString branchName)))
    assertBool ("~ lookup excludes multi-branch literal rule " <> branchName)
      (isEmptyMap looked)
  -- 2. Captured multi-branch literal declarations remain structurally comparable in closed functions & blocks.
  let blockExpr = hostDoExpression [] (ref "second")
      fnExpr = FunctionApplication (FunctionTypeExpression testAnyExpr (ref "Nat")) blockExpr
  fnA <- either (fail . show) pure (evaluateExpressionInScope scopeA fnExpr)
  fnB <- either (fail . show) pure (evaluateExpressionInScope scopeB fnExpr)
  fnC <- either (fail . show) pure (evaluateExpressionInScope scopeC fnExpr)
  assertBool "closed functions capturing equal multi-branch literal declarations compare equal"
    (valuesProveEqual fnA fnB)
  assertBool "closed functions capturing distinct multi-branch literal declarations compare unequal"
    (not (valuesProveEqual fnA fnC))
  blkA <- either (fail . show) pure (evaluateExpressionInScope scopeA blockExpr)
  blkB <- either (fail . show) pure (evaluateExpressionInScope scopeB blockExpr)
  blkC <- either (fail . show) pure (evaluateExpressionInScope scopeC blockExpr)
  assertBool "closed blocks capturing equal multi-branch literal declarations compare equal"
    (valuesProveEqual blkA blkB)
  assertBool "closed blocks capturing distinct multi-branch literal declarations compare unequal"
    (not (valuesProveEqual blkA blkC))
  -- 3. Multi-branch zero-capture recursive declarations unfold lazily via scopedDeclarationHasNoCaptures.
  let recDecl = addDeclarationModifier DeclarationRule
        (declareValue (multiHead "alpha" "beta")
          (Fun (MapConcatenation (natural 4) (contextualAccessAt ContextualThis 0))))
  forM_ ["alpha", "beta"] $ \branchName -> do
    elemVal <- either (fail . show) pure (executeExpressionInScope base
      (hostDoExpression [recDecl] (MapAccess (ref branchName) (natural 5))))
    assertEqual ("lazy recursive access through multi-branch " <> branchName)
      (Just 4) (interpretedInteger elemVal)

testInverseRespectsLocalDeclarationAndMaybeThenScopes :: Assertion
testInverseRespectsLocalDeclarationAndMaybeThenScopes = do
  scope <- withHostScope hostScope
  let xCapture = dependentArgumentType "x" (ref "Int")
      innerDecl = declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "inner ", TemplateInterpolation xCapture]))
        (Addition (ref "x") (natural 1))
      constOffset = FunctionApplication
        (FunctionApplication
          (FunctionTypeExpression (AtlasMap []) (ref "Int"))
          (hostDoExpression [innerDecl] (ref "inner 10")))
        (AtlasMap [])
      shiftDecl = declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "shift ", TemplateInterpolation xCapture]))
        (Addition (ref "x") constOffset)
      tagDecl = declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "tag ", TemplateInterpolation xCapture]))
        (AtlasMap [ref "x", MaybeThen (AtlasMap [natural 1, natural 2]) (ref "it")])
  shiftVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [shiftDecl] (ref "shift 3")))
  assertEqual "shift 3 evaluates to 14" (Just 14) (interpretedInteger shiftVal)
  assertEqual "inner DeclarationExpression capture shadows outer x in exprReferencesCaptures"
    (Right "shift 3") (canonicalValueText shiftVal)
  tagVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [tagDecl] (ref "tag 3")))
  assertEqual "MaybeThen local it does not count as outer capture reference in exprReferencesCaptures"
    (Right "tag 3") (canonicalValueText tagVal)

testScopedExpressionIsolatesBody :: Assertion
testScopedExpressionIsolatesBody = do
  let ambientName = declaration "name" (natural 99)
      scope = addDeclaration ambientName hostScope
      param = optionalDependentType "p" testAnyExpr
      fnExpr = FunctionApplication
        (FunctionTypeExpression param testAnyExpr)
        (hostDoExpression [] (ScopedExpression (ref "p") (ref "name")))
  (_, closed) <- evaluatedFunctionSourceIn scope fnExpr
  assertEqual "isolated ScopedExpression body must not capture ambient name"
    [] (expressionBlockCapturedDeclarations closed)

testCodomainDoesNotBindOrdinaryParameter :: Assertion
testCodomainDoesNotBindOrdinaryParameter = do
  base <- withHostScope hostScope
  let scope1 = addDeclaration (declaration "x" (ref "Nat")) base
      scope2 = addDeclaration (declaration "x" (ref "Int")) base
      param = optionalDependentType "x" (ref "Nat")
      fnExpr = FunctionApplication
        (FunctionTypeExpression param (ref "x"))
        (hostDoExpression [] (ref "x"))
  f1 <- either (fail . show) pure (evaluateExpressionInScope scope1 fnExpr)
  f2 <- either (fail . show) pure (evaluateExpressionInScope scope2 fnExpr)
  (_, closed1) <- requireClosedBlockFunctionSource f1
  assertEqual "outer x referenced by codomain is captured"
    [literalIdentifierExpression (ident "x")]
    (map blockEntryHead (expressionBlockCapturedDeclarations closed1))
  assertBool "functions with distinct codomain captures do not compare equal"
    (not (valuesProveEqual f1 f2))

testShadowedDefCapturedLexically :: Assertion
testShadowedDefCapturedLexically = do
  base <- withHostScope hostScope
  let outerDef = addDeclarationModifier DeclarationDef
        (declareTypedValue (literalIdentifierExpression (ident "x")) (ref "Int") (natural 1))
      innerDef = addDeclarationModifier DeclarationDef
        (declareTypedValue (literalIdentifierExpression (ident "x")) (ref "Int") (natural 2))
      outerId :& innerId :& _ = forkIdentities rootEvaluationIdentity
  outer <- either (fail . show) pure (evaluateDeclarationScope outerId base [outerDef])
  inner <- either (fail . show) pure (evaluateDeclarationScope innerId outer [innerDef])
  let fnExpr = functionExpression (ref "x")
  fOuter <- either (fail . show) pure (evaluateExpressionInScope outer fnExpr)
  fInner <- either (fail . show) pure (evaluateExpressionInScope inner fnExpr)
  assertBool "subtype-shadowed def declarations must be captured lexically and stay distinct"
    (not (valuesProveEqual fOuter fInner))
  rOuter <- either (fail . show) pure (evaluateExpressionInScope outer (FunctionApplication fnExpr (AtlasMap [])))
  rInner <- either (fail . show) pure (evaluateExpressionInScope inner (FunctionApplication fnExpr (AtlasMap [])))
  assertEqual "outer def evaluates to 1" (Just 1) (interpretedInteger rOuter)
  assertEqual "inner narrowed def evaluates to 2" (Just 2) (interpretedInteger rInner)

testBareContextualAndLookupClosure :: Assertion
testBareContextualAndLookupClosure = do
  let kDecl = declaration "k" (natural 7)
      scope = addDeclaration kDecl hostScope
  base <- withHostScope scope
  let bareThisFn = functionExpression (ref "_this")
      bareItFn = functionExpression (ref "_it")
      dynLookupFn = FunctionApplication
        (FunctionTypeExpression (optionalDependentType "q" testAnyExpr) testAnyExpr)
        (hostDoExpression [] (Lookup (ref "q")))
      staticLookupFn = functionExpression (Lookup (asciiString "k"))
  forM_ [("bare _this", bareThisFn), ("bare _it", bareItFn), ("dynamic Lookup", dynLookupFn)] $ \(label, expr) -> do
    val <- either (fail . show) pure (evaluateExpressionInScope base expr)
    assertBool (label <> " degrades cleanly to opaque body")
      (maybe False (not . functionHasEqualityEvidence) (interpretedFunction val))
  staticVal <- either (fail . show) pure (evaluateExpressionInScope base staticLookupFn)
  (_, staticClosed) <- requireClosedBlockFunctionSource staticVal
  assertEqual "static literal Lookup captures its referenced declaration"
    [testBlockEntry kDecl] (expressionBlockCapturedDeclarations staticClosed)

testAmbientBranchApplicationCaptured :: Assertion
testAmbientBranchApplicationCaptured = do
  let ruleHead = IdentifierExpression (testStringTemplate
        [templateLiteral "wrap ", TemplateInterpolation (optionalDependentType "v" (ref "Nat"))])
      wrapRule = addDeclarationModifier DeclarationRule (declareValue ruleHead (Addition (ref "v") (natural 1)))
      branchRef = DeclarationBranchReference ruleHead zeroSlot Nothing
      callExpr = DeclarationBranchApplication branchRef [ExpressionBranchCapture (natural 4)]
  base <- withHostScope hostScope
  scope <- either (fail . show) pure (evaluateDeclarationScope rootEvaluationIdentity base [wrapRule])
  fnVal <- either (fail . show) pure (evaluateExpressionInScope scope (functionExpression callExpr))
  (_, closed) <- requireClosedBlockFunctionSource fnVal
  assertEqual "ambient rule declaration is captured by DeclarationBranchApplication"
    [ruleHead] (map blockEntryHead (expressionBlockCapturedDeclarations closed))
  res <- either (fail . show) pure
    (evaluateExpressionInScope scope (FunctionApplication (functionExpression callExpr) (AtlasMap [])))
  assertEqual "ambient rule application evaluates to 5" (Just 5) (interpretedInteger res)

testRecursiveFunThisDoesNotDiverge :: Assertion
testRecursiveFunThisDoesNotDiverge = do
  base <- withHostScope hostScope
  let recDecl = addDeclarationModifier DeclarationLet
        (declaration "ones" (Fun (MapConcatenation (natural 1) (ref "this"))))
      fnExpr = functionExpression (MapAccess (ref "ones") (natural 3))
  scope <- either (fail . show) pure (evaluateDeclarationScope rootEvaluationIdentity base [recDecl])
  fnVal <- either (fail . show) pure (evaluateExpressionInScope scope fnExpr)
  (_, closed) <- requireClosedBlockFunctionSource fnVal
  assertEqual "recursive Fun declaration is captured without diverging"
    [literalIdentifierExpression (ident "ones")]
    (map blockEntryHead (expressionBlockCapturedDeclarations closed))
  res <- either (fail . show) pure
    (evaluateExpressionInScope scope (FunctionApplication fnExpr (AtlasMap [])))
  assertEqual "evaluating captured recursive Fun returns 1" (Just 1) (interpretedInteger res)

testOpenFrameDependencyAnalysis :: Assertion
testOpenFrameDependencyAnalysis = do
  let itFrame = contextualOpenFrame ContextualIt
      thisFrame = contextualOpenFrame ContextualThis
  assertEqual "direct it under contextualOpenFrame ContextualIt"
    (DecisionProved ()) (decideOpenFrameDependency itFrame (ref "it"))
  assertEqual "direct this under contextualOpenFrame ContextualThis"
    (DecisionProved ()) (decideOpenFrameDependency thisFrame (ref "this"))
  assertEqual "unrelated outer identifier is refuted without touching Scope"
    DecisionRefuted (decideOpenFrameDependency itFrame (ref "outerAlias"))
  assertEqual "bare _this does not trigger ContextualIt dependence"
    DecisionRefuted (decideOpenFrameDependency itFrame (ref "_this"))
  assertEqual "bare _it is undecidable under ContextualIt"
    DecisionUndecidable (decideOpenFrameDependency itFrame (ref "_it"))
  assertEqual "dynamic Lookup is undecidable"
    DecisionUndecidable (decideOpenFrameDependency itFrame (Lookup (ref "q")))
  assertEqual "ScopedExpression isolates body from ambient it"
    DecisionRefuted (decideOpenFrameDependency itFrame (ScopedExpression (natural 1) (ref "it")))
  assertEqual "BlockBranchCapture local it := 1 shadows outer it in yield"
    DecisionRefuted
    (decideOpenFrameDependency itFrame
      (hostDoExpression [declaration "it" (natural 1)] (ref "it")))
  assertEqual "BlockBranchCapture let alias := it transitively depends on outer it"
    (DecisionProved ())
    (decideOpenFrameDependency itFrame
      (hostDoExpression [addDeclarationModifier DeclarationLet (declaration "alias" (ref "it"))] (ref "alias")))
  let paramDecl = declareValue
        (IdentifierExpression (testStringTemplate [templateLiteral "tag ", TemplateInterpolation (ref "Int")]))
        (ref "it")
  assertEqual "BlockBranchCapture parameterized declaration binds local it and does not depend on outer it"
    DecisionRefuted
    (decideOpenFrameDependency itFrame (hostDoExpression [paramDecl] (natural 0)))

testInverseCaptureShadowingAndNonSingleton :: Assertion
testInverseCaptureShadowingAndNonSingleton = do
  base <- withHostScope hostScope
  let wrapItHead = IdentifierExpression (testStringTemplate
        [templateLiteral "wrap ", TemplateInterpolation (dependentArgumentType "it" (ref "Int"))])
      wrapItDecl = declareValue wrapItHead (Addition (ref "it") (natural 1))
      pickAltHead = IdentifierExpression (testStringTemplate
        [ templateLiteral "pick "
        , TemplateInterpolation (DeclarationExpression (declareType
            (EitherType
              (literalIdentifierExpression (ident "a"))
              (literalIdentifierExpression (ident "b")))
            (ref "Int")))
        ])
      pickAltDecl = declareValue pickAltHead (Addition (ref "a") (natural 1))
  scopeWrap <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity base [wrapItDecl])
  wrappedFour <- either (fail . show) pure (evaluateExpressionInScope scopeWrap (ref "wrap 3"))
  assertEqual "wrap 3 evaluates to 4" (Just 4) (interpretedInteger wrappedFour)
  assertEqual "capture named it shadows contextual it and proves injective"
    (Right "wrap 3") (canonicalValueTextInScope scopeWrap wrappedFour)
  scopeAlt <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity base [pickAltDecl])
  pickedFive <- either (fail . show) pure (evaluateExpressionInScope scopeAlt (ref "pick 4"))
  assertEqual "pick 4 evaluates to 5" (Just 5) (interpretedInteger pickedFive)
  assertEqual "non-singleton capture head ($a | $b) : Int proves injective"
    (Right "pick 4") (canonicalValueTextInScope scopeAlt pickedFive)

testRecursiveFunDirectThisAndAliases :: Assertion
testRecursiveFunDirectThisAndAliases = do
  base <- withHostScope hostScope
  -- 1. Top-level Fun (() | Int, this) with no outer contextual this recognizes List Int.
  let listExpr = Fun (MapConcatenation (EitherType (AtlasMap []) (ref "Int")) (ref "this"))
  listType <- either (fail . show) pure (evaluateExpressionInScope base listExpr)
  emptyVal <- either (fail . show) pure (evaluateExpressionInScope base (AtlasMap []))
  pairVal <- either (fail . show) pure
    (evaluateExpressionInScope base (AtlasMap [natural 1, natural 2]))
  assertBool "() subtypes top-level Fun (() | Int, this)"
    (decisionProved (decideValueSubfederation emptyVal listType))
  assertBool "(1, 2) subtypes top-level Fun (() | Int, this)"
    (decisionProved (decideValueSubfederation pairVal listType))
  -- 2. Zero-capture alias chain let self := xs; let xs := (1, self) unfolds lazily.
  let selfDecl = addDeclarationModifier DeclarationLet (declaration "self" (ref "xs"))
      xsDecl = addDeclarationModifier DeclarationLet
        (declaration "xs" (MapConcatenation (natural 1) (ref "self")))
      cyclicA = addDeclarationModifier DeclarationLet (declaration "cycA" (ref "cycB"))
      cyclicB = addDeclarationModifier DeclarationLet (declaration "cycB" (ref "cycA"))
  aliasScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity base [selfDecl, xsDecl, cyclicA, cyclicB])
  accessed <- either (fail . show) pure
    (evaluateExpressionInScope aliasScope (MapAccess (ref "xs") (natural 3)))
  assertEqual "xs[3] unfolds through zero-capture alias self := xs"
    (Just 1) (interpretedInteger accessed)
  -- 3. Outer alias := this inside a block is NOT mistaken for inner Fun's this.
  let outerBlock = hostDoExpression
        [ declaration "outerVal" (natural 9)
        , declaration "outerAlias" (ref "this")
        ]
        (MapAccess (Fun (MapConcatenation (natural 1) (ref "outerAlias"))) (natural 0))
  outerRes <- either (fail . show) pure (executeExpressionInScope base outerBlock)
  assertEqual "outer alias := this does not alias inner Fun this"
    (Just 1) (interpretedInteger outerRes)

testLookupNonEmptyInvariant :: Assertion
testLookupNonEmptyInvariant = do
  base <- withHostScope hostScope
  let neverScope = extendDependentDeclarations
        [evaluatedDependentDeclaration "Never" neverValue]
        base
      emptyStr = StringTemplate (StringTemplateBody Nothing [])
      nullableStr = EitherType emptyStr (asciiString "x")
  assertEqual "lookup on empty string rejects with emptyIdentifierError"
    (Left Strings.emptyIdentifierError)
    (const () <$> evaluateExpressionInScope neverScope (Lookup emptyStr))
  assertEqual "lookup on nullable string federation rejects with emptyIdentifierError"
    (Left Strings.emptyIdentifierError)
    (const () <$> evaluateExpressionInScope neverScope (Lookup nullableStr))
  neverResult <- either (fail . show) pure
    (evaluateExpressionInScope neverScope (Lookup (ref "Never")))
  assertBool "lookup on uninhabited Never returns empty map"
    (isEmptyMap neverResult)

testLazyImplementationMemoization :: Assertion
testLazyImplementationMemoization = do
  base <- withHostScope hostScope
  -- 1. 28-step doubling DAG (2^28 = 268435456): exponential without memoization,
  -- linear with DeclarationNameEvidence.declarationMemoizedImplementation.
  let stepName :: Int -> String
      stepName i = "x" <> show i
      dagDecls =
        addDeclarationModifier DeclarationLet (declaration (stepName 0) (natural 1))
        : [ addDeclarationModifier DeclarationLet
              (declaration (stepName i) (Addition (ref (stepName (i - 1))) (ref (stepName (i - 1)))))
          | i <- [1 .. 28]
          ]
      unusedBroken = addDeclarationModifier DeclarationLet (declaration "unusedBroken" (ref "missing"))
  dagScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity base (unusedBroken : dagDecls))
  dagResult <- either (fail . show) pure (evaluateExpressionInScope dagScope (ref (stepName 28)))
  assertEqual "28-step doubling DAG evaluates to 2^28 without exponential blowup"
    (Just (2 ^ (28 :: Int))) (interpretedInteger dagResult)
  -- 2. Capture-independent parameterized declarations reuse memoized RHS while
  -- capture-dependent declarations evaluate freshly per call.
  let mkMulFn k = FunctionApplication
        (FunctionTypeExpression (optionalDependentType "v" (ref "Int")) (ref "Int"))
        (hostDoExpression [] (Multiplication (ref "v") (natural k)))
      doubleDecl = declareValue
        (IdentifierExpression (testStringTemplate [templateLiteral "double ", TemplateInterpolation (ref "Int")]))
        (mkMulFn 2)
      tripleDecl = declareValue
        (IdentifierExpression (testStringTemplate [templateLiteral "triple ", TemplateInterpolation (dependentArgumentType "n" (ref "Int"))]))
        (mkMulFn 3)
      shiftDecl = declareValue
        (IdentifierExpression (testStringTemplate [templateLiteral "shift ", TemplateInterpolation (dependentArgumentType "n" (ref "Int"))]))
        (Addition (ref "n") (natural 10))
  paramScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity base [doubleDecl, tripleDecl, shiftDecl])
  forM_ [("double 3", 6), ("double 7", 14), ("triple 4", 12), ("triple 5", 15), ("shift 1", 11), ("shift 9", 19)] $
    \(callName, expected) -> do
      val <- either (\err -> fail (callName <> ": " <> show err)) pure (evaluateExpressionInScope paramScope (ref callName))
      assertEqual (callName <> " evaluates to " <> show expected) (Just expected) (interpretedInteger val)
  -- 3. Lazy def annotation-only demand never forces the memoized implementation,
  -- and chained evaluateDeclarationScope calls at rootEvaluationIdentity never collide.
  let outerDef = addDeclarationModifier DeclarationDef
        (declareTypedValue (literalIdentifierExpression (ident "guarded")) (ref "Int") (ref "missing"))
      innerDef = addDeclarationModifier DeclarationDef
        (declareTypedValue (literalIdentifierExpression (ident "guarded")) (ref "Int") (natural 5))
  outerScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity base [outerDef])
  innerScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity outerScope [innerDef])
  guardedVal <- either (fail . show) pure (evaluateExpressionInScope innerScope (ref "guarded"))
  assertEqual "shadowing consistent def checks outer annotation without forcing outer memo thunk"
    (Just 5) (interpretedInteger guardedVal)

withHostScope :: Scope -> IO Scope
withHostScope scope = do
  natType <- either (assertFailure . show) pure naturalTypeValue
  intType <- either (assertFailure . show) pure integerTypeValue
  pure (extendDependentDeclarations
    [ evaluatedDependentDeclaration "Nat" natType
    , evaluatedDependentDeclaration "Int" intType
    ] scope)

evaluatedFunctionInBlock
  :: [DependentDeclaration Expression]
  -> Expression
  -> IO (Expression, ExpressionBlock)
evaluatedFunctionInBlock declarations yielded = do
  scope <- withHostScope hostScope
  blockValue <- either (assertFailure . show) pure
    (evaluateExpressionInScope scope (hostDoExpression declarations yielded))
  block <- maybe (assertFailure "expression did not evaluate to a block") pure
    (interpretedExpressionBlock blockValue)
  value <- either (assertFailure . show) pure
    (executeExpressionBlock scope block)
  requireClosedBlockFunctionSource value

evaluatedFunctionSourceIn
  :: Scope
  -> Expression
  -> IO (Expression, ExpressionBlock)
evaluatedFunctionSourceIn scope expression = do
  withHost <- withHostScope scope
  value <- either (assertFailure . show) pure
    (evaluateExpressionInScope withHost expression)
  requireClosedBlockFunctionSource value

requireClosedBlockFunctionSource :: InterpretedValue -> IO (Expression, ExpressionBlock)
requireClosedBlockFunctionSource value = do
  function <- maybe (assertFailure "yielded value is not a function") pure
    (interpretedFunction value)
  maybe (assertFailure "function source is not a closed block") pure
    (functionClosedBlock function)

evaluatedBlockSourceIn
  :: Scope
  -> [DependentDeclaration Expression]
  -> Expression
  -> IO ExpressionBlock
evaluatedBlockSourceIn scope declarations yielded = do
  withHost <- withHostScope scope
  value <- either (assertFailure . show) pure
    (evaluateExpressionInScope withHost (hostDoExpression declarations yielded))
  block <- maybe (assertFailure "expression did not evaluate to a block") pure
    (interpretedExpressionBlock value)
  maybe (assertFailure "evaluated block has no closed source") pure
    (evaluatedExpressionBlockSource block)

functionExpression :: Expression -> Expression
functionExpression body = FunctionApplication
  (FunctionTypeExpression testAnyExpr testAnyExpr)
  (hostDoExpression [] body)

containsExpression :: Expression -> Expression -> Bool
containsExpression wanted = elem wanted . expressionUniverse

expressionUniverse :: Expression -> [Expression]
expressionUniverse expressionValue = expressionValue
  : concatMap expressionUniverse (expressionChildren expressionValue)

declaration
  :: String
  -> Expression
  -> DependentDeclaration Expression
declaration name = declareValue
  (literalIdentifierExpression (ident name))

qualified :: String -> String -> Expression
qualified root member = ScopedExpression (ref root) (ref member)

ref :: String -> Expression
ref = IdentifierReference . ident
