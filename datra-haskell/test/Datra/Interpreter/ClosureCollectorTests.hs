module Datra.Interpreter.ClosureCollectorTests (closureCollectorTests) where

import Control.Monad (forM_)
import Datra.TestSupport (hostDoExpression)
import DatraHost (datraDeclaration)
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualThis, ContextualIt)
  , contextualAccess
  , contextualAccessAt
  )
import Data.List.NonEmpty (NonEmpty (..))
import DatraTypes
  ( EvaluatedFunction (..)
  , ExpressionBlock
  , InterpretedValue
  , InterpretingError (TemporaryCanonicalPresentationUnavailable, UnknownIdentifier)
  , SelfRecursion (..)
  , accessValues
  , canonicalValueText
  , childEvaluationIdentity
  , rootEvaluationIdentity
  , evaluatedExpressionBlockSource
  , expressionBlockBodyDeclarations
  , expressionBlockCapturedDeclarations
  , expressionBlockYieldedExpression
  , functionSourceClosedBlock
  , identifierUnderlyingValue
  , interpretedExpressionBlock
  , interpretedFunction
  , interpretedInteger
  , interpretedSpecificationSourceValue
  , justUnderlying
  , makeClosedExpressionBlock
  , makeExpressionBlock
  , namedAccessValue
  , naturalValue
  , valuedNaturalRangeValue
  , valuesProveEqual
  )
import DatraTypes.FunctionSource (functionSourceHasEqualityEvidence)
import DatraTypes.Lookup (lookupValueFieldName)
import DatraTypes.Scope
  ( Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (..)
  , dependentDeclarationLayerMembers
  )
import Evaluation.Expression
  ( evaluateDeclarationScope
  , evaluateExpressionInScope
  , executeExpressionBlock
  , executeExpressionInScope
  )
import Evaluation.Scope
  ( evaluatedDependentDeclaration
  , extendDependentDeclarations
  , rootScope
  , sourceDependentDeclarationBinding
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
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
  , testCase "the actual recursive self edge records self-recursion without rewriting"
      testRecursiveSelf
  , testCase "block locals remain local instead of becoming captures"
      testBlockLocal
  , testCase "an earlier local captures an ambient name before a later ordinary declaration"
      testSourceOrderedCapture
  , testCase "an outer declaration with the same name is not a recursive tail"
      testShadowedRecursiveTail
  , testCase "the evaluator captures a later block-wide let by its root"
      testEvaluatedBlockWideLet
  , testCase "mutual recursion marks self-recursion and retains peer and self without rewriting"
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
  ]

testDoBodyRetainsClosedSource :: Assertion
testDoBodyRetainsClosedSource = do
  let helper = declaration "_helper" (ref "_private")
      private = declaration "_private" (EllipsisNatural 11)
  scope <- withHostScope (extendDependentDeclarations
    (map sourceDependentDeclarationBinding [private, helper]) rootScope)
  let signature = FunctionTypeExpression AnyType AnyType
      attached = FunctionApplication signature (hostDoExpression [] (ref "_helper"))
      refined = MapSpecification attached signature
      evaluate expression = either (fail . show) pure
        (evaluateExpressionInScope scope expression)
  value <- evaluate attached
  (_, _, closedBlock) <- requireClosedBlockFunctionSource value
  assertEqual "the private transitive dependency survives"
    [dependentDeclarationHead helper, dependentDeclarationHead private]
    (map dependentDeclarationHead (expressionBlockCapturedDeclarations closedBlock))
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
  scope <- withHostScope rootScope
  let body = functionExpression (EllipsisNatural 12)
      evaluate expression = either (fail . show) pure
        (evaluateExpressionInScope scope expression)
  firstValue <- evaluate body
  secondValue <- evaluate body
  (selfRecursive, _, closedBlock) <- requireClosedBlockFunctionSource firstValue
  assertEqual "capture-free body is not self-recursive" NonRecursive selfRecursive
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
      visible = declaration name (EllipsisNatural 9)
      excludes = captureTemplate (ref "range_1_3")
  scope <- withHostScope (addDeclaration excludes
    (addDeclaration visible
      (extendDependentDeclarations [evaluatedDependentDeclaration "range_1_3" range13] rootScope)))
  let body = functionExpression (ref name)
      evaluate = evaluateExpressionInScope scope
  value <- either (fail . show) pure (evaluate body)
  (_, _, closedBlock) <- requireClosedBlockFunctionSource value
  assertEqual "the retained source owns the concrete name"
    [dependentDeclarationHead visible]
    (map dependentDeclarationHead (expressionBlockCapturedDeclarations closedBlock))
  result <- either (fail . show) pure
    (evaluate (FunctionApplication body (AtlasMap [])))
  assertEqual "ordinary invocation selects the same declaration" (Just 9) (interpretedInteger result)

testFunctionCaptureSchemaIsDeferred :: Assertion
testFunctionCaptureSchemaIsDeferred = do
  let missing = "missing_capture_schema"
  scope <- withHostScope (addDeclaration (captureTemplate (ref missing)) rootScope)
  let evaluate = evaluateExpressionInScope scope
      reference = ref "item 9"
      body = functionExpression (Conditional (BooleanLiteral False) reference (EllipsisNatural 12))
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

captureTemplate :: Expression -> DependentDeclaration Expression Expression
captureTemplate domain = DependentDeclaration
  { dependentDeclarationHead = IdentifierExpressionBody (StringTemplate
      (StringTemplateInterpolation (AsciiStringLiteral "item ") :|
        [StringTemplateInterpolation domain]))
  , dependentDeclarationModifierApplications = []
  , dependentDeclarationImplementation = EllipsisNatural 1
  }

addDeclaration :: DependentDeclaration Expression Expression -> Scope -> Scope
addDeclaration entry = extendDependentDeclarations [sourceDependentDeclarationBinding entry]

testCaptureFree :: Assertion
testCaptureFree = do
  let unused = declaration "unused" (EllipsisNatural 9)
      scope = addDeclaration unused rootScope
      body = AtlasMap [EllipsisNatural 1, EllipsisNatural 2]
  (selfRecursive, _, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertEqual "capture-free function is not self-recursive" NonRecursive selfRecursive
  assertEqual "unused ambient declaration is absent" []
    (expressionBlockCapturedDeclarations closed)
  assertEqual "capture-free body is unchanged" body
    (expressionBlockYieldedExpression closed)

testContextualSelector :: Assertion
testContextualSelector = do
  let selector = declaration "selector" (EllipsisNatural 1)
      scope = addDeclaration selector rootScope
      body = MapAccess (contextualAccess ContextualThis) (ref "selector")
  (_, _, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertBool "the contextual access is not evaluated or reconstructed"
    (containsExpression body (expressionBlockYieldedExpression closed))
  assertEqual "the selector dependency is still collected"
    [selector] (expressionBlockCapturedDeclarations closed)

testCaptureOrder :: Assertion
testCaptureOrder = do
  let first = declaration "first" (EllipsisNatural 1)
      second = declaration "second" (EllipsisNatural 2)
      scope = addDeclaration second (addDeclaration first rootScope)
  (_, _, closed) <- evaluatedFunctionSourceIn scope
    (functionExpression (AtlasMap [ref "second", ref "first", ref "second"]))
  assertEqual "capture order follows the first written reference"
    [second, first] (expressionBlockCapturedDeclarations closed)

testQualifiedRoot :: Assertion
testQualifiedRoot = do
  let root = declaration "Std" (ref "family")
      scope = addDeclaration root rootScope
      body = qualified "Std" "Int"
  (_, _, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertBool "written qualified reference"
    (containsExpression body (expressionBlockYieldedExpression closed))
  assertEqual "complete root declaration" [root]
    (expressionBlockCapturedDeclarations closed)

testSharedRoot :: Assertion
testSharedRoot = do
  let root = declaration "Std" (ref "family")
      scope = addDeclaration root rootScope
      body = AtlasMap [qualified "Std" "Int", qualified "Std" "Bool"]
  (_, _, closed) <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertEqual "one captured declaration" [root]
    (expressionBlockCapturedDeclarations closed)
  assertBool "both paths remain written"
    (containsExpression body (expressionBlockYieldedExpression closed))

testDistinctScopes :: Assertion
testDistinctScopes = do
  let same = declaration "same" (EllipsisNatural 1)
      left = declaration "left" (ref "same")
  outer <- either (assertFailure . show) pure
    (evaluateDeclarationScope (childEvaluationIdentity 0 rootEvaluationIdentity) rootScope [] [same, left])
  inner <- either (assertFailure . show) pure
    (evaluateDeclarationScope (childEvaluationIdentity 1 rootEvaluationIdentity) outer [] [same])
  (_, _, closed) <- evaluatedFunctionSourceIn inner
    (functionExpression (AtlasMap [ref "left", ref "same"]))
  assertEqual "scope identity prevents accidental deduplication"
    [left, same, same] (expressionBlockCapturedDeclarations closed)

testDistinctSlots :: Assertion
testDistinctSlots = do
  let same = declaration "same" (EllipsisNatural 1)
      binding = sourceDependentDeclarationBinding same
      scope = extendDependentDeclarations [binding, binding] rootScope
  case scopeDependentDeclarationLayers scope of
    layer : _
      | [left, right] <- dependentDeclarationLayerMembers layer ->
          assertBool "both source slots receive distinct occurrences"
            (scopedDeclarationOccurrence left /= scopedDeclarationOccurrence right)
    _ -> assertFailure "expected two installed declarations"

testTransitiveCapture :: Assertion
testTransitiveCapture = do
  let inner = declaration "inner" (EllipsisNatural 2)
      outer = declaration "outer" (ref "inner")
      scope = addDeclaration outer (addDeclaration inner rootScope)
  (_, _, closed) <- evaluatedFunctionSourceIn scope (functionExpression (ref "outer"))
  assertEqual "root followed by its private dependency"
    [outer, inner] (expressionBlockCapturedDeclarations closed)

testRecursiveSelf :: Assertion
testRecursiveSelf = do
  let definition = functionExpression (FunctionApplication (ref "self") (EllipsisNatural 1))
      selfDecl = (declaration "self" definition)
        { dependentDeclarationModifierApplications = [DeclarationLet] }
  (selfRecursive, _, closed) <- evaluatedFunctionInBlock [selfDecl] (ref "self")
  assertEqual "recursive body records self-recursion" SelfRecursive selfRecursive
  assertEqual "recursive body retains its owning declaration"
    [selfDecl] (expressionBlockCapturedDeclarations closed)
  assertEqual "recursive self reference stays lexical without rewriting"
    (FunctionApplication (ref "self") (EllipsisNatural 1))
    (expressionBlockYieldedExpression closed)

testBlockLocal :: Assertion
testBlockLocal = do
  let local = declaration "local" (EllipsisNatural 1)
  block <- evaluatedBlockSourceIn rootScope [local] (ref "local")
  assertEqual "no local capture" []
    (expressionBlockCapturedDeclarations block)
  assertEqual "body declaration is unchanged" [local]
    (expressionBlockBodyDeclarations block)
  assertEqual "yield remains local" (ref "local")
    (expressionBlockYieldedExpression block)

testSourceOrderedCapture :: Assertion
testSourceOrderedCapture = do
  let ambientValue = declaration "x" (EllipsisNatural 1)
      later = declaration "x" (EllipsisNatural 2)
      first = declaration "first" (ref "x")
      scope = addDeclaration ambientValue rootScope
      laterLet = later { dependentDeclarationModifierApplications = [DeclarationLet] }
  ordinaryBlock <- evaluatedBlockSourceIn scope [first, later] (ref "first")
  letBlock <- evaluatedBlockSourceIn scope [first, laterLet] (ref "first")
  assertEqual "a later ordinary declaration does not bind an earlier use"
    [ambientValue] (expressionBlockCapturedDeclarations ordinaryBlock)
  assertEqual "a later let binds the same earlier use"
    [] (expressionBlockCapturedDeclarations letBlock)

testShadowedRecursiveTail :: Assertion
testShadowedRecursiveTail = do
  let outer = declaration "items" (AtlasMap [EllipsisNatural 10, EllipsisNatural 20])
      inner = declaration "items"
        (MapConcatenation (AtlasMap [EllipsisNatural 1]) (ref "items"))
      block = makeExpressionBlock [outer] [inner]
        (MapAccess (ref "items") (EllipsisNatural 2))
  case executeExpressionBlock rootScope []
      (makeClosedExpressionBlock block [] []) of
    Left failure -> assertFailure (show failure)
    Right result -> assertEqual "the tail comes from the outer lexical slot"
      (Just 20) (interpretedInteger result)

testEvaluatedBlockWideLet :: Assertion
testEvaluatedBlockWideLet = do
  let function = functionExpression (qualified "Std" "Int")
      std = (declaration "Std" (ref "family"))
        { dependentDeclarationModifierApplications = [DeclarationLet] }
  (_, _, closed) <- evaluatedFunctionInBlock [declaration "f" function, std] (ref "f")
  assertBool "captured root declaration is present"
    (any ((== literalIdentifierExpression (SimpleIdentifierString "Std"))
      . dependentDeclarationHead)
      (expressionBlockCapturedDeclarations closed))
  assertBool "qualified use remains written in the function body"
    (containsExpression (qualified "Std" "Int")
      (expressionBlockYieldedExpression closed))

testEvaluatedMutualRecursion :: Assertion
testEvaluatedMutualRecursion = do
  let evenFunction = functionExpression (ref "odd")
      oddFunction = functionExpression (ref "even")
      recursive name implementation =
        (declaration name implementation)
          { dependentDeclarationModifierApplications = [DeclarationLet] }
  (selfRecursive, _, closed) <- evaluatedFunctionInBlock
    [ recursive "even" evenFunction
    , recursive "odd" oddFunction
    ]
    (ref "even")
  assertEqual "mutual recursion marks self-recursion via the peer back edge" SelfRecursive selfRecursive
  case expressionBlockCapturedDeclarations closed of
    [peer, selfDecl] -> do
      assertEqual "the peer declaration is retained"
        (literalIdentifierExpression (SimpleIdentifierString "odd"))
        (dependentDeclarationHead peer)
      assertEqual "the owning declaration is retained for the back edge"
        (literalIdentifierExpression (SimpleIdentifierString "even"))
        (dependentDeclarationHead selfDecl)
      assertBool "the peer's recursive back edge keeps its lexical name"
        (containsExpression (ref "even")
          (dependentDeclarationImplementation peer))
      assertBool "the call to the peer keeps its lexical name"
        (containsExpression (ref "odd") (expressionBlockYieldedExpression closed))
    other -> assertFailure ("expected captured peer and self, got " <> show (map dependentDeclarationHead other))

testEqualFunctionImplementations :: Assertion
testEqualFunctionImplementations = do
  let implementation = functionExpression (ref "first")
      first = (declaration "first" implementation)
        { dependentDeclarationModifierApplications = [DeclarationLet] }
  (_, _, closed) <- evaluatedFunctionInBlock
    [first, declaration "selected" implementation]
    (ref "selected")
  assertEqual "the selected function captures the actual referenced slot"
    [literalIdentifierExpression (SimpleIdentifierString "first")]
    (map dependentDeclarationHead (expressionBlockCapturedDeclarations closed))
  assertBool "the reference stays lexical in the selected function"
    (containsExpression (ref "first") (expressionBlockYieldedExpression closed))

testContextualNamePairs :: Assertion
testContextualNamePairs = do
  outerThis <- either (assertFailure . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity rootScope [] [declaration "marker" (EllipsisNatural 1)])
  let scope = extendConstantContextualScope ContextualIt (naturalValue 2) outerThis
      body = AtlasMap
        [ ref "this", contextualAccess ContextualThis
        , ref "it", contextualAccess ContextualIt
        ]
      source = functionExpression body
  (selfRecursive, _, closed) <- evaluatedFunctionSourceIn scope source
  assertEqual "local contextual references do not trigger spurious self-recursion" NonRecursive selfRecursive
  assertEqual "local contextual names never capture an outer surface alias" []
    (expressionBlockCapturedDeclarations closed)
  assertEqual "both surface aliases and private accessors stay local" body
    (expressionBlockYieldedExpression closed)

testOuterShadowedParameterEquality :: Assertion
testOuterShadowedParameterEquality = do
  let param = constructDependentArgument
        (literalIdentifierExpression (SimpleIdentifierString "x"))
        True (Just NaturalType) Nothing
      fnExpr = FunctionApplication
        (FunctionTypeExpression param NaturalType)
        (hostDoExpression [] (ref "x"))
  scope1 <- withHostScope (addDeclaration (declaration "x" (EllipsisNatural 1)) rootScope)
  scope2 <- withHostScope (addDeclaration (declaration "x" (EllipsisNatural 2)) rootScope)
  f1 <- either (fail . show) pure (evaluateExpressionInScope scope1 fnExpr)
  f2 <- either (fail . show) pure (evaluateExpressionInScope scope2 fnExpr)
  (_, _, closed1) <- requireClosedBlockFunctionSource f1
  assertEqual "shadowed outer x is not captured" [] (expressionBlockCapturedDeclarations closed1)
  assertBool "functions shadowing distinct outer variables compare equal" (valuesProveEqual f1 f2)
  r1 <- either (fail . show) pure (evaluateExpressionInScope scope1 (FunctionApplication fnExpr (EllipsisNatural 7)))
  r2 <- either (fail . show) pure (evaluateExpressionInScope scope2 (FunctionApplication fnExpr (EllipsisNatural 7)))
  assertEqual "first function returns its parameter" (Just 7) (interpretedInteger r1)
  assertEqual "second function returns its parameter" (Just 7) (interpretedInteger r2)

testFirstClassBlockAndSignature :: Assertion
testFirstClassBlockAndSignature = do
  scope <- withHostScope rootScope
  let param = constructDependentArgument
        (literalIdentifierExpression (SimpleIdentifierString "x"))
        True (Just NaturalType) Nothing
      sigExpr = FunctionTypeExpression param NaturalType
      blockVarDecl = declaration "b" (hostDoExpression [declaration "y" (EllipsisNatural 4)] (Addition (ref "x") (ref "y")))
      sigVarDecl = declaration "Sig" sigExpr
      runWith decls expr = either (fail . show) pure
        (executeExpressionInScope scope (hostDoExpression decls expr))
  fromBlockVar <- runWith [blockVarDecl]
    (FunctionApplication (FunctionApplication sigExpr (ref "b")) (EllipsisNatural 3))
  assertEqual "first-class block variable attaches to a signature" (Just 7) (interpretedInteger fromBlockVar)
  fromSigVar <- runWith [sigVarDecl]
    (FunctionApplication (FunctionApplication (ref "Sig") (hostDoExpression [] (Addition (ref "x") (EllipsisNatural 1)))) (EllipsisNatural 5))
  assertEqual "first-class signature variable attaches to a do block" (Just 6) (interpretedInteger fromSigVar)

testNestedDoInCapturedPeer :: Assertion
testNestedDoInCapturedPeer = do
  scope <- withHostScope rootScope
  let peerDecl = declaration "peer" (hostDoExpression [declaration "a" (EllipsisNatural 10)] (Addition (ref "a") (EllipsisNatural 1)))
      fnDecl = declaration "f" (functionExpression (ref "peer"))
  fnVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [peerDecl, fnDecl] (ref "f")))
  (_, _, closed) <- requireClosedBlockFunctionSource fnVal
  assertEqual "captured peer declaration is retained"
    [literalIdentifierExpression (SimpleIdentifierString "peer")]
    (map dependentDeclarationHead (expressionBlockCapturedDeclarations closed))
  blockResult <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [peerDecl, fnDecl] (FunctionApplication (ref "f") (AtlasMap []))))
  nestedBlock <- maybe (fail "expected nested ExpressionBlock from f ()") pure (interpretedExpressionBlock blockResult)
  executed <- either (fail . show) pure (executeExpressionBlock rootScope [] nestedBlock)
  assertEqual "nested do block returned through captured peer executes" (Just 11) (interpretedInteger executed)

testCyclicBlockSeededFunction :: Assertion
testCyclicBlockSeededFunction = do
  scope <- withHostScope rootScope
  let param = constructDependentArgument
        (literalIdentifierExpression (SimpleIdentifierString "n"))
        True (Just IntegerType) Nothing
      body = Conditional
        (Equality (ref "n") (EllipsisNatural 0))
        (EllipsisNatural 1)
        (Multiplication (ref "n") (FunctionApplication (ref "fact") (Subtraction (ref "n") (EllipsisNatural 1))))
      factDecl = (declaration "fact" (FunctionApplication (FunctionTypeExpression param IntegerType) (hostDoExpression [] body)))
        { dependentDeclarationModifierApplications = [DeclarationLet] }
  result <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [factDecl] (FunctionApplication (ref "fact") (EllipsisNatural 5))))
  assertEqual "cyclic let seeded from an EvaluatedExpressionBlock computes factorial 5"
    (Just 120) (interpretedInteger result)

testCaptureFreeTopLevelVsNestedEquality :: Assertion
testCaptureFreeTopLevelVsNestedEquality = do
  scope <- withHostScope rootScope
  let fnExpr = FunctionApplication
        (FunctionTypeExpression NaturalType NaturalType)
        (hostDoExpression [] (Addition (ref "it") (EllipsisNatural 1)))
  topFn <- either (fail . show) pure (evaluateExpressionInScope scope fnExpr)
  nestedFn <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [declaration "marker" (EllipsisNatural 1)] fnExpr))
  (topSelf, _, topClosed) <- requireClosedBlockFunctionSource topFn
  (nestedSelf, _, nestedClosed) <- requireClosedBlockFunctionSource nestedFn
  assertEqual "top-level function is not self-recursive" NonRecursive topSelf
  assertEqual "nested function is not self-recursive" NonRecursive nestedSelf
  assertEqual "top-level function has no captures" [] (expressionBlockCapturedDeclarations topClosed)
  assertEqual "nested function has no captures" [] (expressionBlockCapturedDeclarations nestedClosed)
  assertBool "identical capture-free functions at top level and inside do compare equal"
    (valuesProveEqual topFn nestedFn)

testRecursiveSelfPreservesArgument :: Assertion
testRecursiveSelfPreservesArgument = do
  let definition = functionExpression (FunctionApplication (ref "self") (EllipsisNatural 0))
      selfDecl = (declaration "self" definition)
        { dependentDeclarationModifierApplications = [DeclarationLet] }
  (selfRecursive, _, closed) <- evaluatedFunctionInBlock [selfDecl] (ref "self")
  assertEqual "recursive self 0 records self-recursion" SelfRecursive selfRecursive
  assertEqual "recursive self 0 preserves its lexical reference and literal 0 argument"
    (FunctionApplication (ref "self") (EllipsisNatural 0))
    (expressionBlockYieldedExpression closed)

testOuterContextualRefsPreventFalseEquality :: Assertion
testOuterContextualRefsPreventFalseEquality = do
  let mkOuterScope markerVal itVal = do
        base <- withHostScope rootScope
        thisScope <- either (fail . show) pure
          (evaluateDeclarationScope (childEvaluationIdentity (fromInteger markerVal) rootEvaluationIdentity) base []
            [ declaration "marker" (EllipsisNatural (fromInteger markerVal))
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
          (maybe False (not . functionSourceHasEqualityEvidence) (interpretedFunction f1 >>= functionSource))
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
  base <- withHostScope rootScope
  let scope = extendConstantContextualScope ContextualIt (naturalValue 99) base
      sampleList = AtlasMap [EllipsisNatural 1, EllipsisNatural 2]
      localExpr = hostDoExpression [] (MaybeThen sampleList (ref "it"))
      escapedExpr = hostDoExpression [] (MaybeThen sampleList (contextualAccessAt ContextualIt 1))
  localVal <- either (fail . show) pure (evaluateExpressionInScope scope localExpr)
  localBlock <- maybe (fail "expected block") pure (interpretedExpressionBlock localVal)
  localClosed <- maybe (fail "MaybeThen local it should remain closed") pure
    (evaluatedExpressionBlockSource localBlock)
  assertEqual "MaybeThen local it needs no captures" [] (expressionBlockCapturedDeclarations localClosed)
  localRes <- either (fail . show) pure (executeExpressionBlock rootScope [] localBlock)
  localPair <- maybe (fail "expected Just uncons pair from MaybeThen") pure (justUnderlying localRes)
  localHead <- either (fail . show) pure (accessValues localPair (naturalValue 0))
  assertEqual "MaybeThen binds local it to the unconsed left operand" (Just 1) (interpretedInteger localHead)
  escapedVal <- either (fail . show) pure (evaluateExpressionInScope scope escapedExpr)
  escapedBlock <- maybe (fail "expected escaped block") pure (interpretedExpressionBlock escapedVal)
  assertEqual "MaybeThen _it 1 escapes to outer it and has no closed source"
    Nothing (evaluatedExpressionBlockSource escapedBlock)
  escapedRes <- either (fail . show) pure (executeExpressionBlock scope [] escapedBlock)
  escapedUnderlying <- maybe (fail "expected Just outer it value from MaybeThen") pure (justUnderlying escapedRes)
  assertEqual "MaybeThen _it 1 still executes in live scope" (Just 99) (interpretedInteger escapedUnderlying)

testUserAuthoredThisInResource :: Assertion
testUserAuthoredThisInResource = do
  let userThis = declaration "this" (EllipsisNatural 23)
  scope <- withHostScope (addDeclaration userThis rootScope)
  let fnExpr = FunctionApplication
        (FunctionTypeExpression (ref "this") NaturalType)
        (hostDoExpression [] (ref "it"))
  val <- either (fail . show) pure (evaluateExpressionInScope scope fnExpr)
  (_, _, closed) <- requireClosedBlockFunctionSource val
  assertEqual "user-authored this := 23 without contextual this is captured from signature"
    [userThis] (expressionBlockCapturedDeclarations closed)
  res <- either (fail . show) pure (evaluateExpressionInScope scope (FunctionApplication fnExpr (EllipsisNatural 23)))
  assertEqual "calling function with captured user-authored this domain returns 23"
    (Just 23) (interpretedInteger res)

testInverseRecognizesExplicitItZero :: Assertion
testInverseRecognizesExplicitItZero = do
  scope <- withHostScope rootScope
  let headExpr = IdentifierExpressionBody (StringTemplate
        ( StringTemplateInterpolation (AsciiStringLiteral "mirror ") :|
          [StringTemplateInterpolation IntegerType]))
      directHead = IdentifierExpressionBody (StringTemplate
        ( StringTemplateInterpolation (AsciiStringLiteral "direct ") :|
          [StringTemplateInterpolation IntegerType]))
      mirrorFn = FunctionApplication
        (FunctionTypeExpression IntegerType IntegerType)
        (hostDoExpression [] (contextualAccessAt ContextualIt 0))
      mirrorDecl = DependentDeclaration headExpr [] mirrorFn
      directDecl = DependentDeclaration directHead [] (contextualAccessAt ContextualIt 0)
  val <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [mirrorDecl] (ref "mirror 42")))
  assertEqual "mirror 42 evaluates to 42" (Just 42) (interpretedInteger val)
  assertEqual "explicit _it 0 in function body proves injective and retains canonical presentation"
    (Right "mirror 42") (canonicalValueText val)
  directVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [directDecl] (ref "direct 42")))
  directElem <- either (fail . show) pure (accessValues directVal (naturalValue 0))
  assertEqual "direct 42 evaluates to tuple carrying 42 ~> Int" (Just 42)
    (interpretedSpecificationSourceValue directElem >>= interpretedInteger)
  assertEqual "explicit _it 0 on declaration RHS proves injective and retains canonical presentation"
    (Right "direct 42") (canonicalValueText directVal)

testMultiBranchLiteralDeclarationScoping :: Assertion
testMultiBranchLiteralDeclarationScoping = do
  base <- withHostScope rootScope
  let multiHead a b = IdentifierExpressionBody
        (EitherType (AsciiStringLiteral a) (AsciiStringLiteral b))
      multiDecl value = DependentDeclaration (multiHead "first" "second") [DeclarationRule] (EllipsisNatural value)
      scopeA = extendDependentDeclarations [sourceDependentDeclarationBinding (multiDecl 7)] base
      scopeB = extendDependentDeclarations [sourceDependentDeclarationBinding (multiDecl 7)] base
      scopeC = extendDependentDeclarations [sourceDependentDeclarationBinding (multiDecl 8)] base
      lookupPayload value = identifierUnderlyingValue value >>= interpretedInteger
  -- 1. Lookup enumerates every static literal branch.
  forM_ ["first", "second"] $ \branchName -> do
    row <- either (fail . show) pure (evaluateExpressionInScope scopeA
      (MapAccess (Lookup (AsciiStringLiteral branchName)) (EllipsisNatural 0)))
    assertEqual ("Lookup finds multi-branch literal " <> branchName) (Right (Just 7))
      (lookupPayload <$> namedAccessValue row (simpleIdentifierStringText lookupValueFieldName))
  -- 2. Captured multi-branch literal declarations remain structurally comparable in closed functions & blocks.
  let blockExpr = hostDoExpression [] (ref "second")
      fnExpr = FunctionApplication (FunctionTypeExpression AnyType NaturalType) blockExpr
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
  let recDecl = DependentDeclaration (multiHead "alpha" "beta") [DeclarationRule]
        (Fun (MapConcatenation (EllipsisNatural 4) (contextualAccessAt ContextualThis 0)))
  forM_ ["alpha", "beta"] $ \branchName -> do
    elemVal <- either (fail . show) pure (executeExpressionInScope base
      (hostDoExpression [recDecl] (MapAccess (ref branchName) (EllipsisNatural 5))))
    assertEqual ("lazy recursive access through multi-branch " <> branchName)
      (Just 4) (interpretedInteger elemVal)

testInverseRespectsLocalDeclarationAndMaybeThenScopes :: Assertion
testInverseRespectsLocalDeclarationAndMaybeThenScopes = do
  scope <- withHostScope rootScope
  let xCapture = DependentArgument (literalIdentifierExpression (SimpleIdentifierString "x")) (Just IntegerType)
      innerDecl = DependentDeclaration
        (IdentifierExpressionBody (StringTemplate
          ( StringTemplateInterpolation (AsciiStringLiteral "inner ") :|
            [StringTemplateInterpolation xCapture])))
        [] (Addition (ref "x") (EllipsisNatural 1))
      constOffset = FunctionApplication
        (FunctionApplication
          (FunctionTypeExpression (AtlasMap []) IntegerType)
          (hostDoExpression [innerDecl] (ref "inner 10")))
        (AtlasMap [])
      shiftDecl = DependentDeclaration
        (IdentifierExpressionBody (StringTemplate
          ( StringTemplateInterpolation (AsciiStringLiteral "shift ") :|
            [StringTemplateInterpolation xCapture])))
        [] (Addition (ref "x") constOffset)
      tagDecl = DependentDeclaration
        (IdentifierExpressionBody (StringTemplate
          ( StringTemplateInterpolation (AsciiStringLiteral "tag ") :|
            [StringTemplateInterpolation xCapture])))
        [] (AtlasMap [ref "x", MaybeThen (AtlasMap [EllipsisNatural 1, EllipsisNatural 2]) (ref "it")])
  shiftVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [shiftDecl] (ref "shift 3")))
  assertEqual "shift 3 evaluates to 14" (Just 14) (interpretedInteger shiftVal)
  assertEqual "inner DeclarationExpression capture shadows outer x in exprReferencesCaptures"
    (Right "shift 3") (canonicalValueText shiftVal)
  tagVal <- either (fail . show) pure
    (executeExpressionInScope scope (hostDoExpression [tagDecl] (ref "tag 3")))
  assertEqual "MaybeThen local it does not count as outer capture reference in exprReferencesCaptures"
    (Right "tag 3") (canonicalValueText tagVal)

withHostScope :: Scope -> IO Scope
withHostScope scope = do
  host <- either (assertFailure . show) pure datraDeclaration
  pure (extendDependentDeclarations [host] scope)

evaluatedFunctionInBlock
  :: [DependentDeclaration Expression Expression]
  -> Expression
  -> IO (SelfRecursion, Expression, ExpressionBlock)
evaluatedFunctionInBlock declarations yielded = do
  scope <- withHostScope rootScope
  blockValue <- either (assertFailure . show) pure
    (evaluateExpressionInScope scope (hostDoExpression declarations yielded))
  block <- maybe (assertFailure "expression did not evaluate to a block") pure
    (interpretedExpressionBlock blockValue)
  value <- either (assertFailure . show) pure
    (executeExpressionBlock scope [] block)
  requireClosedBlockFunctionSource value

evaluatedFunctionSourceIn
  :: Scope
  -> Expression
  -> IO (SelfRecursion, Expression, ExpressionBlock)
evaluatedFunctionSourceIn scope expression = do
  withHost <- withHostScope scope
  value <- either (assertFailure . show) pure
    (evaluateExpressionInScope withHost expression)
  requireClosedBlockFunctionSource value

requireClosedBlockFunctionSource :: InterpretedValue -> IO (SelfRecursion, Expression, ExpressionBlock)
requireClosedBlockFunctionSource value = do
  function <- maybe (assertFailure "yielded value is not a function") pure
    (interpretedFunction value)
  source <- maybe (assertFailure "function has no retained source") pure
    (functionSource function)
  maybe (assertFailure "function source is not a closed block") pure
    (functionSourceClosedBlock source)

evaluatedBlockSourceIn
  :: Scope
  -> [DependentDeclaration Expression Expression]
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
  (FunctionTypeExpression AnyType AnyType)
  (hostDoExpression [] body)

containsExpression :: Expression -> Expression -> Bool
containsExpression wanted = elem wanted . expressionUniverse

expressionUniverse :: Expression -> [Expression]
expressionUniverse expressionValue = expressionValue
  : concatMap expressionUniverse (expressionChildren expressionValue)

declaration
  :: String
  -> Expression
  -> DependentDeclaration Expression Expression
declaration name = DependentDeclaration
  (literalIdentifierExpression (SimpleIdentifierString name)) []

qualified :: String -> String -> Expression
qualified root member = ScopedExpression (ref root) (ref member)

ref :: String -> Expression
ref = IdentifierReference . SimpleIdentifierString
