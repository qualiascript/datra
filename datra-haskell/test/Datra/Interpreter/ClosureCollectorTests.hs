module Datra.Interpreter.ClosureCollectorTests (closureCollectorTests) where

import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import DatraHost (datraDeclaration)
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualThis, ContextualIt)
  , contextualAccess
  )
import DatraLanguage.Diagnostics (locatedValue)
import DatraLanguage.Pretty (renderExpression)
import Data.List.NonEmpty (NonEmpty (..))
import DatraTypes
  ( ClosedExpression
  , CanonicalResult (CanonicalFunctionBody)
  , EvaluatedFunction (..)
  , ExpressionBlock
  , EvaluatedExpressionBlock (..)
  , InterpretedValue
  , InterpretingError (TemporaryCanonicalPresentationUnavailable, UnknownIdentifier)
  , canonicalValueText
  , childEvaluationIdentity
  , rootEvaluationIdentity
  , closedExpressionBody
  , closedExpressionCapturedDeclarations
  , expressionBlockBodyDeclarations
  , expressionBlockCapturedDeclarations
  , expressionBlockYieldedExpression
  , functionSourceClosedExpression
  , functionSourcePresentation
  , interpretedExpressionBlock
  , interpretedFunction
  , interpretedInteger
  , interpretedSemanticResult
  , makeExpressionBlock
  , naturalValue
  , valuedNaturalRangeValue
  )
import DatraTypes.Scope
  ( Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (..)
  , dependentDeclarationLayerMembers
  )
import Evaluation.Expression
  ( evaluateDeclarationScope
  , evaluateExpressionInScope
  , executeExpressionBlock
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
  , testCase "the actual recursive self edge becomes contextual this"
      testRecursiveSelf
  , testCase "block locals remain local instead of becoming captures"
      testBlockLocal
  , testCase "an earlier local captures an ambient name before a later ordinary declaration"
      testSourceOrderedCapture
  , testCase "an outer declaration with the same name is not a recursive tail"
      testShadowedRecursiveTail
  , testCase "the evaluator captures a later block-wide let by its root"
      testEvaluatedBlockWideLet
  , testCase "mutual recursion retains one peer and rewrites the back edge"
      testEvaluatedMutualRecursion
  , testCase "an equal function implementation cannot impersonate the selected declaration"
      testEqualFunctionImplementations
  , testCase "contextual surface and private names share one local owner"
      testContextualNamePairs
  , testCase "contextual selectors remain structural"
      testContextualSelector
  , testCase "bare bodies use the callable's retained closure source"
      testBareBodyRetainsClosedSource
  , testCase "function source captures the proved declaration through layers"
      testFunctionCaptureUsesNameEvidence
  , testCase "function construction leaves a body's capture schema deferred"
      testFunctionCaptureSchemaIsDeferred
  , testCase "capture-free bodies round trip through canonical AST"
      testCaptureFreeBodyCanonical
  ]

testBareBodyRetainsClosedSource :: Assertion
testBareBodyRetainsClosedSource = do
  let helper = declaration "_helper" (ref "_private")
      private = declaration "_private" (EllipsisNatural 11)
      scope = extendDependentDeclarations
        (map sourceDependentDeclarationBinding [private, helper]) rootScope
      body = FunctionBody [] (ref "_helper")
      signature = FunctionTypeExpression AnyType AnyType
      attached = FunctionApplication signature body
      refined = MapSpecification attached signature
      evaluate expression = either (fail . show) pure
        (evaluateExpressionInScope scope expression)
  value <- evaluate body
  case (interpretedSemanticResult value, interpretedFunction value >>= functionSource) of
    (CanonicalFunctionBody bodySource, Just callableSource) -> do
      assertEqual "body semantics and the callable share one source"
        callableSource bodySource
      closed <- maybe (fail "the body source is not closed") pure
        (functionSourceClosedExpression bodySource)
      assertEqual "the private transitive dependency survives"
        [dependentDeclarationHead helper, dependentDeclarationHead private]
        (map dependentDeclarationHead (closedExpressionCapturedDeclarations closed))
    _ -> assertFailure "the bare function body did not retain its callable source"
  mapM_ (\expression -> do
    callable <- evaluate expression
    assertBool "an unrepresentable capture does not produce an open presentation"
      (case canonicalValueText callable of
        Left TemporaryCanonicalPresentationUnavailable {} -> True
        _ -> False)
    result <- evaluate (FunctionApplication expression (AtlasMap []))
    assertEqual "ordinary application still uses the live lexical capture"
      (Just 11) (interpretedInteger result))
    [body, attached, refined]

testCaptureFreeBodyCanonical :: Assertion
testCaptureFreeBodyCanonical = do
  let body = FunctionBody [] (EllipsisNatural 12)
      evaluate expression = either (fail . show) pure
        (evaluateExpressionInScope rootScope expression)
  value <- evaluate body
  presented <- maybe (fail "a capture-free body has no presentation") pure
    (interpretedFunction value >>= functionSource >>= functionSourcePresentation)
  decoded <- either (fail . show) (pure . locatedValue)
    (parseDatraAstLocatedWithSourceName "bare-body.ast" (renderExpression presented))
  result <- evaluate (FunctionApplication decoded (AtlasMap []))
  assertEqual "the re-executed canonical body returns the original result"
    (Just 12) (interpretedInteger result)

testFunctionCaptureUsesNameEvidence :: Assertion
testFunctionCaptureUsesNameEvidence = do
  range13 <- either (fail . show) pure (valuedNaturalRangeValue 1 3)
  let name = "item 9"
      visible = declaration name (EllipsisNatural 9)
      excludes = captureTemplate (ref "range_1_3")
      scope = addDeclaration excludes
        (addDeclaration visible
          (extendDependentDeclarations [evaluatedDependentDeclaration "range_1_3" range13] rootScope))
      body = FunctionBody [] (ref name)
      evaluate = evaluateExpressionInScope scope
  value <- either (fail . show) pure (evaluate body)
  closed <- maybe (fail "the body source did not retain the selected declaration") pure
    (interpretedFunction value >>= functionSource >>= functionSourceClosedExpression)
  assertEqual "the retained source owns the concrete name"
    [dependentDeclarationHead visible]
    (map dependentDeclarationHead (closedExpressionCapturedDeclarations closed))
  result <- either (fail . show) pure
    (evaluate (FunctionApplication body (AtlasMap [])))
  assertEqual "ordinary invocation selects the same declaration" (Just 9) (interpretedInteger result)

testFunctionCaptureSchemaIsDeferred :: Assertion
testFunctionCaptureSchemaIsDeferred = do
  let missing = "missing_capture_schema"
      scope = addDeclaration (captureTemplate (ref missing)) rootScope
      evaluate = evaluateExpressionInScope scope
      reference = ref "item 9"
      body = FunctionBody [] (Conditional (BooleanLiteral False) reference (EllipsisNatural 12))
  value <- either (fail . show) pure (evaluate body)
  assertBool "the live body remains callable" (maybe False (const True) (interpretedFunction value))
  result <- either (fail . show) pure
    (evaluate (FunctionApplication body (AtlasMap [])))
  assertEqual "an unused reference leaves its schema deferred" (Just 12) (interpretedInteger result)
  case canonicalValueText value of
    Left TemporaryCanonicalPresentationUnavailable {} -> pure ()
    _ -> assertFailure "presentation succeeded without the capture evidence"
  case evaluate (FunctionApplication (FunctionBody [] reference) (AtlasMap [])) of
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
  closed <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertEqual "unused ambient declaration is absent" []
    (closedExpressionCapturedDeclarations closed)
  assertEqual "capture-free body is unchanged" (functionExpression body)
    (closedExpressionBody closed)

testContextualSelector :: Assertion
testContextualSelector = do
  let selector = declaration "selector" (EllipsisNatural 1)
      scope = addDeclaration selector rootScope
      body = MapAccess (contextualAccess ContextualThis) (ref "selector")
  closed <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertBool "the contextual access is not evaluated or reconstructed"
    (containsExpression body (closedExpressionBody closed))
  assertEqual "the selector dependency is still collected"
    [selector] (closedExpressionCapturedDeclarations closed)

testCaptureOrder :: Assertion
testCaptureOrder = do
  let first = declaration "first" (EllipsisNatural 1)
      second = declaration "second" (EllipsisNatural 2)
      scope = addDeclaration second (addDeclaration first rootScope)
  closed <- evaluatedFunctionSourceIn scope
    (functionExpression (AtlasMap [ref "second", ref "first", ref "second"]))
  assertEqual "capture order follows the first written reference"
    [second, first] (closedExpressionCapturedDeclarations closed)

testQualifiedRoot :: Assertion
testQualifiedRoot = do
  let root = declaration "Std" (ref "family")
      scope = addDeclaration root rootScope
      body = qualified "Std" "Int"
  closed <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertBool "written qualified reference"
    (containsExpression body (closedExpressionBody closed))
  assertEqual "complete root declaration" [root]
    (closedExpressionCapturedDeclarations closed)

testSharedRoot :: Assertion
testSharedRoot = do
  let root = declaration "Std" (ref "family")
      scope = addDeclaration root rootScope
      body = AtlasMap [qualified "Std" "Int", qualified "Std" "Bool"]
  closed <- evaluatedFunctionSourceIn scope (functionExpression body)
  assertEqual "one captured declaration" [root]
    (closedExpressionCapturedDeclarations closed)
  assertBool "both paths remain written"
    (containsExpression body (closedExpressionBody closed))

testDistinctScopes :: Assertion
testDistinctScopes = do
  let same = declaration "same" (EllipsisNatural 1)
      left = declaration "left" (ref "same")
  outer <- either (assertFailure . show) pure
    (evaluateDeclarationScope (childEvaluationIdentity 0 rootEvaluationIdentity) rootScope [] [same, left])
  inner <- either (assertFailure . show) pure
    (evaluateDeclarationScope (childEvaluationIdentity 1 rootEvaluationIdentity) outer [] [same])
  closed <- evaluatedFunctionSourceIn inner
    (functionExpression (AtlasMap [ref "left", ref "same"]))
  assertEqual "scope identity prevents accidental deduplication"
    [left, same, same] (closedExpressionCapturedDeclarations closed)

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
  closed <- evaluatedFunctionSourceIn scope (functionExpression (ref "outer"))
  assertEqual "root followed by its private dependency"
    [outer, inner] (closedExpressionCapturedDeclarations closed)

testRecursiveSelf :: Assertion
testRecursiveSelf = do
  let definition = functionExpression (FunctionApplication (ref "self") (EllipsisNatural 1))
      selfDecl = (declaration "self" definition)
        { dependentDeclarationModifierApplications = [DeclarationLet] }
      block = makeExpressionBlock [] [selfDecl] (ref "self")
  closed <- evaluatedFunctionSource block
  assertEqual "recursive body has no capture"
    [] (closedExpressionCapturedDeclarations closed)
  assertEqual "only the recursive edge is rewritten"
    (Fun (functionExpression (FunctionApplication (contextualAccess ContextualThis)
      (EllipsisNatural 1))))
    (closedExpressionBody closed)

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
      (EvaluatedExpressionBlock block [] []) of
    Left failure -> assertFailure (show failure)
    Right result -> assertEqual "the tail comes from the outer lexical slot"
      (Just 20) (interpretedInteger result)

testEvaluatedBlockWideLet :: Assertion
testEvaluatedBlockWideLet = do
  let function = functionExpression (qualified "Std" "Int")
      std = (declaration "Std" (ref "family"))
        { dependentDeclarationModifierApplications = [DeclarationLet] }
      block = makeExpressionBlock []
        [ declaration "f" function
        , std
        ]
        (ref "f")
  closed <- evaluatedFunctionSource block
  assertBool "captured root declaration is present"
    (any ((== literalIdentifierExpression (SimpleIdentifierString "Std"))
      . dependentDeclarationHead)
      (closedExpressionCapturedDeclarations closed))
  assertBool "qualified use remains written in the function body"
    (containsExpression (qualified "Std" "Int")
      (closedExpressionBody closed))

testEvaluatedMutualRecursion :: Assertion
testEvaluatedMutualRecursion = do
  let evenFunction = functionExpression (ref "odd")
      oddFunction = functionExpression (ref "even")
      recursive name implementation =
        (declaration name implementation)
          { dependentDeclarationModifierApplications = [DeclarationLet] }
      block = makeExpressionBlock []
        [ recursive "even" evenFunction
        , recursive "odd" oddFunction
        ]
        (ref "even")
  closed <- evaluatedFunctionSource block
  case closedExpressionCapturedDeclarations closed of
    [peer] -> do
      assertEqual "the peer declaration is retained"
        (literalIdentifierExpression (SimpleIdentifierString "odd"))
        (dependentDeclarationHead peer)
      assertBool "the peer's recursive back edge uses contextual this"
        (containsExpression (contextualAccess ContextualThis)
          (dependentDeclarationImplementation peer))
      assertBool "the call to the peer keeps its lexical name"
        (containsExpression (ref "odd") (closedExpressionBody closed))
    _ -> assertFailure "expected a single captured peer"

testEqualFunctionImplementations :: Assertion
testEqualFunctionImplementations = do
  let implementation = functionExpression (ref "first")
      first = (declaration "first" implementation)
        { dependentDeclarationModifierApplications = [DeclarationLet] }
      block = makeExpressionBlock [] [first, declaration "selected" implementation]
        (ref "selected")
  closed <- evaluatedFunctionSource block
  assertEqual "the selected function captures the actual referenced slot"
    [literalIdentifierExpression (SimpleIdentifierString "first")]
    (map dependentDeclarationHead (closedExpressionCapturedDeclarations closed))
  assertBool "the reference stays lexical in the selected function"
    (containsExpression (ref "first") (closedExpressionBody closed))

testContextualNamePairs :: Assertion
testContextualNamePairs = do
  outerThis <- either (assertFailure . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity rootScope [] [declaration "marker" (EllipsisNatural 1)])
  let scope = extendConstantContextualScope ContextualIt (naturalValue 2) outerThis
      source = functionExpression (AtlasMap
        [ ref "this", contextualAccess ContextualThis
        , ref "it", contextualAccess ContextualIt
        ])
  closed <- evaluatedFunctionSourceIn scope source
  assertEqual "local contextual names never capture an outer surface alias" []
    (closedExpressionCapturedDeclarations closed)
  assertEqual "both surface aliases and private accessors stay local" (Fun source)
    (closedExpressionBody closed)

evaluatedFunctionSource
  :: ExpressionBlock
  -> IO ClosedExpression
evaluatedFunctionSource block = do
  value <- either (assertFailure . show) pure
    (executeExpressionBlock rootScope [] (EvaluatedExpressionBlock block [] []))
  requireClosedFunctionSource value

evaluatedFunctionSourceIn
  :: Scope
  -> Expression
  -> IO ClosedExpression
evaluatedFunctionSourceIn scope expression = do
  value <- either (assertFailure . show) pure
    (evaluateExpressionInScope scope expression)
  requireClosedFunctionSource value

requireClosedFunctionSource :: InterpretedValue -> IO ClosedExpression
requireClosedFunctionSource value = do
  function <- maybe (assertFailure "yielded value is not a function") pure
    (interpretedFunction value)
  source <- maybe (assertFailure "function has no retained source") pure
    (functionSource function)
  maybe (assertFailure "function source is not a closed expression") pure
    (functionSourceClosedExpression source)

evaluatedBlockSourceIn
  :: Scope
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> IO ExpressionBlock
evaluatedBlockSourceIn scope declarations yielded = do
  host <- either (assertFailure . show) pure datraDeclaration
  let withHost = extendDependentDeclarations [host] scope
      beginHead = IdentifierExpressionBody (StringTemplate
        ( StringTemplateInterpolation (AsciiStringLiteral "begin ") :|
          [ StringTemplateInterpolation (DependentArgument
              (literalIdentifierExpression (SimpleIdentifierString "_b"))
              (Just (OptionalType (ref "Block"))))
          , StringTemplateInterpolation (AsciiStringLiteral " yield ")
          , StringTemplateInterpolation (DependentArgument
              (literalIdentifierExpression (SimpleIdentifierString "_e"))
              (Just (ref "Expr")))
          ]))
      beginCall = DeclarationBranchApplication
        (DeclarationBranchReference beginHead 0 (Just (CallerProvider (ref "Datra"))))
        [MapSequence (map DeclarationExpression declarations), yielded]
  value <- either (assertFailure . show) pure
    (evaluateExpressionInScope withHost beginCall)
  block <- maybe (assertFailure "expression did not evaluate to a block") pure
    (interpretedExpressionBlock value)
  pure (evaluatedExpressionBlockSource block)

functionExpression :: Expression -> Expression
functionExpression body = FunctionApplication
  (FunctionTypeExpression AnyType AnyType)
  (FunctionBody [] body)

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
