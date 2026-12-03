module Datra.Interpreter.ClosureCollectorTests (closureCollectorTests) where

import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualThis)
  , contextualAccess
  , contextualAccessAt
  )
import DatraTypes
  ( ClosedExpression
  , EvaluatedFunction (..)
  , ExpressionBlock
  , ReductionContext (UnrestrictedReduction)
  , closedExpressionBody
  , closedExpressionCapturedDeclarations
  , expressionBlockBodyDeclarations
  , expressionBlockCapturedDeclarations
  , expressionBlockYieldedExpression
  , functionSourceClosedExpression
  , interpretedFunction
  , makeExpressionBlock
  )
import DatraTypes.Evaluation (BlockExecutionResult (blockExecutionValue))
import DatraTypes.Scope (Scope (scopeActivation))
import Evaluation.Closure
import Evaluation.Expression (executeExpressionBlock)
import Evaluation.Scope (rootScope)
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
  , testCase "captured implementations close transitively"
      testTransitiveCapture
  , testCase "the actual recursive self edge becomes contextual this"
      testRecursiveSelf
  , testCase "block locals remain local instead of becoming captures"
      testBlockLocal
  , testCase "the evaluator captures a later block-wide let by its root"
      testEvaluatedBlockWideLet
  , testCase "mutual recursion retains one peer and rewrites the back edge"
      testEvaluatedMutualRecursion
  , testCase "outer contextual depth is captured structurally"
      testContextualDepth
  , testCase "contextual selectors remain structural"
      testContextualSelector
  ]

testCaptureFree :: Assertion
testCaptureFree = do
  let scope = rootScope ("capture-free" :: String)
      unused = declaration "unused" (EllipsisNatural 9)
      dependency = dependencyIn scope "unused" unused emptyResolver
      body = AtlasMap [EllipsisNatural 1, EllipsisNatural 2]
      closed = closeExpression
        (resolverFor [(ambient ["unused"], dependency)])
        Nothing False body
  assertEqual "unused ambient declaration is absent" []
    (closedExpressionCapturedDeclarations closed)
  assertEqual "capture-free body is unchanged" body
    (closedExpressionBody closed)

testContextualSelector :: Assertion
testContextualSelector = do
  let scope = rootScope ("contextual-selector" :: String)
      selector = declaration "selector" (EllipsisNatural 1)
      dependency = dependencyIn scope "selector" selector emptyResolver
      body = MapAccess (contextualAccess ContextualThis) (ref "selector")
      closed = closeExpression
        (resolverFor [(ambient ["selector"], dependency)])
        Nothing False body
  assertEqual "the contextual access is not evaluated or reconstructed"
    body (closedExpressionBody closed)
  assertEqual "the selector dependency is still collected"
    [selector] (closedExpressionCapturedDeclarations closed)

testCaptureOrder :: Assertion
testCaptureOrder = do
  let scope = rootScope ("capture-order" :: String)
      first = declaration "first" (EllipsisNatural 1)
      second = declaration "second" (EllipsisNatural 2)
      firstDependency = dependencyIn scope "first" first emptyResolver
      secondDependency = dependencyIn scope "second" second emptyResolver
      resolver = resolverFor
        [ (ambient ["first"], firstDependency)
        , (ambient ["second"], secondDependency)
        ]
      closed = closeExpression resolver Nothing False
        (AtlasMap [ref "second", ref "first", ref "second"])
  assertEqual "capture order follows the first written reference"
    [second, first] (closedExpressionCapturedDeclarations closed)

testQualifiedRoot :: Assertion
testQualifiedRoot = do
  let scope = rootScope ("qualified-root" :: String)
      root = declaration "Std" (ref "family")
      dependency = dependencyIn scope "Std" root emptyResolver
      body = qualified "Std" "Int"
      closed = closeExpression
        (resolverFor [(ambient ["Std", "Int"], dependency)])
        Nothing False body
  assertEqual "written qualified reference" body (closedExpressionBody closed)
  assertEqual "complete root declaration" [root]
    (closedExpressionCapturedDeclarations closed)

testSharedRoot :: Assertion
testSharedRoot = do
  let scope = rootScope ("shared-root" :: String)
      root = declaration "Std" (ref "family")
      dependency = dependencyIn scope "Std" root emptyResolver
      resolver = resolverFor
        [ (ambient ["Std", "Int"], dependency)
        , (ambient ["Std", "Bool"], dependency)
        ]
      body = AtlasMap [qualified "Std" "Int", qualified "Std" "Bool"]
      closed = closeExpression resolver Nothing False body
  assertEqual "one captured declaration" [root]
    (closedExpressionCapturedDeclarations closed)
  assertEqual "both paths remain written" body (closedExpressionBody closed)

testDistinctScopes :: Assertion
testDistinctScopes = do
  let leftScope = rootScope ("left-scope" :: String)
      rightScope = rootScope ("right-scope" :: String)
      same = declaration "same" (EllipsisNatural 1)
      left = dependencyIn leftScope "same" same emptyResolver
      right = dependencyIn rightScope "same" same emptyResolver
      closed = closeExpression
        (resolverFor
          [ (ambient ["left"], left)
          , (ambient ["right"], right)
          ])
        Nothing False (AtlasMap [ref "left", ref "right"])
  assertEqual "scope identity prevents accidental deduplication"
    [same, same] (closedExpressionCapturedDeclarations closed)

testTransitiveCapture :: Assertion
testTransitiveCapture = do
  let scope = rootScope ("transitive" :: String)
      inner = declaration "inner" (EllipsisNatural 2)
      innerDependency = dependencyIn scope "inner" inner emptyResolver
      innerResolver = resolverFor [(ambient ["inner"], innerDependency)]
      outer = declaration "outer" (ref "inner")
      outerDependency = dependencyIn scope "outer" outer innerResolver
      closed = closeExpression
        (resolverFor [(ambient ["outer"], outerDependency)])
        Nothing False (ref "outer")
  assertEqual "root followed by its private dependency"
    [outer, inner] (closedExpressionCapturedDeclarations closed)

testRecursiveSelf :: Assertion
testRecursiveSelf = do
  let scope = rootScope ("recursive" :: String)
      definition = FunctionApplication (ref "self") (EllipsisNatural 1)
      self = scopedDependencyIdentity
        (scopeActivation scope) "self" definition
      dependency = Dependency
        { dependencyKey = self
        , dependencyDeclaration = declaration "self" definition
        , dependencyResolver = emptyResolver
        }
      closed = closeExpression
        (resolverFor [(ambient ["self"], dependency)])
        (Just self) False definition
  assertEqual "recursive body has no capture"
    [] (closedExpressionCapturedDeclarations closed)
  assertEqual "only the recursive edge is rewritten"
    (Fun (FunctionApplication (contextualAccess ContextualThis)
      (EllipsisNatural 1)))
    (closedExpressionBody closed)

testBlockLocal :: Assertion
testBlockLocal = do
  let local = declaration "local" (EllipsisNatural 1)
      block = closeExpressionBlock emptyResolver [local] (ref "local")
  assertEqual "no local capture" []
    (expressionBlockCapturedDeclarations block)
  assertEqual "body declaration is unchanged" [local]
    (expressionBlockBodyDeclarations block)
  assertEqual "yield remains local" (ref "local")
    (expressionBlockYieldedExpression block)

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
  assertBool "the peer declaration is retained"
    (any ((== literalIdentifierExpression (SimpleIdentifierString "odd"))
      . dependentDeclarationHead)
      (closedExpressionCapturedDeclarations closed))
  assertBool "the recursive back edge uses contextual this"
    (containsExpression (contextualAccess ContextualThis)
      (closedExpressionBody closed))

testContextualDepth :: Assertion
testContextualDepth = do
  let scope = rootScope ("contextual-depth" :: String)
      outer = declaration "outer" (EllipsisNatural 7)
      dependency = dependencyIn scope "outer" outer emptyResolver
      resolver = emptyResolver
        { resolveContextualDepth = \_ depth ->
            if depth == 1 then Just dependency else Nothing
        }
      source = contextualAccessAt ContextualThis 1
      closed = closeExpression resolver Nothing False source
  assertEqual "outer contextual declaration is captured" [outer]
    (closedExpressionCapturedDeclarations closed)

evaluatedFunctionSource
  :: ExpressionBlock
  -> IO ClosedExpression
evaluatedFunctionSource block = do
  let scope = rootScope block
  value <- either (assertFailure . show) (pure . blockExecutionValue)
    (executeExpressionBlock UnrestrictedReduction scope [] block)
  function <- maybe (assertFailure "yielded value is not a function") pure
    (interpretedFunction value)
  source <- maybe (assertFailure "function has no retained source") pure
    (functionSource function)
  maybe (assertFailure "function source is not a closed expression") pure
    (functionSourceClosedExpression source)

functionExpression :: Expression -> Expression
functionExpression body = FunctionApplication
  (FunctionTypeExpression [] AnyType AnyType)
  (FunctionBody [] body)

containsExpression :: Expression -> Expression -> Bool
containsExpression wanted = elem wanted . expressionUniverse

expressionUniverse :: Expression -> [Expression]
expressionUniverse expressionValue = expressionValue
  : concatMap expressionUniverse (expressionChildren expressionValue)

dependencyIn
  :: Scope
  -> String
  -> DependentDeclaration Expression Expression
  -> Resolver
  -> Dependency
dependencyIn scope name selected nested = Dependency
  { dependencyKey = scopedDependencyIdentity
      (scopeActivation scope) name
      (dependentDeclarationImplementation selected)
  , dependencyDeclaration = selected
  , dependencyResolver = nested
  }

resolverFor :: [(DependencyPath, Dependency)] -> Resolver
resolverFor dependencies = emptyResolver
  { resolveDependency = (`lookup` dependencies) }

emptyResolver :: Resolver
emptyResolver = Resolver
  { resolveDependency = const Nothing
  , resolveContextualDepth = \_ _ -> Nothing
  , resolveDefinitionReference = const False
  }

ambient :: [String] -> DependencyPath
ambient = DependencyPath AmbientRoot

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
