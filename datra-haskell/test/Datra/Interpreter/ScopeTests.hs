module Datra.Interpreter.ScopeTests (scopeTests) where

import Datra.TestSupport
import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import Data.List.NonEmpty (NonEmpty (..))
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, omega)
import DatraTypes
  ( ScopeActivation
  , DynamicScopeLabel (..)
  , Decision (..)
  , DeclarationNameEvidence (..)
  , DeclarationSourceWitness (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedFunction (functionDomain, functionCodomain)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , ModuleEvaluationFailure (ModuleRequiresIdentifierBinderFederation)
  , NameOverlap (..)
  , ScopeProtection (..)
  , ScopeProtectionPolicy (..)
  , InterpretedValue
  , InterpretingError
      ( AmbiguousStrictImport
      , AmbiguousStringTemplate
      , InconsistentShadowing
      , FunctionEvaluationFailed
      , ModuleEvaluationFailed
      , OperationHasNoEffect
      , OverlappingNames
      , SingletonTypeAnnotation
      , UnknownIdentifier
      )
  , anyTypeValue
  , coalizeDependentDeclarationFamily
  , decideClosedPublicResultContract
  , decideValueSubfederation
  , declarationGroupFamily
  , emptyNamedNamespace
  , identifierUnderlyingValue
  , integerTypeValue
  , interpretedFunction
  , interpretedMap
  , interpretedMapFinalOrderType
  , interpretedMapValueAtChecked
  , interpretedSemanticResult
  , interpretedScopeProtection
  , interpretedInteger
  , isEmptyMap
  , makeClosedExpressionBlock
  , makeExpressionBlock
  , makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , makeFlatAtlasMap
  , makeLazyMapValue
  , makeWithExpression
  , interpretedExpressionBlock
  , valuesProveEqual
  , naturalRangeValue
  , naturalTypeValue
  , naturalValue
  , neverValue
  , nothingValue
  , rootEvaluationIdentity
  , moduleEvaluationIdentity
  , IdentityFork ((:&))
  , forkIdentities
  , slotEvaluationIdentity
  , withoutScopeProtection
  , valuedNaturalRangeUpwardsValue
  , valuedNaturalRangeValue
  )
import DatraTypes.Lookup (lookupValueFieldName)
import DatraTypes.Strings qualified as Strings
import DatraTypes.Module
  ( ModuleImportMode (..)
  , PreparedModule (..)
  , singletonPreparedModules
  )
import DatraTypes.Module.Source (ModuleSource (..))
import DatraLanguage.AST
  ( DeclarationBranchProvider (EnclosingProvider)
  , DeclarationBranchReference (..)
  , DeclarationModifier (..)
  , DependentDeclaration (..)
  , Expression (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , constructDependentArgument
  , literalIdentifierExpression
  , simpleIdentifierStringText
  )
import DatraLanguage.AST.Syntax (asciiString, natural)
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt, ContextualThis)
  , contextualAccessAt
  , contextualSurfaceDeclaration
  )
import DatraLanguage.Diagnostics (locatedValue, withoutSourceSpan)
import DatraLanguage.Diagnostics.Application (ModuleInputFailure (ModuleReadFailed))
import DatraLanguage.Diagnostics.Localization (Locale (English, Romanian), renderDatraError)
import DatraLanguage.Pretty (renderExpression)
import DatraLanguage.SlotIndex (SlotIndex, nextSlot, slotFromNatural, zeroSlot)
import DatraTypes.Evaluation (makeEvalCapabilities, runEvalM, throwEval)
import Evaluation.Declaration.Projection (captureDeclarationProjections)
import Evaluation.Expression
  ( evaluateDeclarationScope
  , evaluateExpressionInScope
  , evaluateWithExpression
  , executeExpressionBlock
  , executeExpressionInScope
  , dependentDeclarationFamilyValueForBindings
  )
import Evaluation.Syntax (syntaxEvaluator)
import Evaluation.Module (installPreparedModules, prepareModule)
import Interpreting.Source (rewriteDatraSourceInScope)
import ModuleInputs (loadRequestedModules)
import Parsing (parseDatraRawLocatedWithSourceName)
import Runtime (evaluateLocatedInScope)
import SyntaxRewriting (rewriteStandaloneSyntax)
import Evaluation.Scope.Lookup (selectDeclarationMemberInGroup)
import Evaluation.Scope
  ( extendDependentDeclarations
  , scopeLocalDeclarationMembers
  , scopedDeclarationGroupForValue
  , sourceDependentDeclarationBinding
  )
import DatraTypes.Scope
  ( OpenedDeclarationProvider (..)
  , Scope
  , declarationGroupEntries
  , declarationGroupMembers
  , DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..)
  , scopedDeclarationBinding
  , scopedDeclarationOccurrence
  )
import DatraTypes.Scope.Internal (DeclarationGroup (UncheckedDeclarations))
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import Evaluation.Scope.GenericProtection
import Evaluation.Scope.Protection
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit
  ( assertBool
  , assertEqual
  , assertFailure
  , testCase
  )

scopeTests :: StandardLibraryScope -> TestTree
scopeTests stdScope =
  testGroup "lexical scope"
    [ scopeProtectionTests
    , singletonTypeAnnotationTests
    , multiScopeExpressionBlockTests stdScope
    , partBStandaloneTests
    , withExpressionTests
    , modulePreparationTests
    , declarationAdmissionTests
    , testGroup "contextual depth"
        [ programCase "this selects explicit declaration scopes"
            ( "yield do middle := 20; "
                <> "yield do inner := 30; "
                <> "yield ((_this 0).inner; "
                <> "(_this 1).middle)"
            )
            "(30; 20)"
        , testCase "this has the exact available valued-natural domain" $ do
            expectedDomain <- either (fail . show) pure (valuedNaturalRangeValue 0 0)
            value <- either (fail . show) pure
              (executeScopeLayers [[binding [] "marker" (natural 1)]]
                (identifier "_this"))
            case interpretedFunction value of
              Nothing -> assertFailure "expected _this to evaluate to a function"
              Just fn -> do
                assertBool "exact valued-natural domain"
                  (valuesProveEqual (functionDomain fn) expectedDomain)
                assertBool "codomain is Any"
                  (valuesProveEqual (functionCodomain fn) anyTypeValue)
        , programCase "it skips scopes which introduce no it binding"
            ( "outer := (Nat -> Nat do\n"
                <> " inner := (Nat -> Nat do "
                <> "yield do marker := 0; yield _it 1)\n"
                <> " yield inner 9)\n"
                <> "yield outer 7"
            )
            "7"
        , testCase "it has the exact available valued-natural domain" $ do
            expectedDomain <- either (fail . show) pure (valuedNaturalRangeValue 0 1)
            natType <- either (fail . show) pure naturalTypeValue
            let inner = FunctionApplication
                  (FunctionTypeExpression (identifier "Nat") testAnyExpr)
                  (hostDoExpression [] (identifier "_it"))
                outer = FunctionApplication
                  (FunctionTypeExpression (identifier "Nat") testAnyExpr)
                  (hostDoExpression [binding [] "inner" inner]
                    (FunctionApplication (identifier "inner") (natural 9)))
                scopeWithNat = extendDependentDeclarations
                  [evaluatedDependentDeclaration "Nat" natType] hostScope
            value <- either (fail . show) pure
              (executeScopeLayersIn scopeWithNat [[binding [] "outer" outer]]
                (FunctionApplication (identifier "outer") (natural 7)))
            case interpretedFunction value of
              Nothing -> assertFailure "expected _it to evaluate to a function"
              Just fn -> do
                assertBool "exact valued-natural domain"
                  (valuesProveEqual (functionDomain fn) expectedDomain)
                assertBool "codomain is Any"
                  (valuesProveEqual (functionCodomain fn) anyTypeValue)
        , programCase "closure-local _inner_this cannot collide with source"
            ( "yield do _inner_this := 23; value := 4; "
                <> "yield this.value"
            )
            "4"
        , programCase "closure-local _inner_it cannot collide with source"
            ( "f := (Nat -> Nat do _inner_it := 23; yield it)\n"
                <> "yield f 7"
            )
            "7"
        , programFailureCase "it rejects the first unavailable outer depth"
            ( "outer := (Nat -> Nat do\n"
                <> " inner := (Nat -> Nat do yield _it 2)\n"
                <> " yield inner 9)\n"
                <> "yield outer 7"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        ]
    , testGroup "ordinary block declarations"
        [ testCase "constructing this does not enumerate its family" $ do
            let firstBinding = evaluatedDependentDeclaration "first" anyTypeValue
                bindings = firstBinding : error "contextual family tail was forced"
            case dependentDeclarationFamilyValueForBindings rootEvaluationIdentity bindings of
              Left failure -> assertFailure
                ("family construction failed: " <> show failure)
              Right _ -> pure ()
        , programCase "quoted identifier can name a block entry"
            "value := do\n $\"~~~\" := 2\nyield this.$\"~~~\"\nyield value"
            "2"
        , programCase "computed this projection demands only its selected declaration"
            ( "yield do x := 2; y := 3; "
                <> "z := this[y-x][1]; yield z"
            )
            "3"
        , programCase "computed this name projection"
            ( "yield do x := 2; y := 3; "
                <> "z := this[y-x][0]; yield z"
            )
            "$y"
        , expressionCase "explicit do sees earlier declarations"
            "do a := 1; b := a + 1 yield b"
            "2 <~ do a := 1; b := a + 1; yield b"
        , programFailureCase "an annotated assignment is not a declaration"
            "x : Int := 2\nyield x"
            (SourceEvaluationFailure OperationHasNoEffect)
        , programFailureCase "an unassigned identifier is not a declaration"
            "x : Int\nyield x"
            (SourceEvaluationFailure OperationHasNoEffect)
        , programCase "local aliases reveal an enclosing canonical name on exit"
            "x := Str\ny := x\nyield y"
            "Str"
        , programCase "local aliases reveal canonical application names on exit"
            "type := List\nelement := Char\nyield type element"
            "List Char"
        , expressionCase "shadowing removes only the inner canonical name"
            "do Str := Str yield Str"
            "(Str) <~ do Str := Str; yield Str"
        , expressionCase "explicit do aliases this"
            "do value := 4; my_this := this; yield my_this.value"
            "4 <~ do value := 4; my_this := this; yield my_this.value"
        , programCase "an explicit do inside a resource introduces this"
            "do yield this"
            "()"
        , programCase "an explicit do inside a resource returns its result"
            "do yield 5"
            "5"
        , expressionCase "a parenthesized do retains block provenance"
            "do yield 5"
            "5 <~ do yield 5"
        , expressionFailureCase "explicit resources do not introduce this"
            "this"
            (SourceEvaluationFailure (UnknownIdentifier "this"))
        , expressionFailureCase "explicit resources do not introduce it"
            "it"
            (SourceEvaluationFailure (UnknownIdentifier "it"))
        , programCase "a resource without contextual this may define _this"
            "_this := 23\nyield _this"
            "23"
        , programCase "ordinary identifier named this remains addressable"
            "this := 23\nyield this"
            "23"
        , programFailureCase "def declarations require override consistency"
            "def locked := 1\nyield do locked := 2; yield locked"
            (SourceEvaluationFailure (InconsistentShadowing "locked"))
        , programCase "an equal value is a consistent fixed point"
            "def locked := 1\nyield do locked := 1; yield locked"
            "1"
        , programCase
            "let uses the ordinary consistency rule"
            "def locked := 1\nyield do let locked := 1; yield locked"
            "1"
        , programCase
            "a new def let does not shadow itself"
            "yield do let def locked := 1; yield locked"
            "1"
        , programCase "a reducing expression may establish a fixed point"
            ( "identity := ({x?:Int} -> Int do yield x)\n"
                <> "def locked := 1\n"
                <> "yield do locked := identity locked; yield locked"
            )
            "1"
        , programFailureCase "divergence cannot establish a fixed point"
            ( "let loop := ({x?:Int} -> Int do yield loop x)\n"
                <> "def locked := 1\n"
                <> "yield do locked := loop locked; yield locked"
            )
            (SourceEvaluationFailure (InconsistentShadowing "locked"))
        , programCase "apostrophe names no longer imply override protection"
            "'locked := 1\nyield do 'locked := 2; yield 'locked"
            "2"
        , expressionFailureCase "explicit do cannot see later declarations"
            "do a := b; b := 1 yield a"
            (SourceEvaluationFailure (UnknownIdentifier "b"))
        , expressionFailureCase "a declaration cannot see itself"
            "do a := a yield a"
            (SourceEvaluationFailure (UnknownIdentifier "a"))
        , programCase "identifier directly binds an inferred do block"
            "my_val := do\n a := 2\n b := 3\nyield a + b\nyield my_val"
            "5"
        , programCase "optional identifier binds an inferred do block"
            "my_val? := (do\n a := 2\n b := 3\nyield a + b)\nyield my_val"
            "5"
        ]
    , testGroup "module scope operator"
        [ programCase "short access evaluates its identifier in the opened scope"
            "source := (a:5;b:8)\nyield source.a"
            "5"
        , programCase "an arbitrary RHS can combine opened bindings"
            "source := (a:5;b:8)\nyield source.(a+b)"
            "13"
        , programCase "an arbitrary RHS returns an ordinary map"
            ( "source := (a:5;b:8)\n"
                <> "yield source.(left : a; right : b)"
            )
            "(left : 5; right : 8)"
        , programCase "an explicit lookup can select a deeper page"
            ( "source := (def:(5;8))\n"
                <> "yield source.(do selected := def; yield selected)[1]"
            )
            "8"
        , programCase "an empty source opens an empty child scope"
            "yield ().()"
            "()"
        , programFailureCase "opened bindings do not leak"
            "source := (a:5)\nopened := source.a\nyield a"
            (SourceEvaluationFailure (UnknownIdentifier "a"))
        , programFailureCase "private source members are not opened"
            "source := (_hidden:5;a:8)\nyield source._hidden"
            (SourceEvaluationFailure (UnknownIdentifier "_hidden"))
        , programFailureCase
            "a non-identical opened member cannot shadow a def"
            "def locked := 1\nsource := (locked:2)\nyield source.locked"
            (SourceEvaluationFailure (InconsistentShadowing "locked"))
        , programCase "an identical member may be opened over a def"
            "def locked := 1\nsource := (locked:1)\nyield source.locked"
            "1"
        ]
    , testGroup "let block declarations"
        [ expressionCase "let is visible before its declaration"
            "do a := x + 1; let x := 10 yield a"
            "11 <~ do a := x + 1; let x := 10; yield a"
        ]
    , testGroup "function bodies"
        [ programCase "explicit do sees earlier declarations"
            "f := (() -> Int do a := 1; b := a + 1; yield b)\nyield f ()"
            "2"
        , programFailureCase "explicit do cannot see later declarations"
            "f := (() -> Int do a := b; b := 1; yield a)\nyield f ()"
            (SourceEvaluationFailure (UnknownIdentifier "b"))
        , programCase "let declarations are visible throughout do"
            "f := (() -> Int do a := x + 1; let x := 10; yield a)\nyield f ()"
            "11"
        , programCase "ordinary identifier named it remains addressable"
            "f := (() -> Int do it := 23; yield this.it)\nyield f ()"
            "23"
        , programCase "explicit private it accepts literal zero"
            "f := (Nat -> Nat do yield _it 0)\nyield f 7"
            "7"
        , programCase
            "apostrophe domain bindings no longer imply override protection"
            ( "f := ({'x:Int} -> Int do 'x := 2; yield 'x)\n"
                <> "yield f ('x:1)"
            )
            "2"
        , programCase
            "apostrophe domain binding permits an equal body rebinding"
            ( "f := ({'x:Int} -> Int do 'x := 'x; yield 'x)\n"
                <> "yield f ('x:1)"
            )
            "1"
        ]
    , testGroup "condition-local declarations"
        [ programCase "named comparison operand is available in a branch"
            "yield if 1 >= (next : 2) then 1 else next"
            "2"
        , programCase "named condition value works outside comparisons"
            "yield if (next : 2) = 2 then next else 0"
            "2"
        , programCase "Maybe branch aliases it"
            "yield (1; 2; 3) !? do my_it := it; yield my_it[1][0]"
            "Just : 1"
        ]
    , testGroup "map members"
        [ programCase "quoted identifier remains valid in a map"
            "yield ($\"~~~\" : 2)[1]"
            "2"
        , programFailureCase "ordinary map member cannot see itself"
            "yield (a : a)"
            (SourceEvaluationFailure (UnknownIdentifier "a"))
        , programFailureCase "ordinary map member cannot see an earlier sibling"
            "yield (a : Nat, b : a)"
            (SourceEvaluationFailure (UnknownIdentifier "a"))
        , programFailureCase "ordinary map member cannot see a later sibling"
            "yield (a : b, b : Nat)"
            (SourceEvaluationFailure (UnknownIdentifier "b"))
        , programFailureCase "argumentative-map member cannot see itself"
            "yield {a : a}"
            (SourceEvaluationFailure (UnknownIdentifier "a"))
        , programFailureCase "argumentative-map member cannot see an earlier sibling"
            "yield {a : Nat; b : a}"
            (SourceEvaluationFailure (UnknownIdentifier "a"))
        , programFailureCase "argumentative-map member cannot see a later sibling"
            "yield {a : b; b : Nat}"
            (SourceEvaluationFailure (UnknownIdentifier "b"))
        , expressionFailureCase "ordinary map members do not escape into a block"
            "do (a : 1, b : 2) yield a"
            (SourceEvaluationFailure OperationHasNoEffect)
        , expressionFailureCase "argumentative-map members do not escape into a block"
            "do {a : 1; b : 2} yield a"
            (SourceEvaluationFailure OperationHasNoEffect)
        , expressionFailureCase "specified map members do not become block declarations"
            "do\n ((a : Nat) ~> (a : Int))\nyield a"
            (SourceEvaluationFailure OperationHasNoEffect)
        ]
    ]
  where
    expressionCase = expressionCaseIn stdScope
    expressionFailureCase = expressionFailureCaseIn stdScope
    programCase = programCaseIn stdScope
    programFailureCase = programFailureCaseIn stdScope

withExpressionTests :: TestTree
withExpressionTests = testGroup "structural with strict imports"
  [ testCase "unused overlap is accepted" $ do
      assertWithValue "0" (withExpression (natural 0))
  , testCase "disjoint members remain available beside overlap" $ do
      assertWithValue "6" (withExpression
        (Addition (ref "only_first") (ref "only_second")))
  , testCase "using overlap reports strict-import ambiguity" $ do
      case evaluate (withExpression (ref "x")) of
        Left failure -> assertEqual "strict overlap"
          (AmbiguousStrictImport "x") failure
        Right value -> assertFailure
          ("expected strict overlap, received " <> renderInterpretedValue value)
  , testCase "a higher local declaration wins over overlap" $ do
      case evaluate (withExpression (ScopedExpression (ref "local") (ref "x"))) of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "with result" (Just 9) (interpretedInteger value)
  , testCase "an explicit block operand is executed by WithExpression" $ do
      case evaluateWithExpression blockScope
          (makeWithExpression [ref "block_source"] (ref "only_first")) of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "with block result"
          (Just 2) (interpretedInteger value)
  , testCase "WithExpression preserves contextual this depth in a closure" $ do
      let block marker = makeExpressionBlock []
            [declaration "marker" marker] (ref "this")
          execute parent marker = either (assertFailure . show) pure
            (evaluateDeclarationScope rootEvaluationIdentity parent
              [declaration "marker" marker])
          inspect depth = ScopedExpression
            (contextualAccessAt ContextualThis (slotFromNatural depth)) (ref "marker")
          callClosed depth = FunctionApplication
            (FunctionApplication
              (FunctionTypeExpression (AtlasMap []) testAnyExpr)
              (hostDoExpression [] (inspect depth)))
            (AtlasMap [])
          inspectValue result = either (assertFailure . show)
            (pure . interpretedInteger) result
      outer <- execute hostScope 11
      inner <- execute outer 22
      let caller = extendDependentDeclarations
            [evaluatedDependentDeclaration "operand" (makeExpressionBlockValue (block 33))]
            inner
          compareDepth expected expression = do
            before <- inspectValue (evaluateExpressionInScope caller expression)
            opened <- inspectValue
              (evaluateWithExpression caller
                (makeWithExpression [ref "operand"] expression))
            assertEqual "the caller's contextual level" (Just expected) before
            assertEqual "the operand's contextual this stays in the operand" before opened
      compareDepth 11 (inspect 1)
      compareDepth 22 (callClosed 1)
      compareDepth 11 (callClosed 2)
  , testCase "WithExpression preserves contextual it depth in a closure" $ do
      let contextual = extendConstantContextualScope ContextualIt (naturalValue 22)
            (extendConstantContextualScope ContextualIt (naturalValue 11) hostScope)
          caller = extendDependentDeclarations
            [evaluatedDependentDeclaration "block_source" blockValue] contextual
          inspect depth = contextualAccessAt ContextualIt (slotFromNatural depth)
          callClosed depth = FunctionApplication
            (FunctionApplication
              (FunctionTypeExpression (AtlasMap []) testAnyExpr)
              (hostDoExpression [] (inspect depth)))
            (AtlasMap [])
          inspectValue result = either (assertFailure . show)
            (pure . renderInterpretedValue) result
          compareDepth expected expression = do
            before <- inspectValue (evaluateExpressionInScope caller expression)
            opened <- inspectValue
              (evaluateWithExpression caller
                (makeWithExpression [ref "block_source"] expression))
            assertEqual "the caller's argument level" expected before
            assertEqual "the imported scope leaves argument depth unchanged" before opened
      compareDepth "11" (inspect 1)
      compareDepth "22" (callClosed 1)
      compareDepth "11" (callClosed 2)
  , testCase "repeated operands retain written multiplicity" $ do
      case evaluate
          (makeWithExpression [ref "first", ref "first"] (ref "only_first")) of
        Left failure -> assertEqual "repeated strict import"
          (AmbiguousStrictImport "only_first") failure
        Right value -> assertFailure
          ("repeated operand was collapsed: " <> renderInterpretedValue value)
  ]
  where
    withExpression body = makeWithExpression
      [ ref "first"
      , ref "second"
      ]
      body
    scope = extendDependentDeclarations
      [ evaluatedDependentDeclaration "first"
          (family [("x", 1), ("only_first", 2)])
      , evaluatedDependentDeclaration "second"
          (family [("x", 3), ("only_second", 4)])
      , evaluatedDependentDeclaration "local" (family [("x", 9)])
      ]
      hostScope
    blockValue = makeEvaluatedExpressionBlockValue
      (makeClosedExpressionBlock
        (makeExpressionBlock []
          [ declaration "x" 1
          , declaration "only_first" 2
          ]
          (ref "this"))
        (scopeLocalDeclarationMembers hostScope)
        [])
    blockScope = extendDependentDeclarations
      [evaluatedDependentDeclaration "block_source" blockValue]
      hostScope
    declaration name value = DependentDeclaration
      (literalIdentifierExpression (SimpleIdentifierString name))
      []
      (natural value)
    family members = either (error . show) id
      (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "retained-family")
        [ evaluatedDependentDeclaration name (naturalValue value)
        | (name, value) <- members
        ])
    evaluate = evaluateWithExpression
      scope
    assertWithValue expected expression =
      case evaluate expression of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "with result"
          expected (renderInterpretedValue value)

modulePreparationTests :: TestTree
modulePreparationTests = testGroup "module preparation"
  [ testCase "unqualified import opens one singleton declaration" $ do
      prepared <- requirePrepared UnqualifiedModuleImport
        (family [evaluatedDependentDeclaration "Std" innerBlock])
      assertEqual "opened inner declarations"
        [Just "a", Just "b"]
        (map bindingName (declarationGroupMembers (preparedModuleDeclarations prepared)))
  , testCase "qualified import evaluates and retains outer declarations" $ do
      prepared <- requirePrepared QualifiedModuleImport
        (family [evaluatedDependentDeclaration "Std" innerBlock])
      case declarationGroupMembers (preparedModuleDeclarations prepared) of
        [preparedDeclaration] -> do
          assertEqual "retained outer name" (Just "Std")
            (bindingName preparedDeclaration)
          value <- requireBindingValue (scopedDeclarationBinding preparedDeclaration)
          opened <- maybe
            (assertFailure "expected declaration group for qualified value" >> fail "unreachable")
            (pure . declarationGroupMembers)
            (scopedDeclarationGroupForValue value)
          assertEqual "qualified declaration value was evaluated"
            [Just "a", Just "b"] (map bindingName opened)
        declarations -> assertFailure
          ("expected one qualified declaration, received "
            <> show (length declarations))
  , testCase "unqualified import rejects several declarations" $ do
      assertPreparationFailure UnqualifiedModuleImport
        (family
          [ evaluatedDependentDeclaration "Std1" innerBlock
          , evaluatedDependentDeclaration "Std2" innerBlock
          ])
        (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation)
  , testCase "qualified import keeps several declarations" $ do
      prepared <- requirePrepared QualifiedModuleImport
        (family
          [ evaluatedDependentDeclaration "Std1" innerBlock
          , evaluatedDependentDeclaration "Std2" innerBlock
          ])
      assertEqual "qualified outer declarations"
        [Just "Std1", Just "Std2"]
        (map bindingName (declarationGroupMembers (preparedModuleDeclarations prepared)))
  , testCase "unqualified import rejects one multi-rule declaration" $ do
      assertPreparationFailure UnqualifiedModuleImport
        (family [multiRuleDeclaration])
        (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation)
  , testCase "qualified import preserves one multi-rule declaration" $ do
      prepared <- requirePrepared QualifiedModuleImport
        (family [multiRuleDeclaration])
      case declarationGroupMembers (preparedModuleDeclarations prepared) of
        [preparedDeclaration] -> assertEqual "multi-rule head"
          (dependentDeclarationBindingHead multiRuleDeclaration)
          (dependentDeclarationBindingHead (scopedDeclarationBinding preparedDeclaration))
        declarations -> assertFailure
          ("expected one multi-rule declaration, received "
            <> show (length declarations))
  , testCase "module opening leaves unselected bodies and schemas deferred" $ do
      let unavailable = (sourceDeclaration "broken_value" 0)
            { dependentDeclarationImplementation = ref "missing_body" }
          unavailableSchema = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [templateLiteral "broken ", TemplateInterpolation (ref "missing_schema")]))
            [] (natural 0)
          block = makeEvaluatedExpressionBlockValue
            (makeClosedExpressionBlock
              (makeExpressionBlock []
                [sourceDeclaration "available" 7, unavailable, unavailableSchema]
                (ref "this"))
              (scopeLocalDeclarationMembers hostScope)
              [])
      prepared <- requirePrepared UnqualifiedModuleImport
        (family [evaluatedDependentDeclaration "Std" block])
      let opened = installPreparedModules (singletonPreparedModules prepared) hostScope
      assertScopeValue 7 (evaluateExpressionInScope opened (ref "available"))
      assertScopeFailure (UnknownIdentifier "missing_body")
        (evaluateExpressionInScope opened (ref "broken_value"))
      assertScopeFailure (UnknownIdentifier "missing_schema")
        (evaluateExpressionInScope opened (ref "broken witness"))
  , testCase "a multi-rule export keeps its private dependency and lexical owner" $ do
      let rule = DependentDeclaration
            (dependentDeclarationBindingHead multiRuleDeclaration) [DeclarationRule] (ref "_helper")
          runBody declarations result =
            FunctionApplication
              (FunctionApplication (FunctionTypeExpression testAnyExpr testAnyExpr) (hostDoExpression declarations result))
              (AtlasMap [])
          exportScope = runBody [sourceDeclaration "_helper" 17]
            (runBody [rule] (ref "this"))
          wrapper = (sourceDeclaration "Std" 0)
            { dependentDeclarationImplementation = exportScope }
      moduleBlock <- either (fail . show) pure
        (evaluateExpressionInScope hostScope (hostDoExpression [wrapper] (ref "this")))
      let base = extendDependentDeclarations
            [evaluatedDependentDeclaration "module_block" moduleBlock] hostScope
          resource = ModuleSource "private-export.datra" (ref "module_block")
          load mode = either (fail . show) pure (prepareModule mode base resource)
          install prepared = installPreparedModules (singletonPreparedModules prepared) hostScope
      unqualified <- load UnqualifiedModuleImport
      qualified <- load QualifiedModuleImport
      let imported = install unqualified
          qualifiedScope = install qualified
          shadow = extendDependentDeclarations [evaluatedDependentDeclaration "_helper" (naturalValue 99)]
      qualifiedFamily <- either (fail . show) pure
        (evaluateExpressionInScope qualifiedScope (ref "Std"))
      group <- maybe (assertFailure "expected declaration group for Std" >> fail "unreachable") pure
        (scopedDeclarationGroupForValue qualifiedFamily)
      let retained = declarationGroupMembers group
      case (declarationGroupEntries group, declarationGroupEntries (preparedModuleDeclarations unqualified), declarationGroupEntries (preparedModuleDeclarations qualified)) of
        ([(_, Just _)], [(_, Just _)], [(_, Just _)]) -> pure ()
        _ -> assertFailure "module preparation lost the declaration name evidence"
      assertEqual "the complete declaration has one retained occurrence" 1 (length retained)
      assertBool "unqualified opening preserves the same lexical occurrence"
        (map scopedDeclarationOccurrence retained
          == map scopedDeclarationOccurrence (declarationGroupMembers (preparedModuleDeclarations unqualified)))
      assertScopeFailure (UnknownIdentifier "_helper")
        (evaluateExpressionInScope imported (ref "_helper"))
      assertScopeFailure (UnknownIdentifier "_helper")
        (evaluateExpressionInScope qualifiedScope (ScopedExpression (ref "Std") (ref "_helper")))
      mapM_ (\name -> do
        assertScopeValue 17 (evaluateExpressionInScope (shadow imported) (ref name))
        assertScopeValue 17
          (evaluateExpressionInScope (shadow qualifiedScope) (ScopedExpression (ref "Std") (ref name)))
        assertScopeValue 17
          (evaluateWithExpression (shadow qualifiedScope)
            (makeWithExpression [ref "Std"] (ref name))))
        ["first syntax", "second syntax"]
  , testCase "separate modules retain distinct occurrences for the same slots" $ do
      let exports = family [evaluatedDependentDeclaration "Std" innerBlock]
      first <- either (fail . show) pure (prepareAt "first.datra" UnqualifiedModuleImport exports)
      second <- either (fail . show) pure (prepareAt "second.datra" UnqualifiedModuleImport exports)
      assertBool "declaration occurrences include the module owner"
        (map scopedDeclarationOccurrence (declarationGroupMembers (preparedModuleDeclarations first))
          /= map scopedDeclarationOccurrence (declarationGroupMembers (preparedModuleDeclarations second)))
  , testCase "ordered module inputs retain their imported provider" $ do
      let base = hostScope
          origin = "test/fixtures/modules/main.datra"
      modules <- loadRequestedModules base origin
        ["retained_first", "retained_second"] >>= either (fail . show) pure
      let imported = installPreparedModules modules base
          shadowed = extendDependentDeclarations
            [evaluatedDependentDeclaration "First" (naturalValue 99)] imported
      expression <- either (fail . show) pure
        (parseDatraRawLocatedWithSourceName origin "Second.member"
          >>= rewriteDatraSourceInScope shadowed)
      assertEqual "the later module sees the earlier provider"
        (Right "member") (renderInterpretedValue <$>
          evaluateLocatedInScope shadowed expression)
  , testCase "a failing module input rejects the whole request" $ do
      let base = hostScope
          origin = "test/fixtures/modules/main.datra"
          missing = "missing_retained_module_fixture"
      result <- loadRequestedModules base origin ["retained_first", missing]
      case result of
        Left (ModuleReadFailed requested _ _) ->
          assertEqual "the failure identifies the second requested input" missing requested
        Left failure -> assertFailure (show failure)
        Right _ -> assertFailure "expected a failed request without partial modules"
      assertScopeFailure (UnknownIdentifier "First")
        (evaluateExpressionInScope base (ref "First"))
  ]
  where
    sourceDeclaration name value = DependentDeclaration
      (literalIdentifierExpression (SimpleIdentifierString name))
      []
      (natural value)
    innerBlock = makeEvaluatedExpressionBlockValue
      (makeClosedExpressionBlock
        (makeExpressionBlock []
          [ sourceDeclaration "a" 1
          , sourceDeclaration "b" 2
          ]
          (ref "this"))
        (scopeLocalDeclarationMembers hostScope)
        [])
    multiRuleDeclaration = DependentDeclarationBinding
      { dependentDeclarationBindingHead = IdentifierExpressionBody
          (EitherType
            (asciiString "first syntax")
            (asciiString "second syntax"))
      , dependentDeclarationBindingModifiers = []
      , dependentDeclarationBindingImplementation =
          EvaluatedDependentDeclarationImplementation
            (InterpretedDependentDeclarationValue innerBlock)
      }
    family declarations = either (error . show) id
      (dependentDeclarationFamilyValueForBindings
        (moduleEvaluationIdentity "module-fixture") declarations)
    moduleScope exports = extendDependentDeclarations
      [ evaluatedDependentDeclaration "module_exports" exports ]
      hostScope
    prepare = prepareAt "scope-test.datra"
    prepareAt path mode exports = prepareModule mode (moduleScope exports)
      (ModuleSource path (hostDoExpression [] (ref "module_exports")))
    assertScopeValue expected result = do
      value <- either (fail . show) pure result
      assertEqual "selected module result" (Just expected) (interpretedInteger value)
    assertScopeFailure expected result = case result of
      Left failure -> assertEqual "selected declaration failure" expected failure
      Right value -> assertFailure ("expected a failure but selected " <> renderInterpretedValue value)
    requirePrepared mode exports = case prepare mode exports of
      Left failure -> assertFailure (show failure) >> fail "unreachable"
      Right prepared -> pure prepared
    assertPreparationFailure mode exports expected =
      case prepare mode exports of
        Left failure -> assertEqual "module preparation failure"
          expected failure
        Right _ -> assertFailure "module preparation unexpectedly succeeded"
    bindingName importedDeclaration = simpleIdentifierStringText <$>
      testStaticHeadName
        (dependentDeclarationBindingHead (scopedDeclarationBinding importedDeclaration))
    requireBindingValue importedBinding =
      case dependentDeclarationBindingImplementation importedBinding of
        EvaluatedDependentDeclarationImplementation
            (InterpretedDependentDeclarationValue value) -> pure value
        _ -> assertFailure "expected an evaluated declaration value"
          >> fail "unreachable"

declarationAdmissionTests :: TestTree
declarationAdmissionTests = testGroup "block name admission"
  [ testCase "identical unused declarations are distinct occurrences" $
      expectOverlap (Just "item 2") [literal, literal]
  , testCase "an earlier template uses a block-wide let to prove overlap" $
      expectOverlap (Just "item 2")
        [ template (identifier "domain")
        , literal
        , binding [DeclarationLet] "domain" (identifier "range_0_4")
        ]
  , testCase "declaration alternatives are admitted even when never selected" $
      expectOverlap (Just "item 2")
        [(template (identifier "range_0_up"))
          { dependentDeclarationHead = IdentifierExpressionBody
              (EitherType (asciiString "item 2") (headBody (identifier "range_0_up")))
          }]
  , testCase "overlapping open ranges prove a concrete overlap witness" $
      expectOverlap (Just "item 10")
        [template (identifier "range_0_up"), template (identifier "range_10_up")]
  , testCase "same-shaped heads with disjoint finite images are admitted" $ do
      scope <- rangeScope
      case executeScopeLayersIn scope
          [[template (identifier "range_0_4"), template (identifier "range_8_12")]]
          (natural 3) of
        Left failure -> assertFailure ("unexpected failure: " <> show failure)
        Right value -> assertEqual "integer value" (Just 3) (interpretedInteger value)
  , testCase "an admitted family stops after a retained inverse proves the name" $ do
      scope <- rangeScope
      let first = template (identifier "range_0_4")
          second = template (identifier "range_8_12")
          key = "item 2"
      thisVal <- either (fail . show) pure
        (executeScopeLayersIn scope [[first, second]] (identifier "this"))
      group <- maybe (assertFailure "the completed block did not retain its admitted declarations" >> fail "unreachable") pure
        (scopedDeclarationGroupForValue thisVal)
      case declarationGroupEntries group of
        [(owner, Just _), _] -> do
          let observe scoped admitted
                | scopedDeclarationOccurrence scoped == scopedDeclarationOccurrence owner
                , Just evidence <- admitted = declarationNameSelector evidence key
                | otherwise = Left (UnknownIdentifier "unexpected_membership_probe")
          selected <- either (fail . show) pure (selectDeclarationMemberInGroup observe key group)
          assertEqual "the retained inverse recovers the ordered witness"
            (Just [Just 2]) (fmap (map interpretedInteger . sourceWitnessValues . snd) selected)
          case selectDeclarationMemberInGroup observe key
              (UncheckedDeclarations (declarationGroupMembers group)) of
            Left failure -> assertEqual "an unchecked group carries no inverse"
              (UnknownIdentifier "unexpected_membership_probe") failure
            Right _ -> assertFailure "an unchecked group had admission evidence"
        _ -> assertFailure "the completed block did not retain its admitted declarations"
  , testCase "declaration projections share the admitted branch preparation" $ do
      scope <- rangeScope
      let first = (template (identifier "range_0_4"))
            { dependentDeclarationModifierApplications = [DeclarationRule] }
          second = template (identifier "range_8_12")
          rejectCaps = makeEvalCapabilities
            (\_ -> throwEval (UnknownIdentifier "recompiled_capture_schema"))
            (\_ _ -> throwEval (UnknownIdentifier "recompiled_capture_schema"))
            (\_ s -> pure s)
      project <- either (fail . show) pure
        (runEvalM rejectCaps rootEvaluationIdentity scope captureDeclarationProjections)
      thisVal <- either (fail . show) pure
        (executeScopeLayersIn scope [[first, second]] (identifier "this"))
      group <- maybe (assertFailure "the completed block did not retain its admitted declarations" >> fail "unreachable") pure
        (scopedDeclarationGroupForValue thisVal)
      case declarationGroupEntries group of
        [(owner, Just evidence), _] -> do
          let admittedFamily = declarationGroupFamily group emptyNamedNamespace (Just (project owner (Just evidence)))
              uncheckedFamily = declarationGroupFamily group emptyNamedNamespace (Just (project owner Nothing))
          coalized <- either (fail . show) pure (coalizeDependentDeclarationFamily admittedFamily)
          rowsVal <- maybe (assertFailure "the ordinal path discarded the admitted branch" >> fail "unreachable") pure coalized
          assertEqual "the ordinal path has the original capture family" (finiteOrdinal 5)
            (interpretedMapFinalOrderType (interpretedMap rowsVal))
          case coalizeDependentDeclarationFamily uncheckedFamily of
            Left (UnknownIdentifier "recompiled_capture_schema") -> pure ()
            _ -> assertFailure "an unchecked declaration did not use its lexical evaluator"
        _ -> assertFailure "the completed block did not retain its admitted declarations"
  , closedScopeIntegerCase
      "literal disjointness leaves an unrelated head unevaluated"
      [[template (identifier "missing_schema"), binding [] "other" missingBody]]
      (natural 3)
      3
  , closedScopeIntegerCase
      "an inner block can still shadow the same name"
      [[literal], [binding [] "item 2" (natural 3)]]
      (identifier "item 2")
      3
  , closedScopeIntegerCase
      "recursive access skips a template that refutes the requested name"
      [[ fixedSuffix
       , refutedTemplate (repeated 99)
       , binding [DeclarationLet] "itemx" (repeated 4)
       ]]
      (MapAccess (identifier "itemx") (natural 7))
      4
  , testCase "block closure captures the proved declaration behind a refuted template" $ do
      let declarations = map sourceDependentDeclarationBinding
            [fixedSuffix, refutedTemplate missingBody, binding [] "itemx" (natural 7)]
          scope = extendDependentDeclarations declarations hostScope
          sourceName = "closure-name-proof"
      raw <- either (fail . show) pure (parseDatraRawLocatedWithSourceName sourceName
        "Datra@(do yield itemx)")
      rewritten <- either (fail . show) pure
        (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
      decoded <- either (fail . show) pure
        (parseDatraAstLocatedWithSourceName sourceName (renderExpression rewritten))
      mapM_ (\expression -> case executeExpressionInScope scope expression of
        Left failure -> assertFailure ("could not execute retained block: " <> show failure)
        Right value -> assertEqual "only the accepting declaration supplies the name"
          (Just 7) (interpretedInteger value)) [rewritten, locatedValue decoded]
      family <- either (fail . show) pure
        (dependentDeclarationFamilyValueForBindings rootEvaluationIdentity (hostBinding : declarations))
      assertEqual "the named view uses the accepting declaration"
        (Right (Just 7)) (interpretedInteger <$> testNamedAccessValue family "itemx")
      row <- either (fail . show) pure (evaluateExpressionInScope scope
        (MapAccess (Lookup (asciiString "itemx")) (natural 0)))
      let lookupPayload value = interpretedInteger (maybe value id (identifierUnderlyingValue value))
      assertEqual "checked lookup demands the same accepted payload" (Right (Just 7))
        (lookupPayload <$> testNamedAccessValue row (Strings.nonEmptyStringToText lookupValueFieldName))
      let duplicate = sourceDependentDeclarationBinding (binding [] "itemx" missingBody)
          conflictingScope = extendDependentDeclarations [duplicate, duplicate] hostScope
      assertOverlap (Just "itemx") (executeExpressionInScope conflictingScope (locatedValue decoded))
  , testCase "an unadmitted layer detects two names before demanding either body" $ do
      let declarations = map sourceDependentDeclarationBinding [literal, literal]
          scope = extendDependentDeclarations declarations hostScope
      assertOverlap (Just "item 2")
        (evaluateExpressionInScope scope (identifier "item 2"))
      assertOverlap (Just "item 2")
        (evaluateExpressionInScope scope (Lookup (asciiString "item 2")))
      family <- either (fail . show) pure
        (dependentDeclarationFamilyValueForBindings rootEvaluationIdentity (hostBinding : declarations))
      assertOverlap (Just "item 2") (testNamedAccessValue family "item 2")
  , testCase "canonical block execution enforces admission before evaluation" $ do
      let scope = hostScope
          resource = "duplicate-head"
      raw <- either (fail . show) pure
        (parseDatraRawLocatedWithSourceName resource "Datra@(do yield \"unused\")")
      rewritten <- either (fail . show) pure
        (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
      case rewritten of
        DeclarationBranchApplication reference [yielded] -> do
          let duplicateBlock = DeclarationBranchApplication
                (reference { declarationReferenceBranch = zeroSlot })
                [AtlasMap (map DeclarationExpression [literal, literal]), yielded]
          decoded <- either (fail . show) pure
            (parseDatraAstLocatedWithSourceName resource (renderExpression duplicateBlock))
          assertOverlap (Just "item 2")
            (executeExpressionInScope scope (locatedValue decoded))
        _ -> assertFailure "the block fixture did not produce a structural declaration application"
  , testCase "Option A admits syntax-category, optional-prefix, and non-stringifiable rules alongside non-rules" $ do
      scope <- rangeScope
      let exprCategoryRule = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [ templateLiteral "expr "
              , TemplateInterpolation (ScopedExpression (identifier "Datra") (identifier "Expr"))
              ]))
            [DeclarationRule] (natural 1)
          optionalPrefixRule = DependentDeclaration
            (IdentifierExpressionBody (EitherType
              (testStringTemplate
                [ templateLiteral "if "
                , TemplateInterpolation (identifier "range_0_4")
                , templateLiteral " then "
                , TemplateInterpolation (identifier "range_0_4")
                ])
              (testStringTemplate
                [ templateLiteral "if "
                , TemplateInterpolation (identifier "range_0_4")
                , templateLiteral " then "
                , TemplateInterpolation (identifier "range_0_4")
                , templateLiteral " else "
                , TemplateInterpolation (identifier "range_0_4")
                ])))
            [DeclarationRule] (natural 2)
          nonStringifiableBoolRule = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [ TemplateInterpolation testBoolExpr
              , templateLiteral " or "
              , TemplateInterpolation testBoolExpr
              ]))
            [DeclarationRule] (natural 3)
          ordinary = binding [] "target" (natural 42)
      case executeScopeLayersIn scope
          [[exprCategoryRule, optionalPrefixRule, nonStringifiableBoolRule, ordinary]]
          (identifier "target") of
        Left failure -> assertFailure ("Option A should admit rules alongside non-rules: " <> show failure)
        Right value -> assertEqual "unrelated lookup resolves ordinary declaration"
          (Just 42) (interpretedInteger value)
      -- Overlapping ordinary non-rules are still rejected at admission time.
      expectOverlap (Just "item 2") [literal, template (identifier "range_0_4")]
  , testCase "Option A concrete lookup enforces same-frame rule collisions and intra-rule branch collisions" $ do
      scope <- rangeScope
      let ruleA = binding [DeclarationRule] "hit" (natural 1)
          ruleB = binding [DeclarationRule] "hit" (natural 2)
          ordinary = binding [] "hit" (natural 3)
          intraRule = DependentDeclaration
            (IdentifierExpressionBody (EitherType
              (asciiString "item 2")
              (headBody (identifier "range_0_4"))))
            [DeclarationRule] (natural 4)
      assertOverlap (Just "hit") (executeScopeLayersIn scope [[ruleA, ruleB]] (identifier "hit"))
      assertOverlap (Just "hit") (executeScopeLayersIn scope [[ruleA, ordinary]] (identifier "hit"))
      assertOverlap (Just "hit") (executeScopeLayersIn scope [[ordinary, ruleA]] (identifier "hit"))
      assertOverlap (Just "item 2") (executeScopeLayersIn scope [[intraRule]] (identifier "item 2"))
  , testCase "Option A concrete lookup skips non-matching rules without forcing schemas and skips sibling admitted non-rules" $ do
      scope <- rangeScope
      let brokenRule = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [ templateLiteral "prefix "
              , TemplateInterpolation (identifier "missing_schema")
              ]))
            [DeclarationRule] missingBody
          firstOrdinary = template (identifier "range_0_4")
          secondOrdinary = template (identifier "range_8_12")
          key = "item 2"
      thisVal <- either (fail . show) pure
        (executeScopeLayersIn scope [[brokenRule, firstOrdinary, secondOrdinary]] (identifier "this"))
      group <- maybe (assertFailure "expected admitted declarations group with rule and two ordinary declarations" >> fail "unreachable") pure
        (scopedDeclarationGroupForValue thisVal)
      case declarationGroupEntries group of
        [(ruleDecl, Just _), (firstDecl, Just _), _] -> do
          let observe scoped admitted
                | scopedDeclarationOccurrence scoped == scopedDeclarationOccurrence ruleDecl
                , Just evidence <- admitted = declarationNameSelector evidence key
                | scopedDeclarationOccurrence scoped == scopedDeclarationOccurrence firstDecl
                , Just evidence <- admitted = declarationNameSelector evidence key
                | otherwise = Left (UnknownIdentifier "unexpected_sibling_probe")
          selected <- either (fail . show) pure (selectDeclarationMemberInGroup observe key group)
          assertEqual "skeleton skips broken rule and stops probing admitted non-rules after match"
            (Just [Just 2]) (fmap (map interpretedInteger . sourceWitnessValues . snd) selected)
        _ -> assertFailure "expected admitted declarations group with rule and two ordinary declarations"
  , testCase "Option A lookup matching a non-stringifiable rule skeleton propagates explicit boundary without outer fallthrough" $ do
      scope <- rangeScope
      let outerFallback = binding [] "map 1" (natural 99)
          nonStringMapRule = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [ templateLiteral "map "
              , TemplateInterpolation (AtlasMap [natural 1, natural 2])
              ]))
            [DeclarationRule] (natural 1)
          exprRule = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [ templateLiteral "expr "
              , TemplateInterpolation (ScopedExpression (identifier "Datra") (identifier "Expr"))
              ]))
            [DeclarationRule] (natural 2)
      let outerId :& innerId :& _ = forkIdentities rootEvaluationIdentity
      outerScope <- either (fail . show) pure
        (evaluateDeclarationScope outerId scope
          [outerFallback, binding [] "expr hello" (natural 88)])
      innerScope <- either (fail . show) pure
        (evaluateDeclarationScope innerId outerScope
          [nonStringMapRule, exprRule])
      case evaluateExpressionInScope innerScope (identifier "map 1") of
        Left AmbiguousStringTemplate -> pure ()
        other -> assertFailure
          ("expected AmbiguousStringTemplate without outer fallthrough, got: "
            <> either show renderInterpretedValue other)
      case evaluateExpressionInScope innerScope (identifier "expr hello") of
        Left AmbiguousStringTemplate -> pure ()
        other -> assertFailure
          ("expected AmbiguousStringTemplate without outer fallthrough, got: "
            <> either show renderInterpretedValue other)
  , testCase "~ lookup excludes rules, lets inner rules shadow outer bindings, and keeps internal parameters visible" $ do
      scope <- rangeScope
      let itemTemplateQuery = testStringTemplate
            [ templateLiteral "item "
            , TemplateInterpolation (identifier "range_0_4")
            ]
          outerLayer =
            [ binding [] "item 1" (natural 10)
            , binding [] "item 2" (natural 20)
            , binding [DeclarationRule] "item 3" (natural 30)
            ]
          innerLiteralRuleLayer =
            [ binding [DeclarationRule] "item 2" (natural 200) ]
          innerTemplateRuleLayer =
            [ DependentDeclaration
                (IdentifierExpressionBody (headBody (identifier "range_0_4")))
                [DeclarationRule]
                (natural 300)
            ]
          rowValues value = do
            let rowMap = interpretedMap value
            count <- maybe (Left (UnknownIdentifier "non_finite_lookup")) Right
              (naturalAtOrdinal (interpretedMapFinalOrderType rowMap))
            traverse (\index -> do
              row <- interpretedMapValueAtChecked rowMap (finiteOrdinal index)
                >>= maybe (Left (UnknownIdentifier "missing_lookup_row")) Right
              field <- testNamedAccessValue row (Strings.nonEmptyStringToText lookupValueFieldName)
              let payload = maybe field id (identifierUnderlyingValue field)
              maybe (Left (UnknownIdentifier "non_integer_lookup")) Right (interpretedInteger payload))
              (take (fromIntegral count) [0 ..])
      let outerId :& innerLitId :& innerTplId :& _ = forkIdentities rootEvaluationIdentity
      outerScope <- either (fail . show) pure
        (evaluateDeclarationScope outerId scope outerLayer)
      innerLitScope <- either (fail . show) pure
        (evaluateDeclarationScope innerLitId
          outerScope innerLiteralRuleLayer)
      innerTplScope <- either (fail . show) pure
        (evaluateDeclarationScope innerTplId
          outerScope innerTemplateRuleLayer)
      -- 1. Direct reference resolves rule; exact ~ lookup excludes it.
      assertEqual "direct reference resolves rule"
        (Right (Just 30)) (interpretedInteger <$> evaluateExpressionInScope outerScope (identifier "item 3"))
      assertEqual "exact ~ lookup excludes rule"
        (Right True) (isEmptyMap <$> evaluateExpressionInScope outerScope (Lookup (asciiString "item 3")))
      assertEqual "template ~ lookup excludes rule and returns only ordinary declarations"
        (Right [10, 20])
        (evaluateExpressionInScope outerScope (Lookup itemTemplateQuery) >>= rowValues)
      -- 2. Inner literal rule shadows outer ordinary binding for both exact and template ~ lookup.
      assertEqual "direct reference sees inner shadowing rule"
        (Right (Just 200)) (interpretedInteger <$> evaluateExpressionInScope innerLitScope (identifier "item 2"))
      assertEqual "exact ~ lookup does not leak outer binding shadowed by inner rule"
        (Right True) (isEmptyMap <$> evaluateExpressionInScope innerLitScope (Lookup (asciiString "item 2")))
      assertEqual "template ~ lookup does not leak outer binding shadowed by inner literal rule"
        (Right [10])
        (evaluateExpressionInScope innerLitScope (Lookup itemTemplateQuery) >>= rowValues)
      -- 3. Inner template rule shadows outer ordinary bindings for both exact and template ~ lookup.
      assertEqual "exact ~ lookup does not leak outer binding shadowed by inner template rule"
        (Right True) (isEmptyMap <$> evaluateExpressionInScope innerTplScope (Lookup (asciiString "item 1")))
      assertEqual "template ~ lookup does not leak outer bindings shadowed by inner template rule"
        (Right True)
        (isEmptyMap <$> evaluateExpressionInScope innerTplScope (Lookup itemTemplateQuery))
      -- 4. Internal evaluated parameters (BoundEvaluatedValue) remain visible to ~ lookup
      --    without hijacking canonical presentation.
      let fnParamLookup = FunctionApplication
            (FunctionApplication
              (FunctionTypeExpression
                (DependentArgument
                  (IdentifierExpressionBody (OptionalType (asciiString "x")))
                  (Just (identifier "Nat")))
                testAnyExpr)
              (hostDoExpression [] (Lookup (asciiString "x"))))
            (natural 42)
      assertEqual "function parameter x remains visible to ~ lookup"
        (Right [42])
        (evaluateExpressionInScope scope fnParamLookup >>= rowValues)
  , testCase "Option A rule admission and lookup cover optional names, optional values, specification, and subfederation" $ do
      scope <- rangeScope
      let nonStringRule = DependentDeclaration
            (IdentifierExpressionBody (testStringTemplate
              [ templateLiteral "map "
              , TemplateInterpolation (AtlasMap [natural 1, natural 2])
              ]))
            [DeclarationRule] (natural 0)
          optNameDecl = binding [DeclarationRule] "opt_name_schema"
            (DependentArgument (IdentifierExpressionBody (OptionalType (asciiString "a")))
              (Just (identifier "range_0_4")))
          optValDecl = binding [DeclarationRule] "opt_val_type"
            (OptionalType (identifier "range_0_4"))
          specDecl = binding [] "spec_val"
            (MapSpecification (natural 2) (identifier "range_0_4"))
          revSpecDecl = binding [] "rev_spec_val"
            (MapSpecification (natural 3) (identifier "range_0_4"))
          decls = [nonStringRule, optNameDecl, optValDecl, specDecl, revSpecDecl]
      case executeScopeLayersIn scope [decls]
          (AtlasMap [identifier "spec_val", identifier "rev_spec_val"]) of
        Left failure -> assertFailure ("unexpected failure: " <> show failure)
        Right _ -> pure ()
      bareTwo <- either (fail . show) pure (executeScopeLayersIn scope [decls] (natural 2))
      namedTwo <- either (fail . show) pure
        (executeScopeLayersIn scope [decls]
          (MapSpecification (natural 2)
            (DependentArgument (literalIdentifierExpression (SimpleIdentifierString "a")) Nothing)))
      optNameSchemaVal <- either (fail . show) pure
        (executeScopeLayersIn scope [decls] (identifier "opt_name_schema"))
      assertEqual "bare value satisfies optional-name schema (a? : range_0_4)"
        (DecisionProved ()) (decideValueSubfederation bareTwo optNameSchemaVal)
      assertEqual "named value satisfies optional-name schema (a? : range_0_4)"
        (DecisionProved ()) (decideValueSubfederation namedTwo optNameSchemaVal)
      nothingVal <- either (fail . show) pure (executeScopeLayersIn scope [decls] (identifier "nothing"))
      namedNothing <- either (fail . show) pure
        (executeScopeLayersIn scope [decls]
          (MapSpecification (identifier "nothing")
            (DependentArgument (literalIdentifierExpression (SimpleIdentifierString "a")) Nothing)))
      reqNameSchemaVal <- either (fail . show) pure
        (executeScopeLayersIn scope [decls]
          (DependentArgument (literalIdentifierExpression (SimpleIdentifierString "a"))
            (Just (identifier "range_0_4"))))
      optValTypeVal <- either (fail . show) pure (executeScopeLayersIn scope [decls] (identifier "opt_val_type"))
      r04Val <- either (fail . show) pure (executeScopeLayersIn scope [decls] (identifier "range_0_4"))
      assertEqual "Nothing satisfies optional value type (range_0_4?)"
        (DecisionProved ()) (decideValueSubfederation nothingVal optValTypeVal)
      assertEqual "Nothing is refuted by non-optional range_0_4"
        DecisionRefuted (decideValueSubfederation nothingVal r04Val)
      assertEqual "named Nothing is refuted by required-name schema (a : range_0_4)"
        DecisionRefuted (decideValueSubfederation namedNothing reqNameSchemaVal)
      assertBool "Nothing ~> opt_val_type succeeds while Nothing ~> opt_name_schema fails"
        (either (const False) (const True)
            (executeScopeLayersIn scope [decls] (MapSpecification (identifier "nothing") (identifier "opt_val_type")))
          && either (const True) (const False)
            (executeScopeLayersIn scope [decls] (MapSpecification (identifier "nothing") (identifier "opt_name_schema"))))
      specVal <- either (fail . show) pure (executeScopeLayersIn scope [decls] (identifier "spec_val"))
      assertEqual "specified value satisfies range subfederation"
        (DecisionProved ()) (decideValueSubfederation specVal r04Val)
  ]
  where
    rangeScope = do
      natType <- either (fail . show) pure naturalTypeValue
      r04 <- either (fail . show) pure (valuedNaturalRangeValue 0 4)
      r812 <- either (fail . show) pure (valuedNaturalRangeValue 8 12)
      r0Up <- either (fail . show) pure (valuedNaturalRangeUpwardsValue 0)
      r10Up <- either (fail . show) pure (valuedNaturalRangeUpwardsValue 10)
      pure (extendDependentDeclarations
        [ evaluatedDependentDeclaration "Nat" natType
        , evaluatedDependentDeclaration "nothing" nothingValue
        , evaluatedDependentDeclaration "range_0_4" r04
        , evaluatedDependentDeclaration "range_8_12" r812
        , evaluatedDependentDeclaration "range_0_up" r0Up
        , evaluatedDependentDeclaration "range_10_up" r10Up
        ]
        hostScope)
    literal = binding [] "item 2" missingBody
    fixedSuffix = binding [] "suffix" (asciiString "a")
    refutedTemplate = DependentDeclaration (IdentifierExpressionBody (testStringTemplate
      [templateLiteral "item", TemplateInterpolation (identifier "suffix")])) []
    repeated value = Fun (MapConcatenation
      (natural value) (contextualAccessAt ContextualThis zeroSlot))
    missingBody = identifier "missing_body"
    headBody domain = testStringTemplate
      [templateLiteral "item ", TemplateInterpolation domain]
    template domain = DependentDeclaration (IdentifierExpressionBody (headBody domain)) [] missingBody
    expectOverlap witness declarations = do
      scope <- rangeScope
      assertOverlap witness (executeScopeLayersIn scope [declarations] (natural 3))
    assertOverlap witness result =
      case result of
        Left (OverlappingNames overlap) -> do
          assertEqual "the conflict carries the shared name when proved" witness
            (nameOverlapWitness overlap)
          assertBool "both written heads survive in the diagnostic"
            (case nameOverlapProviders overlap of
              Just _ -> True
              Nothing -> False)
        Left failure -> assertFailure ("unexpected admission failure: " <> show failure)
        Right _ -> assertFailure "the block was admitted"

partBStandaloneTests :: TestTree
partBStandaloneTests = testGroup "unified declaration scopes"
  [ closedScopeIntegerCase
      "scope construction does not evaluate an unused let implementation"
      [[binding [DeclarationLet] "unused" (identifier "missing")]]
      (natural 1)
      1
  , closedScopeFailureCase
      "a let implementation is evaluated when its member is selected"
      [[binding [DeclarationLet] "selected" (identifier "missing")]]
      (identifier "selected")
      (UnknownIdentifier "missing")
  , testCase "a recursive signature uses the implementation of its own overload arm" $ do
      let call argument = FunctionApplication (identifier "choose") (natural argument)
          alternative callable argument codomain = MapSpecification
            (identifier callable) (FunctionTypeExpression (natural argument) codomain)
          left = alternative "leftBody" 0 testAnyExpr
          right = alternative "rightBody" 1 (call 1)
          family = binding [DeclarationLet] "choose" (EitherType left right)
          implementation value = FunctionApplication (FunctionTypeExpression testAnyExpr (natural value))
            (hostDoExpression [] (natural value))
          declarations =
            [ binding [] "leftBody" (implementation 10)
            , binding [] "rightBody" (implementation 20)
            , family
            ]
          invoke argument = FunctionApplication
            (FunctionApplication (FunctionTypeExpression testAnyExpr testAnyExpr) (hostDoExpression declarations (call argument)))
            (AtlasMap [])
          check (argument, expected) = do
            let expression = invoke argument
            roundTrip <- either (fail . show) (pure . locatedValue)
              (parseDatraAstLocatedWithSourceName "recursive-overload.ast" (renderExpression expression))
            mapM_ (\entry -> assertEqual "the arm determines its own codomain"
              (Right (Just expected)) (interpretedInteger <$> evaluateExpressionInScope hostScope entry))
              [expression, roundTrip]
      mapM_ check [(0, 10), (1, 20)]
  , closedScopeIntegerCase
      "public this is an ordinary depth-zero declaration"
      [[binding [] "inner" (natural 30)]]
      (ScopedExpression
        (identifier "this")
        (identifier "inner"))
      30
  , testCase "the public contextual declaration is unmarked" $
      case contextualSurfaceDeclaration ContextualThis of
        DependentDeclaration _ modifiers _ ->
          assertEqual "contextual surface binding carries no modifiers" [] modifiers
  , closedScopeIntegerCase
      "a user declaration can shadow public this"
      [[ binding [] "this" (natural 99)
        , binding [] "inner" (natural 30)
        ]]
      (identifier "this")
      99
  , closedScopeIntegerCase
      "a user declaration can shadow private _this"
      [[ binding [] "_this" (natural 99)
        , binding [] "inner" (natural 30)
        ]]
      (identifier "_this")
      99
  , testCase "a user declaration can shadow public it" $
      case evaluateExpressionInScope hostScope
        (FunctionApplication
          (FunctionApplication
            (FunctionTypeExpression testAnyExpr testAnyExpr)
            (hostDoExpression
              [binding [] "it" (natural 99)]
              (identifier "it")))
          (natural 7)) of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "shadowed it" (Just 99) (interpretedInteger value)
  , testCase "a user declaration can shadow private _it" $
      case evaluateExpressionInScope hostScope
        (FunctionApplication
          (FunctionApplication
            (FunctionTypeExpression testAnyExpr testAnyExpr)
            (hostDoExpression
              [binding [] "_it" (natural 99)]
              (identifier "_it")))
          (natural 7)) of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "shadowed _it" (Just 99) (interpretedInteger value)
  , closedScopeIntegerCase
      "private this selects an inherited contextual scope"
      [ [binding [] "middle" (natural 20)]
      , [binding [] "inner" (natural 30)]
      ]
      (ScopedExpression
        (contextualAccessAt ContextualThis (nextSlot zeroSlot))
        (identifier "middle"))
      20
  , closedScopeFailureCase
      "private this rejects the first unavailable depth"
      [[]]
      (contextualAccessAt ContextualThis (nextSlot zeroSlot))
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  , testCase "opening a plain named map projects its declaration family" $
      case evaluateClosedExpression
        (ScopedExpression
          (AtlasMap
            [MapSpecification (natural 5)
              (DependentArgument
                (literalIdentifierExpression (SimpleIdentifierString "opened"))
                Nothing)])
          (identifier "opened")) of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "opened named field" (Just 5) (interpretedInteger value)
  , testCase "an equal replacement is shadowing-consistent" $
      case lockedValue [([DeclarationDef], 1), ([], 1)] of
        Right value -> assertEqual "integer value" (Just 1) (interpretedInteger value)
        Left failure -> assertFailure ("unexpected shadowing failure: " <> show failure)
  , testCase "protected shadowing compares the underlying values of declarations" $ do
      let protected = [DeclarationDef]
      assertEqual "an equal rule replacement is consistent" (Right (Just 1))
        (interpretedInteger <$> lockedValue [(protected, 1), ([DeclarationRule], 1)])
      assertEqual "equal preferred names cannot justify unequal replacements"
        (Left (InconsistentShadowing "locked"))
        (interpretedInteger <$> lockedValue [(protected, 1), ([], 2)])
  , testCase "shadowing consistency accepts a fully reduced equal value" $ do
      let call result = FunctionApplication
            (FunctionApplication (FunctionTypeExpression testAnyExpr testAnyExpr) (hostDoExpression [] result))
            (natural 0)
          protected = foldr ($) (natural 1) (replicate 96 call)
          outer = extendDependentDeclarations
            [sourceDependentDeclarationBinding (binding [DeclarationDef] "locked" protected)] hostScope
          inner = extendDependentDeclarations
            [evaluatedDependentDeclaration "locked" (naturalValue 1)] outer
      assertEqual "finite reduction depth does not change equality"
        (Right (Just 1)) (interpretedInteger <$> evaluateExpressionInScope inner (identifier "locked"))
  , testCase "matching closure syntax does not prove equality of retained providers" $ do
      let headValue = literalIdentifierExpression (SimpleIdentifierString "selected")
          reference = DeclarationBranchReference headValue zeroSlot (Just (EnclosingProvider zeroSlot))
          source = makeExpressionBlock [] [] (DeclarationBranchApplication reference [])
          block name number = do
            let identity = moduleEvaluationIdentity name
            family <- either (fail . show) pure (dependentDeclarationFamilyValueForBindings
              identity [evaluatedDependentDeclaration "selected" (naturalValue number)])
            group <- maybe (assertFailure "expected declaration group" >> fail "unreachable") pure
              (scopedDeclarationGroupForValue family)
            pure (makeClosedExpressionBlock source [] [OpenedDeclarationProvider identity group])
      first <- block "first-provider" 1
      second <- block "second-provider" 2
      let firstValue = makeEvaluatedExpressionBlockValue first
          secondValue = makeEvaluatedExpressionBlockValue second
      assertBool "the written provider slot supplies no equality evidence"
        (not (valuesProveEqual firstValue secondValue))
      assertEqual "the block type cannot prove membership from provider slot syntax"
        DecisionUndecidable (decideValueSubfederation firstValue secondValue)
      let execute blockValue = interpretedInteger
            <$> executeExpressionBlock hostScope blockValue
      assertEqual "each block executes its own provider"
        (Right [Just 1, Just 2]) (traverse execute [first, second])
  , testCase "ordinary declaration lookup preserves a block value" $ do
      let blockValue = makeExpressionBlockValue
            (makeExpressionBlock [] [binding [] "only_first" (natural 2)] (identifier "this"))
          scope = extendDependentDeclarations
            [evaluatedDependentDeclaration "block_source" blockValue] hostScope
      case evaluateExpressionInScope scope (identifier "block_source") of
        Left failure -> assertFailure (show failure)
        Right value -> assertBool "block was not executed"
          (case interpretedExpressionBlock value of
            Just _ -> True
            Nothing -> False)
  , testCase "shadowing checks every protected outer declaration layer" $
      case lockedValue [([DeclarationDef], 1), ([DeclarationDef], 2), ([], 2)] of
        Left failure -> assertEqual "outer declaration conflict"
          (InconsistentShadowing "locked") failure
        Right value -> assertFailure ("unexpected value: " <> renderInterpretedValue value)
  ]
  where
    lockedValue entries = evaluateExpressionInScope
      (foldl install hostScope entries) (identifier "locked")
    install scope (modifiers, value) = extendDependentDeclarations
      [sourceDependentDeclarationBinding (binding modifiers "locked" (natural value))] scope

identifier :: String -> Expression
identifier = IdentifierReference . SimpleIdentifierString

binding
  :: [DeclarationModifier]
  -> String
  -> Expression
  -> DependentDeclaration Expression Expression
binding modifiers name implementation = DependentDeclaration
  (literalIdentifierExpression (SimpleIdentifierString name))
  modifiers
  implementation

closedScopeIntegerCase
  :: String
  -> [[DependentDeclaration Expression Expression]]
  -> Expression
  -> Integer
  -> TestTree
closedScopeIntegerCase name layers expression expected = testCase name $
  case executeScopeLayers layers expression of
    Left failure -> assertFailure ("unexpected failure: " <> show failure)
    Right value -> assertEqual "integer value"
      (Just expected) (interpretedInteger value)

closedScopeFailureCase
  :: String
  -> [[DependentDeclaration Expression Expression]]
  -> Expression
  -> InterpretingError
  -> TestTree
closedScopeFailureCase name layers expression expected = testCase name $
  case executeScopeLayers layers expression of
    Left failure -> assertEqual name expected failure
    Right value -> assertFailure
      ("unexpected value: " <> renderInterpretedValue value)

executeScopeLayers
  :: [[DependentDeclaration Expression Expression]]
  -> Expression
  -> Either InterpretingError InterpretedValue
executeScopeLayers = executeScopeLayersIn hostScope

executeScopeLayersIn
  :: Scope
  -> [[DependentDeclaration Expression Expression]]
  -> Expression
  -> Either InterpretingError InterpretedValue
executeScopeLayersIn initialScope layers expression = go initialScope layers
  where
    go scope [] = evaluateExpressionInScope scope expression
    go scope [declarations] = executeExpressionInScope scope (hostDoExpression declarations expression)
    go scope (declarations : remaining) = do
      next <- evaluateDeclarationScope rootEvaluationIdentity scope declarations
      go next remaining

scopeProtectionTests :: TestTree
scopeProtectionTests =
  testGroup "scope-protection substrate"
    [ testCase "nested scopes retain deterministic occurrence identities" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            grandchild = testChildActivation zeroSlot child
            DynamicScopeLabel first = currentScopeLabel child
            DynamicScopeLabel second = currentScopeLabel grandchild
        assertEqual "child occurrence identity"
          (slotEvaluationIdentity zeroSlot rootEvaluationIdentity) first
        assertEqual "grandchild occurrence identity"
          (slotEvaluationIdentity zeroSlot first) second
    , testCase "an active ancestor label authorizes observation" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            label = currentScopeLabel child
            protected = protectGenericExistential label (naturalValue 3)
        case authorizeProtectedValue child protected of
          Left inaccessible ->
            assertEqual "authorized value became inaccessible"
              "3" (renderInterpretedValue inaccessible)
          Right actual ->
            assertEqual "authorized value did not unwrap temporarily"
              "3" (renderInterpretedValue actual)
    , testCase "an expired label produces Never without running the operation" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            label = currentScopeLabel child
            protected = protectGenericExistential label (naturalValue 3)
            result = runProtectedOperation root [protected]
              (\_ -> error "inaccessible operation was evaluated")
        case result of
          Left failure -> assertBool (show failure) False
          Right value -> assertEqual "inaccessible observation"
            (interpretedSemanticResult neverValue)
            (interpretedSemanticResult value)
    , testCase "derived results retain normalized policy metadata" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            label = currentScopeLabel child
            protected = protectGenericExistential label (naturalValue 3)
            result = runProtectedOperation child [protected]
              (const (Right (naturalValue 4)))
        case result of
          Left failure -> assertBool (show failure) False
          Right value ->
            case interpretedScopeProtection value of
              Nothing -> assertBool "missing protection" False
              Just protection -> do
                assertEqual "derived label"
                  label (scopeProtectionLabel protection)
                assertEqual "derived policies"
                  [GenericExistentialProtection]
                  (case scopeProtectionPolicies protection of
                    first :| remaining -> first : remaining)
    , testCase "eligible result contracts remove protection after validation" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            protected = protectGenericExistential
              (currentScopeLabel child) (naturalValue 3)
            result = runProtectedOperationWithContract child
              (\_ _ -> DecisionProved ())
              (\actual _ -> Right actual)
              [protected]
              (\_ -> Right (naturalValue 4, Just (naturalValue 4)))
        case result of
          Left failure -> assertBool (show failure) False
          Right value -> do
            assertEqual "validated result" "4" (renderInterpretedValue value)
            assertEqual "removed protection" Nothing
              (interpretedScopeProtection value)
    , testCase "undecidable result contracts conservatively retain protection" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            protected = protectGenericExistential
              (currentScopeLabel child) (naturalValue 3)
            result = runProtectedOperationWithContract child
              (\_ _ -> DecisionUndecidable)
              (\_ -> error "undecidable contract was validated")
              [protected]
              (\_ -> Right (naturalValue 4, Just (naturalValue 4)))
        case result of
          Left failure -> assertBool (show failure) False
          Right value -> assertBool "missing retained protection"
            (valueIsScopeProtected value)
    , testCase "closed maps are eligible only when every member is eligible" $ do
        let closed = makeFlatAtlasMap [naturalValue 2, naturalValue 3]
            containingAny = makeFlatAtlasMap [naturalValue 2, anyTypeValue]
        assertEqual "closed map"
          (DecisionProved ())
          (decideClosedPublicResultContract closed)
        assertEqual "map containing Any"
          DecisionRefuted
          (decideClosedPublicResultContract containingAny)
    , testCase "function result contracts are ineligible" $ do
        function <- either (assertFailure . show) pure
          (evaluateExpressionInScope hostScope (FunctionTypeExpression testAnyExpr testAnyExpr))
        assertEqual "function contract"
          DecisionRefuted
          (decideClosedPublicResultContract function)
    , testCase "deep finite maps stay exact while lazy maps stay unforced" $ do
        let deeplyNested = foldr
              (\_ nested -> makeFlatAtlasMap [naturalValue 0, nested])
              (naturalValue 1)
              [1 :: Int .. 257]
            lazyFinite = makeLazyMapValue (finiteOrdinal 2)
              (\_ -> error "finite lazy map contract must not force members")
            lazyInfinite = makeLazyMapValue omega
              (\_ -> error "infinite lazy map contract must not force members")
            protectedChild = makeFlatAtlasMap
              [ naturalValue 0
              , protectGenericExistential
                  (currentScopeLabel initialScopeActivation) (naturalValue 1)
              ]
            unwrapped = withoutScopeProtection
              (protectGenericExistential
                (currentScopeLabel initialScopeActivation) (naturalValue 3))
        assertEqual "arbitrarily deep finite closed map"
          (DecisionProved ())
          (decideClosedPublicResultContract deeplyNested)
        assertEqual "finite lazy map is undecidable without forcing"
          DecisionUndecidable
          (decideClosedPublicResultContract lazyFinite)
        assertEqual "infinite lazy map is ineligible without forcing"
          DecisionRefuted
          (decideClosedPublicResultContract lazyInfinite)
        assertEqual "map containing protected child is ineligible"
          DecisionRefuted
          (decideClosedPublicResultContract protectedChild)
        assertEqual "stripping outer protection restores intrinsic contract"
          (DecisionProved ())
          (decideClosedPublicResultContract unwrapped)
    , testCase "handoff preserves an ancestor-protected wrapper" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            protected = protectGenericExistential
              (currentScopeLabel root) (naturalValue 3)
            handed = handoffProtectedValue child root
              (const PreserveScopeProtection) protected
        assertEqual "preserved protection"
          (interpretedScopeProtection protected)
          (interpretedScopeProtection handed)
    , testCase "handoff transfers protection to the receiver" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            protected = protectGenericExistential
              (currentScopeLabel child) (naturalValue 3)
            handed = handoffProtectedValue child root
              (const TransferScopeProtection) protected
        case interpretedScopeProtection handed of
          Nothing -> assertBool "missing transferred protection" False
          Just protection -> assertEqual "receiver label"
            (currentScopeLabel root)
            (scopeProtectionLabel protection)
    ]

singletonTypeAnnotationTests :: TestTree
singletonTypeAnnotationTests =
  testGroup "singleton type annotation rejections and controls"
    [ testCase "English and Romanian diagnostics render SingletonTypeAnnotation clearly" $ do
        assertEqual "English diagnostic"
          "type annotation cannot be a singleton value\n  use := instead of : to bind a single value"
          (renderDatraError English (withoutSourceSpan SingletonTypeAnnotation))
        assertEqual "Romanian diagnostic"
          "adnotarea de tip nu poate fi o valoare unică\n  folosește := în loc de : pentru a lega o singură valoare"
          (renderDatraError Romanian (withoutSourceSpan SingletonTypeAnnotation))
    , testCase "negative: singleton RHS with : is rejected across forms" $ do
        scope <- testScope
        mapM_ (\(label, expr) ->
          case evaluateExpressionInScope scope expr of
            Left SingletonTypeAnnotation -> pure ()
            Left other -> assertFailure (label <> ": expected SingletonTypeAnnotation, got " <> show other)
            Right _ -> assertFailure (label <> ": unexpectedly succeeded"))
          [ ("a : 1", typed "a" (natural 1))
          , ("a : \"x\"", typed "a" (asciiString "x"))
          , ("a : ()", typed "a" (AtlasMap []))
          , ("a : from 0 to 0", typed "a" (ref "from_0_0"))
          , ("a : (1 ~> Nat)", typed "a" (MapSpecification (natural 1) (ref "Nat")))
          , ("a : (do yield 1)", typed "a" (hostDoExpression [] (natural 1)))
          , ("a : ((x : Nat -> Int) (do yield x))", typed "a" callableFn)
          , ("a? : 1", constructDependentArgument (lit "a") True (Just (natural 1)) Nothing)
          , ("(a : 1 -> Any)", FunctionTypeExpression (typed "a" (natural 1)) testAnyExpr)
          , ("$\"p_%(it)\" : 0", DependentArgument depHead (Just (natural 0)))
          ]
        let singletonCaptureDecl = DependentDeclaration
              (IdentifierExpressionBody
                (testStringTemplate
                  [ templateLiteral "hit_"
                  , TemplateInterpolation (typed "x" (ref "from_0_0"))
                  ]))
              []
              (natural 1)
        case executeExpressionInScope scope (hostDoExpression [singletonCaptureDecl] (ref "hit_0")) of
          Left SingletonTypeAnnotation -> pure ()
          Left other -> assertFailure ("%(x : from_0_0): expected SingletonTypeAnnotation, got " <> show other)
          Right _ -> assertFailure "%(x : from_0_0): unexpectedly succeeded"
    , testCase "positive controls: non-singleton : and singleton/non-singleton := succeed" $ do
        scope <- testScope
        mapM_ (\(label, expr) ->
          case evaluateExpressionInScope scope expr of
            Right _ -> pure ()
            Left failure -> assertFailure (label <> ": unexpected failure " <> show failure))
          [ ("a : Nat", typed "a" (ref "Nat"))
          , ("a : (0 | 1)", typed "a" (EitherType (natural 0) (natural 1)))
          , ("a : ((0 | 1) ~> Nat)", typed "a" (MapSpecification (EitherType (natural 0) (natural 1)) (ref "Nat")))
          , ("a : Never", typed "a" (ScopedExpression (ref "Datra") (ref "Never")))
          , ("a : range 0 to 0", typed "a" (ref "range_0_0"))
          , ("a : Datra.ExpressionBlock", typed "a" (ScopedExpression (ref "Datra") (ref "ExpressionBlock")))
          , ("a : (Nat -> Int)", typed "a" (FunctionTypeExpression (ref "Nat") (ref "Int")))
          , ("a : Any", typed "a" testAnyExpr)
          , ("a := 1", assigned "a" (natural 1))
          , ("a := \"x\"", assigned "a" (asciiString "x"))
          , ("a := ()", assigned "a" (AtlasMap []))
          , ("a := from 0 to 0", assigned "a" (ref "from_0_0"))
          , ("a := Nat", assigned "a" (ref "Nat"))
          , ("a? := 1", constructDependentArgument (lit "a") True Nothing (Just (natural 1)))
          , ("$\"p_%(it)\" := 0", MapSpecification (natural 0) (DependentArgument depHead Nothing))
          ]
        let singletonValCaptureDecl = DependentDeclaration
              (IdentifierExpressionBody
                (testStringTemplate
                  [ templateLiteral "hit_"
                  , TemplateInterpolation (assigned "x" (ref "from_0_0"))
                  ]))
              []
              (natural 1)
        case executeExpressionInScope scope (hostDoExpression [singletonValCaptureDecl] (ref "hit_0")) of
          Right value -> assertEqual "%(x := from_0_0) resolves" (Just 1) (interpretedInteger value)
          Left failure -> assertFailure ("%(x := from_0_0): unexpected failure " <> show failure)
    ]
  where
    lit = literalIdentifierExpression . SimpleIdentifierString
    typed name ty = DependentArgument (lit name) (Just ty)
    assigned name val = MapSpecification val (DependentArgument (lit name) Nothing)
    depHead = IdentifierExpressionBody
      (testStringTemplate [templateLiteral "p_", TemplateInterpolation (ref "it")])
    callableFn = FunctionApplication
      (FunctionTypeExpression (typed "x" (ref "Nat")) (ref "Int"))
      (hostDoExpression [] (ref "x"))
    testScope = do
      natType <- either (fail . show) pure naturalTypeValue
      intType <- either (fail . show) pure integerTypeValue
      from00 <- either (fail . show) pure (valuedNaturalRangeValue 0 0)
      range00 <- either (fail . show) pure (naturalRangeValue 0 0)
      pure (extendDependentDeclarations
        [ evaluatedDependentDeclaration "Nat" natType
        , evaluatedDependentDeclaration "Int" intType
        , evaluatedDependentDeclaration "from_0_0" from00
        , evaluatedDependentDeclaration "range_0_0" range00
        ]
        hostScope)

multiScopeExpressionBlockTests :: StandardLibraryScope -> TestTree
multiScopeExpressionBlockTests stdScope =
  testGroup "multi-scope live ExpressionBlock execution"
    [ testCase "Std.do Branch 1 executes do yield 1 without closed-block replay" $ do
        scope <- either (assertFailure . show) pure stdScope
        expr <- either (assertFailure . show) pure (parseSourceIn stdScope "pre2-std-do" "do yield 1")
        value <- either (assertFailure . show) pure (executeExpressionInScope scope expr)
        assertEqual "do yield 1" (Just 1) (interpretedInteger value)
    , testCase "Std.do Branch 1 executes as function body (Nat -> Nat) (do yield it)" $ do
        scope <- either (assertFailure . show) pure stdScope
        expr <- either (assertFailure . show) pure
          (parseSourceIn stdScope "pre2-std-do-fn" "((Nat -> Nat) (do yield it)) 7")
        value <- either (assertFailure . show) pure (evaluateExpressionInScope scope expr)
        assertEqual "function body do yield it" (Just 7) (interpretedInteger value)
    , testCase "two-scope macro resolves declarations in defining scope and result in caller scope" $ do
        let macroBase = extendDependentDeclarations
              [ evaluatedDependentDeclaration "secret" (naturalValue 10)
              , evaluatedDependentDeclaration "one" (naturalValue 1)
              ]
              hostScope
        macroFamily <- evalSourceBlock macroBase
          "Datra@(do `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body; rule `with_secret yield %(_e : Datra.Expr)` := Datra@(do x := secret + one; yield _e); yield this)"
        let callerScope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "M" macroFamily
              , evaluatedDependentDeclaration "secret" (naturalValue 999)
              , evaluatedDependentDeclaration "one" (naturalValue 100)
              , evaluatedDependentDeclaration "salt" (naturalValue 2)
              ]
              hostScope
        result <- evalSourceBlock callerScope "M@(with_secret yield (x + salt))"
        assertEqual "x from M (10 + 1) + salt from C (2)" (Just 13) (interpretedInteger result)
    , testCase "two-scope macro as function body keeps macro declaration it in M and result it in caller function" $ do
        let macroBase = extendConstantContextualScope ContextualIt (naturalValue 100)
              (extendDependentDeclarations
                [ evaluatedDependentDeclaration "secret" (naturalValue 10) ]
                hostScope)
        macroFamily <- evalSourceBlock macroBase
          "Datra@(do `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body; rule `with_secret yield %(_e : Datra.Expr)` := Datra@(do x := it + secret; yield _e); yield this)"
        let callerScope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "M" macroFamily
              , evaluatedDependentDeclaration "secret" (naturalValue 999)
              , evaluatedDependentDeclaration "five" (naturalValue 5)
              ]
              hostScope
        result <- evalSourceExpr callerScope
          "((Datra.Any -> Datra.Any) (M@(with_secret yield (x + it)))) five"
        assertEqual "x from M (M's it=100 + secret=10) + caller function it=5"
          (Just 115) (interpretedInteger result)
    , testCase "omitted optional block capture binds at call-site scope for standalone and function blocks" $ do
        let macroBase = extendDependentDeclarations
              [ evaluatedDependentDeclaration "shadow" (naturalValue 999) ]
              hostScope
        macroFamily <- evalSourceBlock macroBase
          "Datra@(do `rule %(Datra.DeclarationExpression)` := (Datra.DeclarationExpression -> Datra.DeclarationExpression) Datra.rule_body; rule `do_opt %(_b : Datra.Block)? yield %(_e : Datra.Expr)` := Datra@(do _b yield _e); yield this)"
        let callerScope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "M" macroFamily
              , evaluatedDependentDeclaration "shadow" (naturalValue 7)
              , evaluatedDependentDeclaration "arg" (naturalValue 42)
              ]
              hostScope
        standalone <- evalSourceBlock callerScope "M@(do_opt yield shadow)"
        assertEqual "standalone omitted capture uses caller scope"
          (Just 7) (interpretedInteger standalone)
        fnResult <- evalSourceExpr callerScope
          "((Datra.Any -> Datra.Any) (M@(do_opt yield it))) arg"
        assertEqual "function body omitted capture shares caller scope with function it"
          (Just 42) (interpretedInteger fnResult)
    ]
  where
    parseAndRewrite scope src = do
      raw <- either (assertFailure . show) pure
        (parseDatraRawLocatedWithSourceName "pre2-test" src)
      locatedValue <$> either (assertFailure . show) pure
        (rewriteDatraSourceInScope scope raw)
    evalSourceBlock scope src = do
      expr <- parseAndRewrite scope src
      either (assertFailure . show) pure (executeExpressionInScope scope expr)
    evalSourceExpr scope src = do
      expr <- parseAndRewrite scope src
      either (assertFailure . show) pure (evaluateExpressionInScope scope expr)

testChildActivation :: SlotIndex () -> ScopeActivation -> ScopeActivation
testChildActivation occurrence parent =
  case currentScopeLabel parent of
    DynamicScopeLabel identity -> enterScopeActivation
      (slotEvaluationIdentity occurrence identity)
      parent
