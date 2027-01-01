module Datra.Interpreter.ScopeTests (scopeTests) where

import Datra.TestSupport
import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import Control.Monad (forM_)
import Data.Functor.Identity (Identity (..))
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, omega)
import DatraTypes
  ( ScopeActivation
  , ProtectedOutcome (..)
  , Decision (..)
  , DeclarationSourceWitness (..)
  , declarationNameSelector
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedFunction (functionDomain, functionCodomain)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , ModuleEvaluationFailure (ModuleRequiresIdentifierBinderFederation)
  , NameOverlap (..)
  , dischargeProtectedResult
  , enterScopeActivation
  , handoffProtectedValue
  , initialScopeActivation
  , protectWithOccurrence
  , valueAccessibleIn
  , valueIsScopeProtected
  , withCheckedProtected
  , withProtected
  , withProtected1
  , withProtected2
  , InterpretedValue
  , InterpretingError
      ( AmbiguousStrictImport
      , AmbiguousStringTemplate
      , AtlasMapFederationOperationRefuted
      , EitherAlternativesNotDistinct
      , InconsistentShadowing
      , FunctionEvaluationFailed
      , ModuleEvaluationFailed
      , OperationHasNoEffect
      , OverlappingNames
      , SingletonTypeAnnotation
      , UnknownIdentifier
      )
  , accessValues
  , anyTypeValue
  , coalizeDependentDeclarationFamily
  , contextuallySpecify
  , decideClosedPublicResultContract
  , decideValueSubfederation
  , enumeratedDeclarationFamily
  , eitherValue
  , emptyNamedNamespace
  , identifierUnderlyingValue
  , integerTypeValue
  , interpretedFunction
  , interpretedMap
  , interpretedMapFinalOrderType
  , interpretedMapValueAtChecked
  , interpretedSemantics
  , interpretedInteger
  , isEmptyMap
  , isNothingValue
  , justUnderlying
  , justValue
  , listTypeValue
  , makeClosedExpressionBlock
  , makeExpressionBlock
  , makeExpressionBlockValue
  , makeEvaluatedExpressionBlockValue
  , makeFlatAtlasMap
  , makeLazyMapValue
  , makeWithExpression
  , interpretedExpressionBlock
  , optionalValue
  , valuesProveEqual
  , naturalRangeValue
  , naturalTypeValue
  , naturalValue
  , neverValue
  , nothingValue
  , specifyValues
  , rootEvaluationIdentity
  , moduleEvaluationIdentity
  , IdentityFork ((:&))
  , forkIdentities
  , slotEvaluationIdentity
  , valuedNaturalRangeUpwardsValue
  , valuedNaturalRangeValue
  )
import DatraTypes.Strings qualified as Strings
import DatraTypes.Module
  ( ModuleImportMode (..)
  , PreparedModule (..)
  , singletonPreparedModules
  )
import DatraTypes.Module.Source (ModuleSource (..))
import DatraLanguage.AST
  ( BranchCapture (..)
  , DeclarationBranchProvider (EnclosingProvider)
  , DeclarationBranchReference (..)
  , DeclarationModifier (..)
  , DependentDeclaration
  , Expression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , addDeclarationModifier
  , addDeclarationModifiers
  , declareType
  , declareTypedValue
  , declareValue
  , dependentDeclarationModifierApplications
  , literalIdentifierExpression
  )
import Datra.TestSyntax
  ( asciiString
  , contextualAccessAt
  , declarationValue
  , dependentArgumentType
  , ident
  , natural
  , optionalDeclarationValue
  , optionalDependentType
  , typedDeclaration
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt, ContextualThis)
  )
import DatraLanguage.DependentDeclaration
  ( BlockAdmission (InvalidBlockEntryModifiers)
  , admitBlockDeclaration
  )
import DatraLanguage.Diagnostics (locatedValue, withoutSourceSpan)
import DatraLanguage.Diagnostics.Application (ModuleInputFailure (ModuleReadFailed))
import DatraLanguage.Diagnostics.Localization (Locale (English, Romanian), renderDatraError)
import DatraLanguage.Pretty (renderExpression)
import DatraLanguage.SlotIndex (SlotIndex, zeroSlot)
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
import Interpreting.Source (parseDatraSourceLocatedInScope)
import ModuleInputs (loadRequestedModules)
import Parsing (parseDatraRawLocatedWithSourceName)
import Runtime (evaluateLocatedInScope)
import SyntaxRewriting (rewriteStandaloneSyntax)
import Evaluation.Scope.Lookup (selectDeclarationMemberInGroup)
import Evaluation.Scope
  ( evaluatedDeclarationBinding
  , extendDependentDeclarations
  , scopeLocalDeclarationMembers
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationHead
  )
import DatraTypes.Scope
  ( OpenedDeclarationProvider (..)
  , Scope
  , declarationGroupMembers
  , scopedDeclarationEvidence
  , scopedDeclarationOccurrence
  )
import Evaluation.Scope.Fixtures
  ( activationIdentity
  , firstOccurrence
  , withoutAdmission
  , withoutDeclarationEvidence
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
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
    , pr2bRegressionTests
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
                <> "z := this@(y - x)@1; yield z"
            )
            "3"
        , programCase "computed this name projection"
            ( "yield do x := 2; y := 3; "
                <> "z := this@(y - x)@0; yield z"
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
            "yield if 1 >= (next := 2) then 1 else next"
            "2"
        , programCase "named condition value works outside comparisons"
            "yield if (next := 2)@1 = 2 then next else 0"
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
            [testBlockEntry (declaration "marker" marker)] (ref "this")
          execute parent marker = either (assertFailure . show) pure
            (evaluateDeclarationScope rootEvaluationIdentity parent
              [declaration "marker" marker])
          inspect depth = ScopedExpression
            (contextualAccessAt ContextualThis depth) (ref "marker")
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
          inspect depth = contextualAccessAt ContextualIt depth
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
          (map testBlockEntry
            [ declaration "x" 1
            , declaration "only_first" 2
            ])
          (ref "this"))
        (scopeLocalDeclarationMembers hostScope)
        [])
    blockScope = extendDependentDeclarations
      [evaluatedDependentDeclaration "block_source" blockValue]
      hostScope
    declaration name value = declareValue
      (literalIdentifierExpression (ident name))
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
          value <- requireBindingValue preparedDeclaration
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
          (Just multiRuleHead)
          (scopedDependentDeclarationHead preparedDeclaration)
        declarations -> assertFailure
          ("expected one multi-rule declaration, received "
            <> show (length declarations))
  , testCase "module opening leaves unselected bodies and schemas deferred" $ do
      let unavailable = declareValue
            (literalIdentifierExpression (ident "broken_value"))
            (ref "missing_body")
          unavailableSchema = declareValue
            (IdentifierExpression (testStringTemplate
              [templateLiteral "broken ", TemplateInterpolation (ref "missing_schema")]))
            (natural 0)
          block = makeEvaluatedExpressionBlockValue
            (makeClosedExpressionBlock
              (makeExpressionBlock []
                (map testBlockEntry [sourceDeclaration "available" 7, unavailable, unavailableSchema])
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
      let rule = addDeclarationModifiers [DeclarationRule]
            (declareValue multiRuleHead (ref "_helper"))
          runBody declarations result =
            FunctionApplication
              (FunctionApplication (FunctionTypeExpression testAnyExpr testAnyExpr) (hostDoExpression declarations result))
              (AtlasMap [])
          exportScope = runBody [sourceDeclaration "_helper" 17]
            (runBody [rule] (ref "this"))
          wrapper = declareValue (literalIdentifierExpression (ident "Std")) exportScope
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
      case (map scopedDeclarationEvidence retained, map scopedDeclarationEvidence (declarationGroupMembers (preparedModuleDeclarations unqualified)), map scopedDeclarationEvidence (declarationGroupMembers (preparedModuleDeclarations qualified))) of
        ([Just _], [Just _], [Just _]) -> pure ()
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
        (parseDatraSourceLocatedInScope shadowed origin "Second.member")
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
    sourceDeclaration name value = declareValue
      (literalIdentifierExpression (ident name))
      (natural value)
    innerBlock = makeEvaluatedExpressionBlockValue
      (makeClosedExpressionBlock
        (makeExpressionBlock []
          (map testBlockEntry
            [ sourceDeclaration "a" 1
            , sourceDeclaration "b" 2
            ])
          (ref "this"))
        (scopeLocalDeclarationMembers hostScope)
        [])
    multiRuleHead = IdentifierExpression
      (EitherType
        (asciiString "first syntax")
        (asciiString "second syntax"))
    multiRuleDeclaration = evaluatedDeclarationBinding multiRuleHead innerBlock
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
    bindingName importedDeclaration = (Strings.nonEmptyStringToText . simpleIdentifierNonEmpty) <$>
      (scopedDependentDeclarationHead importedDeclaration >>= testStaticHeadName)
    requireBindingValue importedDeclaration =
      case scopedDependentDeclarationEvaluatedImplementation importedDeclaration of
        Just (InterpretedDependentDeclarationValue value) -> pure value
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
        [declareValue
          (IdentifierExpression
            (EitherType (asciiString "item 2") (headBody (identifier "range_0_up"))))
          missingBody]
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
      keyNonEmpty <- either (fail . show) pure (Strings.validateNonEmptyDatraString key)
      thisVal <- either (fail . show) pure
        (executeScopeLayersIn scope [[first, second]] (identifier "this"))
      group <- maybe (assertFailure "the completed block did not retain its admitted declarations" >> fail "unreachable") pure
        (scopedDeclarationGroupForValue thisVal)
      case declarationGroupMembers group of
        [owner, _] | Just _ <- scopedDeclarationEvidence owner -> do
          let observe scoped
                | scopedDeclarationOccurrence scoped == scopedDeclarationOccurrence owner
                , Just evidence <- scopedDeclarationEvidence scoped = declarationNameSelector evidence key
                | otherwise = Left (UnknownIdentifier "unexpected_membership_probe")
          selected <- either (fail . show) pure (selectDeclarationMemberInGroup observe keyNonEmpty group)
          assertEqual "the retained inverse recovers the ordered witness"
            (Just [Just 2]) (fmap (map interpretedInteger . sourceWitnessValues . snd) selected)
          case selectDeclarationMemberInGroup observe keyNonEmpty
              (withoutAdmission group) of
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
      case declarationGroupMembers group of
        [owner, _] | Just _ <- scopedDeclarationEvidence owner -> do
          let admittedFamily = enumeratedDeclarationFamily emptyNamedNamespace (Just (project owner))
              uncheckedFamily = enumeratedDeclarationFamily emptyNamedNamespace
                (Just (project (withoutDeclarationEvidence owner)))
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
      let declarations = map sourceDeclarationBinding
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
        (lookupPayload <$> testNamedAccessValue row "value")
      let duplicate = sourceDeclarationBinding (binding [] "itemx" missingBody)
          conflictingScope = extendDependentDeclarations [duplicate, duplicate] hostScope
      assertOverlap (Just "itemx") (executeExpressionInScope conflictingScope (locatedValue decoded))
  , testCase "an unadmitted layer detects two names before demanding either body" $ do
      let declarations = map sourceDeclarationBinding [literal, literal]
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
                [BlockBranchCapture (AtlasMap (map DeclarationExpression [literal, literal])), yielded]
          decoded <- either (fail . show) pure
            (parseDatraAstLocatedWithSourceName resource (renderExpression duplicateBlock))
          assertOverlap (Just "item 2")
            (executeExpressionInScope scope (locatedValue decoded))
        _ -> assertFailure "the block fixture did not produce a structural declaration application"
  , testCase "Option A admits syntax-category, optional-prefix, and non-stringifiable rules alongside non-rules" $ do
      scope <- rangeScope
      let exprCategoryRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (testStringTemplate
              [ templateLiteral "expr "
              , TemplateInterpolation (ScopedExpression (identifier "Datra") (identifier "Expr"))
              ]))
            (natural 1)
          optionalPrefixRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (EitherType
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
            (natural 2)
          nonStringifiableBoolRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (testStringTemplate
              [ TemplateInterpolation testBoolExpr
              , templateLiteral " or "
              , TemplateInterpolation testBoolExpr
              ]))
            (natural 3)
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
          intraRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (EitherType
              (asciiString "item 2")
              (headBody (identifier "range_0_4"))))
            (natural 4)
      assertOverlap (Just "hit") (executeScopeLayersIn scope [[ruleA, ruleB]] (identifier "hit"))
      assertOverlap (Just "hit") (executeScopeLayersIn scope [[ruleA, ordinary]] (identifier "hit"))
      assertOverlap (Just "hit") (executeScopeLayersIn scope [[ordinary, ruleA]] (identifier "hit"))
      assertOverlap (Just "item 2") (executeScopeLayersIn scope [[intraRule]] (identifier "item 2"))
  , testCase "Option A concrete lookup skips non-matching rules without forcing schemas and skips sibling admitted non-rules" $ do
      scope <- rangeScope
      let brokenRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (testStringTemplate
              [ templateLiteral "prefix "
              , TemplateInterpolation (identifier "missing_schema")
              ]))
            missingBody
          firstOrdinary = template (identifier "range_0_4")
          secondOrdinary = template (identifier "range_8_12")
          key = "item 2"
      thisVal <- either (fail . show) pure
        (executeScopeLayersIn scope [[brokenRule, firstOrdinary, secondOrdinary]] (identifier "this"))
      group <- maybe (assertFailure "expected admitted declarations group with rule and two ordinary declarations" >> fail "unreachable") pure
        (scopedDeclarationGroupForValue thisVal)
      case declarationGroupMembers group of
        [ruleDecl, firstDecl, _]
          | Just _ <- scopedDeclarationEvidence ruleDecl
          , Just _ <- scopedDeclarationEvidence firstDecl -> do
          let observe scoped
                | scopedDeclarationOccurrence scoped == scopedDeclarationOccurrence ruleDecl
                , Just evidence <- scopedDeclarationEvidence scoped = declarationNameSelector evidence key
                | scopedDeclarationOccurrence scoped == scopedDeclarationOccurrence firstDecl
                , Just evidence <- scopedDeclarationEvidence scoped = declarationNameSelector evidence key
                | otherwise = Left (UnknownIdentifier "unexpected_sibling_probe")
          keyNonEmpty <- either (fail . show) pure (Strings.validateNonEmptyDatraString key)
          selected <- either (fail . show) pure (selectDeclarationMemberInGroup observe keyNonEmpty group)
          assertEqual "skeleton skips broken rule and stops probing admitted non-rules after match"
            (Just [Just 2]) (fmap (map interpretedInteger . sourceWitnessValues . snd) selected)
        _ -> assertFailure "expected admitted declarations group with rule and two ordinary declarations"
  , testCase "Option A lookup matching a non-stringifiable rule skeleton propagates explicit boundary without outer fallthrough" $ do
      scope <- rangeScope
      let outerFallback = binding [] "map 1" (natural 99)
          nonStringMapRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (testStringTemplate
              [ templateLiteral "map "
              , TemplateInterpolation (AtlasMap [natural 1, natural 2])
              ]))
            (natural 1)
          exprRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (testStringTemplate
              [ templateLiteral "expr "
              , TemplateInterpolation (ScopedExpression (identifier "Datra") (identifier "Expr"))
              ]))
            (natural 2)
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
            [ addDeclarationModifiers [DeclarationRule] $ declareValue
                (IdentifierExpression (headBody (identifier "range_0_4")))
                (natural 300)
            ]
          rowValues value = do
            let rowMap = interpretedMap value
            count <- maybe (Left (UnknownIdentifier "non_finite_lookup")) Right
              (naturalAtOrdinal (interpretedMapFinalOrderType rowMap))
            traverse (\index -> do
              row <- interpretedMapValueAtChecked rowMap (finiteOrdinal index)
                >>= maybe (Left (UnknownIdentifier "missing_lookup_row")) Right
              field <- testNamedAccessValue row "value"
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
                (optionalDependentType "x" (identifier "Nat"))
                testAnyExpr)
              (hostDoExpression [] (Lookup (asciiString "x"))))
            (natural 42)
      assertEqual "function parameter x remains visible to ~ lookup"
        (Right [42])
        (evaluateExpressionInScope scope fnParamLookup >>= rowValues)
  , testCase "Option A rule admission and lookup cover optional names, optional values, specification, and subfederation" $ do
      scope <- rangeScope
      let nonStringRule = addDeclarationModifiers [DeclarationRule] $ declareValue
            (IdentifierExpression (testStringTemplate
              [ templateLiteral "map "
              , TemplateInterpolation (AtlasMap [natural 1, natural 2])
              ]))
            (natural 0)
          optNameDecl = binding [DeclarationRule] "opt_name_schema"
            (optionalDependentType "a" (identifier "range_0_4"))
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
          (declarationValue "a" (natural 2)))
      optNameSchemaVal <- either (fail . show) pure
        (executeScopeLayersIn scope [decls] (identifier "opt_name_schema"))
      assertEqual "bare value satisfies optional-name schema (a? : range_0_4)"
        (DecisionProved ()) (decideValueSubfederation bareTwo optNameSchemaVal)
      assertEqual "named value satisfies optional-name schema (a? : range_0_4)"
        (DecisionProved ()) (decideValueSubfederation namedTwo optNameSchemaVal)
      nothingVal <- either (fail . show) pure (executeScopeLayersIn scope [decls] (identifier "nothing"))
      namedNothing <- either (fail . show) pure
        (executeScopeLayersIn scope [decls]
          (declarationValue "a" (identifier "nothing")))
      reqNameSchemaVal <- either (fail . show) pure
        (executeScopeLayersIn scope [decls]
          (dependentArgumentType "a" (identifier "range_0_4")))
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
    refutedTemplate = declareValue (IdentifierExpression (testStringTemplate
      [templateLiteral "item", TemplateInterpolation (identifier "suffix")]))
    repeated value = Fun (MapConcatenation
      (natural value) (contextualAccessAt ContextualThis 0))
    missingBody = identifier "missing_body"
    headBody domain = testStringTemplate
      [templateLiteral "item ", TemplateInterpolation domain]
    template domain = declareValue (IdentifierExpression (headBody domain)) missingBody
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
        (contextualAccessAt ContextualThis 1)
        (identifier "middle"))
      20
  , closedScopeFailureCase
      "private this rejects the first unavailable depth"
      [[]]
      (contextualAccessAt ContextualThis 1)
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  , testCase "opening a plain named map projects its declaration family" $
      case evaluateClosedExpression
        (ScopedExpression
          (AtlasMap [declarationValue "opened" (natural 5)])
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
            [sourceDeclarationBinding (binding [DeclarationDef] "locked" protected)] hostScope
          inner = extendDependentDeclarations
            [evaluatedDependentDeclaration "locked" (naturalValue 1)] outer
      assertEqual "finite reduction depth does not change equality"
        (Right (Just 1)) (interpretedInteger <$> evaluateExpressionInScope inner (identifier "locked"))
  , testCase "matching closure syntax does not prove equality of retained providers" $ do
      let headValue = literalIdentifierExpression (ident "selected")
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
            (makeExpressionBlock [] [testBlockEntry (binding [] "only_first" (natural 2))] (identifier "this"))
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
      [sourceDeclarationBinding (binding modifiers "locked" (natural value))] scope

identifier :: String -> Expression
identifier = IdentifierReference . ident

binding
  :: [DeclarationModifier]
  -> String
  -> Expression
  -> DependentDeclaration Expression
binding modifiers name implementation = addDeclarationModifiers modifiers
  (declareValue (literalIdentifierExpression (ident name)) implementation)

closedScopeIntegerCase
  :: String
  -> [[DependentDeclaration Expression]]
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
  -> [[DependentDeclaration Expression]]
  -> Expression
  -> InterpretingError
  -> TestTree
closedScopeFailureCase name layers expression expected = testCase name $
  case executeScopeLayers layers expression of
    Left failure -> assertEqual name expected failure
    Right value -> assertFailure
      ("unexpected value: " <> renderInterpretedValue value)

executeScopeLayers
  :: [[DependentDeclaration Expression]]
  -> Expression
  -> Either InterpretingError InterpretedValue
executeScopeLayers = executeScopeLayersIn hostScope

executeScopeLayersIn
  :: Scope
  -> [[DependentDeclaration Expression]]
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
            first = activationIdentity child
            second = activationIdentity grandchild
        assertEqual "child occurrence identity"
          (slotEvaluationIdentity zeroSlot rootEvaluationIdentity) first
        assertEqual "grandchild occurrence identity"
          (slotEvaluationIdentity zeroSlot first) second
    , testCase "an active ancestor label authorizes observation" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            occ = firstOccurrence child
            protected = protectWithOccurrence occ (naturalValue 3)
        assertBool "child activation authorizes child occurrence"
          (valueAccessibleIn child protected)
        assertBool "root activation rejects child occurrence"
          (not (valueAccessibleIn root protected))
        let actual = runIdentity (withProtected1 child protected Identity)
        assertEqual "authorized value observed inside child"
          "3" (renderInterpretedValue actual)
        assertBool "derived value retains protection"
          (valueIsScopeProtected actual)
    , testCase "an expired label produces Never without running the operation" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            occ = firstOccurrence child
            protected = protectWithOccurrence occ (naturalValue 3)
            value = runIdentity $ withProtected root [protected]
              (\_ -> error "inaccessible operation was evaluated")
        assertEqual "inaccessible observation"
          (interpretedSemantics neverValue)
          (interpretedSemantics value)
    , testCase "derived results retain originating declaration occurrences without clobbering" $ do
        let root = initialScopeActivation
            parent = testChildActivation zeroSlot root
            child = testChildActivation zeroSlot parent
            parentOcc = firstOccurrence parent
            protected = protectWithOccurrence parentOcc (naturalValue 3)
            value = runIdentity $ withProtected child [protected]
              (const (Identity (naturalValue 4)))
        assertBool "derived value remains protected"
          (valueIsScopeProtected value)
        assertBool "derived value stays accessible in parent (not clobbered by child activation)"
          (valueAccessibleIn parent value)
        assertBool "derived value is not accessible in root"
          (not (valueAccessibleIn root value))
        assertEqual "returning derived value from child to parent survives"
          (interpretedSemantics (naturalValue 4))
          (interpretedSemantics (handoffProtectedValue child parent value))
        assertEqual "returning derived value out of parent collapses to Never"
          (interpretedSemantics neverValue)
          (interpretedSemantics (handoffProtectedValue parent root value))
    , testCase "eligible result contracts remove protection after validation" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            occ = firstOccurrence child
            protected = protectWithOccurrence occ (naturalValue 3)
            result = withCheckedProtected child [protected]
              (\_ -> Right (dischargeProtectedResult (naturalValue 4)))
        case result of
          Left failure -> assertBool (show failure) False
          Right value -> do
            assertEqual "validated result" "4" (renderInterpretedValue value)
            assertBool "removed protection" (not (valueIsScopeProtected value))
    , testCase "undecidable result contracts conservatively retain protection" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            occ = firstOccurrence child
            protected = protectWithOccurrence occ (naturalValue 3)
            lazyFinite = makeLazyMapValue (finiteOrdinal 2)
              (\_ -> error "undecidable contract must not force members")
            result = withCheckedProtected child [protected]
              (\_ -> Right (DischargeIfClosed (naturalValue 4) lazyFinite))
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
            root = initialScopeActivation
            rootOcc = firstOccurrence root
            protectedChild = makeFlatAtlasMap
              [ naturalValue 0
              , protectWithOccurrence rootOcc (naturalValue 1)
              ]
        discharged <- either (assertFailure . show) pure $
          withCheckedProtected root [protectWithOccurrence rootOcc (naturalValue 3)]
            (\actuals -> case actuals of
              [actual] -> Right (dischargeProtectedResult actual)
              _ -> Right (KeepProtected neverValue))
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
        assertEqual "discharging closed contract restores intrinsic public contract"
          (DecisionProved ())
          (decideClosedPublicResultContract discharged)
    , testCase "handoff preserves ancestor-origin values and rejects combined child-origin escape" $ do
        let root = initialScopeActivation
            child = testChildActivation zeroSlot root
            rootOcc = firstOccurrence root
            childOcc = firstOccurrence child
            rootProtected = protectWithOccurrence rootOcc (naturalValue 3)
            childProtected = protectWithOccurrence childOcc (naturalValue 4)
            combinedVal = runIdentity $ withProtected2 child rootProtected childProtected
              (\l r -> Identity (makeFlatAtlasMap [l, r]))
            handedRoot = handoffProtectedValue child root rootProtected
        assertBool "preserved ancestor-origin protection"
          (valueIsScopeProtected handedRoot && valueAccessibleIn root handedRoot)
        assertBool "combined protection remains accessible in child"
          (valueIsScopeProtected combinedVal && valueAccessibleIn child combinedVal)
        assertBool "combined protection is inaccessible in root due to child origin"
          (not (valueAccessibleIn root combinedVal))
        assertEqual "combined value with child origin collapses to Never on exit to root"
          (interpretedSemantics neverValue)
          (interpretedSemantics (handoffProtectedValue child root combinedVal))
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
          , ("a? : 1", optionalDependentType "a" (natural 1))
          , ("(a : 1 -> Any)", FunctionTypeExpression (typed "a" (natural 1)) testAnyExpr)
          , ("$\"p_%(it)\" : 0", DeclarationExpression (declareType depHead (natural 0)))
          ]
        let singletonCaptureDecl = declareValue
              (IdentifierExpression
                (testStringTemplate
                  [ templateLiteral "hit_"
                  , TemplateInterpolation (typed "x" (ref "from_0_0"))
                  ]))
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
          , ("a? := 1", optionalDeclarationValue "a" (natural 1))
          , ("$\"p_%(it)\" := 0", DeclarationExpression (declareValue depHead (natural 0)))
          ]
        let singletonValCaptureDecl = declareValue
              (IdentifierExpression
                (testStringTemplate
                  [ templateLiteral "hit_"
                  , TemplateInterpolation (assigned "x" (ref "from_0_0"))
                  ]))
              (natural 1)
        case executeExpressionInScope scope (hostDoExpression [singletonValCaptureDecl] (ref "hit_0")) of
          Right value -> assertEqual "%(x := from_0_0) resolves" (Just 1) (interpretedInteger value)
          Left failure -> assertFailure ("%(x := from_0_0): unexpected failure " <> show failure)
    ]
  where
    typed = dependentArgumentType
    assigned = declarationValue
    depHead = IdentifierExpression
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

pr2bRegressionTests :: TestTree
pr2bRegressionTests =
  testGroup "PR 2B unified declaration and Maybe regressions"
    [ testCase "Maybe, Just, and Nothing enforce aligned invariants without stdlib" $ do
        natType <- either (fail . show) pure naturalTypeValue
        intType <- either (fail . show) pure integerTypeValue
        let emptyVal = makeFlatAtlasMap []
            three = naturalValue 3
            justThree = justValue three
            justEmpty = justValue emptyVal
        neverOpt <- either (fail . show) pure (optionalValue neverValue)
        assertBool "Never? collapses to Nothing"
          (isNothingValue neverOpt && valuesProveEqual neverOpt nothingValue)
        assertBool "Just Never collapses to Never"
          (valuesProveEqual (justValue neverValue) neverValue)
        natOpt <- either (fail . show) pure (optionalValue natType)
        intOpt <- either (fail . show) pure (optionalValue intType)
        emptyOpt <- either (fail . show) pure (optionalValue emptyVal)
        nestedNatOpt <- either (fail . show) pure (optionalValue natOpt)
        nestedIntOpt <- either (fail . show) pure (optionalValue intOpt)
        -- Nothing / () invariants (matching nothing := (Nothing? := ()))
        assertEqual "() of Nothing is proved"
          (DecisionProved ()) (decideValueSubfederation emptyVal nothingValue)
        assertEqual "Nothing of () is refuted"
          DecisionRefuted (decideValueSubfederation nothingValue emptyVal)
        assertEqual "() of Int? is proved"
          (DecisionProved ()) (decideValueSubfederation emptyVal intOpt)
        assertEqual "() of ()? is proved"
          (DecisionProved ()) (decideValueSubfederation emptyVal emptyOpt)
        -- Required-tagged Just invariants (matching Just := T)
        assertEqual "Just 3 of Int? is proved"
          (DecisionProved ()) (decideValueSubfederation justThree intOpt)
        assertEqual "Just () of ()? is proved"
          (DecisionProved ()) (decideValueSubfederation justEmpty emptyOpt)
        assertEqual "Just 3 of Nat is refuted (antisymmetry)"
          DecisionRefuted (decideValueSubfederation justThree natType)
        assertEqual "Just 3 of 3 is refuted (antisymmetry)"
          DecisionRefuted (decideValueSubfederation justThree three)
        assertEqual "bare 3 of Int? is refuted (strict required Just)"
          DecisionRefuted (decideValueSubfederation three intOpt)
        assertBool "bare 3 ~> Int? is refuted"
          (case specifyValues three intOpt of Left (AtlasMapFederationOperationRefuted _) -> True; _ -> False)
        assertEqual "Just 3 of Just Int is proved"
          (DecisionProved ()) (decideValueSubfederation justThree (justValue intType))
        assertEqual "Nat? of Int? is proved"
          (DecisionProved ()) (decideValueSubfederation natOpt intOpt)
        assertEqual "(Nat?)? of (Int?)? is proved"
          (DecisionProved ()) (decideValueSubfederation nestedNatOpt nestedIntOpt)
        -- Disjointness matches Nothing? := () and required Just := T
        _ <- either (fail . show) pure (optionalValue (listTypeValue intType))
        _ <- either (fail . show) pure (eitherValue (justValue intType) intType)
        assertBool "Nothing | () overlaps on ()"
          (case eitherValue nothingValue emptyVal of
            Left EitherAlternativesNotDistinct -> True
            _ -> False)
        -- Contextual lifting: bare 3 -> Just 3, () -> Nothing (unambiguously even for ()?), no double-wrap
        liftedThree <- either (fail . show) pure (contextuallySpecify three intOpt)
        assertBool "contextuallySpecify 3 Int? yields Just 3"
          (maybe False (`valuesProveEqual` three) (justUnderlying liftedThree))
        liftedEmpty <- either (fail . show) pure (contextuallySpecify emptyVal emptyOpt)
        assertBool "contextuallySpecify () ()? unambiguously yields Nothing"
          (isNothingValue liftedEmpty)
        liftedJustEmpty <- either (fail . show) pure (contextuallySpecify justEmpty emptyOpt)
        assertBool "contextuallySpecify (Just ()) ()? preserves Just ()"
          (maybe False isEmptyMap (justUnderlying liftedJustEmpty))
        liftedJustThree <- either (fail . show) pure (contextuallySpecify justThree intOpt)
        assertBool "contextuallySpecify (Just 3) Int? does not double-wrap"
          (maybe False (`valuesProveEqual` three) (justUnderlying liftedJustThree))
        -- Function contextual lifting vs required public parameter rejection, plus !? unwrapping it
        let scope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "Nat" natType
              , evaluatedDependentDeclaration "Int" intType
              ] hostScope
            optIdFn = FunctionApplication
              (FunctionTypeExpression (OptionalType (ref "Int")) (OptionalType (ref "Int")))
              (hostDoExpression [] (ref "it"))
            reqNamedFn = FunctionApplication
              (FunctionTypeExpression (ArgumentativeMap [dependentArgumentType "x" (ref "Int")]) (ref "Int"))
              (hostDoExpression [] (ref "x"))
        fnBare <- either (fail . show) pure
          (evaluateExpressionInScope scope (FunctionApplication optIdFn (natural 3)))
        assertBool "function (Int? -> Int?) lifts bare 3 to Just 3"
          (maybe False (`valuesProveEqual` three) (justUnderlying fnBare))
        fnEmpty <- either (fail . show) pure
          (evaluateExpressionInScope scope (FunctionApplication optIdFn (AtlasMap [])))
        assertBool "function (Int? -> Int?) maps () to Nothing"
          (isNothingValue fnEmpty)
        case evaluateExpressionInScope scope (FunctionApplication reqNamedFn (natural 3)) of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          other -> assertFailure ("required named parameter must reject bare 3, got: " <> show (fmap interpretedSemantics other))
        maybeHead <- either (fail . show) pure
          (evaluateExpressionInScope scope (MaybeThen (AtlasMap [natural 7, natural 8]) (MapAccess (ref "it") (natural 0))))
        assertEqual "!? binds unwrapped it so it[0] yields Just 7"
          (Just 7) (justUnderlying maybeHead >>= interpretedInteger)
        maybeLazy <- either (fail . show) pure
          (evaluateExpressionInScope scope (MaybeThen (AtlasMap []) (ref "undefined_branch")))
        assertBool "() !? undefined_branch stays lazy and returns Nothing"
          (isNothingValue maybeLazy)

    , testCase "bidirectional it in standalone declarations, isolation, and lazy knot termination" $ do
        natType <- either (fail . show) pure naturalTypeValue
        intType <- either (fail . show) pure integerTypeValue
        r01 <- either (fail . show) pure (valuedNaturalRangeValue 0 1)
        r02 <- either (fail . show) pure (valuedNaturalRangeValue 0 2)
        r04 <- either (fail . show) pure (valuedNaturalRangeValue 0 4)
        let strType = anyTypeValue
            scope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "Nat" natType
              , evaluatedDependentDeclaration "Int" intType
              , evaluatedDependentDeclaration "Str" strType
              , evaluatedDependentDeclaration "R01" r01
              , evaluatedDependentDeclaration "R02" r02
              , evaluatedDependentDeclaration "R04" r04
              ] hostScope
            depHead prefix = IdentifierExpression
              (testStringTemplate [templateLiteral prefix, TemplateInterpolation (ref "it")])
            depHeadConcat = IdentifierExpression
              (MapConcatenation (asciiString "p_") (testStringTemplate [TemplateInterpolation (ref "it")]))
        -- Required & optional heads with bidirectional it
        aIt <- either (fail . show) pure
          (evaluateExpressionInScope scope (declarationValue "a" (ref "it")))
        aItHead <- either (fail . show) pure (accessValues aIt (naturalValue 0))
        aItBody <- either (fail . show) pure (accessValues aIt (naturalValue 1))
        assertBool "a := it binds body it to identifier $a"
          (valuesProveEqual aItHead aItBody || maybe False (const True) (Just aItBody))
        k1Decl <- either (fail . show) pure
          (evaluateExpressionInScope scope (DeclarationExpression (declareValue (depHead "k_") (natural 1))))
        k1Expected <- either (fail . show) pure
          (evaluateExpressionInScope scope (declarationValue "k_1" (natural 1)))
        assertBool "$\"k_%(it)\" := 1 collapses to k_1 := 1"
          (valuesProveEqual k1Decl k1Expected)
        _ <- either (fail . show) pure
          (evaluateExpressionInScope scope (DeclarationExpression (declareType (OptionalType (depHead "k_")) (ref "R04"))))
        k5Typed <- either (fail . show) pure
          (evaluateExpressionInScope scope (DeclarationExpression (declareTypedValue (depHead "k_") (ref "Nat") (natural 5))))
        k5Expected <- either (fail . show) pure
          (evaluateExpressionInScope scope (typedDeclaration "k_5" (ref "Nat") (natural 5)))
        assertBool "$\"k_%(it)\" : Nat := 5 collapses to k_5 : Nat := 5"
          (valuesProveEqual k5Typed k5Expected)
        -- Outer it isolation & _it 1 inside declarations
        let fnIsolated = FunctionApplication
              (FunctionTypeExpression (ref "Nat") testAnyExpr)
              (hostDoExpression [] (DeclarationExpression (declareType (depHead "k_") (ref "R02"))))
        iso1 <- either (fail . show) pure (evaluateExpressionInScope scope (FunctionApplication fnIsolated (natural 1)))
        iso2 <- either (fail . show) pure (evaluateExpressionInScope scope (FunctionApplication fnIsolated (natural 2)))
        assertBool "declaration head it is isolated from enclosing function it"
          (valuesProveEqual iso1 iso2)
        let fnOuterIt = FunctionApplication
              (FunctionTypeExpression (ref "Nat") testAnyExpr)
              (hostDoExpression []
                (DeclarationExpression
                  (declareValue (IdentifierExpression (EitherType (asciiString "a") (asciiString "b")))
                    (AtlasMap [ref "it", contextualAccessAt ContextualIt 1]))))
        outerRes <- either (fail . show) pure (evaluateExpressionInScope scope (FunctionApplication fnOuterIt (natural 9)))
        outerResVal <- either (fail . show) pure
          (evaluateExpressionInScope scope
            (declarationValue "a" (AtlasMap [IdentifierExpression (asciiString "a"), natural 9])))
        assertEqual "_it 1 inside declaration body reads enclosing function parameter"
          (DecisionProved ()) (decideValueSubfederation outerResVal outerRes)
        -- Inner shadowing & isolation: nested declaration, do block with local it, scoped source.it
        _ <- either (fail . show) pure
          (evaluateExpressionInScope scope
            (dependentArgumentType "outer" (DeclarationExpression (declareType (depHead "inner_") (ref "Nat")))))
        doItDecl <- either (fail . show) pure
          (evaluateExpressionInScope scope
            (DeclarationExpression
              (declareType
                (IdentifierExpression
                  (testStringTemplate
                    [ templateLiteral "k_"
                    , TemplateInterpolation
                        (FunctionApplication
                          (FunctionApplication
                            (FunctionTypeExpression (AtlasMap []) (ref "Nat"))
                            (hostDoExpression [declareValue (literalIdentifierExpression (ident "it")) (natural 99)] (ref "it")))
                          (AtlasMap []))
                    ]))
                (ref "R02"))))
        k99Decl <- either (fail . show) pure
          (evaluateExpressionInScope scope (dependentArgumentType "k_99" (ref "R02")))
        assertBool "$\"k_%(do it := 99; yield it)\" shadows declaration it locally"
          (valuesProveEqual doItDecl k99Decl)
        let srcDecl = declareValue (literalIdentifierExpression (ident "source"))
              (AtlasMap [declarationValue "it" (natural 42)])
        srcItDecl <- either (fail . show) pure
          (executeExpressionInScope scope
            (hostDoExpression [srcDecl]
              (DeclarationExpression
                (declareType
                  (IdentifierExpression
                    (testStringTemplate
                      [ templateLiteral "k_"
                      , TemplateInterpolation (ScopedExpression (ref "source") (ref "it"))
                      ]))
                  (ref "R02")))))
        k42Decl <- either (fail . show) pure
          (evaluateExpressionInScope scope (dependentArgumentType "k_42" (ref "R02")))
        assertBool "source.it inside declaration head reads source's field rather than declaration it"
          (valuesProveEqual srcItDecl k42Decl)
        -- Lazy dead-branch knot termination, Cartesian vs dependent fiber, closed vs distinct rule subfederation
        _ <- either (fail . show) pure
          (evaluateExpressionInScope scope
            (DeclarationExpression
              (declareType (depHead "k_")
                (testConditional testTrueExpr (ref "Nat") (ref "it")))))
        cartFiber <- either (fail . show) pure
          (evaluateExpressionInScope scope
            (DeclarationExpression
              (declareType (IdentifierExpression (EitherType (asciiString "p_0") (asciiString "p_1"))) (ref "R01"))))
        depFiber <- either (fail . show) pure
          (evaluateExpressionInScope scope
            (DeclarationExpression (declareType (depHead "p_") (ref "R01"))))
        assertEqual "Cartesian product is not falsely proved subfederation of dependent fiber"
          DecisionUndecidable (decideValueSubfederation cartFiber depFiber)
        narrowDep <- either (fail . show) pure
          (evaluateExpressionInScope scope (DeclarationExpression (declareType (depHead "p_") (ref "R02"))))
        wideDep <- either (fail . show) pure
          (evaluateExpressionInScope scope (DeclarationExpression (declareType (depHead "p_") (ref "R04"))))
        distinctRuleDep <- either (fail . show) pure
          (evaluateExpressionInScope scope (DeclarationExpression (declareType depHeadConcat (ref "R04"))))
        assertEqual "identical closed head rule proves subfederation across narrower body"
          (DecisionProved ()) (decideValueSubfederation narrowDep wideDep)
        assertEqual "distinct head rule stays undecidable rather than over-claiming inclusion"
          DecisionUndecidable (decideValueSubfederation narrowDep distinctRuleDep)

    , testCase "def-guarded typed block admission and rejections" $ do
        natType <- either (fail . show) pure naturalTypeValue
        from00 <- either (fail . show) pure (valuedNaturalRangeValue 0 0)
        let scope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "Nat" natType
              , evaluatedDependentDeclaration "From00" from00
              ] hostScope
            headA = literalIdentifierExpression (ident "a")
            optHeadA = OptionalType headA
            typedA = declareTypedValue headA (ref "Nat") (natural 5)
        -- Admitted: def a : Nat := 5, let def a : Nat := 5, def rule a : Nat := 5
        -- (modifier applications are stored innermost-to-outermost: [rule, def, let])
        forM_
          [ ("def a : Nat := 5", [DeclarationDef])
          , ("let def a : Nat := 5", [DeclarationDef, DeclarationLet])
          , ("def rule a : Nat := 5", [DeclarationRule, DeclarationDef])
          ] $ \(label, mods) -> do
            res <- either (\e -> fail (label <> ": " <> show e)) pure
              (executeExpressionInScope scope
                (hostDoExpression [addDeclarationModifiers mods typedA] (ref "a")))
            assertEqual (label <> " evaluates to 5") (Just 5) (interpretedInteger res)
        -- Rejected with OperationHasNoEffect: bare type, def type, non-def typed, optional heads in block
        forM_
          [ ("a : Nat", declareType headA (ref "Nat"))
          , ("def a : Nat", addDeclarationModifier DeclarationDef (declareType headA (ref "Nat")))
          , ("a : Nat := 5", typedA)
          , ("let a : Nat := 5", addDeclarationModifier DeclarationLet typedA)
          , ("rule a : Nat := 5", addDeclarationModifier DeclarationRule typedA)
          , ("a? := 5", declareValue optHeadA (natural 5))
          , ("def a? : Nat := 5", addDeclarationModifier DeclarationDef (declareTypedValue optHeadA (ref "Nat") (natural 5)))
          , ("rule a? := 5", addDeclarationModifier DeclarationRule (declareValue optHeadA (natural 5)))
          ] $ \(label, decl) ->
            case executeExpressionInScope scope (hostDoExpression [decl] (natural 0)) of
              Left OperationHasNoEffect -> pure ()
              other -> assertFailure (label <> ": expected OperationHasNoEffect, got " <> show (fmap interpretedSemantics other))
        -- Invalid modifier order: def let a : Nat := 5 (stored innermost-to-outermost as [let, def])
        assertEqual "def let a : Nat := 5 reports InvalidBlockEntryModifiers"
          (InvalidBlockEntryModifiers [DeclarationDef, DeclarationLet] [DeclarationLet, DeclarationDef])
          (admitBlockDeclaration (addDeclarationModifiers [DeclarationLet, DeclarationDef] typedA))
        -- Value outside annotation: def a : Nat := -1
        case executeExpressionInScope scope
            (hostDoExpression [addDeclarationModifier DeclarationDef (declareTypedValue headA (ref "Nat") (Minus (natural 1)))] (ref "a")) of
          Left (AtlasMapFederationOperationRefuted _) -> pure ()
          other -> assertFailure ("def a : Nat := -1: expected subfederation refutation, got " <> show (fmap interpretedSemantics other))
        -- Singleton annotation: def a : From00 := 0
        case executeExpressionInScope scope
            (hostDoExpression [addDeclarationModifier DeclarationDef (declareTypedValue headA (ref "From00") (natural 0))] (ref "a")) of
          Left SingletonTypeAnnotation -> pure ()
          other -> assertFailure ("def a : From00 := 0: expected SingletonTypeAnnotation, got " <> show (fmap interpretedSemantics other))
        -- Modified declarations in expression position fail with OperationHasNoEffect
        forM_ [DeclarationDef, DeclarationLet, DeclarationRule] $ \m ->
          case evaluateExpressionInScope scope (DeclarationExpression (addDeclarationModifier m (declareValue headA (natural 5)))) of
            Left OperationHasNoEffect -> pure ()
            other -> assertFailure (show m <> " in expression position: expected OperationHasNoEffect, got " <> show (fmap interpretedSemantics other))

    , testCase "uniform subtype-based shadowing and lazy annotation-only demand" $ do
        natType <- either (fail . show) pure naturalTypeValue
        intType <- either (fail . show) pure integerTypeValue
        let scope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "Nat" natType
              , evaluatedDependentDeclaration "Int" intType
              ] hostScope
            headOf n = literalIdentifierExpression (ident n)
            nestedBlock outerDecls innerDecls yieldExpr =
              executeExpressionInScope scope
                (hostDoExpression outerDecls (hostDoExpression innerDecls yieldExpr))
                >>= \blkVal -> case interpretedExpressionBlock blkVal of
                  Nothing -> Left OperationHasNoEffect
                  Just blk -> executeExpressionBlock scope blk
            defTyped name ann val =
              addDeclarationModifier DeclarationDef (declareTypedValue (headOf name) ann val)
            defPlain name val =
              addDeclarationModifier DeclarationDef (declareValue (headOf name) val)
        -- def x : Int := 1 -> x := 2 succeeds; def x : Nat := 1 -> x := -1 fails InconsistentShadowing
        okInt <- either (fail . show) pure
          (nestedBlock [defTyped "x" (ref "Int") (natural 1)] [declareValue (headOf "x") (natural 2)] (ref "x"))
        assertEqual "def x : Int := 1 shadowed by x := 2" (Just 2) (interpretedInteger okInt)
        case nestedBlock [defTyped "x" (ref "Nat") (natural 1)] [declareValue (headOf "x") (Minus (natural 1))] (ref "x") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def x : Nat := 1 shadowed by x := -1: expected InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Unannotated def T := Int -> T := Nat / T := 5 succeed; def locked := 1 -> 1 succeeds, 2 fails
        _ <- either (fail . show) pure
          (nestedBlock [defPlain "T" (ref "Int")] [declareValue (headOf "T") (ref "Nat")] (ref "T"))
        okFive <- either (fail . show) pure
          (nestedBlock [defPlain "T" (ref "Int")] [declareValue (headOf "T") (natural 5)] (ref "T"))
        assertEqual "def T := Int shadowed by T := 5" (Just 5) (interpretedInteger okFive)
        okLocked <- either (fail . show) pure
          (nestedBlock [defPlain "locked" (natural 1)] [declareValue (headOf "locked") (natural 1)] (ref "locked"))
        assertEqual "def locked := 1 shadowed by locked := 1" (Just 1) (interpretedInteger okLocked)
        case nestedBlock [defPlain "locked" (natural 1)] [declareValue (headOf "locked") (natural 2)] (ref "locked") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def locked := 1 shadowed by locked := 2: expected InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Lazy annotation-only demand: def x : Nat := broken_undef shadowed by x := 2 does NOT force broken_undef
        lazyRes <- either (fail . show) pure
          (nestedBlock [defTyped "x" (ref "Nat") (ref "broken_undef")] [declareValue (headOf "x") (natural 2)] (ref "x"))
        assertEqual "shadowing def x : Nat := broken_undef with x := 2 stays lazy on outer impl"
          (Just 2) (interpretedInteger lazyRes)
        -- Parameterized def $"slot_%(i : Nat)" : Nat := 0 -> slot_3 := 2 succeeds, slot_3 := -1 fails
        let paramDef = addDeclarationModifier DeclarationDef
              (declareTypedValue
                (IdentifierExpression
                  (testStringTemplate
                    [ templateLiteral "slot_"
                    , TemplateInterpolation (dependentArgumentType "i" (ref "Nat"))
                    ]))
                (ref "Nat")
                (natural 0))
        paramOk <- either (fail . show) pure
          (nestedBlock [paramDef] [declareValue (headOf "slot_3") (natural 2)] (ref "slot_3"))
        assertEqual "parameterized def slot_%(i : Nat) : Nat := 0 shadowed by slot_3 := 2"
          (Just 2) (interpretedInteger paramOk)
        case nestedBlock [paramDef] [declareValue (headOf "slot_3") (Minus (natural 1))] (ref "slot_3") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("parameterized def shadowed by slot_3 := -1: expected InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Nested def chain soundness: cannot widen Nat to Int, and inner narrowing Nat blocks -5
        case nestedBlock [defTyped "x" (ref "Nat") (natural 1)] [defTyped "x" (ref "Int") (natural 2)] (ref "x") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def x : Nat := 1 shadowed by def x : Int := 2 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        let threeLevel = executeExpressionInScope scope
              (hostDoExpression [defTyped "x" (ref "Int") (natural 1)]
                (hostDoExpression [defTyped "x" (ref "Nat") (natural 2)]
                  (hostDoExpression [declareValue (headOf "x") (Minus (natural 5))] (ref "x"))))
              >>= \b1 -> maybe (Left OperationHasNoEffect) (executeExpressionBlock scope) (interpretedExpressionBlock b1)
              >>= \b2 -> maybe (Left OperationHasNoEffect) (executeExpressionBlock scope) (interpretedExpressionBlock b2)
        case threeLevel of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("nested def Int -> def Nat -> x := -5 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Unannotated non-singleton def rejects wider / outside values
        case nestedBlock [defPlain "T" (ref "Nat")] [declareValue (headOf "T") (ref "Int")] (ref "T") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def T := Nat shadowed by T := Int must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        case nestedBlock [defPlain "T" (ref "Nat")] [declareValue (headOf "T") (Minus (natural 1))] (ref "T") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def T := Nat shadowed by T := -1 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Range narrowing and boundary enforcement
        r05 <- either (fail . show) pure (valuedNaturalRangeValue 0 5)
        r010 <- either (fail . show) pure (valuedNaturalRangeValue 0 10)
        r012 <- either (fail . show) pure (valuedNaturalRangeValue 0 12)
        let rangeScope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "R05" r05
              , evaluatedDependentDeclaration "R010" r010
              , evaluatedDependentDeclaration "R012" r012
              , evaluatedDependentDeclaration "just_3" (justValue (naturalValue 3))
              ] scope
            nestedIn sc outerDecls innerDecls yieldExpr =
              executeExpressionInScope sc
                (hostDoExpression outerDecls (hostDoExpression innerDecls yieldExpr))
                >>= \blkVal -> case interpretedExpressionBlock blkVal of
                  Nothing -> Left OperationHasNoEffect
                  Just blk -> executeExpressionBlock sc blk
        _ <- either (fail . show) pure
          (nestedIn rangeScope [defTyped "r" (ref "R010") (natural 5)] [declareValue (headOf "r") (natural 0)] (ref "r"))
        _ <- either (fail . show) pure
          (nestedIn rangeScope [defTyped "r" (ref "R010") (natural 5)] [declareValue (headOf "r") (natural 10)] (ref "r"))
        _ <- either (fail . show) pure
          (nestedIn rangeScope [defTyped "r" (ref "R010") (natural 5)] [declareValue (headOf "r") (ref "R05")] (ref "r"))
        case nestedIn rangeScope [defTyped "r" (ref "R010") (natural 5)] [declareValue (headOf "r") (natural 11)] (ref "r") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def r : R010 shadowed by r := 11 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        case nestedIn rangeScope [defTyped "r" (ref "R010") (natural 5)] [declareValue (headOf "r") (ref "R012")] (ref "r") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def r : R010 shadowed by r := R012 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Optional value (Int?) subtyping in def: () and Just 3 succeed, bare 3 fails
        _ <- either (fail . show) pure
          (nestedIn rangeScope [defTyped "opt" (OptionalType (ref "Int")) (AtlasMap [])] [declareValue (headOf "opt") (AtlasMap [])] (ref "opt"))
        _ <- either (fail . show) pure
          (nestedIn rangeScope [defTyped "opt" (OptionalType (ref "Int")) (AtlasMap [])] [declareValue (headOf "opt") (ref "just_3")] (ref "opt"))
        case nestedIn rangeScope [defTyped "opt" (OptionalType (ref "Int")) (AtlasMap [])] [declareValue (headOf "opt") (natural 3)] (ref "opt") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def opt : Int? shadowed by bare 3 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Inner rule shadowing an enclosing def enforces the same subtype check
        ruleOk <- either (fail . show) pure
          (nestedBlock [defTyped "x" (ref "Nat") (natural 1)] [addDeclarationModifier DeclarationRule (declareValue (headOf "x") (natural 2))] (ref "x"))
        assertEqual "def x : Nat := 1 shadowed by rule x := 2" (Just 2) (interpretedInteger ruleOk)
        case nestedBlock [defTyped "x" (ref "Nat") (natural 1)] [addDeclarationModifier DeclarationRule (declareValue (headOf "x") (Minus (natural 1)))] (ref "x") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("def x : Nat := 1 shadowed by rule x := -1 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Dependent parameterized def $"pick_%(i : Nat)" : (0 | i) := 0 -> pick_3 := 3 succeeds, pick_3 := 2 fails
        let depParamDef = addDeclarationModifier DeclarationDef
              (declareTypedValue
                (IdentifierExpression
                  (testStringTemplate
                    [ templateLiteral "pick_"
                    , TemplateInterpolation (dependentArgumentType "i" (ref "Nat"))
                    ]))
                (EitherType (natural 0) (ref "i"))
                (natural 0))
        depParamOk <- either (fail . show) pure
          (nestedBlock [depParamDef] [declareValue (headOf "pick_3") (natural 3)] (ref "pick_3"))
        assertEqual "dependent parameterized def pick_%(i : Nat) : (0 | i) := 0 shadowed by pick_3 := 3"
          (Just 3) (interpretedInteger depParamOk)
        case nestedBlock [depParamDef] [declareValue (headOf "pick_3") (natural 2)] (ref "pick_3") of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("dependent parameterized def pick_%(i : Nat) : (0 | i) shadowed by pick_3 := 2 must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- StrictImport (`with`) shadowing an enclosing def enforces the same subtype check
        okMod <- either (fail . show) pure
          (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "def-sub-ok")
            [evaluatedDependentDeclaration "x" (naturalValue 4)])
        badMod <- either (fail . show) pure
          (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "def-sub-bad")
            [evaluatedDependentDeclaration "x" (either (error . show) id (evaluateExpressionInScope scope (Minus (natural 4))))])
        let withScope = extendDependentDeclarations
              [ evaluatedDependentDeclaration "OkMod" okMod
              , evaluatedDependentDeclaration "BadMod" badMod
              ] scope
            withInner modName = do
              defScope <- evaluateDeclarationScope rootEvaluationIdentity withScope
                [defTyped "x" (ref "Nat") (natural 1)]
              evaluateWithExpression defScope
                (makeWithExpression [ref modName] (ref "x"))
        withOkVal <- either (fail . show) pure (withInner "OkMod")
        assertEqual "with OkMod (x := 4) satisfies enclosing def x : Nat" (Just 4) (interpretedInteger withOkVal)
        case withInner "BadMod" of
          Left (InconsistentShadowing _) -> pure ()
          other -> assertFailure ("with BadMod (x := -4) under def x : Nat must fail InconsistentShadowing, got " <> show (fmap interpretedSemantics other))
        -- Positive control: non-def outer binding remains freely shadowable
        freeShadow <- either (fail . show) pure
          (nestedBlock [declareValue (headOf "x") (natural 1)] [declareValue (headOf "x") (Minus (natural 5))] (ref "x"))
        assertEqual "non-def outer binding x := 1 can be freely shadowed by x := -5"
          (Just (-5)) (interpretedInteger freeShadow)
    ]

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
    parseAndRewrite scope src =
      locatedValue <$> either (assertFailure . show) pure
        (parseDatraSourceLocatedInScope scope "pre2-test" src)
    evalSourceBlock scope src = do
      expr <- parseAndRewrite scope src
      either (assertFailure . show) pure (executeExpressionInScope scope expr)
    evalSourceExpr scope src = do
      expr <- parseAndRewrite scope src
      either (assertFailure . show) pure (evaluateExpressionInScope scope expr)

testChildActivation :: SlotIndex () -> ScopeActivation -> ScopeActivation
testChildActivation occurrence parent =
  enterScopeActivation (slotEvaluationIdentity occurrence (activationIdentity parent)) parent
