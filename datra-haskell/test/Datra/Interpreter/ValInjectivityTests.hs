{-# LANGUAGE LambdaCase #-}

-- | Stdlib-independent tests for dependent @val@ injectivity, function-owned
-- lazy inverse proofs, coalization boundaries, unified constant numerical
-- analysis, multi-alternative disjointness, laziness, unquoted presentation,
-- canonical round-trips, and operational transparency.
module Datra.Interpreter.ValInjectivityTests
  ( valInjectivityTests
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Datra.TestSupport (renderInterpretedValue)
import DatraHost (datraDeclaration)
import DatraLanguage.AST
  ( DeclarationBranchReference (..)
  , DeclarationModifier (DeclarationDef, DeclarationRule)
  , DependentDeclaration (..)
  , Expression (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , constructDependentArgument
  , literalIdentifierExpression
  )
import DatraOrdinal (finiteOrdinal)
import DatraTypes
import DatraTypes.Evaluation (BlockExecutionResult (..))
import DatraTypes.Lookup (lookupValueFieldName)
import DatraTypes.Scope
  ( DeclarationGroup (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration
  , dependentDeclarationLayerMembers
  )
import Evaluation.Expression (executeExpressionBlock)
import Evaluation.Scope
  ( evaluatedDependentDeclaration
  , extendDependentDeclarations
  , rootScope
  )
import Evaluation.Scope.DependentDeclarations (dependentDeclarationsForValue)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)

valInjectivityTests :: TestTree
valInjectivityTests =
  testGroup "dependent declaration injectivity"
    [ testGroup "proved single-branch declarations and unquoted presentation"
        [ blockRenderedCase "0-capture literal declaration renders its unquoted name"
            [declLit "zero" (nat 0)]
            (ref "zero")
            "zero"
        , blockRenderedCase "0-capture multi-word declaration renders its unquoted phrase"
            [declHead (IdentifierExpressionBody (AtlasMap [str "the", str "answer"])) (nat 42)]
            (ref "the answer")
            "the answer"
        , blockRenderedCase "n-capture declaration over it renders unquoted canonical phrase"
            [declTemplate [tLit "pair ", tCap "_x" IntegerType, tLit " with ", tCap "_y" IntegerType] (ref "it")]
            (ref "pair 1 with 2")
            "pair 1 with 2"
        , blockRenderedCase "n-capture declaration via direct branch application renders canonical phrase"
            [let pairHead = tplHead [tLit "pair ", tCap "_x" IntegerType, tLit " with ", tCap "_y" IntegerType]
             in declHead pairHead (ref "it")]
            (DeclarationBranchApplication
              (DeclarationBranchReference
                (tplHead [tLit "pair ", tCap "_x" IntegerType, tLit " with ", tCap "_y" IntegerType]) 0 Nothing)
              [nat 1, nat 2])
            "pair 1 with 2"
        , testCase "concrete lookup reaches dependent declaration with canonical presentation" $ do
            base <- stdlibFreeScope
            row <- expectBlock base
              [declTemplate [tLit "pair ", tCap "_x" IntegerType, tLit " with ", tCap "_y" IntegerType] (ref "it")]
              (MapAccess (Lookup (str "pair 1 with 2")) (nat 0))
            field <- either (fail . show) pure
              (namedAccessValue row (simpleIdentifierStringText lookupValueFieldName))
            let payload = maybe field id (identifierUnderlyingValue field)
            assertEqual "concrete lookup yields canonical presentation"
              "pair 1 with 2" (renderInterpretedValue payload)
        , blockRenderedCase "tagged assignment declaration is proved injective"
            [declTemplate [tLit "tagged ", tCap "x" IntegerType]
              (MapSpecification
                (DependentArgument (litId "tag") (Just (ref "x")))
                (DependentArgument (litId "tag") (Just IntegerType)))]
            (ref "tagged 9")
            "tagged 9"
        , blockRenderedCase "dependent argument type declaration is proved injective"
            [declTemplate [tLit "typed ", tCap "x" IntegerType]
              (DependentArgument (litId "tag") (Just (ref "x")))]
            (ref "typed 9")
            "typed 9"
        , blockRenderedCase "ordered product declaration is proved injective"
            [declTemplate [tLit "vec ", tCap "x" IntegerType, tLit " ", tCap "y" IntegerType]
              (AtlasMap [ref "x", ref "y"])]
            (ref "vec 3 4")
            "vec 3 4"
        , blockRenderedCase "argumentative product declaration is proved injective"
            [declTemplate [tLit "argpair ", tCap "x" IntegerType, tLit " ", tCap "y" IntegerType]
              (ArgumentativeMap
                [ MapSpecification
                    (DependentArgument (litId "a") (Just (ref "x")))
                    (DependentArgument (litId "a") (Just IntegerType))
                , MapSpecification
                    (DependentArgument (litId "b") (Just (ref "y")))
                    (DependentArgument (litId "b") (Just IntegerType))
                ])]
            (ref "argpair 3 4")
            "argpair 3 4"
        , blockRenderedCase "coalized capture declaration is proved injective"
            [declTemplate [tLit "coal ", tCap "x" IntegerType] (Coalization (ref "x"))]
            (ref "coal 5")
            "coal 5"
        , blockRenderedCase "string template declaration is proved injective"
            [declTemplate [tLit "key ", tCap "x" NaturalType]
              (StringTemplate (tLit "k_" :| [StringTemplateInterpolation (ref "x")]))]
            (ref "key 7")
            "key 7"
        , blockRenderedCase "bounded super-ellipsis range declaration is proved injective"
            [declTemplate [tLit "span ", tCap "a" NaturalType, tLit " to ", tCap "b" NaturalType]
              (SuperEllipsisRange (ref "a") (ref "b"))]
            (ref "span 1 to 5")
            "span 1 to 5"
        , blockRenderedCase "open-upwards super-ellipsis range declaration is proved injective"
            [declTemplate [tLit "up ", tCap "a" NaturalType] (SuperEllipsisRangePlus (ref "a"))]
            (ref "up 3")
            "up 3"
        , blockRenderedCase "open-downwards super-ellipsis range declaration is proved injective"
            [declTemplate [tLit "down ", tCap "b" NaturalType] (SuperEllipsisRangeMinus (ref "b"))]
            (ref "down 3")
            "down 3"
        , blockRenderedCase "composition with an earlier proved declaration is proved injective"
            [ let innerHead = tplHead [tLit "inner ", tCap "_x" IntegerType]
              in declHead innerHead (Addition (ref "_x") (nat 1))
            , let innerRef = DeclarationBranchReference
                    (tplHead [tLit "inner ", tCap "_x" IntegerType]) 0 Nothing
              in declTemplate [tLit "outer ", tCap "y" IntegerType]
                (DeclarationBranchApplication innerRef [ref "y"])
            ]
            (ref "outer 5")
            "outer 5"
        , blockRenderedCase "unused capture over singleton domain is proved injective"
            [declTemplate [tLit "keep ", tCap "x" IntegerType, tLit " ", tCap "u" (ref "range_0_0")]
              (ref "x")]
            (ref "keep 5 0")
            "keep 5 0"
        , blockRenderedCase "finite exhaustive fallback proves non-structural injective body"
            [declTemplate [tLit "sq_pos ", tCap "x" (ref "range_0_3")]
              (Multiplication (ref "x") (ref "x"))]
            (ref "sq_pos 2")
            "sq_pos 2"
        ]
    , testGroup "function-owned lazy inverse proofs and coalization boundary"
        [ blockRenderedCase "uncoalized proved function on declaration RHS succeeds"
            [declLit "inc" (fnUnary "x" IntegerType IntegerType (Addition (ref "x") (nat 1)))
            , declTemplate [tLit "step ", tCap "n" IntegerType] (ref "inc")
            ]
            (ref "step 4")
            "step 4"
        , blockRenderedCase "non-injective function still works normally outside template"
            [ declLit "const0" (fnUnary "x" IntegerType IntegerType (nat 0)) ]
            (FunctionApplication (ref "const0") (nat 5))
            "0"
        , blockErrorCase "non-injective function on declaration RHS reports colliding names and value"
            [ declLit "const0" (fnUnary "x" IntegerType IntegerType (nat 0))
            , declTemplate [tLit "bad ", tCap "n" IntegerType] (ref "const0")
            ]
            (ref "bad 5")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just ("bad 0", "bad 1")) (Just "0") _) -> True
              _ -> False)
        , blockRenderedCase "singleton declaration domain rescues a non-injective function"
            [ declLit "const0" (fnUnary "x" IntegerType IntegerType (nat 0))
            , declTemplate [tLit "only0 ", tCap "n" (ref "range_0_0")] (ref "const0")
            ]
            (ref "only0 0")
            "only0 0"
        , blockErrorCase "coalized function acts as a constant value and collides on open domain"
            [ declTemplate [tLit "fn_val ", tCap "x" IntegerType]
                (Coalization (fnUnary "y" IntegerType IntegerType (ref "y")))
            ]
            (ref "fn_val 1")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just ("fn_val 0", "fn_val 1")) _ _) -> True
              _ -> False)
        , blockRenderedCase "coalized function succeeds on singleton declaration domain"
            [ declTemplate [tLit "fn_one ", tCap "x" (ref "range_0_0")]
                (Coalization (fnUnary "y" IntegerType IntegerType (ref "y")))
            ]
            (ref "fn_one 0")
            "fn_one 0"
        ]
    , testGroup "unified constant-operand numerical rules"
        [ blockRenderedCase "unary negation declaration is proved injective"
            [declTemplate [tLit "neg ", tCap "x" IntegerType] (Minus (ref "x"))]
            (ref "neg 4")
            "neg 4"
        , blockRenderedCase "constant addition declaration is proved injective"
            [declTemplate [tLit "plus5 ", tCap "x" IntegerType] (Addition (ref "x") (nat 5))]
            (ref "plus5 4")
            "plus5 4"
        , blockRenderedCase "constant subtraction from constant declaration is proved injective"
            [declTemplate [tLit "sub5 ", tCap "x" IntegerType] (Subtraction (nat 5) (ref "x"))]
            (ref "sub5 4")
            "sub5 4"
        , blockRenderedCase "nonzero constant multiplication declaration is proved injective"
            [declTemplate [tLit "dbl ", tCap "x" IntegerType] (Multiplication (nat 2) (ref "x"))]
            (ref "dbl 4")
            "dbl 4"
        , blockRenderedCase "exponent 1 declaration is proved injective"
            [declTemplate [tLit "pow1 ", tCap "x" IntegerType] (Exponentiation (ref "x") (nat 1))]
            (ref "pow1 4")
            "pow1 4"
        , blockErrorCase "multiplying Int capture by 0 reports collision"
            [declTemplate [tLit "z ", tCap "x" IntegerType] (Multiplication (ref "x") (nat 0))]
            (ref "z 3")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just ("z 0", "z 1")) (Just "0") _) -> True
              _ -> False)
        , blockErrorCase "raising Int capture to 0 reports collision"
            [declTemplate [tLit "p0 ", tCap "x" IntegerType] (Exponentiation (ref "x") (nat 0))]
            (ref "p0 3")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just ("p0 0", "p0 1")) (Just "1") _) -> True
              _ -> False)
        , blockRenderedCase "multiplying singleton capture by 0 succeeds"
            [declTemplate [tLit "z_one ", tCap "x" (ref "range_0_0")]
              (Multiplication (ref "x") (nat 0))]
            (ref "z_one 0")
            "z_one 0"
        , blockErrorCase "multiplying IntLimit capture by 0 reports NumericalOperationImpossible"
            [declTemplate [tLit "inf_mul ", tCap "x" (ref "IntLimit")]
              (Multiplication (ref "x") (nat 0))]
            (ref "inf_mul 3")
            (\case
              NumericalOperationImpossible _ _ -> True
              _ -> False)
        , blockErrorCase "adding Infinity to IntLimit capture reports NumericalOperationImpossible"
            [declTemplate [tLit "inf_add ", tCap "x" (ref "IntLimit")]
              (Addition (ref "x") (ref "Infinity"))]
            (ref "inf_add 3")
            (\case
              NumericalOperationImpossible _ _ -> True
              _ -> False)
        , blockErrorCase "open non-invertible x * x reports undecidable injectivity"
            [declTemplate [tLit "open_sq ", tCap "x" IntegerType]
              (Multiplication (ref "x") (ref "x"))]
            (ref "open_sq 3")
            (\case
              NonInjectiveDeclaration (DeclarationInjectivityUndecidable _) -> True
              _ -> False)
        , blockErrorCase "finite non-injective x * x on (-2)..2 reports collision"
            [declTemplate [tLit "sq_signed ", tCap "x" (ref "irange_m2_2")]
              (Multiplication (ref "x") (ref "x"))]
            (ref "sq_signed 2")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just (_, _)) (Just _) _) -> True
              _ -> False)
        ]
    , testGroup "multi-alternative declarations and unrecovered captures"
        [ blockRenderedCase "multi-alternative declaration with disjoint unnamed numeric ranges succeeds"
            [ declHead
                (IdentifierExpressionBody
                  (EitherType
                    (tplExpr [tLit "pos ", tUnnamed (ref "irange_up_1")])
                    (tplExpr [tLit "neg ", tUnnamed (ref "irange_down_m1")])))
                (ref "it")
            ]
            (ref "pos 4")
            "pos 4"
        , blockErrorCase "multi-alternative declaration with overlapping numeric ranges reports collision"
            [ declHead
                (IdentifierExpressionBody
                  (EitherType
                    (tplExpr [tLit "low ", tUnnamed (ref "range_0_5")])
                    (tplExpr [tLit "high ", tUnnamed (ref "range_3_8")])))
                (ref "it")
            ]
            (ref "low 1")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just (leftName, rightName)) (Just _) _) ->
                  leftName /= rightName
              _ -> False)
        , blockErrorCase "same-branch unused capture over non-singleton domain reports collision"
            [declTemplate [tLit "drop ", tCap "x" IntegerType, tLit " ", tCap "y" IntegerType]
              (ref "x")]
            (ref "drop 2 3")
            (\case
              NonInjectiveDeclaration
                (DeclarationValueCollision (Just ("drop 0 0", "drop 0 1")) (Just "0") _) -> True
              _ -> False)
        ]
    , testGroup "rule opt-out for non-injectivity and transparent presentation"
        [ blockRenderedCase "rule literal declaration does not own canonical presentation"
            [ruleLit "zero" (nat 0)]
            (ref "zero")
            "0"
        , blockRenderedCase "rule template opts out of injectivity and preserves underlying value presentation"
            [ruleTemplate [tLit "const ", tCap "x" IntegerType] (nat 1)]
            (ref "const 42")
            "1"
        , blockRenderedCase "rule template over open x * x succeeds without injectivity proof"
            [ruleTemplate [tLit "sq ", tCap "x" IntegerType] (Multiplication (ref "x") (ref "x"))]
            (ref "sq 3")
            "9"
        ]
    , testGroup "laziness and deferred proof demand"
        [ blockRenderedCase "unused colliding and undecidable declarations do not fail sibling evaluation"
            [ declTemplate [tLit "bad ", tCap "x" IntegerType] (Multiplication (ref "x") (nat 0))
            , declTemplate [tLit "undec ", tCap "x" IntegerType] (Multiplication (ref "x") (ref "x"))
            , declTemplate [tLit "ok ", tCap "x" IntegerType] (Addition (ref "x") (nat 1))
            ]
            (ref "ok 10")
            "ok 10"
        , blockRenderedCase "constructing contextual this does not force unrelated non-injective declarations"
            [ declTemplate [tLit "bad ", tCap "x" IntegerType] (Multiplication (ref "x") (nat 0))
            , ruleLit "good" (nat 42)
            ]
            (ScopedExpression (ref "this") (ref "good"))
            "42"
        ]
    , testGroup "canonical round-trip, operational transparency, shadowing, and optionals"
        [ testCase "canonical evidence round-trips 0-capture, transfinite n-capture, and function-RHS declarations" $ do
            base <- stdlibFreeScope
            valFamily <- expectBlock base
              [ declLit "zero" (nat 0)
              , declTemplate [tLit "step ", tCap "x" IntegerType] (Addition (ref "x") (nat 1))
              , declLit "inc" (fnUnary "x" IntegerType IntegerType (Addition (ref "x") (nat 1)))
              , declTemplate [tLit "fnstep ", tCap "n" IntegerType] (ref "inc")
              ]
              (ref "this")
            group <- either (fail . show) pure (dependentDeclarationsForValue valFamily)
            case group of
              AdmittedDeclarations [(_, zeroEv), (_, stepEv), _, (_, fnStepEv)] -> do
                zeroCanon <- maybe (assertFailure "missing zero canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence zeroEv)
                stepCanon <- maybe (assertFailure "missing step canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence stepEv)
                fnStepCanon <- maybe (assertFailure "missing fnstep canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence fnStepEv)
                let recoverInt canon name =
                      case canonicalRecoverValue canon name of
                        Right (DecisionProved v) -> Right (interpretedInteger v)
                        Right DecisionRefuted -> Left "refuted"
                        Right DecisionUndecidable -> Left "undecidable"
                        Left err -> Left (show err)
                assertEqual "present 0 recovers zero"
                  (Right (DecisionProved "zero"))
                  (canonicalPresentValue zeroCanon (integerValue 0))
                assertEqual "recover zero yields 0"
                  (Right (Just 0))
                  (recoverInt zeroCanon "zero")
                assertEqual "present 1000001 recovers step 1000000 without enumeration"
                  (Right (DecisionProved "step 1000000"))
                  (canonicalPresentValue stepCanon (integerValue 1000001))
                assertEqual "recover step 1000000 yields 1000001"
                  (Right (Just 1000001))
                  (recoverInt stepCanon "step 1000000")
                assertEqual "present 5 recovers fnstep 4 via function inverse proof"
                  (Right (DecisionProved "fnstep 4"))
                  (canonicalPresentValue fnStepCanon (integerValue 5))
                assertEqual "recover fnstep 4 yields 5"
                  (Right (Just 5))
                  (recoverInt fnStepCanon "fnstep 4")
              _ -> assertFailure "expected admitted declarations in this"
        , testCase "operational equality, specification (~>), reverse specification (<~), and subfederation (of) ignore canonical envelope" $ do
            base <- stdlibFreeScope
            step4 <- expectBlock base
              [declTemplate [tLit "step ", tCap "x" IntegerType] (Addition (ref "x") (nat 1))]
              (ref "step 4")
            intType <- either (fail . show) pure integerTypeValue
            specFive <- expectBlock base [] (MapSpecification (nat 5) IntegerType)
            assertEqual "step 4 renders canonically" "step 4" (renderInterpretedValue step4)
            assertBool "step 4 carries canonical witness"
              (maybe False (const True) (interpretedCanonicalValueWitness step4))
            eqRes <- either (fail . show) pure (equalValues step4 (integerValue 5))
            assertEqual "step 4 = 5 is true" (Just True) (either (const Nothing) Just (booleanCondition eqRes))
            specFwd <- expectBlock base
              [declTemplate [tLit "step ", tCap "x" IntegerType] (Addition (ref "x") (nat 1))]
              (MapSpecification (ref "step 4") IntegerType)
            specFwdEq <- either (fail . show) pure (equalValues specFwd specFive)
            assertEqual "(step 4 ~> Int) = (5 ~> Int)" (Just True)
              (either (const Nothing) Just (booleanCondition specFwdEq))
            specRev <- expectBlock base
              [declTemplate [tLit "step ", tCap "x" IntegerType] (Addition (ref "x") (nat 1))]
              (ReverseMapSpecification IntegerType (ref "step 4"))
            specRevEq <- either (fail . show) pure (equalValues specRev specFive)
            assertEqual "(Int <~ step 4) = (5 ~> Int)" (Just True)
              (either (const Nothing) Just (booleanCondition specRevEq))
            subRes <- either (fail . show) pure (subfederationValues step4 intType)
            assertEqual "step 4 of Int is true" (Just True) (either (const Nothing) Just (booleanCondition subRes))
        , testCase "optional value (T?) and optional name (a? : T) work separately with dependent declaration" $ do
            base <- stdlibFreeScope
            let optValDecl = declTemplate [tLit "optval ", tCap "x" IntegerType]
                  (MapSpecification (ref "x") (OptionalType IntegerType))
            optVal <- expectBlock base [optValDecl] (ref "optval 3")
            optIntType <- expectBlock base [] (OptionalType IntegerType)
            plainOptThree <- expectBlock base [] (MapSpecification (nat 3) (OptionalType IntegerType))
            assertEqual "optval 3 renders canonically" "optval 3" (renderInterpretedValue optVal)
            optValEq <- either (fail . show) pure (equalValues optVal plainOptThree)
            assertEqual "(optval 3) = (3 ~> Int?)" (Just True)
              (either (const Nothing) Just (booleanCondition optValEq))
            optValSub <- either (fail . show) pure (subfederationValues optVal optIntType)
            assertEqual "(optval 3) of Int? is true" (Just True)
              (either (const Nothing) Just (booleanCondition optValSub))
            optValThis <- expectBlock base [optValDecl] (ref "this")
            optValGroup <- either (fail . show) pure (dependentDeclarationsForValue optValThis)
            case optValGroup of
              AdmittedDeclarations [(_, optValEv)] -> do
                optValCanon <- maybe (assertFailure "missing optval canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence optValEv)
                assertEqual "present (3 ~> Int?) recovers optval 3 via specificationSlotInverter"
                  (Right (DecisionProved "optval 3"))
                  (canonicalPresentValue optValCanon plainOptThree)
              _ -> assertFailure "expected admitted optval declaration"
            let optNameSchema = constructDependentArgument (litId "a") True (Just IntegerType) Nothing
            optName <- expectBlock base
              [declTemplate [tLit "optname ", tCap "x" IntegerType]
                (MapSpecification
                  (MapSpecification
                    (DependentArgument (litId "a") (Just (ref "x")))
                    (DependentArgument (litId "a") (Just IntegerType)))
                  optNameSchema)]
              (ref "optname 4")
            assertEqual "optname 4 renders canonically" "optname 4" (renderInterpretedValue optName)
            optNameTarget <- expectBlock base [] optNameSchema
            subRes <- either (fail . show) pure (subfederationValues optName optNameTarget)
            assertEqual "optname 4 of (a? : Int) is true" (Just True)
              (either (const Nothing) Just (booleanCondition subRes))
        , testCase "rule alias preserves canonical presentation and non-rule declaration replaces envelope" $ do
            base <- stdlibFreeScope
            pairVal <- expectBlock base
              [ declTemplate [tLit "step ", tCap "x" IntegerType] (Addition (ref "x") (nat 1))
              , ruleLit "alias" (ref "step 4")
              , declLit "renamed" (ref "alias")
              ]
              (AtlasMap [ref "alias", ref "renamed"])
            first <- either (fail . show) pure
              (interpretedMapValueAtChecked (interpretedMap pairVal) (finiteOrdinal 0)
                >>= maybe (Left (UnknownIdentifier "missing0")) Right)
            second <- either (fail . show) pure
              (interpretedMapValueAtChecked (interpretedMap pairVal) (finiteOrdinal 1)
                >>= maybe (Left (UnknownIdentifier "missing1")) Right)
            assertEqual "rule alias retains step 4 presentation" "step 4" (renderInterpretedValue first)
            assertEqual "outer declaration replaces canonical envelope" "renamed" (renderInterpretedValue second)
            assertEqual "both have semantic integer 5" (Just 5, Just 5)
              (interpretedInteger first, interpretedInteger second)
        , testCase "consistent def shadowing preserves canonical declaration behavior" $ do
            base <- stdlibFreeScope
            outer <- either (fail . show) pure
              (executeExpressionBlock base []
                (EvaluatedExpressionBlock
                  (makeExpressionBlock []
                    [ DependentDeclaration
                        (tplHead [tLit "step ", tCap "x" IntegerType])
                        [DeclarationDef]
                        (Addition (ref "x") (nat 1))
                    ]
                    (nat 0))
                  (scopeInputs base)
                  []))
            val <- either (\err -> assertFailure ("unexpected failure: " <> show err)) pure
              (blockExecutionValue <$> executeExpressionBlock (blockExecutionCompletedScope outer) []
                (EvaluatedExpressionBlock
                  (makeExpressionBlock []
                    [ declTemplate [tLit "step ", tCap "x" IntegerType] (Addition (ref "x") (nat 1)) ]
                    (ref "step 4"))
                  (scopeInputs base)
                  []))
            assertEqual "consistent def shadowing succeeds" (Just 5) (interpretedInteger val)
            assertEqual "shadowing declaration retains canonical presentation" "step 4" (renderInterpretedValue val)
        , testCase "multi-alternative and primitive range declarations round-trip witnesses and refute out-of-image probes" $ do
            base <- stdlibFreeScope
            valFamily <- expectBlock base
              [ declHead
                  (IdentifierExpressionBody
                    (EitherType
                      (tplExpr [tLit "pos ", tUnnamed (ref "irange_up_1")])
                      (tplExpr [tLit "neg ", tUnnamed (ref "irange_down_m1")])))
                  (ref "it")
              , declTemplate [tLit "span ", tCap "a" NaturalType, tLit " to ", tCap "b" NaturalType]
                  (SuperEllipsisRange (ref "a") (ref "b"))
              ]
              (ref "this")
            rangeVal <- expectBlock base [] (SuperEllipsisRange (nat 1) (nat 5))
            group <- either (fail . show) pure (dependentDeclarationsForValue valFamily)
            case group of
              AdmittedDeclarations [(_, signEv), (_, spanEv)] -> do
                signCanon <- maybe (assertFailure "missing sign canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence signEv)
                spanCanon <- maybe (assertFailure "missing span canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence spanEv)
                assertEqual "present 4 selects pos branch"
                  (Right (DecisionProved "pos 4"))
                  (canonicalPresentValue signCanon (integerValue 4))
                assertEqual "present -3 selects neg branch"
                  (Right (DecisionProved "neg -3"))
                  (canonicalPresentValue signCanon (integerValue (-3)))
                assertEqual "present 0 is refuted across both branches"
                  (Right DecisionRefuted)
                  (canonicalPresentValue signCanon (integerValue 0))
                case canonicalRecoverValue signCanon "neg -3" of
                  Right (DecisionProved recovered) -> do
                    assertEqual "recover neg -3 renders canonically" "neg -3" (renderInterpretedValue recovered)
                    assertEqual "present(recover(neg -3)) round-trips to neg -3"
                      (Right (DecisionProved "neg -3"))
                      (canonicalPresentValue signCanon recovered)
                  Right DecisionRefuted -> assertFailure "unexpected refutation for neg -3"
                  Right DecisionUndecidable -> assertFailure "unexpected undecidable for neg -3"
                  Left err -> assertFailure ("unexpected error for neg -3: " <> show err)
                case canonicalRecoverValue signCanon "pos 0" of
                  Right DecisionRefuted -> pure ()
                  Right DecisionUndecidable -> assertFailure "expected refutation for pos 0, got undecidable"
                  Right (DecisionProved v) ->
                    assertFailure ("expected refutation for pos 0, got value: " <> renderInterpretedValue v)
                  Left err -> assertFailure ("expected refutation for pos 0, got error: " <> show err)
                assertEqual "present (1 ... 5) recovers span 1 to 5"
                  (Right (DecisionProved "span 1 to 5"))
                  (canonicalPresentValue spanCanon rangeVal)
                assertEqual "present 42 is refuted by span"
                  (Right DecisionRefuted)
                  (canonicalPresentValue spanCanon (integerValue 42))
              _ -> assertFailure "expected admitted declarations in this"
        , testCase "retained export declaration evaluates and presents in its defining lexical scope under caller shadowing" $ do
            base <- stdlibFreeScope
            provider <- expectBlock base
              [ declLit "offset" (nat 10)
              , declTemplate [tLit "shifted ", tCap "x" IntegerType] (Addition (ref "x") (ref "offset"))
              ]
              (ref "this")
            let callerBase = extendDependentDeclarations
                  [ evaluatedDependentDeclaration "provider" provider ]
                  base
            selected <- expectBlock callerBase
              [ declLit "offset" (nat 999) ]
              (ScopedExpression (ref "provider") (ref "shifted 4"))
            assertEqual "retained export uses defining offset 10, not caller offset 999"
              (Just 14) (interpretedInteger selected)
            assertEqual "retained export keeps canonical presentation"
              "shifted 4" (renderInterpretedValue selected)
            group <- either (fail . show) pure (dependentDeclarationsForValue provider)
            case group of
              AdmittedDeclarations [_, (_, shiftedEv)] -> do
                shiftedCanon <- maybe (assertFailure "missing shifted canonical evidence")
                  (either (fail . show) pure) (declarationCanonicalEvidence shiftedEv)
                assertEqual "present 14 recovers shifted 4 using defining offset 10"
                  (Right (DecisionProved "shifted 4"))
                  (canonicalPresentValue shiftedCanon (integerValue 14))
              _ -> assertFailure "expected admitted declarations in provider"
        ]
    , testGroup "positional tuple packing and range hook inverses"
        [ testCase "multi-branch canonical declaration with overlapping positional slot domains proves injective" $ do
            base <- stdlibFreeScope
            -- Two branches whose first capture slot is IntegerType and second slot
            -- overlaps (IntLimit vs ($up | $down)) or (IntegerType vs IntLimit):
            -- positional tuple packing must not reject overlapping slot domains.
            let pairDecl = declHead
                  (IdentifierExpressionBody
                    (EitherType
                      (tplExpr [tLit "span ", tCap "_a" IntegerType, tLit " to ", tCap "_b" (ref "IntLimit")])
                      (tplExpr [tLit "span ", tCap "_a" IntegerType, tLit " dir ", tCap "_d" (EitherType (IdentifierExpression (str "up")) (IdentifierExpression (str "down")))])))
                  (ref "it")
            selected <- expectBlock base [pairDecl]
              (DeclarationBranchApplication
                (DeclarationBranchReference (dependentDeclarationHead pairDecl) 0 Nothing)
                [nat 1, nat 5])
            assertEqual "multi-branch overlapping positional declaration renders canonically"
              "span 1 to 5" (renderInterpretedValue selected)
        , testCase "positional contextual it on overlapping capture domains preserves ordered 2-slot tuple" $ do
            base <- stdlibFreeScope
            let overlapDecl = declTemplate
                  [tLit "mix ", tUnnamed NaturalType, tLit " and ", tUnnamed IntegerType]
                  (ref "it")
            selected <- expectBlock base [overlapDecl]
              (DeclarationBranchApplication
                (DeclarationBranchReference (dependentDeclarationHead overlapDecl) 0 Nothing)
                [nat 3, nat 7])
            assertEqual "canonical presentation preserved" "mix 3 and 7" (renderInterpretedValue selected)
            case unpackPositionalArguments 2 selected of
              Just [firstVal, secondVal] -> do
                assertEqual "first positional slot" (Just 3)
                  (interpretedSpecificationSourceValue firstVal >>= interpretedInteger)
                assertEqual "second positional slot" (Just 7)
                  (interpretedSpecificationSourceValue secondVal >>= interpretedInteger)
              other -> assertFailure
                ("expected 2-slot positional tuple from contextual it, got: "
                  <> show (fmap (map renderInterpretedValue) other))
        , testCase "Datra.range_body inverse proof refutes bare Infinity and recovers finite-origin ranges" $ do
            hostBinding <- either (fail . show) pure datraDeclaration
            let hostScope = extendDependentDeclarations [hostBinding] rootScope
            rangeBody <- expectBlock hostScope []
              (ScopedExpression (ref "Datra") (ref "range_body"))
            evidence <- case interpretedFunctionInverse rangeBody of
              Just (Right (FunctionInverseProved ev)) -> pure ev
              other -> assertFailure
                ("expected proved FunctionInverseEvidence on Datra.range_body, got: "
                  <> show (fmap (const "result") other))
                >> fail "unreachable"
            let posInf = makeIntegerLimit PositiveInfinity
                negInf = makeIntegerLimit NegativeInfinity
            case inverseRecoverInput evidence posInf of
              Right DecisionRefuted -> pure ()
              Right DecisionUndecidable -> assertFailure "range_body inverse on +Infinity was undecidable"
              Right (DecisionProved v) -> assertFailure ("range_body inverse proved +Infinity: " <> renderInterpretedValue v)
              Left err -> assertFailure ("range_body inverse on +Infinity errored: " <> show err)
            case inverseRecoverInput evidence negInf of
              Right DecisionRefuted -> pure ()
              Right DecisionUndecidable -> assertFailure "range_body inverse on -Infinity was undecidable"
              Right (DecisionProved v) -> assertFailure ("range_body inverse proved -Infinity: " <> renderInterpretedValue v)
              Left err -> assertFailure ("range_body inverse on -Infinity errored: " <> show err)
            bounded <- either (fail . show) pure (naturalRangeValue 2 5)
            case inverseRecoverInput evidence bounded of
              Right (DecisionProved packed) -> case unpackPositionalArguments 2 packed of
                Just [originVal, targetVal] -> do
                  assertEqual "recovered range origin" (Just 2) (interpretedInteger originVal)
                  assertEqual "recovered range target" (Just 5) (interpretedInteger targetVal)
                _ -> assertFailure "expected 2-slot positional recovery from range_body inverse"
              Right DecisionRefuted -> assertFailure "range_body inverse refuted bounded natural range"
              Right DecisionUndecidable -> assertFailure "range_body inverse was undecidable on bounded natural range"
              Left err -> assertFailure ("range_body inverse errored on bounded natural range: " <> show err)
        ]
    ]

--------------------------------------------------------------------------------
-- AST & block execution helpers (stdlib-independent)
--------------------------------------------------------------------------------

ref :: String -> Expression
ref = IdentifierReference . SimpleIdentifierString

nat :: Integer -> Expression
nat n
  | n >= 0 = EllipsisNatural (fromIntegral n)
  | otherwise = Minus (EllipsisNatural (fromIntegral (negate n)))

str :: String -> Expression
str = AsciiStringLiteral

litId :: String -> IdentifierExpression Expression
litId = literalIdentifierExpression . SimpleIdentifierString

tLit :: String -> StringTemplateInterpolation Expression
tLit = StringTemplateInterpolation . AsciiStringLiteral

tCap :: String -> Expression -> StringTemplateInterpolation Expression
tCap name domain = StringTemplateInterpolation (DependentArgument (litId name) (Just domain))

tUnnamed :: Expression -> StringTemplateInterpolation Expression
tUnnamed = StringTemplateInterpolation

tplExpr :: [StringTemplateInterpolation Expression] -> Expression
tplExpr (first : rest) = StringTemplate (first :| rest)
tplExpr [] = AsciiStringLiteral ""

tplHead :: [StringTemplateInterpolation Expression] -> IdentifierExpression Expression
tplHead = IdentifierExpressionBody . tplExpr

declLit :: String -> Expression -> DependentDeclaration Expression Expression
declLit name = DependentDeclaration (litId name) []

declHead :: IdentifierExpression Expression -> Expression -> DependentDeclaration Expression Expression
declHead headExpr = DependentDeclaration headExpr []

declTemplate :: [StringTemplateInterpolation Expression] -> Expression -> DependentDeclaration Expression Expression
declTemplate parts = declHead (tplHead parts)

ruleLit :: String -> Expression -> DependentDeclaration Expression Expression
ruleLit name = DependentDeclaration (litId name) [DeclarationRule]

ruleTemplate :: [StringTemplateInterpolation Expression] -> Expression -> DependentDeclaration Expression Expression
ruleTemplate parts = DependentDeclaration (tplHead parts) [DeclarationRule]

fnUnary :: String -> Expression -> Expression -> Expression -> Expression
fnUnary paramName dom cod body =
  FunctionApplication
    (FunctionTypeExpression
      (constructDependentArgument (litId paramName) True (Just dom) Nothing)
      cod)
    (FunctionBody [] body)

stdlibFreeScope :: IO Scope
stdlibFreeScope = do
  intType <- either (fail . show) pure integerTypeValue
  range00 <- either (fail . show) pure (valuedNaturalRangeValue 0 0)
  range03 <- either (fail . show) pure (valuedNaturalRangeValue 0 3)
  range05 <- either (fail . show) pure (valuedNaturalRangeValue 0 5)
  range38 <- either (fail . show) pure (valuedNaturalRangeValue 3 8)
  irangeM22 <- either (fail . show) pure (valuedIntegerRangeValue (-2) 2)
  irangeUp1 <- either (fail . show) pure (valuedIntegerRangeUpwardsValue 1)
  irangeDownM1 <- either (fail . show) pure (valuedIntegerRangeDownwardsValue (-1))
  let posInf = withCanonicalValueName (SimpleIdentifierString "Infinity") (makeIntegerLimit PositiveInfinity)
      negInf = withCanonicalValueName (SimpleIdentifierString "-Infinity") (makeIntegerLimit NegativeInfinity)
  infs <- either (fail . show) pure (eitherValue posInf negInf)
  intLimit <- withCanonicalValueName (SimpleIdentifierString "IntLimit")
    <$> either (fail . show) pure (eitherValue intType infs)
  pure (extendDependentDeclarations
    [ evaluatedDependentDeclaration "IntLimit" intLimit
    , evaluatedDependentDeclaration "Infinity" posInf
    , evaluatedDependentDeclaration "range_0_0" range00
    , evaluatedDependentDeclaration "range_0_3" range03
    , evaluatedDependentDeclaration "range_0_5" range05
    , evaluatedDependentDeclaration "range_3_8" range38
    , evaluatedDependentDeclaration "irange_m2_2" irangeM22
    , evaluatedDependentDeclaration "irange_up_1" irangeUp1
    , evaluatedDependentDeclaration "irange_down_m1" irangeDownM1
    ] rootScope)

scopeInputs :: Scope -> [ScopedDependentDeclaration]
scopeInputs = concatMap dependentDeclarationLayerMembers . scopeDependentDeclarationLayers

tryBlock
  :: Scope
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> Either InterpretingError InterpretedValue
tryBlock scope decls yielded =
  blockExecutionValue <$> executeExpressionBlock scope []
    (EvaluatedExpressionBlock (makeExpressionBlock [] decls yielded) (scopeInputs scope) [])

expectBlock
  :: Scope
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> IO InterpretedValue
expectBlock scope decls yielded =
  either (\err -> assertFailure ("unexpected failure: " <> show err)) pure
    (tryBlock scope decls yielded)

blockRenderedCase
  :: String
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> String
  -> TestTree
blockRenderedCase label decls yielded expected = testCase label $ do
  scope <- stdlibFreeScope
  value <- expectBlock scope decls yielded
  assertEqual label expected (renderInterpretedValue value)

blockErrorCase
  :: String
  -> [DependentDeclaration Expression Expression]
  -> Expression
  -> (InterpretingError -> Bool)
  -> TestTree
blockErrorCase label decls yielded predicate = testCase label $ do
  scope <- stdlibFreeScope
  case tryBlock scope decls yielded of
    Left err | predicate err -> pure ()
    Left err -> assertFailure (label <> ": unexpected error: " <> show err)
    Right val -> assertFailure (label <> ": expected failure, got value: " <> show (canonicalValueText val))
