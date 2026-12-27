{-# LANGUAGE ImplicitParams #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE PostfixOperators #-}

module DatraInterpretingTests (main) where

import Datra.Interpreter.ClosureCollectorTests (closureCollectorTests)
import Datra.Interpreter.FunctionTests (functionTests)
import Datra.Interpreter.DatraTypeLawTests (datraTypeLawTests)
import Datra.Interpreter.IntegrationTests (integrationTests)
import Datra.Interpreter.OverloadTests (overloadTests)
import Datra.Interpreter.ScopeTests (scopeTests)
import Datra.Interpreter.StandardLibraryTests (standardLibraryTests)
import Datra.Interpreter.ValInjectivityTests (valInjectivityTests)
import Datra.TestSupport
  ( StandardLibraryScope
  , evaluateClosedExpression
  , evaluateClosedLocatedExpression
  , evaluateClosedWithDeclarations
  , evaluateWithModules
  , evaluatedDependentDeclaration
  , hostDoExpression
  , hostBinding
  , hostScope
  , loadStandardLibraryScope
  , parseSourceIn
  , renderInterpretedValue
  , runProgramIn
  , templateLiteral
  , testAnyExpr
  , testBoolExpr
  , testConditional
  , testFalseExpr
  , testNamedAccessValue
  , testStringTemplate
  , testTrueExpr
  )
import DatraHost (datraDeclaration)
import DatraLanguage.AST
  ( DeclarationBranchReference (..)
  , DeclarationModifier (DeclarationRule)
  , DependentDeclaration (..)
  , Expression (..)
  , IdentifierExpression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation (..)
  , constructDependentArgument
  , literalIdentifierExpression
  , literalIdentifierName
  , pattern FunctionType
  )
import DatraLanguage.ContextualDeclaration
import DatraLanguage.AST.Syntax
  ( natural
  , (...)
  , (<:>)
  , (<+>)
  , (<..>)
  , (..+)
  , (..-)
  , (<.>)
  , (<@>)
  , (~>)
  )
import DatraLanguage.AST.Syntax qualified as AST
import DatraLanguage.SlotIndex (nextSlot, slotOffset)
import DatraTypes
  ( AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  , FunctionFailure (..)
  , InterpretedValue
  , InterpretedValueKind (..)
  , InterpretingError (..)
  , interpretedExplicitOrdinal
  , interpretedFormulationLevel
  , interpretedInteger
  , interpretedMap
  , interpretedMapPageCount
  , interpretedMapFinalOrderType
  , interpretedMapValueAt
  , interpretedRangeDescription
  , interpretedValueKind
  )
import DatraTypes qualified as Types
import DatraTypes.Strings qualified as Strings
import DatraTypes.Module
  ( PreparedModules (..)
  )
import DatraTypes.Scope
  ( DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..)
  , Scope
  , declarationGroupMembers
  , scopedDeclarationBinding
  )
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings
  , evaluateDeclarationScope
  , evaluateExpressionInScope
  )
import Evaluation.Scope
  ( evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , scopedDeclarationGroupForValue
  , sourceDependentDeclarationBinding
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import DatraOrdinal
  ( addOrdinals
  , finiteOrdinal
  , naturalAtOrdinal
  , omega
  , ordinal
  )
import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.Diagnostics
  ( DatraError (DatraError)
  , Located (Located)
  , atSourceSpan
  , SourcePosition (SourcePosition)
  , SourceSpan (SourceSpan)
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application
  ( ParseFailure )
import DatraLanguage.Diagnostics.Localization
  ( Locale (English, Romanian)
  , renderDatraError
  )
import MapOperators.AccessOperator
  ( AccessError
      ( AccessPositionOutOfBounds )
  )
import ModuleInputs (loadRequestedModules)
import Numeric.Natural (Natural)
import Hedgehog qualified as H
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import SuperEllipsisRange
  ( SuperEllipsisRangeConcatError (SuperEllipsisRangesOverlap)
  , SuperEllipsisRangeDescription (SuperEllipsisRangeDescription)
  , SuperEllipsisRangeTarget (GivenTarget, MinusSign, PlusSign)
  )
import Test.Tasty (TestTree, defaultMain, testGroup)
import Test.Tasty.Hedgehog (testProperty)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)

main :: IO ()
main = do
  stdScope <- loadStandardLibraryScope
  let ?stdScope = stdScope
  defaultMain (testTree stdScope)

renderParseFailure :: ParseFailure -> String
renderParseFailure = renderDatraError English . withoutSourceSpan

testTree :: (?stdScope :: StandardLibraryScope) => StandardLibraryScope -> TestTree
testTree stdScope =
  testGroup "Datra interpreter"
    [ testGroup "examples"
        [ testCase "literals and arithmetic" testLiteralsAndArithmetic
        , testCase "ordinal library arithmetic" testRemainingLiterals
        , testCase "slot ordinal distinctness" testSlotOrdinalDistinctness
        , testCase "generic product ordinal indexing"
            testGenericProductOrdinalIndexing
        , testCase "string templates" testStringTemplates
        , testCase "pointwise string templates retain a proved capture tuple" testPointwiseTemplateNameEvidence
        , testCase "pointwise numerical templates share their decimal inverse" testPointwiseNumericalTemplate
        , testCase "computed identifiers require a canonical string"
            testComputedIdentifierRequiresString
        , testCase "callable branch syntax retains structural capture schemas"
            testCallableBranchSyntax
        , testCase "rendered declaration descriptors are presentation only"
            testDeclarationDescriptorIsNotAName
        , testCase "declaration alternatives share a proved name inverse"
            testDeclarationNameImage
        , testCase "dependent identifier rule identity survives narrowing"
            testDependentIdentifierRuleIdentity
        , testCase "dependent identifier access retains the selected name"
            testDependentIdentifierFibres
        , testCase "declaration projections preserve ordered capture witnesses"
            testDeclarationWitnessOrder
        , testCase "dependent declarations" testDependentDeclarations
        , testCase "lookup follows transfinite foliage traversal"
            testLookupFoliageTraversal
        , testCase "finite template lookup ranks proved keys and defers rows"
            testFiniteTemplateLookup
        , testCase "finite template lookup checks names absent from scope"
            testFiniteTemplateLookupOverlap
        , testCase "transfinite position recovery preserves the proof gate"
            testTransfinitePositionRecovery
        , testCase "transfinite template lookup ranks sparse canonical witnesses"
            testTransfiniteTemplateLookup
        , testCase "named field access" testNamedAccess
        , testCase "named map collisions precede declaration payload demand"
            testNamedMapCollisionBeforePayload
        , testCase "argumentative maps" testArgumentativeMaps
        , testCase "argumentative maps in concatenation" testArgumentativeMapConcatenation
        , testCase "argumentative maps in string templates" testArgumentativeMapTemplates
        , testCase "template-backed keyword forms" testEvalBackedKeywords
        , testCase "do/yield scope and provenance" testDo
        , testCase "do/yield scope rejections" testDoRejections
        , testCase "integers and integer ranges" testIntegers
        , testCase "closed infinite valued range" testClosedInfiniteValuedRange
        , testCase "booleans and Either" testBooleansAndEither
        , testCase "optionals and conditionals" testOptionalsAndConditionals
        , testCase "combined type systems" testCombinedTypeSystems
        , testCase "combinatorial numerical systems" testCombinatorialNumericalSystems
        , testCase "ranges" testRanges
        , testCase "canonical results" testCanonicalResults
        , testCase "explicit datra host" testDatraHost
        , testCase "typed presentation boundary" testPresentationBoundary
        , testCase "identifier mismatch diagnostics without libraries"
            testIdentifierMismatchDiagnostics
        , testCase "rendering" testRendering
        , testCase "maps" testMaps
        , testCase "atlas-map federations" testAtlasMapFederations
        , testCase "access" testAccess
        , testCase "specification" testSpecification
        , testCase "identifier types and assignments" testIdentifiers
        , testCase "Datra and canonical type capabilities" testCanonicalTypes
        , testCase "typed rejections" testTypedRejections
        , testCase "located rejection" testLocatedRejection
        ]
    , closureCollectorTests
    , functionTests stdScope
    , datraTypeLawTests stdScope
    , integrationTests stdScope
    , scopeTests stdScope
    , valInjectivityTests
    , overloadTests stdScope
    , standardLibraryTests stdScope
    , testGroup "properties"
        [ testProperty "natural addition agrees with Haskell" propNaturalAddition
        , testProperty "natural multiplication agrees with Haskell" propNaturalMultiplication
        , testProperty "natural exponentiation agrees with Haskell" propNaturalExponentiation
        , testProperty "integer addition agrees with Haskell" propIntegerAddition
        , testProperty "integer subtraction agrees with Haskell" propIntegerSubtraction
        , testProperty "integer multiplication agrees with Haskell" propIntegerMultiplication
        , testProperty "integer powers agree with Haskell" propIntegerExponentiation
        , testProperty
            "nested integer ranges compose by subtyping"
            propNestedIntegerRangeSubtyping
        , testProperty
            "conditional arithmetic specifies into integer ranges"
            propConditionalArithmeticRange
        , testProperty
            "optional integer ranges accept both branches"
            propOptionalIntegerRangeBranches
        ]
    ]

assert :: String -> Bool -> IO ()
assert = assertBool

identifierReference :: String -> Expression
identifierReference = IdentifierReference . SimpleIdentifierString

testNaturalType :: Expression
testNaturalType = identifierReference "Nat"

testIntegerType :: Expression
testIntegerType = identifierReference "Int"

testStringType :: Expression
testStringType = identifierReference "Str"

testBoolean :: Bool -> Expression
testBoolean True = testTrueExpr
testBoolean False = testFalseExpr

testConditionalWithoutElse :: Expression -> Expression -> Expression
testConditionalWithoutElse condition thenBranch =
  testConditional condition thenBranch AST.emptyMap

pageCountNat :: Types.InterpretedMap -> Natural
pageCountNat = slotOffset . interpretedMapPageCount

canonicalString :: String -> Types.CanonicalResult
canonicalString raw =
  Types.CanonicalNonEmptyString (maybe (error ("empty string: " <> raw)) id (Strings.nonEmptyFromText raw))

canonicalIdentifier :: String -> Types.CanonicalResult
canonicalIdentifier raw =
  Types.CanonicalIdentifierExpression (maybe (error ("empty identifier: " <> raw)) id (Strings.nonEmptyFromText raw))

hasBoolean :: Bool -> InterpretedValue -> Bool
hasBoolean expected value =
  Types.interpretedSemanticResult value == Types.interpretedSemanticResult (Types.booleanValue expected)

matchesRangeExpression :: Expression -> InterpretedValue -> Bool
matchesRangeExpression expectedExpr actual =
  case evaluateWithTestRanges expectedExpr of
    Right expected -> Types.valuesProveEqual actual expected
    Left _ -> False

matchesRangeSpecification :: Expression -> Expression -> InterpretedValue -> Bool
matchesRangeSpecification expectedSourceExpr expectedTargetExpr actual =
  case (evaluateWithTestRanges expectedSourceExpr, evaluateWithTestRanges expectedTargetExpr, Types.interpretedSpecificationValues actual) of
    (Right expectedSource, Right expectedTarget, Just (actualSource, actualTarget)) ->
      interpretedValueKind actual == SpecificationValueKind
        && Types.valuesProveEqual actualSource expectedSource
        && Types.valuesProveEqual actualTarget expectedTarget
    _ -> False

hostOperator :: String -> [Expression] -> Expression
hostOperator body arguments =
  FunctionApplication
    (FunctionApplication
      (FunctionType domain testAnyExpr)
      (ScopedExpression
        (identifierReference "Datra")
        (identifierReference body)))
    supplied
  where
    domain = case arguments of
      [_] -> testAnyExpr
      _ -> AtlasMap (map (const testAnyExpr) arguments)
    supplied = case arguments of
      [argument] -> argument
      _ -> AtlasMap arguments

subfederation :: Expression -> Expression -> Expression
subfederation left right = hostOperator "of_body" [left, right]

booleanAnd :: Expression -> Expression -> Expression
booleanAnd left right = hostOperator "and_body" [left, right]

booleanNot :: Expression -> Expression
booleanNot value = hostOperator "not_body" [value]

sourceNatType :: String
sourceNatType = "Nat"

sourceIntType :: String
sourceIntType = "Int"

maybeType :: Expression -> Expression
maybeType target = AST.eitherType
  (AST.dependentArgumentType "Just" target)
  (AST.dependentArgumentType "Nothing" AST.emptyMap)

justValue :: Expression -> Expression
justValue value = AST.dependentArgumentType "Just" value

maybeExpansion :: Expression -> Expression
maybeExpansion value =
  AST.eitherType
    (AST.eitherType
      (AST.dependentArgumentType "Nothing" AST.emptyMap)
      AST.emptyMap)
    (AST.dependentArgumentType "Just" value)

ordinalCall :: String -> [Expression] -> Expression
ordinalCall name arguments =
  FunctionApplication
    (ScopedExpression
      (identifierReference "Ordinals")
      (identifierReference name))
    (AtlasMap arguments)

ordinalSum, ordinalProduct, ordinalExponent :: Expression -> Expression -> Expression
ordinalSum left right = ordinalCall "sum" [left, right]
ordinalProduct left right = ordinalCall "prod" [left, right]
ordinalExponent left right = ordinalCall "exp" [left, right]

propNaturalAddition :: H.Property
propNaturalAddition = H.property $ do
  left <- H.forAll naturalGen
  right <- H.forAll naturalGen
  interpretedNatural (Addition (EllipsisNatural left) (EllipsisNatural right))
    H.=== Just (left + right)

propNaturalMultiplication :: H.Property
propNaturalMultiplication = H.property $ do
  left <- H.forAll naturalGen
  right <- H.forAll naturalGen
  interpretedNatural
      (Multiplication (EllipsisNatural left) (EllipsisNatural right))
    H.=== Just (left * right)

propNaturalExponentiation :: H.Property
propNaturalExponentiation = H.property $ do
  base <- H.forAll (Gen.integral (Range.linear 0 12))
  exponentValue <- H.forAll (Gen.integral (Range.linear 0 8))
  interpretedNatural
      (Exponentiation (EllipsisNatural base) (EllipsisNatural exponentValue))
    H.=== Just (base ^ exponentValue)

propIntegerAddition :: H.Property
propIntegerAddition = H.property $ do
  left <- H.forAll integerGen
  right <- H.forAll integerGen
  interpretedSigned
      (Addition (integerExpression left) (integerExpression right))
    H.=== Just (left + right)

propIntegerSubtraction :: H.Property
propIntegerSubtraction = H.property $ do
  left <- H.forAll integerGen
  right <- H.forAll integerGen
  interpretedSigned
      (Subtraction (integerExpression left) (integerExpression right))
    H.=== Just (left - right)

propIntegerMultiplication :: H.Property
propIntegerMultiplication = H.property $ do
  left <- H.forAll integerGen
  right <- H.forAll integerGen
  interpretedSigned
      (Multiplication (integerExpression left) (integerExpression right))
    H.=== Just (left * right)

propIntegerExponentiation :: H.Property
propIntegerExponentiation = H.property $ do
  base <- H.forAll (Gen.integral (Range.linear (-12) 12))
  exponentValue <- H.forAll (Gen.integral (Range.linear 0 8))
  interpretedSigned
      (Exponentiation
        (integerExpression base)
        (EllipsisNatural exponentValue))
    H.=== Just (base ^ exponentValue)

propNestedIntegerRangeSubtyping :: H.Property
propNestedIntegerRangeSubtyping = H.property $ do
  outerLower <- H.forAll (Gen.integral (Range.linear (-30) 10))
  outerWidth <- H.forAll (Gen.integral (Range.linear 0 30))
  let outerUpper = outerLower + outerWidth
  innerLowerOffset <-
    H.forAll (Gen.integral (Range.linear 0 outerWidth))
  innerUpperOffset <-
    H.forAll
      (Gen.integral (Range.linear innerLowerOffset outerWidth))
  let innerLower = outerLower + innerLowerOffset
      innerUpper = outerLower + innerUpperOffset
  selected <- H.forAll (Gen.integral (Range.linear innerLower innerUpper))
  innerVal <- either (\e -> H.annotateShow e >> H.failure) pure
    (Types.valuedIntegerRangeValue innerLower innerUpper)
  outerVal <- either (\e -> H.annotateShow e >> H.failure) pure
    (Types.valuedIntegerRangeValue outerLower outerUpper)
  let expressionValue =
        ( integerExpression selected
            ~> identifierReference "inner_range"
        ) ~> identifierReference "outer_range"
      bindings =
        [ evaluatedDependentDeclaration "inner_range" innerVal
        , evaluatedDependentDeclaration "outer_range" outerVal
        ]
  case evaluateClosedWithDeclarations bindings expressionValue of
    Right _ -> H.success
    Left rejection -> H.annotateShow rejection >> H.failure

propConditionalArithmeticRange :: H.Property
propConditionalArithmeticRange = H.property $ do
  left <- H.forAll (Gen.integral (Range.linear (-20) 20))
  right <- H.forAll (Gen.integral (Range.linear (-20) 20))
  let commutativeCondition =
        AST.equal
          ((AST.+) (integerExpression left) (integerExpression right))
          ((AST.+) (integerExpression right) (integerExpression left))
      selectedResult =
        (AST.-) (integerExpression left) (integerExpression right)
      rejectedDeadBranch =
        booleanAnd (natural 1) (testBoolean True)
      expressionValue =
        testConditional
          commutativeCondition
          selectedResult
          rejectedDeadBranch
          ~> vir (-40) 40
  case evaluateWithTestRanges expressionValue of
    Right _ -> H.success
    Left rejection -> H.annotateShow rejection >> H.failure

propOptionalIntegerRangeBranches :: H.Property
propOptionalIntegerRangeBranches = H.property $ do
  selectValue <- H.forAll Gen.bool
  selected <- H.forAll (Gen.integral (Range.linear (-25) 25))
  let nothingValue =
        AST.dependentArgumentType "Nothing" AST.emptyMap
      expressionValue =
        testConditional
          (testBoolean selectValue)
          (justValue (integerExpression selected))
          nothingValue
          ~> maybeType (vir (-25) 25)
  case evaluateWithTestRanges expressionValue of
    Right _ -> H.success
    Left rejection -> H.annotateShow rejection >> H.failure

naturalGen :: H.Gen Natural
naturalGen = Gen.integral (Range.linear 0 10000)

integerGen :: H.Gen Integer
integerGen = Gen.integral (Range.linear (-10000) 10000)

integerExpression :: Integer -> Expression
integerExpression value
  | value < 0 = Minus (EllipsisNatural (fromInteger (negate value)))
  | otherwise = EllipsisNatural (fromInteger value)

interpretedSigned :: Expression -> Maybe Integer
interpretedSigned expressionValue =
  case evaluateClosedExpression expressionValue of
    Left _ -> Nothing
    Right value -> interpretedInteger value

interpretedNatural :: Expression -> Maybe Natural
interpretedNatural expressionValue =
  case evaluateClosedExpression expressionValue of
    Left _ -> Nothing
    Right value -> naturalOrdinal value

testEvalScope :: Scope
testEvalScope =
  let natType = either (error . show) id Types.naturalTypeValue
      intType = either (error . show) id Types.integerTypeValue
      boolType = either (error . show) id Types.booleanTypeValue
      strType = Types.coalizeValue (Types.listTypeValue Types.charTypeValue)
      base = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Any" Types.anyTypeValue
        , evaluatedDependentDeclaration "Nat" natType
        , evaluatedDependentDeclaration "Int" intType
        , evaluatedDependentDeclaration "Str" strType
        , evaluatedDependentDeclaration "Bool" boolType
        , evaluatedDependentDeclaration "true" (Types.booleanValue True)
        , evaluatedDependentDeclaration "false" (Types.booleanValue False)
        , evaluatedDependentDeclaration "nothing" Types.nothingValue
        ]
        hostScope
  in either (error . show) id $
      evaluateDeclarationScope Types.rootEvaluationIdentity base []
        [ DependentDeclaration (literalIdentifierExpression (SimpleIdentifierString "true")) [] testTrueExpr
        , DependentDeclaration (literalIdentifierExpression (SimpleIdentifierString "false")) [] testFalseExpr
        ]

expectValue :: String -> Expression -> (InterpretedValue -> IO ()) -> IO ()
expectValue label expressionValue check =
  case evaluateExpressionInScope testEvalScope expressionValue of
    Left rejection ->
      fail (label <> ": unexpected rejection: " <> show rejection)
    Right value -> check value

rangeIntTag :: Integer -> String
rangeIntTag n
  | n < 0 = "m" <> show (negate n)
  | otherwise = show n

nr :: Natural -> Natural -> Expression
nr a b = identifierReference ("nr_" <> show a <> "_" <> show b)

nru :: Natural -> Expression
nru a = identifierReference ("nru_" <> show a)

ir :: Integer -> Integer -> Expression
ir a b = identifierReference ("ir_" <> rangeIntTag a <> "_" <> rangeIntTag b)

ird :: Integer -> Expression
ird a = identifierReference ("ird_" <> rangeIntTag a)

vnr :: Natural -> Natural -> Expression
vnr a b = identifierReference ("vnr_" <> show a <> "_" <> show b)

vnru :: Natural -> Expression
vnru a = identifierReference ("vnru_" <> show a)

vir :: Integer -> Integer -> Expression
vir a b = identifierReference ("vir_" <> rangeIntTag a <> "_" <> rangeIntTag b)

viru :: Integer -> Expression
viru a = identifierReference ("viru_" <> rangeIntTag a)

vird :: Integer -> Expression
vird a = identifierReference ("vird_" <> rangeIntTag a)

testRangeBindings :: [DependentDeclarationBinding]
testRangeBindings =
  [ bind ("nr_" <> show a <> "_" <> show b)
      ("range " <> show a <> " to " <> show b)
      (Types.naturalRangeValue a b)
  | (a, b) <-
      [ (0, 0), (0, 2), (0, 5), (0, 10), (1, 2), (1, 10), (2, 2), (2, 3)
      , (2, 4), (2, 5), (2, 8), (2, 10), (3, 1), (3, 6), (3, 10), (5, 0)
      , (5, 2), (5, 8), (5, 10), (5, 20), (6, 1), (6, 9), (8, 0), (8, 10)
      , (9, 6), (10, 0), (10, 2), (10, 5), (20, 22), (20, 30), (30, 32)
      ]
  ]
  <> [ bind ("nru_" <> show a) ("range " <> show a <> " up")
         (Types.naturalRangeUpwardsValue a)
     | a <- [0, 1, 2, 5, 6, 10, 20]
     ]
  <> [ bind ("ir_" <> rangeIntTag a <> "_" <> rangeIntTag b)
         ("range " <> show a <> " to " <> show b)
         (Types.integerRangeValue a b)
     | (a, b) <- [(-3, 2)]
     ]
  <> [ bind ("ird_" <> rangeIntTag a) ("range " <> show a <> " down")
         (Types.integerRangeDownwardsValue a)
     | a <- [-1]
     ]
  <> [ bind ("vnr_" <> show a <> "_" <> show b)
         ("from " <> show a <> " to " <> show b)
         (Types.valuedNaturalRangeValue a b)
     | (a, b) <-
         [ (0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 10), (0, 100)
         , (1, 3), (1, 10), (1, 20), (1, 100), (2, 3), (2, 5), (3, 8)
         , (3, 10), (4, 8), (5, 0), (5, 2), (5, 6), (5, 8), (5, 20)
         , (6, 9), (8, 8), (8, 9), (9, 9), (20, 40), (25, 35)
         ]
     ]
  <> [ bind ("vnru_" <> show a) ("from " <> show a <> " up")
         (Types.valuedNaturalRangeUpwardsValue a)
     | a <- [0, 2, 5, 8, 10]
     ]
  <> [ bind ("vir_" <> rangeIntTag a <> "_" <> rangeIntTag b)
         ("from " <> show a <> " to " <> show b)
         (Types.valuedIntegerRangeValue a b)
     | (a, b) <-
         [ (-40, 40), (-25, 25), (-10, 10), (-5, 5), (-3, 4)
         , (-2, 2), (-2, 3), (1, 3), (2, -2), (4, 6)
         ]
     ]
  <> [ bind ("viru_" <> rangeIntTag a) ("from " <> show a <> " up")
         (Types.valuedIntegerRangeUpwardsValue a)
     | a <- [-3]
     ]
  <> [ bind ("vird_" <> rangeIntTag a) ("from " <> show a <> " down")
         (Types.valuedIntegerRangeDownwardsValue a)
     | a <- [-1]
     ]
  where
    bind name _label constructed =
      let value = either (error . show) id constructed
      in evaluatedDependentDeclaration name value

evaluateWithTestRanges :: Expression -> Either InterpretingError InterpretedValue
evaluateWithTestRanges =
  evaluateExpressionInScope (extendDependentDeclarations testRangeBindings testEvalScope)

expectRangeValue :: String -> Expression -> (InterpretedValue -> IO ()) -> IO ()
expectRangeValue label expressionValue check =
  case evaluateWithTestRanges expressionValue of
    Left rejection ->
      fail (label <> ": unexpected rejection: " <> show rejection)
    Right value -> check value

expectValueWithModules
  :: PreparedModules
  -> String
  -> Expression
  -> (InterpretedValue -> IO ())
  -> IO ()
expectValueWithModules modules label expressionValue check =
  case evaluateWithModules modules expressionValue of
    Left rejection ->
      fail (label <> ": unexpected rejection: " <> show rejection)
    Right value -> check value

requireOrdinalLibraryModules :: (?stdScope :: StandardLibraryScope) => IO PreparedModules
requireOrdinalLibraryModules = do
  base <- either (fail . ("could not load stdlib for ordinal library: " <>) . renderParseFailure) pure ?stdScope
  loaded <- loadRequestedModules
    base "test/fixtures/modules/main.datra" ["ordinals"]
  case loaded of
    Left failure -> fail
      ("could not load the ordinal library: " <> show failure)
    Right modules -> pure modules

expectSourceValue :: (?stdScope :: StandardLibraryScope) => String -> String -> (InterpretedValue -> IO ()) -> IO ()
expectSourceValue label source check = do
  parsed <- parseProductionSource ("(" <> source <> "\n)")
  case parsed of
    Left message -> fail
      (label <> ": unexpected parse failure: " <> renderParseFailure message)
    Right expressionValue -> expectValue label expressionValue check

expectSourceRejection
  :: (?stdScope :: StandardLibraryScope)
  => String
  -> String
  -> (InterpretingError -> Bool)
  -> IO ()
expectSourceRejection label source matches = do
  parsed <- parseProductionSource ("(" <> source <> "\n)")
  case parsed of
    Left message -> fail
      (label <> ": unexpected parse failure: " <> renderParseFailure message)
    Right expressionValue ->
      case evaluateClosedExpression expressionValue of
        Left rejection
          | matches rejection -> pure ()
          | otherwise ->
              fail (label <> ": unexpected rejection: " <> show rejection)
        Right value ->
          fail
            (label <> ": unexpectedly produced " <> renderInterpretedValue value)

naturalOrdinal :: InterpretedValue -> Maybe Natural
naturalOrdinal value = do
  (level, ordinalValue) <- interpretedExplicitOrdinal value
  if Types.isNaturalFormulationLevel level
    then naturalAtOrdinal ordinalValue
    else Nothing

testIntegers :: IO ()
testIntegers = do
  expectValue "unary natural plus" (AST.plus (natural 6)) $ \value ->
    assert "unary plus preserves a natural"
      ( interpretedInteger value == Just 6
        && renderInterpretedValue value == "6"
      )
  expectValue "unary integer plus" (AST.plus (AST.minus (natural 6))) $ \value ->
    assert "unary plus preserves a negative integer"
      ( interpretedInteger value == Just (-6)
        && renderInterpretedValue value == "-6"
      )
  expectValue "integer negation" (AST.minus (natural 6)) $ \value ->
    assert "minus creates the complemented integer -6"
      ( interpretedValueKind value == IntegerValueKind
        && interpretedInteger value == Just (-6)
        && renderInterpretedValue value == "-6"
      )
  expectValue
      "integer addition"
      ((AST.+) (AST.minus (natural 6)) (natural 2)) $ \value ->
    assert "addition extends to finite integers"
      (interpretedInteger value == Just (-4))
  expectValue
      "integer subtraction"
      ((AST.-) (natural 5) (natural 8)) $ \value ->
    assert "subtraction produces a complemented integer"
      (interpretedInteger value == Just (-3))
  expectValue
      "integer multiplication"
      ((AST.*) (AST.minus (natural 2)) (AST.minus (natural 3))) $ \value ->
    assert "multiplication extends to finite integers"
      (interpretedInteger value == Just 6)
  expectValue
      "odd integer power"
      ((AST.^) (AST.minus (natural 2)) (natural 3)) $ \value ->
    assert "negative bases support natural exponents"
      (interpretedInteger value == Just (-8))
  expectValue
      "even integer power"
      ((AST.^) (AST.minus (natural 2)) (natural 2)) $ \value ->
    assert "even powers canonicalize back to naturals"
      (interpretedInteger value == Just 4)
  expectRangeValue
      "descending integer range"
      (ird (-1)) $ \value ->
    assert "integer range retains its signed bound and descending direction"
      ( interpretedValueKind value == RangeValueKind
        && either (const False) (const True)
            (evaluateWithTestRanges (AtlasMap [AST.minus (natural 1), AST.minus (natural 2)])
              >>= (`Types.specifyValues` value))
        && either (const True) (const False)
            (evaluateWithTestRanges (AtlasMap [natural 0])
              >>= (`Types.specifyValues` value))
      )
  expectRangeValue
      "valued integer range"
      (vir (-3) 4) $ \value ->
    assert "valued integer ranges retain inclusive signed bounds"
      ( interpretedValueKind value == RangeValueKind
        && either (const False) (const True) (Types.specifyValues (Types.integerValue (-3)) value)
        && either (const False) (const True) (Types.specifyValues (Types.integerValue 4) value)
        && either (const True) (const False) (Types.specifyValues (Types.integerValue 5) value)
      )
  expectValue "integer type" testIntegerType $ \value ->
    assert "Int is the full signed integer federation"
      ( interpretedValueKind value == RangeValueKind
        && either (const False) (const True) (Types.specifyValues (Types.integerValue (-6)) value)
        && either (const False) (const True) (Types.specifyValues (Types.integerValue 6) value)
      )
  expectValue
      "negative integer specification into Int"
      (AST.minus (natural 6) ~> testIntegerType) $ \value ->
    assert "Int specification selects complemented members"
      (matchesRangeSpecification (AST.minus (natural 6)) testIntegerType value)
  expectRangeValue
      "directed integer sequence specification"
      ( (AST.minus (natural 2)
          <:> AST.minus (natural 1)
          <:> natural 0)
          ~> ir (-3) 2
      ) $ \value ->
    assert "integer ranges select contiguous signed sequences"
      (matchesRangeSpecification
        (AST.minus (natural 2) <:> AST.minus (natural 1) <:> natural 0)
        (ir (-3) 2)
        value)
  expectRangeValue
      "valued integer subfederation composition"
      ( (AST.minus (natural 2) ~> vir (-2) 3)
          ~> testIntegerType
      ) $ \value ->
    assert "valued integer ranges are subfederations of Int"
      (matchesRangeSpecification (AST.minus (natural 2)) testIntegerType value)
  expectValue
      "Nat subfederation of Int"
      ((natural 2 ~> testNaturalType) ~> testIntegerType) $ \value ->
    assert "the direct half of Int contains every natural"
      (matchesRangeSpecification (natural 2) testIntegerType value)
  expectValue
      "signed arithmetic coerces the first transfinite formulation to Infinity"
      ((AST.+) (AST.minus (natural 1)) (...)) $ \value ->
    assert "finite addition preserves positive Infinity"
      (Types.interpretedSemanticResult value == Types.CanonicalIntegerLimit Types.PositiveInfinity)
  expectValue
      "unary plus coerces the first transfinite formulation to Infinity"
      (AST.plus (...)) $ \value ->
    assert "unary plus preserves positive Infinity"
      (Types.interpretedSemanticResult value == Types.CanonicalIntegerLimit Types.PositiveInfinity)
  assert "negative exponents remain unsupported"
    (case evaluateClosedExpression
        ((AST.^) (natural 2) (AST.minus (natural 1))) of
      Left (ExpectedNaturalExponent IntegerValueKind) -> True
      _ -> False)

testClosedInfiniteValuedRange :: IO ()
testClosedInfiniteValuedRange = do
  let positiveInfinity = Types.makeIntegerLimit Types.PositiveInfinity
      negativeInfinity = Types.makeIntegerLimit Types.NegativeInfinity
  assert "positive infinity has typed integer-limit semantics"
    (Types.interpretedSemanticResult positiveInfinity
      == Types.CanonicalIntegerLimit Types.PositiveInfinity)
  assert "negative infinity has typed integer-limit semantics"
    (Types.interpretedSemanticResult negativeInfinity
      == Types.CanonicalIntegerLimit Types.NegativeInfinity)
  assert "negative infinity is a single-page integer limit"
    (pageCountNat (interpretedMap negativeInfinity) == 1)
  case do
      Types.integerLimitRangeValue
        Types.ValuedIntegerRangeKind
        (Types.naturalValue 0)
        positiveInfinity of
    Left failure ->
      assertFailure ("closed infinite valued range construction failed: " <> show failure)
    Right closed -> do
      assert "closed infinite valued range has order type omega plus one"
        (interpretedMapFinalOrderType (interpretedMap closed) == ordinal [1, 1])
      case Types.specifyValues closed Types.valuedRangeTypeValue of
        Left failure ->
          assertFailure ("closed infinite valued range typing failed: " <> show failure)
        Right _ -> pure ()
      case Types.accessValues closed (Types.formulationValue Types.naturalFormulationLevel) of
        Left failure ->
          assertFailure ("closed infinite valued range access failed: " <> show failure)
        Right endpoint ->
          assertEqual
            "the ellipsis position selects positive infinity"
            (Types.CanonicalIntegerLimit Types.PositiveInfinity)
            (Types.interpretedSemanticResult endpoint)

testLiteralsAndArithmetic :: IO ()
testLiteralsAndArithmetic = do
  expectValue "ASCII string literal" (AsciiStringLiteral "a\255a") $ \value -> do
    let accessedChars =
          map
            (\position ->
              either (const Nothing) Strings.valueString
                (Types.accessValues value (Types.naturalValue position)))
            [0 .. 3]
    assert "ASCII strings retain their byte buffer, indexing, and canonical rendering"
      ( interpretedValueKind value == AsciiStringValueKind
        && Strings.valueString value == Just (Strings.nonEmptyFromText "a\255a")
        && accessedChars
            == [ Just (Strings.nonEmptyFromText "a")
               , Just (Strings.nonEmptyFromText "\255")
               , Just (Strings.nonEmptyFromText "a")
               , Nothing
               ]
        && renderInterpretedValue value == "\"a\\FFa\""
      )
  expectValue "empty ASCII string" (AsciiStringLiteral "") $ \value ->
    assert "the empty ASCII string is the empty map"
      ( interpretedValueKind value == MapValueKind
        && pageCountNat (interpretedMap value) == 0
        && Strings.valueString value == Just Nothing
        && renderInterpretedValue value == "()"
      )
  expectValue "Str type" testStringType $ \value ->
    assert "Str is the ASCII string federation"
      ( interpretedValueKind value == MapValueKind
        && maybe False (const True) (Strings.stringLanguageOf value)
      )
  expectValue "string membership" testStringType $ \strType ->
    assert "a string literal is a member of Str"
      (either (const False) (hasBoolean True)
        (Strings.stringValue "my_string" >>= (`Types.subfederationValues` strType)))
  expectValue "natural literal" (natural 10) $ \value ->
    assert "naturals remain typed rank-one explicit values"
      ( interpretedValueKind value == NaturalValueKind
        && interpretedExplicitOrdinal value
          == Just (Types.naturalFormulationLevel, finiteOrdinal 10)
      )
  expectValue "Ellipsis literal" (...) $ \value ->
    assert "Ellipsis remains a formulation rather than an explicit ordinal"
      (interpretedFormulationLevel value == Just Types.naturalFormulationLevel)
  expectValue
      "arithmetic precedence AST"
      ((AST.+)
        (natural 1)
        ((AST.*) (natural 2) (natural 3))) $ \value ->
    assert "natural arithmetic evaluates through ordinal operators"
      (interpretedExplicitOrdinal value == Just (Types.naturalFormulationLevel, finiteOrdinal 7))
  expectValue
      "empty-map numerical coercion"
      (AST.equal ((AST.+) AST.emptyMap (natural 3)) (natural 3)) $ \value ->
    assert "the total empty map coerces to numerical zero"
      (hasBoolean True value)
  expectValue "transfinite addition" ((AST.+) (...) (natural 0)) $ \value ->
    assert "the first transfinite formulation coerces to Infinity for addition"
      (Types.interpretedSemanticResult value == Types.CanonicalIntegerLimit Types.PositiveInfinity)
  expectValue "transfinite multiplication" ((AST.*) (...) (...)) $ \value ->
    assert "the first transfinite formulation coerces to Infinity for multiplication"
      (Types.interpretedSemanticResult value == Types.CanonicalIntegerLimit Types.PositiveInfinity)
  expectValue "transfinite exponentiation" ((AST.^) (...) (natural 2)) $ \value ->
    assert "the first transfinite formulation coerces to Infinity for exponentiation"
      (Types.interpretedSemanticResult value == Types.CanonicalIntegerLimit Types.PositiveInfinity)

testArgumentativeMaps :: (?stdScope :: StandardLibraryScope) => IO ()
testArgumentativeMaps = do
  mapM_ (\source -> expectSourceValue source source $ \value ->
    assert "argumentative-map relation holds" (renderInterpretedValue value == "true"))
    [ "{} = ()"
    , "{2} = 2"
    , "{1; 2} = ((1; 2) | (2; 1))"
    , "{b : 8; 2} = {2; b : 8}"
    , "{b : 8; 2} of {a? : Nat := 2; b? : Nat}"
    , "{(1; 2); 3} = {3; (1; 2)}"
    , "{2; 2} = (2; 2)"
    , "{1; 2; 3} = {3; 1; 2}"
    , "{(1; 2); 3} = {3; (1; 2)}"
    , "{b : 8; 2} of {a? : Nat := 2; b? : Nat}"
    , "{2; b : 8} of {b? : Nat; a? : Nat}"
    , "{2; 8} of {a? : Nat; b? : Nat}"
    , "{c : 8; 2} of {a? : Nat; b? : Nat}"
    , "{b : 8; b : 2} of {a? : Nat; b? : Nat}"
    , "{a : 2; b : 8} of {a : Nat; b : Nat}"
    , "(2; 8) of {a : Nat; b : Nat}"
    , "{2; 8} of {a : Nat; b : Nat}"
    , "{a? : Nat; b? : Nat} of {b? : Int; a? : Int}"
    , "{1; 2}[0] = (1 | 2)"
    , "\"(b : 8; 2)\" of \"%({a? : Nat; b? : Nat})\""
    ]
  mapM_ (\source -> expectSourceValue source source $ \value ->
    assert "invalid argumentative-map relation is rejected"
      (renderInterpretedValue value == "false"))
    [ "{b : $wrong; 2} of {a? : Nat; b? : Nat}"
    , "{1; 2; 3} of {a? : Nat; b? : Nat}"
    ]
  expectSourceRejection
    "duplicate unnamed argument types have no distinct permutations"
    "($a; $b; 5) of {Int; Str; Str}"
    (== EitherAlternativesNotDistinct)
  expectSourceValue "written order wins over other valid permutations"
      "(1; 2) ~> {x : Int; y : Int}" $ \value ->
    assert "required names accept positional values in written order"
      (renderInterpretedValue value
        == "(1; 2) ~> {x : " <> sourceIntType
          <> "; y : " <> sourceIntType <> "}")
  expectSourceValue "a unique valid argument reorder is selected"
      "($a; 5) ~> {x : Int; y : IdenStr}" $ \value ->
    assert "the unique reordered presentation is retained"
      (renderInterpretedValue value
        == "($a; 5) ~> {x : " <> sourceIntType <> "; y : IdenStr}")
  let example = "{b : 8; 2} ~> {a? : Nat := 2; b? : Nat}"
  expectSourceValue "argument specification preserves written source" example $ \value ->
    assert "argumentative-map source order and partial names survive"
      (renderInterpretedValue value
        == "{b : 8; 2} ~> {a? : " <> sourceNatType
          <> " := 2; b? : " <> sourceNatType <> "}")
  expectSourceValue "argument specification source order reverses independently"
      "{2; b : 8} ~> {a? : Nat; b? : Nat}" $ \value ->
    assert "source order is not rewritten to match the target"
      (renderInterpretedValue value
        == "{2; b : 8} ~> {a? : " <> sourceNatType
          <> "; b? : " <> sourceNatType <> "}")
  expectSourceValue "ordered source can select an argumentative-map presentation"
      "((b : 8; 2) ~> {a? : Nat; b? : Nat})[1] * 5" $ \value ->
    assert "access follows the selected target permutation"
      (renderInterpretedValue value == "10")
  expectSourceValue "argumentative-map reverse specification"
      "{a? : Nat; b? : Nat} <~ {b : 8; 2}" $ \value ->
    assert "reverse specification preserves the same source"
      (renderInterpretedValue value
        == "{b : 8; 2} ~> {a? : " <> sourceNatType
          <> "; b? : " <> sourceNatType <> "}")
  expectSourceValue "widening reselects a reordered argument target"
      "(((b : 8; 2) ~> {a? : Nat; b? : Nat}) ~> {b? : Int; a? : Int})[1] * 5" $ \value ->
    assert "the widened witness still follows source order"
      (renderInterpretedValue value == "10")
  expectSourceValue "argument-family specification widens"
      "({b : 8; 2} ~> {a? : Nat; b? : Nat}) ~> {b? : Int; a? : Int}" $ \value ->
    assert "family widening retains the original source"
      (renderInterpretedValue value
        == "{b : 8; 2} ~> {b? : " <> sourceIntType
          <> "; a? : " <> sourceIntType <> "}")
  mapM_ (\source -> expectSourceValue
    ("argument rendering round trip: " <> source) source $ \value ->
    let rendered = renderInterpretedValue value
    in expectSourceValue ("rendered arguments remain equivalent: " <> rendered) rendered $ \roundTrip ->
      assert ("argument rendering is stable: " <> rendered
        <> " became " <> renderInterpretedValue roundTrip)
        (renderInterpretedValue roundTrip == rendered))
    [ example
    , "{b : 8; 2} ~> {a? : Nat := 2; b? : Nat}"
    , "{(1; 2); 3}"
    , "{(a : Nat; b : Nat); 3}"
    , "{(1 ~> Nat); b : 8}"
    ]
  expectSourceValue "unreserved argument names match positionally"
      "{c : 8; 2} ~> {a? : Nat; b? : Nat}" $ \value ->
    assert "the unrelated source name is retained in the specification"
      (renderInterpretedValue value
        == "{c : 8; 2} ~> {a? : " <> sourceNatType
          <> "; b? : " <> sourceNatType <> "}")
  expectSourceValue "duplicate names fall through after the named pass"
      "{b : 8; b : 2} ~> {a? : Nat; b? : Nat}" $ \value ->
    assert "the first b claims b and the remaining b matches a positionally"
      (renderInterpretedValue value
        == "{b : 8; b : 2} ~> {a? : " <> sourceNatType
          <> "; b? : " <> sourceNatType <> "}")

testArgumentativeMapConcatenation :: (?stdScope :: StandardLibraryScope) => IO ()
testArgumentativeMapConcatenation = do
  let source = "x : 3, {b : 8; 2}"
      target = "x : 3, {a? : Nat := 2; b? : Nat}"
      example = source <> " ~> " <> target
      renderedExample =
        source <> " ~> x : 3, "
          <> "{a? : Nat := 2; b? : Nat}"
  mapM_ (\expression -> expectSourceValue expression expression $ \value -> do
    assert "concatenated specification preserves the supplied presentation"
      (renderInterpretedValue value == renderedExample)
    expectSourceValue "concatenated specification rendering round trip"
      (renderInterpretedValue value) $ \roundTrip ->
        assert "concatenated canonical output is stable"
          (renderInterpretedValue roundTrip == renderedExample))
    [ example, target <> " <~ " <> source ]
  mapM_ (\expression -> expectSourceValue expression expression $ \value ->
    assert "concatenated argumentative-map inclusion holds"
      (renderInterpretedValue value == "true"))
    [ source <> " of " <> target
    , "({b : 8; 2}, x : 3) of ({a? : Nat; b? : Nat}, x : 3)"
    , "x : 3, {a? : Nat; b? : Nat} of x : Int, {b? : Int; a? : Int}"
    ]
  mapM_ (\expression -> expectSourceValue expression expression $ \value ->
    let rendered = renderInterpretedValue value
    in expectSourceValue "distributed concatenation round trip" rendered $ \roundTrip ->
      assert "both sides and nested concatenations preserve their source"
        (renderInterpretedValue roundTrip == rendered))
    [ "{b : 8; 2}, x : 3 ~> {a? : Nat; b? : Nat}, x : Nat"
    , "x : 3, {b : 8; 2}, y : 4 ~> x : Nat, {a? : Nat; b? : Nat}, y : Nat"
    , "{b : 8; 2}, {d : 6; 4} ~> {a? : Nat; b? : Nat}, {c? : Nat; d? : Nat}"
    , "x : 3, {c : 8; 2} ~> " <> target
    , "(" <> example <> ") ~> x : Int, {b? : Int; a? : Int}"
    ]
  expectSourceValue "one ordered presentation matches the ordered target"
    "x : 3, (b : 8; 2) ~> x : 3, (b : Nat; Nat)" $ \_ -> pure ()
  mapM_ (\expression -> expectSourceRejection
    ("every concatenated presentation must match: " <> expression) expression
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSpecification) -> True
      _ -> False))
    [ "x : 4, {b : 8; 2} ~> " <> target
    , "x : 3, {b : $wrong; 2} ~> " <> target
    , source <> " ~> x : 3, (b : Nat; Nat)"
    ]

testArgumentativeMapTemplates :: (?stdScope :: StandardLibraryScope) => IO ()
testArgumentativeMapTemplates = do
  let template = "\"%({a? : Nat; b? : Nat})\""
  mapM_ (\member -> expectSourceValue "template accepts an argument ordering"
    (show member <> " of " <> template) $ \value ->
      assert "canonical argument presentation belongs to the template"
        (renderInterpretedValue value == "true"))
    [ "(b : 8; 2)", "(c : 8; 2)", "(2; b : 8)", "(2; 8)" ]
  mapM_ (\member -> expectSourceValue "template rejects incompatible arguments"
    (show member <> " of " <> template) $ \value ->
      assert "reserved-name type errors and wrong arities are outside the template"
        (renderInterpretedValue value == "false"))
    [ "(b : $wrong; 2)", "(b : 8; 2; 3)" ]
  let member = "\"(b : 8; 2)\""
      specification = member <> " ~> " <> template
      renderedSpecification =
        member <> " ~> \"%({a? : Nat; b? : Nat})\""
  mapM_ (\expression -> expectSourceValue "template argument specification"
    expression $ \value ->
      assert "forward and reverse template specifications agree"
        (renderInterpretedValue value == renderedSpecification))
    [ specification, template <> " <~ " <> member ]
  expectSourceValue "template captures the typed argumentative map"
    ("(" <> specification <> ")[1]") $ \value ->
      assert "capture retains the source ordering and target argumentative map"
        (renderInterpretedValue value
          == "(b : 8; 2) ~> "
            <> "{a? : Nat; b? : Nat}")
  expectSourceValue "argument template capture supports access and arithmetic"
    ("(" <> specification <> ")[1][1] * 5") $ \value ->
      assert "captured unnamed argument remains numeric"
        (renderInterpretedValue value == "10")
  expectSourceValue "literal-delimited argument template"
    "\"args=(2; b : 8)!\" of \"args=%({a? : Nat; b? : Nat})!\"" $ \value ->
      assert "template literals surround the whole argumentative-map capture"
        (renderInterpretedValue value == "true")
  expectSourceValue "argument template assigns required names positionally"
    "\"(2; 8)\" of \"%({a : Nat; b : Nat})\"" $ \value ->
      assert "written order determines required-name template slots"
        (renderInterpretedValue value == "true")

testDo :: (?stdScope :: StandardLibraryScope) => IO ()
testDo = do
  expectSourceValue "retained block canonicalizes strict quoted access"
    "do $\"value with spaces\" := 5; yield this.$\"value with spaces\" + 1" $ \value -> do
      let rendered = renderInterpretedValue value
      assert "block keeps explicit current-scope access"
        (rendered == "6 <~ do $\"value with spaces\" := 5; yield this.$\"value with spaces\" + 1")
      expectSourceValue "canonical strict-access block round trip" rendered $ \decoded ->
        assert "canonical block remains stable"
          (renderInterpretedValue decoded == rendered)
  let example = "do\n a := 2 * 3\n b := 5\nyield a + b"
  expectSourceValue "retained block" example $ \value -> do
    assert "the arithmetic result is eleven" (interpretedInteger value == Just 11)
    assert "the block remains in reverse-specification output"
      (renderInterpretedValue value == "11 <~ do a := 2 * 3; b := 5; yield a + b")
    expectSourceValue "retained block output can be read again"
      (renderInterpretedValue value) $ \decoded ->
        assert "output preserves its value" (interpretedInteger decoded == Just 11)
  expectSourceValue "do block is a total canonical type" "do yield Nat" $ \value ->
    assert "block totality does not depend on the yielded federation"
      (Types.interpretedTypeIsTotal value)
  mapM_ (\(source, expected) -> expectSourceValue source source $ \value ->
    assert (source <> ": " <> renderInterpretedValue value)
      (Types.interpretedCanonicalResult value
        == Types.interpretedCanonicalResult (Types.booleanValue expected)))
    [ ("(do yield 11) of (do yield 11)", True)
    , ("11 of (do yield 11)", True)
    , ("(do yield 11) of 11", True)
    , ("(do yield 11) = 11", True)
    , ("(do x := 11 yield x) = (do yield 11)", True)
    , ("12 of (do yield 11)", False)
    , ("((do yield 11) ~> (do yield 11)) of (do yield 11)", True)
    ]
  expectSourceValue "equal value specifies a do block"
    "11 ~> (do yield 11)" $ \value ->
      assert
        ("specification retains the block and yielded value: "
          <> renderInterpretedValue value)
        (renderInterpretedValue value == "11 <~ do yield 11")
  expectSourceRejection "a different value cannot specify a do block"
    "12 ~> (do yield 11)"
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      _ -> False)
  mapM_ (\(source, expected) -> expectSourceValue source source $ \value ->
    assert (source <> ": " <> renderInterpretedValue value)
      (interpretedInteger value == Just expected))
    [ ("do a := 2 * 3; b := 5 yield a + b", 11)
    , ("do bad := 1 + \"bad\" yield 11", 11)
    , ("do a := x + 1; let x := 10 yield a", 11)
    , ("do let x := 10 yield do y := 1 yield x + y", 11)
    , ("do a := 6; b := 5 yield a + b", 11)
    , ("do a? := 6; b := 5 yield a + b", 11)
    , ("do T := Nat; a := 6 yield a + 0", 6)
    , ("do a := (do b := 2 yield b + 1) yield a * 2", 6)
    , ("do a := 1 yield do a := 2 yield a", 2)
    , ("do yield 11", 11)
    , ("(do a := 6 yield a) + 5", 11)
    , ("do T := Int yield (\"12\" ~> \"%(T)\")[1] + 0", 12)
    , ("do a := 6 yield (\"%Nat\" <~ \"6\")[1] + a", 12)
    ]
  mapM_ (\source -> expectSourceValue source source $ \value ->
    assert (source <> ": " <> renderInterpretedValue value)
      (Types.interpretedCanonicalResult value == Types.interpretedCanonicalResult (Types.booleanValue True)))
    [ "(do a := 6 yield a) of Nat"
    , "((do a := 6 yield a) ~> Int) = (6 ~> Int)"
    , "(Int <~ (do a := 6 yield a)) = (6 ~> Int)"
    , "(do a? := 6 yield a) of Int"
    , "(do T := Nat yield {b : 8; 2} ~> {a? : T := 2; b? : T}) of {b? : Int; a? : Int}"
    ]

testCanonicalTypes :: (?stdScope :: StandardLibraryScope) => IO ()
testCanonicalTypes = do
  mapM_ expectCanonicalType
    [ "Any"
    , "Nat"
    , "Int"
    , "Str"
    , "IdenStr"
    , "Bool"
    , "(Nat; Int)"
    , "do yield 11"
    , "Nat -> Nat"
    , "Nat | (Nat -> Nat)"
    , "Datra.Expr"
    , "Datra.Argument"
    , "Datra.DeclarationExpression"
    , "Datra.Block"
    , "(Nat; Datra.Expr)"
    , "Range"
    , "ValuedRange"
    ]
  expectSourceValue "canonical function string capability" "Nat -> Nat" $ \value ->
    case canonicalValueTextInScope hostScope value of
      Left rejection -> fail ("function conversion was rejected: " <> show rejection)
      Right _ -> pure ()
  expectSourceValue "canonical do block capability" "do yield 11" $ \value -> do
    case canonicalValueTextInScope hostScope value of
      Left rejection ->
        fail ("canonical block conversion was rejected: " <> show rejection)
      Right rendered ->
        assert "canonical block conversion retains block and yielded value"
          (rendered == "11 <~ do yield 11")
  where
    expectCanonicalType source =
      expectSourceValue (source <> " is canonical") source $ \value ->
        case canonicalValueTextInScope hostScope value of
          Left rejection -> fail
            (source <> " canonical conversion was rejected: " <> show rejection)
          Right _ -> pure ()

testDoRejections :: (?stdScope :: StandardLibraryScope) => IO ()
testDoRejections = do
  mapM_ (\source -> expectSourceRejection source source
    (\case OverlappingBindings "a" -> True; _ -> False))
    [ "do a := 1; a := 2 yield a"
    , "do a := 1; let a := 2 yield a"
    , "do a? := 1; a := 2 yield a"
    ]
  mapM_ (\source -> expectSourceRejection source source
    (\case UnknownIdentifier _ -> True; _ -> False))
    [ "do yield missing"
    , "do a := b + 1; b := 5 yield a"
    , "do let x := y + 1; y := 9 yield x"
    , "do a := a yield a"
    , "do a := b; b := a yield a"
    , "do a := b yield do b := 2 yield a"
    , "(do a := 2 yield a), (do yield a)"
    ]
  mapM_ (\source -> expectSourceRejection source source
    (== OperationHasNoEffect))
    [ "do (a : 1; b : 2) yield a"
    , "do {a : 1; b : 2} yield a"
    , "do let (a : 1; b : a) yield 0"
    , "do let {a : 1; b : a} yield 0"
    ]
  expectSourceRejection "unused let must be evaluated"
    "do let bad := 1 + \"bad\" yield 11" (const True)
  expectSourceRejection "let rejects an annotated assignment"
    "do let a : Nat := \"bad\" yield 11" (== OperationHasNoEffect)

testEvalBackedKeywords :: (?stdScope :: StandardLibraryScope) => IO ()
testEvalBackedKeywords = do
  mapM_ (\(source, expected) -> expectSourceValue source source $ \value ->
    assert (source <> " rendered as " <> renderInterpretedValue value)
      (renderInterpretedValue value == expected))
    [ ("from 2 to 5", "from 2 to 5")
    , ("from -3 to 4", "from -3 to 4")
    , ("from 5 to 2", "from 5 to 2")
    , ("from 2 up", "from 2 up")
    , ("from -2 up", "from -2 up")
    , ("from 2 down", "from 2 down")
    , ("range 2 to 5", "range 2 to 5")
    , ("range -3 to 4", "range -3 to 4")
    , ("range 5 to 2", "range 5 to 2")
    , ("range -2 up", "range -2 up")
    , ("range 2 down", "range 2 down")
    , ("from -3 to # normalized source trivia\n4", "from -3 to 4")
    , ("if (true ~> Bool) then 7 else (1 and false)", "7")
    , ("if false then (1 and false) else 9", "9")
    , ("if false then (1 and false)", "()")
    , ("if true then (if false then (1 and false) else 4) else (1 and false)", "4")
    , ( "(\"from 2 to 5\" ~> \"from %Int to %Int\")[1]"
      , "2 ~> Int"
      )
    , ( "(\"from 2 to 5\" ~> \"from %Int to %Int\")[2]"
      , "5 ~> Int"
      )
    , ( "(\"range -3 down\" ~> \"range %Int down\")[1]"
      , "-3 ~> Int"
      )
    , ("(\"if true then\" ~> \"if %Bool then\")[1]", "true ~> Bool")
    ]
  mapM_ (\source -> expectSourceValue source source $ \value ->
    assert ("keyword forms compose with identifiers, specification, and inclusion: " <> source)
      (renderInterpretedValue value == "true"))
    [ "(2 ~> from 0 to 5) of from -1 to 8"
    , "(from 0 to 5 <~ 2) = (2 ~> from 0 to 5)"
    , "(2..3 ~> range 0 to 5) of range 0 to 8"
    , "(range 0 to 5 <~ 2..3) = (2..3 ~> range 0 to 5)"
    , "(2, b : 5) of (a? : from 0 to 8, b? : from 0 to 8)"
    , "(\"(b : 5; 2)\" ~> \"%({a? : from 0 to 8; b? : from 0 to 8})\")[1] of {b? : Int; a? : Int}"
    , "(if true then 2 else (1 and false)) of from 0 to 5"
    , "((if false then (1 and false) else 2) ~> from 0 to 5) of Int"
    , "(from 0 to 5 <~ (if true then 2 else (1 and false))) = (2 ~> from 0 to 5)"
    , "(if true then (b? : from 0 to 5 := 2) else (1 and false)) of (b? : Int)"
    ]
  expectSourceRejection "keyword schema rejects an invalid bound"
    "\"from nope to 5\" ~> \"from %Int to %Int\""
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      _ -> False)
  expectSourceRejection "keyword schema rejects an invalid condition"
    "\"if 1 then\" ~> \"if %Bool then\""
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      _ -> False)

testSlotOrdinalDistinctness :: IO ()
testSlotOrdinalDistinctness = do
  let stringType = Types.listTypeValue Types.charTypeValue
  let coalizedString = Coalization testStringType
      allKeywordDomain = AtlasMap
        [AsciiStringLiteral "all", coalizedString]
      unitFunction domain = FunctionType domain (AtlasMap [])
  assert "different exact slot ordinals distinguish function alternatives"
    (case evaluateClosedWithDeclarations
        [evaluatedDependentDeclaration "Str" stringType]
        (EitherType
          (unitFunction allKeywordDomain)
          (unitFunction coalizedString)) of
      Right _ -> True
      Left _ -> False)

testGenericProductOrdinalIndexing :: (?stdScope :: StandardLibraryScope) => IO ()
testGenericProductOrdinalIndexing = do
  expectSourceValue
      "two natural coordinates"
      "(&n? :: (Nat; Nat)) -> Any do yield n" $ \grid -> do
        let valueMap = interpretedMap grid
            omegaPlusTwo = addOrdinals omega (finiteOrdinal 2)
        assert "Nat products have omega-squared order"
          (interpretedMapFinalOrderType valueMap == ordinal [1, 0, 0])
        assert "Nat products use row-major ordinal blocks"
          ( fmap renderInterpretedValue
              (interpretedMapValueAt valueMap omegaPlusTwo)
              == Just "(1; 2)"
          )
  expectSourceValue
      "finite descending product"
      ( "(&n? :: (from 5 to 10; from 9 to -5)) -> Any "
          <> "do yield n"
      ) $ \grid -> do
        let valueMap = interpretedMap grid
            renderedAt position =
              renderInterpretedValue <$>
                interpretedMapValueAt valueMap (finiteOrdinal position)
        assert "finite product order is the product of component orders"
          (interpretedMapFinalOrderType valueMap == finiteOrdinal 90)
        assertEqual
          "descending components retain their written order"
          (map Just ["(5; 9)", "(5; -5)", "(6; 9)", "(10; -5)"])
          (map renderedAt [0, 14, 15, 89])
  expectSourceValue
      "finite coordinate before Nat"
      "(&n? :: (from 5 to 10; Nat)) -> Any do yield n" $ \grid -> do
        let valueMap = interpretedMap grid
            omegaPlusThree = addOrdinals omega (finiteOrdinal 3)
        assert "an infinite inner coordinate creates one omega block per outer value"
          (interpretedMapFinalOrderType valueMap == ordinal [6, 0])
        assert "transfinite access enters the second omega block"
          ( fmap renderInterpretedValue
              (interpretedMapValueAt valueMap omegaPlusThree)
              == Just "(6; 3)"
          )
  expectSourceValue
      "limit endpoint is not an ordinal-indexed family"
      ( "(&n? :: (from 0 to Infinity; from 0 to 1)) -> Any "
          <> "do yield n"
      ) $ \grid ->
        assert "a positive-infinity endpoint prevents map projection"
          ( interpretedMapFinalOrderType (interpretedMap grid)
              == finiteOrdinal 0
          )
  expectSourceValue
      "negative limit endpoint is not an ordinal-indexed family"
      ( "(&n? :: (from 0 to -Infinity; from 0 to 1)) -> Any "
          <> "do yield n"
      ) $ \grid ->
        assert "a negative-infinity endpoint prevents map projection"
          ( interpretedMapFinalOrderType (interpretedMap grid)
              == finiteOrdinal 0
          )

testStringTemplates :: (?stdScope :: StandardLibraryScope) => IO ()
testStringTemplates = do
  expectSourceValue
      "Int template excludes Infinity"
      "\"Infinity\" of \"%Int\"" $ \value ->
    assert "Infinity is not an Int template member"
      (renderInterpretedValue value == "false")
  expectSourceValue
      "IntLimit template includes Infinity"
      "\"Infinity\" of \"%IntLimit\"" $ \value ->
    assert "Infinity is an IntLimit template member"
      (renderInterpretedValue value == "true")

  expectSourceValue
      "surface arithmetic interpolation equality"
      "\"2 + 2 = %(2+2)\" = \"2 + 2 = 4\"" $ \value ->
    assert "the interpolated arithmetic result equals the expected string"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "comma-composed interpolations of distinct bindings"
      "do x := 2; y := 5 yield (\"%(x)\",\"%(y)\")" $ \value ->
    assert "the composed total interpolations produce a Str value"
      (interpretedValueKind value == AsciiStringValueKind)
  expectSourceValue
      "IdenStr template accepts a compact-string value"
      "\"My name is alco\" ~> \"My name is %IdenStr\"" $ \value ->
    assert "a compact name matches IdenStr"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "\"My name is alco\" ~> \"My name is %IdenStr\""
      )
  expectSourceRejection
    "IdenStr template rejects whitespace within the captured value"
    "\"My name is whatever you call me\" ~> \"My name is %IdenStr\""
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      _ -> False)
  expectSourceRejection
    "IdenStr rejects a digit-leading alphanumeric string"
    "\"345abc\" ~> \"%IdenStr\""
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      _ -> False)
  expectSourceRejection
    "IdenStr rejects an entirely numeric string"
    "\"12\" ~> \"%IdenStr\""
    (\case
      AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember -> True
      _ -> False)
  expectSourceValue
      "a space separates adjacent IdenStr interpolations"
      "\"name alco\" ~> \"%IdenStr %IdenStr\"" $ \value ->
    assert "the separated identifier values are selected uniquely"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "\"name alco\" ~> \"%IdenStr %IdenStr\""
      )
  expectSourceRejection
    "adjacent IdenStr interpolations are ambiguous"
    "\"%IdenStr%IdenStr\""
    (\case
      AmbiguousStringTemplate -> True
      _ -> False)
  expectSourceValue
      "numeric template with an apostrophe suffix"
      "$12' of \"%(Nat)'\"" $ \value ->
    assert "the compact string belongs to the suffixed Nat template"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "plain identifier value belongs to an optional identifier template"
      "\"my name is alco\" of \"my name is %(ie? : IdenStr)\"" $ \value ->
    assert "the missing-name branch renders the plain identifier value"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "canonical optional assignment belongs to its string template"
      ( "\"my name is (ie? : IdenStr := $alco)\" of "
          <> "\"my name is %(ie? : IdenStr)\""
      ) $ \value ->
    assert "the present-name branch renders its canonical assignment"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "noncanonical assignment spelling is outside the template"
      ( "\"my name is (ie := $alco)\" of "
          <> "\"my name is %(ie? : IdenStr)\""
      ) $ \value ->
    assert "only the optional canonical assignment spelling is accepted"
      (renderInterpretedValue value == "false")
  expectSourceValue
      "simple identifier type has an injective string conversion"
      "\"ie : 12\" of \"%(ie : Nat)\"" $ \value ->
    assert "a direct simple identifier member is decoded canonically"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "Either containing a simple identifier type is injective"
      "\"ie : 12\" of \"%(ie : Nat | IdenStr)\"" $ \value ->
    assert "the simple identifier alternative is decoded canonically"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "other branch beside a simple identifier type remains injective"
      "\"alco\" of \"%(ie : Nat | IdenStr)\"" $ \value ->
    assert "the string-valued alternative retains identity conversion"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "template specification index zero selects the complete source string"
      "(my_val : \"%IdenStr %Int\" := \"alco 100\") [0]" $ \value ->
    assert "the first match projection is always the source string"
      (renderInterpretedValue value == "\"alco 100\"")
  expectSourceValue
      "template specification index one selects the IdenStr hole"
      "(my_val : \"%IdenStr %Int\" := \"alco 100\") [1]" $ \value ->
    assert "the second match projection is the first typed hole"
      (renderInterpretedValue value == "$alco ~> IdenStr")
  expectSourceValue
      "template specification index two selects the Int hole"
      "(my_val : \"%IdenStr %Int\" := \"alco 100\") [2]" $ \value ->
    assert "the third match projection is the second typed hole"
      (renderInterpretedValue value
        == "100 ~> Int")
  expectSourceValue
      "projected numerical specifications participate in arithmetic"
      "(my_val : \"%IdenStr %Int\" := \"alco 12\") [2] * 5 = 60" $ \value ->
    assert "a specification with a valued-range target coerces to its source"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "a projected capture participates in subfederation"
      "((\"%Int\" <~ \"5\")[1]) of Int" $ \value ->
    assert "projection retains the capture's type relationship"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "a projected capture participates in specification"
      "((\"%Int\" <~ \"5\")[1]) ~> Int" $ \value ->
    assert "projection composes through ordinary specification"
      (renderInterpretedValue value == "5 ~> Int")
  expectSourceValue
      "a whole-string interpolation exposes its source at index zero"
      "(\"%Str\" <~ \"hello world\") [0]" $ \value ->
    assertEqual "the source remains the complete matched string"
      "\"hello world\"" (renderInterpretedValue value)
  expectSourceValue
      "a whole-string interpolation exposes its selection at index one"
      "(\"%Str\" <~ \"hello world\") [1]" $ \value ->
    assertEqual "the capture retains its declarative target"
      "\"hello world\" ~> Str" (renderInterpretedValue value)
  expectSourceValue
      "a holeless string specification keeps ordinary string indexing"
      "(\"hello world\" <~ \"hello world\") [0]" $ \value ->
    assert "no synthetic Str capture is introduced"
      (renderInterpretedValue value == "$h")
  let template = testStringTemplate
        [ templateLiteral "example"
        , TemplateInterpolation
            (Addition (natural 2) (natural 2))
        ]
  expectValue "arithmetic interpolation" template $ \value ->
    assert "a fully total template collapses to one ASCII string"
      ( interpretedValueKind value == AsciiStringValueKind
        && Types.interpretedValueHasTotalMap value
        && renderInterpretedValue value == "$example4"
      )
  expectValue
      "numeric interpolation"
      (testStringTemplate [TemplateInterpolation (natural 4)]) $ \value ->
    assert "numeric interpolation produces a string rather than an integer"
      ( interpretedValueKind value == AsciiStringValueKind
        && interpretedInteger value == Nothing
        && renderInterpretedValue value == "\"4\""
      )
  expectValue
      "negative interpolation"
      (testStringTemplate
        [TemplateInterpolation (Minus (natural 10))]) $ \value ->
    assert "compound signed values retain their canonical minus spelling"
      ( interpretedValueKind value == AsciiStringValueKind
        && renderInterpretedValue value == "\"-10\""
      )
  expectValue
      "string interpolation"
      (testStringTemplate
        [ templateLiteral "hello, "
        , TemplateInterpolation (AsciiStringLiteral "world")
        , templateLiteral "!"
        ]) $ \value ->
    assert "toString strips the interpolated string's source delimiter"
      (renderInterpretedValue value == "\"hello, world!\"")
  expectValue
      "empty string interpolation"
      (testStringTemplate
        [ templateLiteral "left"
        , TemplateInterpolation (AsciiStringLiteral "")
        , templateLiteral "right"
        ]) $ \value ->
    assert "empty interpolated strings are concatenation identities"
      (renderInterpretedValue value == "$leftright")
  expectValue
      "map interpolation"
      (testStringTemplate
        [TemplateInterpolation
          (AtlasMap [natural 1, natural 2])]) $ \value ->
    assert "total maps use their canonical pretty spelling"
      (renderInterpretedValue value == "\"(1; 2)\"")
  expectValue
      "Boolean interpolation"
      (testStringTemplate
        [TemplateInterpolation (testBoolean True)]) $ \value ->
    assert "non-string total values use canonical source text"
      (renderInterpretedValue value == "$true")
  expectValue
      "single non-total interpolation"
      (testStringTemplate
        [TemplateInterpolation testNaturalType]) $ \value ->
    assert "a non-total hole remains a non-total string federation"
      ( interpretedValueKind value == AsciiStringValueKind
        && not (Types.interpretedValueHasTotalMap value)
        && renderInterpretedValue value == "\"%(from 0 up)\""
      )
  expectValue
      "fixed prefix and suffix around a non-total interpolation"
      (testStringTemplate
        [ templateLiteral "n="
        , TemplateInterpolation testNaturalType
        , templateLiteral "."
        ]) $ \value ->
    assert "singletons concatenate with a non-total string federation"
      ( interpretedValueKind value == AsciiStringValueKind
        && not (Types.interpretedValueHasTotalMap value)
      )
  expectValue
      "delimiter-separated non-total interpolations"
      (testStringTemplate
        [ TemplateInterpolation testNaturalType
        , templateLiteral ":"
        , TemplateInterpolation testNaturalType
        ]) $ \value ->
    assert "a delimiter excluded from Nat establishes a unique boundary"
      ( interpretedValueKind value == AsciiStringValueKind
        && not (Types.interpretedValueHasTotalMap value)
      )
  let separatedNaturals =
        testStringTemplate
          [ TemplateInterpolation testNaturalType
          , templateLiteral ":"
          , TemplateInterpolation testNaturalType
          ]
  expectValue
      "\"12:3\" ~> \"%Nat:%Nat\" terminates"
      (AsciiStringLiteral "12:3" ~> separatedNaturals) $ \value ->
    assert "a concrete delimited string selects both natural fields"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "\"12:3\" ~> \"%(from 0 up):%(from 0 up)\""
      )
  assert "an invalid natural field is finitely refuted"
    (case evaluateClosedExpression
        (AsciiStringLiteral "12:x" ~> separatedNaturals) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationSpecificationHasNoMatchingMember) -> True
      _ -> False)
  expectValue
      "matching delimited string-template subfederation"
      (subfederation separatedNaturals separatedNaturals) $ \value ->
    assert "string-template inclusion follows the same component structure"
      (renderInterpretedValue value == "true")
  expectValue
      "delimited string template is a Str subfederation"
      (subfederation separatedNaturals testStringType) $ \value ->
    assert "every member produced by the template is a string"
      (renderInterpretedValue value == "true")
  let booleanTemplate =
        testStringTemplate [TemplateInterpolation testBoolExpr]
      adjacentBooleans =
        testStringTemplate
          [ TemplateInterpolation testBoolExpr
          , TemplateInterpolation testBoolExpr
          ]
      optionalIntegerTemplate =
        testStringTemplate
          [TemplateInterpolation (maybeType testIntegerType)]
  expectValue
      "\"true\" ~> \"%Bool\""
      (AsciiStringLiteral "true" ~> booleanTemplate) $ \value ->
    assert "a Boolean canonical spelling selects its Boolean member"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value == "$true ~> \"%Bool\""
      )
  expectValue
      "\"falsetrue\" ~> \"%Bool%Bool\""
      (AsciiStringLiteral "falsetrue" ~> adjacentBooleans) $ \value ->
    assert "adjacent fixed Boolean spellings have a unique split"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "$falsetrue ~> \"%Bool%Bool\""
      )
  expectValue
      "\"nothing\" ~> \"%(Maybe Int)\""
      (AsciiStringLiteral "nothing" ~> optionalIntegerTemplate) $ \value ->
    assert
      ("the optional missing constructor selects through toString: got "
        <> renderInterpretedValue value)
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "$nothing ~> \"%(Maybe Int)\""
      )
  expectValue
      "non-digit delimiter between natural interpolations"
      (testStringTemplate
        [ TemplateInterpolation testNaturalType
        , templateLiteral "-"
        , TemplateInterpolation testNaturalType
        ]) $ \value ->
    assert "a dash also cannot occur in Nat's rendered members"
      (not (Types.interpretedValueHasTotalMap value))
  expectValue
      "natural then arbitrary string separated by a delimiter"
      (testStringTemplate
        [ TemplateInterpolation testNaturalType
        , templateLiteral ":"
        , TemplateInterpolation testStringType
        ]) $ \value ->
    assert "a delimiter excluded from the left side fixes the first split"
      (not (Types.interpretedValueHasTotalMap value))
  expectValue
      "arbitrary string then natural separated by a delimiter"
      (testStringTemplate
        [ TemplateInterpolation testStringType
        , templateLiteral ":"
        , TemplateInterpolation testNaturalType
        ]) $ \value ->
    assert "a delimiter excluded from the right side fixes the final split"
      (not (Types.interpretedValueHasTotalMap value))
  assert "a possible natural digit is not a safe delimiter"
    (case evaluateClosedExpression
        (testStringTemplate
          [ TemplateInterpolation testNaturalType
          , templateLiteral "1"
          , TemplateInterpolation testNaturalType
          ]) of
      Left AmbiguousStringTemplate -> True
      _ -> False)
  expectValue
      "three delimiter-separated non-total interpolations"
      (testStringTemplate
        [ TemplateInterpolation testNaturalType
        , templateLiteral ":"
        , TemplateInterpolation testNaturalType
        , templateLiteral ":"
        , TemplateInterpolation testNaturalType
        ]) $ \value ->
    assert "the final-delimiter proof composes for repeated fields"
      (not (Types.interpretedValueHasTotalMap value))
  expectValue
      "nested non-total string template interpolation"
      (testStringTemplate
        [TemplateInterpolation
          (testStringTemplate
            [ templateLiteral "n="
            , TemplateInterpolation testNaturalType
            ])]) $ \value ->
    assert "toString is identity on an already converted template federation"
      ( interpretedValueKind value == AsciiStringValueKind
        && not (Types.interpretedValueHasTotalMap value)
      )
  assert "adjacent Nat interpolations have a dedicated ambiguity error"
    (case evaluateClosedExpression
        (testStringTemplate
          [ TemplateInterpolation testNaturalType
          , TemplateInterpolation testNaturalType
          ]) of
      Left AmbiguousStringTemplate -> True
      _ -> False)
  assert "adjacent Str interpolations are ambiguous"
    (case evaluateClosedExpression
        (testStringTemplate
          [ TemplateInterpolation testStringType
          , TemplateInterpolation testStringType
          ]) of
      Left AmbiguousStringTemplate -> True
      _ -> False)
  assert "a delimiter cannot disambiguate arbitrary Str values"
    (case evaluateClosedExpression
        (testStringTemplate
          [ TemplateInterpolation testStringType
          , templateLiteral ":"
          , TemplateInterpolation testStringType
          ]) of
      Left AmbiguousStringTemplate -> True
      _ -> False)
  case Types.naturalTypeValue of
    Right naturals -> do
      sameStr <- either (fail . show) pure (Strings.stringValue "same")
      let dependentArgument =
            Types.dependentArgumentTemplateTypeValue Nothing sameStr (const (Right sameStr)) naturals
      assert "dependent argument type carries an injective presentation proof"
        (case canonicalValueTextInScope hostScope dependentArgument of
          Right _ -> True
          Left _ -> False)
    Left rejection ->
      fail ("Nat construction was rejected: " <> show rejection)
  expectValue
      "interpolated output is not reparsed"
      (testStringTemplate
        [ TemplateInterpolation (AsciiStringLiteral "$4")
        , TemplateInterpolation (AsciiStringLiteral "#text")
        ]) $ \value ->
    assert "dollar and hash characters produced by holes remain data"
      (renderInterpretedValue value == "\"$4\\#text\"")
  assert "errors raised inside a hole are not reported as ambiguity"
    (case evaluateClosedExpression
        (testStringTemplate
          [TemplateInterpolation
            (Addition (AsciiStringLiteral "x") (natural 1))]) of
      Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
      _ -> False)

testLookupFoliageTraversal :: (?stdScope :: StandardLibraryScope) => IO ()
testLookupFoliageTraversal =
  case runProgramIn ?stdScope (unlines
      [ "$\"cell2.0\" := 20"
      , "$\"cell0.2\" := 2"
      , "$\"cell1.1\" := 11"
      , "$\"cell1.0\" := 10"
      , "$\"cell0.1\" := 1"
      , "$\"cell0.0\" := 0"
      , "rows := ~\"cell%Nat.%Nat\""
      , "yield (rows[0].key; rows[1].key; rows[2].key; "
          <> "rows[3].key; rows[4].key; rows[5].key)"
      ]) of
    Left failure -> assertFailure
      ("transfinite lookup failed: " <> show failure)
    Right value -> assertEqual
      "omega-squared captures use Cantor-diagonal foliage order"
      "(\"cell0.0\"; \"cell0.1\"; \"cell1.0\"; \"cell0.2\"; \"cell1.1\"; \"cell2.0\")"
      (renderInterpretedValue value)

testComputedIdentifierRequiresString :: IO ()
testComputedIdentifierRequiresString = do
  assertBool "a natural value is not a string even if it could serve as a character"
    (case evaluateClosedExpression (IdentifierExpression (natural 65)) of
      Left (LookupRequiresString _) -> True
      _ -> False)
  value <- either (fail . show) pure (Strings.stringValue "A")
  assertEqual "a computed string is a valid identifier name"
    (Right (canonicalIdentifier "A"))
    (Types.interpretedSemanticResult <$> evaluateClosedWithDeclarations
      [evaluatedDependentDeclaration "name" value]
      (IdentifierExpression (IdentifierReference (SimpleIdentifierString "name"))))

testCallableBranchSyntax :: IO ()
testCallableBranchSyntax = do
  let captureSchema = Types.syntaxCategoryTypeValue Types.ExpressionAST
      fixture prefix argument =
        let headExpression = IdentifierExpressionBody (testStringTemplate
              [templateLiteral prefix, TemplateInterpolation
                (identifierReference "capture_schema")])
            declaration = sourceDependentDeclarationBinding DependentDeclaration
              { dependentDeclarationHead = headExpression
              , dependentDeclarationModifierApplications = [DeclarationRule]
              , dependentDeclarationImplementation = FunctionType
                  (natural argument) testAnyExpr
              }
            branch = DeclarationBranchReference headExpression 0 Nothing
        in ([evaluatedDependentDeclaration "capture_schema" captureSchema, declaration], branch)
      callable select prefix argument =
        let (bindings, branch) = fixture prefix argument
        in evaluateClosedWithDeclarations bindings (select branch)
      invoke branch = DeclarationBranchApplication branch [natural 7]
      inspect value = Types.interpretedFunction value >>= Types.functionSyntax
  first <- either (fail . show) pure (callable invoke "form " 0)
  same <- either (fail . show) pure (callable invoke "form " 0)
  sharedDomain <- either (fail . show) pure (callable invoke "other " 0)
  separateDomain <- either (fail . show) pure (callable invoke "other " 1)
  family <- either (fail . show) pure
    (callable DeclarationBranchExpression "form " 0)
  assertBool "the family and its returned callable retain the same template"
    (case (inspect family, inspect first) of
      (Just familySyntax, Just memberSyntax) ->
        Types.functionSyntaxEquivalent familySyntax memberSyntax
      _ -> False)
  case inspect first of
    Just (Strings.ParameterizedTemplate _) -> pure ()
    _ -> assertFailure "the selected branch lost its parameterized function syntax"
  assertEqual "equivalent structural templates allow function subfederation"
    (Right (Types.interpretedSemanticResult (Types.booleanValue True)))
    (Types.interpretedSemanticResult <$> Types.subfederationValues first same)
  assertEqual "a different template refutes function subfederation"
    (Right (Types.interpretedSemanticResult (Types.booleanValue False)))
    (Types.interpretedSemanticResult <$> Types.subfederationValues first sharedDomain)
  assertBool "overload alternatives require distinct ordinary domains"
    (case Types.eitherValue first sharedDomain of
      Left EitherAlternativesNotDistinct -> True
      _ -> False)
  assertBool "distinct ordinary domains still admit the callable alternatives"
    (case Types.eitherValue first separateDomain of
      Right _ -> True
      _ -> False)
  familyValue <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings Types.rootEvaluationIdentity
      (fst (fixture "form " 0)))
  familyView <- maybe (fail "the declaration family has no named view") pure
    (Types.interpretedDependentDeclarationFamily familyValue)
  coalizedFamily <- either (fail . show) pure (Types.coalizeDependentDeclarationFamily familyView)
  assertEqual "collecting declarations needs no capture ordinal family"
    (Just (finiteOrdinal 2))
    (interpretedMapFinalOrderType . interpretedMap <$> coalizedFamily)

testDeclarationDescriptorIsNotAName :: IO ()
testDeclarationDescriptorIsNotAName = do
  range0Up <- either (fail . show) pure (Types.valuedNaturalRangeUpwardsValue 0)
  let prefix = "item "
      domainName = SimpleIdentifierString "CaptureDomain"
      domainReference = IdentifierReference domainName
      domainBase = extendDependentDeclarations
        [evaluatedDependentDeclaration "_range0Up" range0Up] hostScope
  domainScope <- either (fail . show) pure $
    evaluateDeclarationScope Types.rootEvaluationIdentity domainBase []
      [ DependentDeclaration (literalIdentifierExpression domainName) [] (identifierReference "_range0Up") ]
  let domainDeclaration = evaluatedDependentDeclaration "CaptureDomain" range0Up
      declaration = sourceDependentDeclarationBinding DependentDeclaration
        { dependentDeclarationHead = IdentifierExpressionBody (testStringTemplate
            [templateLiteral prefix, TemplateInterpolation domainReference])
        , dependentDeclarationModifierApplications = [DeclarationRule]
        , dependentDeclarationImplementation = identifierReference "missing_payload"
        }
      bindings = [domainDeclaration, declaration]
  schema <- either (fail . show) pure
    (evaluateExpressionInScope domainScope domainReference)
  descriptor <- (prefix <>) <$> either (fail . show) pure (Types.canonicalValueText schema)
  case evaluateClosedWithDeclarations bindings (identifierReference descriptor) of
    Left (UnknownIdentifier name) ->
      assertEqual "scope lookup reports the requested name" descriptor name
    Left failure -> assertFailure ("scope lookup demanded the descriptor: " <> show failure)
    Right _ -> assertFailure "scope lookup treated the descriptor as a concrete name"
  family <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings Types.rootEvaluationIdentity bindings)
  view <- maybe (fail "the declaration family has no named view") pure
    (Types.interpretedDependentDeclarationFamily family)
  coalized <- either (fail . show) pure (Types.coalizeDependentDeclarationFamily view)
  assertEqual "the family enumeration matches the member count (1 + omega = omega)" (Just omega)
    (interpretedMapFinalOrderType . interpretedMap <$> coalized)
  assertEqual "the named view excludes the rendered descriptor" (Right False)
    (maybe False (const True) <$> Types.selectNamedNamespaceMember (Types.dependentDeclarationFamilyNamespace view) descriptor)
  let evaluated = declaration
        { dependentDeclarationBindingImplementation =
            EvaluatedDependentDeclarationImplementation
              (Types.InterpretedDependentDeclarationValue (Types.naturalValue 7)) }
  assertEqual "evaluated bindings also exclude the descriptor" (Left (UnknownIdentifier descriptor))
    (Types.interpretedSemanticResult <$>
      evaluateClosedWithDeclarations [domainDeclaration, evaluated]
        (identifierReference descriptor))
  assertEqual "evaluated bindings resolve the concrete name"
    (Right (Types.interpretedSemanticResult (Types.naturalValue 7)))
    (Types.interpretedSemanticResult <$>
      evaluateClosedWithDeclarations [domainDeclaration, evaluated]
        (identifierReference (prefix <> show (2 :: Integer))))

testPointwiseTemplateNameEvidence :: IO ()
testPointwiseTemplateNameEvidence = do
  let literals first second = EitherType (AsciiStringLiteral first) (AsciiStringLiteral second)
      template left separator right = testStringTemplate
        [ TemplateInterpolation left
        , templateLiteral separator
        , TemplateInterpolation right
        ]
      finite = template (literals "user" "item") ":" (literals "last" "first")
      text = "user:last"
      matched = AsciiStringLiteral text ~> finite
      captureResult value = Types.interpretedSemanticResult
        (maybe value id (Types.interpretedSpecificationSourceValue value))
      recover expression position = captureResult <$>
        evaluateClosedExpression (MapAccess expression (natural position))
  assertEqual "the finite image contains complete string members"
    (Right (Just ["item:first", "item:last", "user:first", "user:last"]))
    ((fmap (map (maybe "" Strings.nonEmptyStringToText) . snd) . Strings.langFiniteEnumeration =<<)
      . Strings.stringLanguageOf <$> evaluateClosedExpression finite)
  assertEqual "the first projection is the original source string"
    (Right (canonicalString text)) (recover matched 0)
  assertEqual "the inverse retains the whole left capture"
    (Right (canonicalString "user")) (recover matched 1)
  assertEqual "the inverse retains the whole right capture"
    (Right (canonicalString "last")) (recover matched 2)
  let bindings =
        [ evaluatedDependentDeclaration "item:first" (Types.naturalValue 8)
        , evaluatedDependentDeclaration text (Types.naturalValue 7)
        ]
      firstLookupKey = do
        row <- evaluateClosedWithDeclarations bindings (MapAccess (Lookup finite) (natural 0))
        key <- testNamedAccessValue row "key"
        pure (Types.interpretedSemanticResult (maybe key id (Types.identifierUnderlyingValue key)))
  assertEqual "textual lookup uses the same inverse and its source order"
    (Right (canonicalString text)) firstLookupKey
  case evaluateClosedExpression (template (literals "1" "12") "" (literals "3" "23")) of
    Left (OverlappingNames overlap) -> assertEqual "the collision names both tuples"
      (Just "123") (Types.nameOverlapWitness overlap)
    Left failure -> assertFailure (show failure)
    Right _ -> assertFailure "pointwise construction admitted a collision"
  let character = Types.charTypeValue
  let domain = Types.coalizeValue (Types.listTypeValue character)
      open = testStringTemplate
        [ templateLiteral "["
        , TemplateInterpolation
            (MapConcatenation (AsciiStringLiteral "text:") (identifierReference "Text"))
        , templateLiteral "]"
        ]
      evaluateOpen = evaluateClosedWithDeclarations [evaluatedDependentDeclaration "Text" domain]
  assertEqual "an anchored open image retains the selected string"
    (Right (canonicalString "text:long]text"))
    (captureResult <$> evaluateOpen
      (MapAccess (AsciiStringLiteral "[text:long]text]" ~> open) (natural 1)))
  case evaluateOpen (AsciiStringLiteral "[missing prefix]" ~> open) of
    Left (AtlasMapFederationOperationRefuted AtlasMapFederationSpecificationHasNoMatchingMember) -> pure ()
    Left failure -> assertFailure (show failure)
    Right _ -> assertFailure "a string outside the image was accepted"

testPointwiseNumericalTemplate :: IO ()
testPointwiseNumericalTemplate = do
  let bound = vnru 5
      wrapped = testStringTemplate
        [templateLiteral "item:", TemplateInterpolation bound, templateLiteral "."]
      captureValue value = Types.interpretedSemanticResult
        (maybe value id (Types.interpretedSpecificationSourceValue value))
      source = AsciiStringLiteral "item:14."
      expected = Types.interpretedSemanticResult (Types.naturalValue 14)
  mapM_ (\matched -> assertEqual "specification recovers the original numerical witness"
      (Right expected) (captureValue <$> evaluateWithTestRanges (MapAccess matched (natural 1))))
    [source ~> wrapped, ReverseMapSpecification wrapped source]
  numeric <- either (fail . show) pure (evaluateWithTestRanges bound)
  assertBool "canonical presentation renders the numerical range"
    (either (const False) (const True) (canonicalValueTextInScope hostScope numeric))
  let bareTemplate = testStringTemplate [TemplateInterpolation bound]
  decoded <- either (fail . show) pure
    (evaluateWithTestRanges (MapAccess (AsciiStringLiteral "14" ~> bareTemplate) (natural 1)))
  assertEqual "template specification returns the typed source witness" expected (captureValue decoded)
  mapM_ (\key -> case evaluateWithTestRanges (AsciiStringLiteral key ~> wrapped) of
      Left (AtlasMapFederationOperationRefuted AtlasMapFederationSpecificationHasNoMatchingMember) -> pure ()
      Left failure -> assertFailure (show failure)
      Right _ -> assertFailure ("accepted invalid decimal spelling " <> key))
    ["item:4.", "item:014.", "item:+14."]
  let character = Types.charTypeValue
  let stringDomain = Types.coalizeValue (Types.listTypeValue character)
      reversed = testStringTemplate
        [ TemplateInterpolation (identifierReference "Text")
        , templateLiteral ":"
        , TemplateInterpolation (vird (-1))
        ]
      matched = AsciiStringLiteral "prefix:with:colons:-14" ~> reversed
      recover index = captureValue <$> evaluateClosedWithDeclarations
        (evaluatedDependentDeclaration "Text" stringDomain : testRangeBindings)
        (MapAccess matched (natural index))
  assertEqual "the final decimal determines the cut even when the string contains delimiters"
    (Right (canonicalString "prefix:with:colons")) (recover 1)
  assertEqual "a reverse cut preserves the written order and the sign"
    (Right (Types.interpretedSemanticResult (Types.integerValue (-14)))) (recover 2)
  let flags = testStringTemplate
        (replicate 2 (TemplateInterpolation
          (EitherType (AsciiStringLiteral "false") (AsciiStringLiteral "true"))))
  assertEqual "finite string-union siblings are proved exhaustively"
    (Right (Just ["falsefalse", "falsetrue", "truefalse", "truetrue"]))
    ((fmap (map (maybe "" Strings.nonEmptyStringToText) . snd) . Strings.langFiniteEnumeration =<<)
      . Strings.stringLanguageOf <$> evaluateClosedExpression flags)

testDeclarationNameImage :: IO ()
testDeclarationNameImage = do
  let prefix = "item "
      name number = prefix <> show (number :: Integer)
      branch domain = testStringTemplate
        [ templateLiteral prefix
        , TemplateInterpolation (AST.dependentArgumentType "_member" domain)
        ]
      resolve = resolveWith [] []
      resolveWith modifiers outer left right body key =
        evaluateClosedWithDeclarations
          (testRangeBindings <> outer <> [sourceDependentDeclarationBinding DependentDeclaration
            { dependentDeclarationHead = IdentifierExpressionBody (EitherType left right)
            , dependentDeclarationModifierApplications = modifiers
            , dependentDeclarationImplementation = body
            }])
          (identifierReference key)
      finiteLeft = branch (vnr 0 3)
      finiteRight = branch (vnr 5 8)
      openFrom = branch . vnru
      missingBody = identifierReference "missing_payload"
      expectOverlap expected result = case result of
        Left (OverlappingNames overlap) -> do
          assertEqual "overlap retains a concrete witness when available" expected
            (Types.nameOverlapWitness overlap)
          assertBool "the alternatives are carried as structural providers"
            (case Types.nameOverlapProviders overlap of
              Just _ -> True
              Nothing -> False)
        Left failure -> assertFailure ("unexpected name decision: " <> show failure)
        Right _ -> assertFailure "the alternatives were admitted without disjointness"
  assertEqual "selection recovers a capture from the second alternative"
    (Right (Types.interpretedSemanticResult (Types.naturalValue 6)))
    (Types.interpretedSemanticResult <$>
      resolve finiteLeft finiteRight (identifierReference "_member") (name 6))
  expectOverlap (Just (name 2))
    (resolve finiteLeft (branch (vnr 2 5)) missingBody (name 0))
  expectOverlap (Just (name 2))
    (resolve (EitherType finiteLeft (branch (vnr 2 5)))
      (AsciiStringLiteral "separate") missingBody "separate")
  expectOverlap (Just (name 12))
    (resolve (AsciiStringLiteral (name 12)) (openFrom 10) missingBody (name 12))
  expectOverlap (Just "item 10") (resolve (openFrom 0) (openFrom 10) missingBody (name 12))
  assertEqual "an incompatible skeleton leaves its schema undemanded"
    (Right (Types.interpretedSemanticResult (Types.naturalValue 14)))
    (Types.interpretedSemanticResult <$> resolveWith [DeclarationRule] []
      (testStringTemplate
        [templateLiteral "other ", TemplateInterpolation (identifierReference "missing_schema")])
      (AsciiStringLiteral "separate") (EllipsisNatural 14) "separate")
  let character = Types.charTypeValue
  let textDomain = Types.coalizeValue (Types.listTypeValue character)
      text = "a value with a space"
      suffix = " end"
      stringBranch = testStringTemplate
        [ templateLiteral prefix
        , TemplateInterpolation (AST.dependentArgumentType "_member"
            (identifierReference "TextDomain"))
        , templateLiteral suffix
        ]
  assertEqual "an open string uses the anchored suffix and retains its witness"
    (Right (canonicalString text))
    (Types.interpretedSemanticResult <$>
      resolveWith [DeclarationRule] [evaluatedDependentDeclaration "TextDomain" textDomain]
        stringBranch (AsciiStringLiteral "fallback") (identifierReference "_member")
        (prefix <> text <> suffix))

testDeclarationWitnessOrder :: IO ()
testDeclarationWitnessOrder = do
  let headFor first second = testStringTemplate
        [ templateLiteral "pair "
        , TemplateInterpolation (AST.dependentArgumentType "_first" first)
        , templateLiteral " with "
        , TemplateInterpolation (AST.dependentArgumentType "second" second)
        ]
      declaration first second body =
        DependentDeclaration (IdentifierExpressionBody (headFor first second)) [DeclarationRule] body
      positionalResult = Addition
        (Multiplication (natural 10) (identifierReference "_first"))
        (identifierReference "second")
      closed body = declaration (vnr 2 3) (vnr 8 9) body
      key = "pair 2 with 8"
      assertResult :: String -> Either InterpretingError InterpretedValue -> IO ()
      assertResult label result = assertEqual label
        (Right (Types.interpretedSemanticResult (Types.naturalValue 28)))
        (Types.interpretedSemanticResult <$> result)
      evaluate decl = evaluateClosedWithDeclarations
        (testRangeBindings <> [sourceDependentDeclarationBinding decl])
        (identifierReference key)
      makeFamily decl = either (fail . show) pure
        (evaluateClosedWithDeclarations (hostBinding : testRangeBindings)
          (FunctionApplication
            (FunctionApplication (FunctionTypeExpression testAnyExpr testAnyExpr)
              (hostDoExpression [decl] (identifierReference "this")))
            (AtlasMap [])))
  assertResult "lexical lookup uses the recovered slot order" (evaluate (closed positionalResult))
  assertResult "open numeric images use the same invocation"
    (evaluate (declaration (vnru 2) (vnru 8) positionalResult))
  family <- makeFamily (closed positionalResult)
  assertResult "the named view uses the same witness" (testNamedAccessValue family key)
  ordinalMap <- coalizedFamily family
  row <- either (fail . show) pure (Types.interpretedMapValueAtChecked (interpretedMap ordinalMap) (finiteOrdinal 0))
    >>= maybe (fail "the ordinal view lost the first witness") pure
  assertResult "ordinal projection applies the same slot order" (Right row)
  let alternativeHead = EitherType
        (headFor (vnr 2 3) (vnr 8 9))
        (headFor (vnr 5 6) (vnr 8 9))
      alternativeDecl = DependentDeclaration (IdentifierExpressionBody alternativeHead) [DeclarationRule] positionalResult
  combinedMap <- makeFamily alternativeDecl >>= coalizedFamily
  let firstOrder = interpretedMapFinalOrderType (interpretedMap ordinalMap)
  laterRow <- either (fail . show) pure
    (Types.interpretedMapValueAtChecked (interpretedMap combinedMap) firstOrder)
    >>= maybe (fail "the ordinal view lost the later branch") pure
  assertEqual "the next branch begins after the first branch's witness family"
    (Just 58)
    (Types.interpretedInteger laterRow)
  let transfiniteHead = EitherType
        (headFor (vnru 2) (vnr 8 8))
        (headFor (vnr 5 6) (vnr 9 9))
      transfiniteDecl body = DependentDeclaration (IdentifierExpressionBody transfiniteHead) [DeclarationRule] body
  transfiniteMap <- makeFamily (transfiniteDecl positionalResult) >>= coalizedFamily
  laterInfinite <- either (fail . show) pure
    (Types.interpretedMapValueAtChecked (interpretedMap transfiniteMap) (finiteOrdinal 1))
  assertEqual "a transfinite first branch preserves the later branch's witness"
    (Just (Just 59))
    (Types.interpretedInteger <$> laterInfinite)
  failingMap <- makeFamily (transfiniteDecl (identifierReference "missing_ordinal_payload"))
    >>= coalizedFamily
  case Types.interpretedMapValueAtChecked (interpretedMap failingMap) (finiteOrdinal 0) of
    Left (UnknownIdentifier "missing_ordinal_payload") -> pure ()
    _ -> assertFailure "ordinal access did not preserve the selected payload failure"
  let contextualDecl = closed (identifierReference "it")
  contextualFamily <- makeFamily contextualDecl
  contextualMap <- coalizedFamily contextualFamily
  fromOrdinal <- firstMapValue contextualMap
  fromLexical <- either (fail . show) pure (evaluate contextualDecl)
  fromName <- either (fail . show) pure (testNamedAccessValue contextualFamily key)
  mapM_ assertContextual [fromLexical, fromName, fromOrdinal]
  let mixedHead = testStringTemplate
        [ templateLiteral "mixed "
        , TemplateInterpolation (AST.dependentArgumentType "first" (vnr 2 3))
        , templateLiteral " with "
        , TemplateInterpolation (EitherType (AsciiStringLiteral "none") (AsciiStringLiteral "eight"))
        ]
      mixedBranch = DeclarationBranchReference (IdentifierExpressionBody mixedHead) 0 Nothing
      mixedDecl body = DependentDeclaration (IdentifierExpressionBody mixedHead) [] body
      mixedBinding = sourceDependentDeclarationBinding (mixedDecl (identifierReference "it"))
      mixedKey = "mixed 2 with none"
      at label = either (fail . ((label <> ": ") <>) . show) pure
  mixedFamily <- makeFamily (mixedDecl (identifierReference "it"))
  mixedMap <- coalizedFamily mixedFamily
  mixedMember <- firstMapValue mixedMap
  mixedLexical <- at "mixed lexical access"
    (evaluateClosedWithDeclarations (testRangeBindings <> [mixedBinding])
      (identifierReference mixedKey))
  mixedNamed <- at "mixed named access" (testNamedAccessValue mixedFamily mixedKey)
  mixedApplied <- at "mixed branch application" (evaluateClosedWithDeclarations
    (testRangeBindings <> [mixedBinding])
    (FunctionApplication (DeclarationBranchExpression mixedBranch)
      (AtlasMap [AST.dependentArgumentType "first" (natural 2), AsciiStringLiteral "none"])))
  mapM_ assertMixed [mixedLexical, mixedNamed, mixedMember, mixedApplied]
  let anyFn body = FunctionApplication (FunctionTypeExpression testAnyExpr testAnyExpr) (hostDoExpression [] body)
      returningCallable = sourceDependentDeclarationBinding
        (DependentDeclaration (IdentifierExpressionBody mixedHead) [DeclarationRule]
          (anyFn (anyFn (identifierReference "first"))))
  callableResult <- at "call the mixed declaration's returned function"
    (evaluateClosedWithDeclarations (hostBinding : testRangeBindings <> [returningCallable])
      (FunctionApplication (identifierReference mixedKey) (natural 0)))
  assertEqual "the returned callable reads the same named capture"
    (Just 2) (Types.interpretedInteger callableResult)
  where
    firstMapValue mapVal = either (fail . show) pure
      (Types.interpretedMapValueAtChecked (interpretedMap mapVal) (finiteOrdinal 0))
      >>= maybe (fail "the declaration lost its first projected member") pure
    assertContextual contextual = do
      members <- maybe (fail "it lost its positional tuple") pure
        (Types.unpackPositionalArguments 2 contextual)
      assertEqual "it retains the capture names and their values"
        [(Just "_first", Just 2), (Just "second", Just 8)]
        [(name >>= fmap Strings.nonEmptyStringToText . Strings.nonEmptyLangSingleLiteral, Types.interpretedInteger value) | memberValue <- members
          , let (name, value) = Types.suppliedArgumentValue memberValue]
    assertMixed contextual = do
      members <- maybe (fail "mixed captures lost their positional tuple") pure
        (Types.unpackPositionalArguments 2 contextual)
      case [(name >>= fmap Strings.nonEmptyStringToText . Strings.nonEmptyLangSingleLiteral, value)
           | memberValue <- members
           , let (name, value) = Types.suppliedArgumentValue memberValue] of
        [(Just "first", first), (Nothing, second)] -> do
          assertEqual "the named capture comes first" (Just 2) (Types.interpretedInteger first)
          assertEqual "the unnamed capture attaches its annotation to the selected string"
            (Just (canonicalString "none"))
            (Types.interpretedSemanticResult <$> Types.interpretedSpecificationSourceValue second)
        _ -> assertFailure "mixed captures did not retain their slot boundaries"
    coalizedFamily family = do
      view <- maybe (fail "the declaration family has no named view") pure
        (Types.interpretedDependentDeclarationFamily family)
      either (fail . show) pure (Types.coalizeDependentDeclarationFamily view)
        >>= maybe (fail "the declaration family has no ordinal enumeration") pure

testFiniteTemplateLookup :: IO ()
testFiniteTemplateLookup = do
  let template = testStringTemplate
        [ templateLiteral "cell"
        , TemplateInterpolation (EitherType (natural 2) (natural 4))
        , templateLiteral "."
        , TemplateInterpolation (EitherType (natural 8) (natural 9))
        ]
      reference = IdentifierReference . SimpleIdentifierString
      failure = sourceDependentDeclarationBinding DependentDeclaration
        { dependentDeclarationHead = literalIdentifierExpression
            (SimpleIdentifierString "cell4.9")
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = reference "missing_payload"
        }
      provider name = evaluatedDependentDeclaration name (Types.naturalValue 0)
      bindings = [failure, provider "cell2.9", provider "cell4.8", provider "cell5.9"]
      run declarations expression = evaluateClosedWithDeclarations declarations expression
      query = Lookup template
  case run bindings query of
    Left failureValue -> assertFailure ("finite lookup failed: " <> show failureValue)
    Right rows -> do
      let rowMap = interpretedMap rows
      assertEqual "only names with witnesses contribute to row count"
        (finiteOrdinal 3) (interpretedMapFinalOrderType rowMap)
      assertBool "past the end is absent"
        (case Types.interpretedMapValueAtChecked rowMap (finiteOrdinal 3) of
          Right Nothing -> True
          _ -> False)
      assertBool "the payload error is deferred to access to its row"
        (case Types.interpretedMapValueAtChecked rowMap (finiteOrdinal 2) of
          Left (UnknownIdentifier "missing_payload") -> True
          _ -> False)
      let keyAt index =
            Types.interpretedMapValueAtChecked rowMap (finiteOrdinal index)
              >>= traverse (\row -> do
                key <- testNamedAccessValue row "key"
                Types.canonicalValueText
                  (maybe key id (Types.identifierUnderlyingValue key)))
      assertEqual "scope order does not affect product order"
        (Right (Just "\"cell2.9\"")) (keyAt 0)
      assertEqual "a second matching row follows the first"
        (Right (Just "\"cell4.8\"")) (keyAt 1)
  assertEqual "no matching names produce an empty lookup"
    (Right True) (Types.isEmptyMap <$> run [] query)
  assertEqual "an absent literal lookup has the same empty map"
    (Right True) (Types.isEmptyMap <$>
      run [] (Lookup (AsciiStringLiteral "absent")))

testFiniteTemplateLookupOverlap :: IO ()
testFiniteTemplateLookupOverlap = do
  let first = EitherType (AsciiStringLiteral "1") (AsciiStringLiteral "12")
      second = EitherType (AsciiStringLiteral "3") (AsciiStringLiteral "23")
      query = Lookup (testStringTemplate
        [ templateLiteral "cell"
        , TemplateInterpolation first
        , TemplateInterpolation second
        ])
  case evaluateClosedExpression query of
    Left (OverlappingNames overlap) ->
      assertEqual "different tuples share one name" (Just "cell123")
        (Types.nameOverlapWitness overlap)
    Left failure -> assertFailure ("unexpected lookup error: " <> show failure)
    Right _ -> assertFailure "the inverse admitted a name with two capture tuples"

testTransfinitePositionRecovery :: IO ()
testTransfinitePositionRecovery = do
  let opaqueSchema = Types.makeExpressionBlockValue (Types.makeExpressionBlock [] [] (natural 0))
      missingView = evaluateClosedWithDeclarations
        [evaluatedDependentDeclaration "opaqueSchema" opaqueSchema]
        (Lookup (testStringTemplate
          [templateLiteral "opaque ", TemplateInterpolation (identifierReference "opaqueSchema")]))
  case missingView of
    Left AmbiguousStringTemplate -> pure ()
    Left failure -> assertFailure ("unexpected missing carrier error: " <> show failure)
    Right _ -> assertFailure "an opaque capture unexpectedly supplied an ordinal carrier"
  let captureDomain = vnru 10
      template = testStringTemplate
        [ templateLiteral "cell"
        , TemplateInterpolation testAnyExpr
        ]
  case evaluateClosedExpression (Lookup template) of
    Left AmbiguousStringTemplate -> pure ()
    Left failure -> assertFailure ("unexpected template rejection: " <> show failure)
    Right _ -> assertFailure "lookup admitted a template without string insertion evidence"

  let family = do
        domain <- either (const Nothing) Just
          (evaluateWithTestRanges captureDomain)
        Types.ordinalIndexedProductFamily [domain, domain]
  case family of
    Nothing -> assertFailure "the natural product has no ordinal view"
    Just productFamily -> do
      let distant = Types.naturalValue 1000010
          first = Types.naturalValue 10
          outside = Types.naturalValue 9
          position = ordinal [1000000, 0]
      case Types.ordinalFamilyPositionsOf productFamily of
        Nothing -> assertFailure "the natural product lost its structural preimage"
        Just recover -> do
          assertEqual "recover a distant product position directly"
            (Right [position]) (recover [distant, first])
          assertEqual "a value outside the insertion image has no position"
            (Right []) (recover [outside, first])
          assertEqual "recovered positions select the original witness"
            (Right (Just (map Types.interpretedSemanticResult [distant, first])))
            (fmap (fmap (map Types.interpretedSemanticResult))
              (Types.ordinalFamilyValueAt productFamily position))

testTransfiniteTemplateLookup :: IO ()
testTransfiniteTemplateLookup = do
  let naturals = vnru 10
      integers = viru (-3)
      template separator first second = testStringTemplate
        [ templateLiteral "cell"
        , TemplateInterpolation first
        , templateLiteral separator
        , TemplateInterpolation second
        ]
      orderedKeys =
        [ "cell10.-3", "cell10.-2", "cell11.-3", "cell10.-1"
        , "cell11.-2", "cell12.-3", "cell1000010.-3"
        ]
      outsideImage =
        [ "cell9.-3", "cell10.-4", "cell010.-3", "cell10.-03"
        , "cell10.-0", "cell10.+1", "cell10.-3suffix"
        ]
      provider name = evaluatedDependentDeclaration name (Types.naturalValue 0)
      run keys query = evaluateClosedWithDeclarations
        (testRangeBindings <> map provider keys) (Lookup query)
      keyAt rowMap position = Types.interpretedMapValueAtChecked rowMap (finiteOrdinal position)
        >>= traverse (\row -> do
          key <- testNamedAccessValue row "key"
          Types.canonicalValueText (maybe key id (Types.identifierUnderlyingValue key)))
  rows <- either (fail . show) pure
    (run (outsideImage <> reverse orderedKeys) (template "." naturals integers))
  let rowMap = interpretedMap rows
  assertEqual "invalid spellings and out-of-range coordinates add no rows"
    (finiteOrdinal 7) (interpretedMapFinalOrderType rowMap)
  assertEqual "lexical order is replaced by Cantor-diagonal witness order"
    (Right (map (Just . show) orderedKeys)) (traverse (keyAt rowMap) [0 .. 6])
  let signedKey = "cell-3--2"
  signed <- either (fail . show) pure
    (run [signedKey] (template "-" integers integers))
  assertEqual "a separator equal to the sign still gives a unique cut after the digits"
    (Right (Just (show signedKey))) (keyAt (interpretedMap signed) 0)
  case run [] (template "" naturals integers) of
    Left AmbiguousStringTemplate -> pure ()
    Left failure -> assertFailure ("unexpected adjacent capture failure: " <> show failure)
    Right _ -> assertFailure "adjacent open captures require unique segmentation evidence"

testDependentDeclarations :: (?stdScope :: StandardLibraryScope) => IO ()
testDependentDeclarations = do
  expectProgram
    "dependent declaration binds captures as it"
    (unlines
      [ "`pair %(_x : Int) with %(_y : Int)` := it"
      , "yield pair 1 with 2"
      ])
    "{_x : Int := 1; _y : Int := 2}"
  expectProgram
    "let dependent declaration is visible recursively"
    (unlines
      [ "answer := pair 1 with 2"
      , "let `pair %(_x : Int) with %(_y : Int)` := it"
      , "yield answer"
      ])
    "{_x : Int := 1; _y : Int := 2}"
  expectProgram
    "unused let dependent declaration does not force its implementation"
    (unlines
      [ "let `unused %(_x : Int)` := missing"
      , "yield 7"
      ])
    "7"
  expectFailure
    "let dependent declaration does not capture later ordinary bindings"
    "UnknownIdentifier \"later\""
    (unlines
      [ "let `late %(_x : Int)` := later"
      , "later := 9"
      , "yield late 1"
      ])
  expectProgram
    "parenthesized declaration head evaluates its template binding"
    (unlines
      [ "pattern := \"pair %(_x : Int) with %(_y : Int)\""
      , "(pattern) := it"
      , "yield pair 1 with 2"
      ])
    "{_x : Int := 1; _y : Int := 2}"
  expectProgram
    "concrete lookup reaches a dependent declaration"
    (unlines
      [ "`pair %(_x : Int) with %(_y : Int)` := it"
      , "yield (~\"pair 1 with 2\")[0].value"
      ])
    "{_x : Int := 1; _y : Int := 2}"
  expectProgram
    "dependent canonical declaration with proved implementation image renders canonical phrase"
    (unlines
      [ "`pair %(_x : Int) with %(_y : Int)` := it"
      , "yield pair 1 with 2"
      ])
    "pair 1 with 2"
  expectFailure
    "dependent declarations cannot be optional"
    "operation has no effect inside block"
    (unlines
      [ "`pair %(_x : Int)`? := it"
      , "yield 1"
      ])
  expectProgram
    "an unused structural declaration admits an unrelated result"
    (unlines
      [ "`operand %(_x : Datra.Expr)` := missing"
      , "yield 1"
      ])
    "1"
  expectFailure
    "overlapping dependent declarations are rejected"
    "OverlappingNames"
    (unlines
      [ "`pair %(_x : Int)` := it"
      , "`pair 1 %(_x : Int)` := it"
      , "yield 1"
      ])
  expectProgram
    "distinct dependent declaration languages coexist"
    (unlines
      [ "`left %(_x : Int)` := it"
      , "`right %(_x : Int)` := it"
      , "yield right 2"
      ])
    "{_x : Int := 2}"
  expectProgram
    "equal template shapes use capture federation disjointness"
    (unlines
      [ "`value %(_x : Int)` := 1"
      , "`value %(_x : Bool)` := 2"
      , "yield (value 3; value true)"
      ])
    "(1; 2)"
  expectFailure
    "ordinary declarations share dependent name-family admission"
    "OverlappingNames"
    (unlines
      [ "abc := 1"
      , "$\"abc\" := 2"
      , "yield abc"
      ])
  where
    expectProgram label source expected = do
      case runProgramIn ?stdScope source of
        Left failure -> assertFailure
          (label <> ": unexpected failure: " <> show failure)
        Right value -> assertEqual label expected
          (renderInterpretedValue value)
    expectFailure label expected source = do
      case runProgramIn ?stdScope source of
        Left failure -> assert
          (label <> ": " <> show failure)
          (expected `contains` show failure)
        Right value -> assertFailure
          (label <> ": unexpectedly produced " <> renderInterpretedValue value)
    contains needle haystack = any (needle `prefixOf`) (tails haystack)
    prefixOf [] _ = True
    prefixOf _ [] = False
    prefixOf (left : lefts) (right : rights) =
      left == right && prefixOf lefts rights
    tails [] = [[]]
    tails value@(_ : rest) = value : tails rest

testRemainingLiterals :: (?stdScope :: StandardLibraryScope) => IO ()
testRemainingLiterals = do
  ordinalModules <- requireOrdinalLibraryModules
  expectValueWithModules ordinalModules
      "zero ordinal exponent"
      (ordinalExponent (...) (natural 0)) $ \value ->
    assert "an ordinal to zero evaluates to one"
      (renderInterpretedValue value == "1")
  expectValueWithModules ordinalModules
      "second ordinal exponent"
      (ordinalExponent (...) (natural 2)) $ \value ->
    assert "ordinal exponentiation returns an explicit ordinal"
      (renderInterpretedValue value == "... ^ 2 + 0")
  expectValueWithModules ordinalModules
      "ordinal multiplication order"
      (ordinalProduct
        (ordinalSum (...) (natural 1))
        (natural 2)) $ \value ->
    assert "ordinal multiplication preserves noncommutative order"
      (interpretedExplicitOrdinal value
        == Just (nextSlot Types.naturalFormulationLevel, ordinal [2, 1]))

testBooleansAndEither :: IO ()
testBooleansAndEither = do
  expectValue "False literal" (testBoolean False) $ \value ->
    assert "False is the named zero map"
      ( interpretedValueKind value == BooleanValueKind
        && hasBoolean False value
      )
  expectValue "Boolean type" testBoolExpr $ \value ->
    assert "the exact Boolean federation has EitherValueKind and matches False | True"
      ( interpretedValueKind value == EitherValueKind
        && matchesRangeExpression (AST.eitherType (testBoolean False) (testBoolean True)) value
      )
  expectValue
      "Boolean specification"
      (testBoolean False ~> testBoolExpr) $ \value ->
    assert "Boolean alternatives use ordinary federation specification"
      (matchesRangeSpecification (testBoolean False) testBoolExpr value)
  assert "True and False is False"
    (either (const False) (hasBoolean False)
      (Types.booleanAndValues (Types.booleanValue True) (Types.booleanValue False)))
  assert "False or True is True"
    (either (const False) (hasBoolean True)
      (Types.booleanOrValues (Types.booleanValue False) (Types.booleanValue True)))
  assert "not False is True"
    (either (const False) (hasBoolean True)
      (Types.booleanNotValue (Types.booleanValue False)))
  expectValue
      "equal federations"
      (AST.equal
        (AST.eitherType (natural 0) (natural 1))
        (AST.eitherType (natural 0) (natural 1))) $ \value ->
    assert "mutual subfederation is true"
      (hasBoolean True value)
  expectValue
      "Either federation order is irrelevant"
      (AST.equal
        (AST.eitherType (natural 0) (natural 1))
        (AST.eitherType (natural 1) (natural 0))) $ \value ->
    assert "the same Atlas maps form the same federation in either order"
      (hasBoolean True value)
  assert "Either rejects duplicate Atlas-map alternatives"
    (case evaluateWithTestRanges
        (AST.eitherType testNaturalType testNaturalType) of
      Left EitherAlternativesNotDistinct -> True
      _ -> False)
  assert "Either rejects a member overlapping a federation"
    (case evaluateWithTestRanges
        (AST.eitherType (natural 0) testNaturalType) of
      Left EitherAlternativesNotDistinct -> True
      _ -> False)
  assert "Either rejects a nested duplicate alternative"
    (case evaluateWithTestRanges
        (AST.eitherType
          (AST.eitherType (natural 0) (natural 1))
          (natural 1)) of
      Left EitherAlternativesNotDistinct -> True
      _ -> False)
  expectValue
      "identifier alternatives distinguish otherwise equal types"
      (AST.eitherType
        (AST.dependentArgumentType "x" testNaturalType)
        (AST.dependentArgumentType "y" testNaturalType)) $ \value ->
    assert "identifier Atlas maps remain distinct federation members"
      ( interpretedValueKind value == EitherValueKind
        && either (const False) (const True)
            (evaluateWithTestRanges (AST.dependentArgumentType "x" (natural 0)) >>= (`Types.specifyValues` value))
        && either (const False) (const True)
            (evaluateWithTestRanges (AST.dependentArgumentType "y" (natural 0)) >>= (`Types.specifyValues` value))
      )
  expectValue
      "disjoint primitive families form an Either federation"
      (AST.eitherType testNaturalType testStringType) $ \value ->
    assert "numeric and string Atlas maps are distinguishable"
      ( interpretedValueKind value == EitherValueKind
        && either (const False) (const True) (Types.specifyValues (Types.naturalValue 0) value)
        && either (const False) (const True) (Strings.stringValue "abc" >>= (`Types.specifyValues` value))
      )
  case evaluateWithTestRanges
      (AST.eitherType
        (AST.dependentArgumentType "x" (natural 0))
        (AST.dependentArgumentType "x" testNaturalType)) of
    Left failure -> assertEqual
      "the same identifier does not distinguish overlapping alternatives"
      EitherAlternativesNotDistinct failure
    Right value -> assertFailure
      ("overlapping alternatives unexpectedly produced "
        <> show (Types.interpretedSemanticResult value))
  assert "a union is included when each alternative is in the target"
    (either (const False) (hasBoolean True)
      (do
        unionVal <- evaluateWithTestRanges (AST.eitherType (natural 0) (natural 1))
        natVal <- evaluateWithTestRanges testNaturalType
        Types.subfederationValues unionVal natVal))
  expectValue
      "associative Either"
      (AST.equal
        (AST.eitherType
          (AST.eitherType (natural 0) (natural 1))
          (natural 2))
        (AST.eitherType
          (natural 0)
          (AST.eitherType (natural 1) (natural 2)))) $ \value ->
    assert "Either association normalizes before subfederation comparison"
      (hasBoolean True value)
  expectValue
      "Either subfederation widening"
      ( (natural 1
          ~> AST.eitherType (natural 0) (natural 1))
          ~> AST.eitherType
                (natural 0)
                (AST.eitherType (natural 1) (natural 2))
      ) $ \value ->
    assert "specification composes through a larger Either federation"
      (matchesRangeSpecification
        (natural 1)
        (AST.eitherType (natural 0) (AST.eitherType (natural 1) (natural 2)))
        value)
  assert "Boolean operators reject non-Booleans"
    (case Types.booleanAndValues (Types.naturalValue 1) (Types.booleanValue True) of
      Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
      _ -> False)

testOptionalsAndConditionals :: (?stdScope :: StandardLibraryScope) => IO ()
testOptionalsAndConditionals = do
  let nothingValue =
        AST.dependentArgumentType "Nothing" AST.emptyMap
      optionalIntegerSlots =
        MapConcatenation
          (AST.eitherType
            (AST.dependentArgumentType "a" testIntegerType)
            testIntegerType)
          (AST.eitherType
            (AST.dependentArgumentType "b" testIntegerType)
            testIntegerType)
      optionalIntegerSequence =
        MapSequence
          [ AST.eitherType
              (AST.dependentArgumentType "a" testIntegerType)
              testIntegerType
          , AST.eitherType
              (AST.dependentArgumentType "b" testIntegerType)
              testIntegerType
          ]
      optionalAssigned identifierString value =
        AST.eitherType
          (AST.assignment
            identifierString testIntegerType (natural value))
          testIntegerType
      optionalIdentifier identifierString =
        AST.eitherType
          (AST.dependentArgumentType identifierString testIntegerType)
          testIntegerType
  expectSourceValue
      "a total dependent argument belongs to an optional IdenStr slot"
      "(ie : $alco) of (ie? : IdenStr)" $ \value ->
    assert "the dependent argument widens through its identifier target"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "canonical optional assignment belongs to its optional IdenStr slot"
      "(ie? : IdenStr := $alco) of (ie? : IdenStr)" $ \value ->
    assert "the optional assignment retains the present branch"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "plain identifier value belongs to an optional IdenStr slot"
      "$alco of (ie? : IdenStr)" $ \value ->
    assert "the plain value selects the unnamed branch"
      (renderInterpretedValue value == "true")
  expectValue "Maybe Nat" (maybeType testNaturalType) $ \value ->
    assert "Maybe evaluates to its source-defined federation"
      (renderInterpretedValue value == "Maybe (from 0 up)")
  expectValue
      "expanded optional equality"
      (AST.equal
        (maybeType testNaturalType)
        (maybeExpansion testNaturalType)) $ \value ->
    assert "optional syntax is definitionally its expanded federation"
      (renderInterpretedValue value == "true")
  expectValue
      "Nothing specification"
      (nothingValue ~> maybeType testNaturalType) $ \value ->
    assert "absence selects the tagged optional alternative"
      (renderInterpretedValue value
        == "nothing ~> Maybe (from 0 up)")
  expectValue
      "canonical Nothing identifier"
      (AST.dependentArgumentType "Nothing" AST.emptyMap
        ~> maybeType testNaturalType) $ \value ->
    assert "Nothing : () round-trips as the distinguished absence"
      (renderInterpretedValue value
        == "nothing ~> Maybe (from 0 up)")
  expectValue
      "optional identifier"
      (AST.eitherType
        (AST.dependentArgumentType "a" testNaturalType)
        testNaturalType) $ \value ->
    assert "a? : Nat includes the missing-identifier Nat branch"
      (renderInterpretedValue value == "a? : from 0 up")
  expectValue
      "positional values specify into optional identifier slots"
      ( MapSequence [natural 12, natural 23]
          ~> optionalIntegerSequence
      ) $ \value ->
    assert "positional values canonicalize as optional assignments"
      (renderInterpretedValue value
        == "a? : Int := 12, b? : Int := 23")
  expectValue
      "named value specifies into its matching optional identifier slot"
      ( MapConcatenation
          (natural 12)
          (AST.dependentArgumentType "b" (natural 23))
          ~> optionalIntegerSlots
      ) $ \value ->
    assert "named and positional values share assignment canonicalization"
      (renderInterpretedValue value
        == "a? : Int := 12, b? : Int := 23")
  expectValue
      "optional assignment reverse-specifies within a concatenation slot"
      (MapConcatenation
        (optionalAssigned "a" 12)
        (optionalAssigned "b" 23 ~> optionalIdentifier "b")) $ \value ->
    assert "the present optional branch supplies a concrete specification source"
      (renderInterpretedValue value
        == "a? : Int := 12, b? : Int := 23")
  expectValue
      "optional-slot specification equals its assigned federation"
      (AST.equal
        ( MapConcatenation
            (natural 12)
            (AST.dependentArgumentType "b" (natural 23))
            ~> optionalIntegerSlots
        )
        (MapConcatenation
          (optionalAssigned "a" 12)
          (optionalAssigned "b" 23))) $ \value ->
    assert "specification wrappers preserve composite federation equality"
      (renderInterpretedValue value == "true")
  let optionalAssignmentSequence =
        AtlasMap [optionalAssigned "a" 12, optionalAssigned "b" 23]
      optionalAssignmentConcatenation =
        MapConcatenation
          (optionalAssigned "a" 12)
          (optionalAssigned "b" 23)
  expectValue
      "optional assignment sequence retains semicolon form"
      optionalAssignmentSequence $ \value ->
    assert "ordered optional slots preserve their map boundary"
      (renderInterpretedValue value
        == "(a? : Int := 12; b? : Int := 23)")
  expectValue
      "optional assignment sequence differs from concatenation"
      (AST.equal
        optionalAssignmentSequence
        optionalAssignmentConcatenation) $ \value ->
    assert "semicolon and comma retain different cardinalities"
      (renderInterpretedValue value == "false")
  expectValue
      "optional identifier specification morphism exists"
      (subfederation
        (MapConcatenation
          (natural 2)
          (AST.dependentArgumentType "b" (natural 5)))
        (MapConcatenation
          (optionalAssigned "a" 2)
          (optionalIdentifier "b"))) $ \value ->
    assert "of recognizes the pointwise optional-identifier morphism"
      (renderInterpretedValue value == "true")
  expectRangeValue
      "optional identifier range subfederation morphism exists"
      (subfederation
        (MapConcatenation
          (natural 2)
          (AST.dependentArgumentType "b" (natural 5)))
        (MapConcatenation
          (AST.eitherType
            (AST.dependentArgumentType "a" testIntegerType)
            testIntegerType)
          (AST.eitherType
            (AST.dependentArgumentType "b" (vnr 3 8))
            (vnr 3 8)))) $ \value ->
    assert "2 and b : 5 inhabit their optional integer range slots"
      (renderInterpretedValue value == "true")
  expectValue
      "ternary true branch"
      (testConditional
        (testBoolean True)
        (natural 3)
        (AST.minus (natural 8))) $ \value ->
    assert "if selects its consequent"
      (renderInterpretedValue value == "3")
  expectValue
      "binary false branch"
      (testConditionalWithoutElse (testBoolean False) (natural 3)) $ \value ->
    assert "binary if defaults its alternative to unit"
      (renderInterpretedValue value == "()")
  expectValue
      "lazy dead conditional branch"
      (testConditional
        (testBoolean True)
        (natural 7)
        (booleanAnd (natural 1) (testBoolean False))) $ \value ->
    assert "an unselected ill-typed branch is not evaluated"
      (renderInterpretedValue value == "7")
  assert "if rejects a non-Boolean condition"
    (case evaluateClosedExpression
        (testConditional (natural 1) (natural 2) (natural 3)) of
      Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
      _ -> False)

testCombinedTypeSystems :: IO ()
testCombinedTypeSystems = do
  let nothingValue =
        AST.dependentArgumentType "Nothing" AST.emptyMap
      expandedBool =
        AST.eitherType
          (AST.dependentArgumentType "False" (natural 0))
          (AST.dependentArgumentType "True" (natural 1))
      condition =
        booleanAnd
          (AST.equal testBoolExpr expandedBool)
          (booleanNot (testBoolean False))
      computedInteger =
        (AST.+) (AST.minus (natural 6)) (natural 2)
  expectValue
      "equality-driven optional integer specification"
      ( testConditional condition (justValue computedInteger) nothingValue
          ~> maybeType testIntegerType
      ) $ \value ->
    assert "Boolean equality and arithmetic compose into Maybe Int"
      (renderInterpretedValue value
        == "(Just : -4) ~> Maybe Int")
  expectValue
      "false branch optional specification"
      ( testConditional
          (booleanAnd (testBoolean True) (testBoolean False))
          (justValue computedInteger)
          nothingValue
          ~> maybeType testIntegerType
      ) $ \value ->
    assert "a conditional absence composes through optional specification"
      (renderInterpretedValue value
        == "nothing ~> Maybe Int")
  expectValue
      "missing optional identifier path"
      ( testConditional
          (AST.equal
            (maybeType testNaturalType)
            (maybeExpansion testNaturalType))
          (natural 12)
          (natural 99)
          ~> AST.eitherType
                (AST.dependentArgumentType "a" testNaturalType)
                testNaturalType
      ) $ \value ->
    assert "conditional results canonicalize as optional assignments"
      (renderInterpretedValue value == "a? : from 0 up := 12")

testCombinatorialNumericalSystems :: IO ()
testCombinatorialNumericalSystems = do
  let smallRange = vir (-2) 2
      largeRange = vir (-5) 5
      nothingValue =
        AST.dependentArgumentType "Nothing" AST.emptyMap
      optionalIdentifierRange =
        AST.eitherType
          (AST.dependentArgumentType "x" (AST.minus (natural 3))
            ~> AST.dependentArgumentType "x" largeRange)
          largeRange
  expectRangeValue
      "identical signed range equality"
      (AST.equal smallRange smallRange) $ \value ->
    assert "equal numerical federations are mutual subfederations"
      (hasBoolean True value)
  expectRangeValue
      "proper signed range inclusion is not equality"
      (AST.equal smallRange largeRange) $ \value ->
    assert "a proper numerical subtype is not extensionally equal"
      (hasBoolean False value)
  assert "of proves an existing inclusion morphism"
    (either (const False) (hasBoolean True)
      (do
        small <- evaluateWithTestRanges smallRange
        large <- evaluateWithTestRanges largeRange
        Types.subfederationValues small large))
  assert "of is false when the inclusion morphism does not exist"
    (either (const False) (hasBoolean False)
      (do
        small <- evaluateWithTestRanges smallRange
        large <- evaluateWithTestRanges largeRange
        Types.subfederationValues large small))
  expectRangeValue
      "chained signed range subtyping"
      ( (AST.minus (natural 1) ~> smallRange)
          ~> largeRange
      ) $ \value ->
    assert "a selected inner-range member widens through its super-range"
      (matchesRangeSpecification (AST.minus (natural 1)) largeRange value)
  expectRangeValue
      "descending range through optional Int"
      ( (justValue (AST.minus (natural 1))
          ~> AST.dependentArgumentType "Just" (vir 2 (-2)))
          ~> maybeType testIntegerType
      ) $ \value ->
    assert "descending numerical subtypes compose into optional Int"
      (matchesRangeSpecification
        (AST.dependentArgumentType "Just" (AST.minus (natural 1)))
        (maybeType testIntegerType)
        value)
  expectRangeValue
      "conditional power and subtraction range check"
      ( testConditional
          (AST.equal smallRange smallRange)
          (justValue
            ((AST.-)
              ((AST.^) (AST.minus (natural 2)) (natural 4))
              (natural 9)))
          nothingValue
          ~> maybeType (vir (-10) 10)
      ) $ \value ->
    assert "range equality can guard signed arithmetic and optional subtyping"
      (matchesRangeSpecification
        (justValue (natural 7))
        (maybeType (vir (-10) 10))
        value)
  expectRangeValue
      "optional numerical identifier equality"
      (AST.equal optionalIdentifierRange optionalIdentifierRange) $ \value ->
    assert "optional identifier ranges retain reflexive subfederation"
      (hasBoolean True value)

testRanges :: (?stdScope :: StandardLibraryScope) => IO ()
testRanges = do
  expectSourceValue
      "inclusive natural range"
      "range 2 to 5" $ \value ->
    assert "natural ranges retain their inclusive canonical form"
      ( interpretedRangeDescription value
          == Just
            (SuperEllipsisRangeDescription
              omega
              (finiteOrdinal 2)
              (GivenTarget (finiteOrdinal 6)))
        && renderInterpretedValue value == "range 2 to 5"
      )
  expectSourceValue
      "descending inclusive natural range"
      "range 5 to 0" $ \value ->
    assert "zero-target natural ranges use the descending open boundary"
      ( interpretedRangeDescription value
          == Just
            (SuperEllipsisRangeDescription
              omega
              (finiteOrdinal 5)
              MinusSign)
        && renderInterpretedValue value == "range 5 to 0"
      )
  expectSourceValue
      "up natural range"
      "range 2 up" $ \value ->
    assert "up natural ranges retain their canonical keyword"
      ( interpretedRangeDescription value
          == Just
            (SuperEllipsisRangeDescription
              omega
              (finiteOrdinal 2)
              PlusSign)
        && renderInterpretedValue value == "range 2 up"
      )
  expectSourceValue
      "inclusive valued natural range"
      "from 2 to 5" $ \value ->
    assert "valued natural ranges retain from syntax"
      ( interpretedRangeDescription value
          == Just
            (SuperEllipsisRangeDescription
              omega
              (finiteOrdinal 2)
              (GivenTarget (finiteOrdinal 6)))
        && renderInterpretedValue value == "from 2 to 5"
      )
  expectSourceValue
      "descending valued natural range"
      "from 5 to 2" $ \value ->
    assert "descending valued ranges retain from syntax"
      (renderInterpretedValue value == "from 5 to 2")
  expectSourceValue
      "up valued natural range"
      "from 2 up" $ \value ->
    assert "up valued ranges retain from syntax"
      (renderInterpretedValue value == "from 2 up")
  expectSourceValue "Nat synonym" "Nat" $ \value ->
    assert "Nat is the open upward valued range"
      (renderInterpretedValue value == "Nat")
  expectValue
      "bounded range"
      ((<..>) (natural 2) (natural 5)) $ \value ->
    assert "bounded range retains its typed description"
      (interpretedRangeDescription value
        == Just
          (SuperEllipsisRangeDescription
            omega
            (finiteOrdinal 2)
            (GivenTarget (finiteOrdinal 5))))
  expectValue
      "open range"
      ((..+) (natural 2)) $ \value ->
    assert "postfix range retains its open target"
      (interpretedRangeDescription value
        == Just
          (SuperEllipsisRangeDescription
            omega
            (finiteOrdinal 2)
            PlusSign))
  expectValue
      "parenthesized Ellipsis range semantics"
      ((..+) (...)) $ \value ->
    assert "Ellipsis range endpoint is silently promoted to rank two"
      (interpretedRangeDescription value
        == Just
          (SuperEllipsisRangeDescription
            (ordinal [1, 0, 0])
            omega
            PlusSign))
  expectValue
      "descending range"
      ((..-) (natural 2)) $ \value ->
    assert "descending range syntax retains its target"
      (interpretedRangeDescription value
        == Just
          (SuperEllipsisRangeDescription
            omega
            (finiteOrdinal 2)
            MinusSign))

testCanonicalResults :: (?stdScope :: StandardLibraryScope) => IO ()
testCanonicalResults = do
  ordinalModules <- requireOrdinalLibraryModules
  expectValue
      "adjacent ascending ranges"
      ((<.>)
        ((<..>) (natural 2) (natural 5))
        ((..+) (natural 5))) $ \value ->
    assert "adjacent ascending ranges canonicalize to one open range"
      (renderInterpretedValue value == "2..")
  expectValue
      "adjacent descending ranges"
      ((<.>)
        ((<..>) (natural 9) (natural 5))
        ((<..>) (natural 5) (natural 2))) $ \value ->
    assert "adjacent descending ranges canonicalize in traversal order"
      (renderInterpretedValue value == "9..2")
  let levelTwoFormulation =
        ordinalExponent (...) (natural 2)
  expectValueWithModules ordinalModules
      "adjacent cross-rank ranges"
      ((<.>)
        ((<..>) (natural 2) (natural 5))
        ((<..>) (natural 5) levelTwoFormulation)) $ \value ->
    assert "contiguous cross-rank ranges widen to the larger range"
      (renderInterpretedValue value == "2..(... ^ 2)")
  expectValue
      "disjoint ranges"
      ((<.>)
        ((<..>) (natural 2) (natural 5))
        ((..+) (natural 8))) $ \value ->
    assert "disjoint ranges retain their ordered concatenation"
      (renderInterpretedValue value == "2..5, 8..")
  expectValue
      "empty then nonempty range"
      ((<.>)
        ((<..>) (natural 2) (natural 2))
        ((..+) (natural 5))) $ \value ->
    assert "empty ranges are canonical concatenation identities"
      (renderInterpretedValue value == "5..")
  expectValue
      "overlapping range value"
      ((<.>)
        ((..+) (natural 3))
        ((..+) (natural 4))) $ \value ->
    assert "overlapping ranges remain an ordered map result"
      (renderInterpretedValue value == "3.., 4..")

testDatraHost :: IO ()
testDatraHost = do
  declaration <- case datraDeclaration of
    Left failure -> assertFailure
      ("datra declaration construction failed: " <> show failure)
      >> fail "unreachable"
    Right binding -> pure binding
  host <- case dependentDeclarationBindingImplementation declaration of
    EvaluatedDependentDeclarationImplementation
        (Types.InterpretedDependentDeclarationValue value) -> pure value
    _ -> assertFailure "datra is not an ordinary evaluated declaration"
      >> fail "unreachable"
  complete <- case fmap (map scopedDeclarationBinding . declarationGroupMembers) (scopedDeclarationGroupForValue host) of
    Nothing -> assertFailure
      "datra family enumeration failed" >> fail "unreachable"
    Just declarations -> pure declarations
  let names =
        [ name
        | member <- complete
        , Just (SimpleIdentifierString name) <-
            [literalIdentifierName
              (dependentDeclarationBindingHead member)]
        ]
      unnamed =
        [ member
        | member <- complete
        , Nothing <-
            [literalIdentifierName
              (dependentDeclarationBindingHead member)]
        ]
  assertEqual "Datra contains the named host declarations"
    [ "Expr"
    , "Argument"
    , "DeclarationExpression"
    , "Block"
    , "IdentifierExpr"
    , "ExpressionBlock"
    , "NaturalLiteral"
    , "Any"
    , "Never"
    , "Ordinal"
    , "Char"
    , "Infinity"
    , "Range"
    , "ValuedRange"
    , "let_body"
    , "def_body"
    , "rule_body"
    , "parse_natural_body"
    , "from_body"
    , "range_body"
    ]
    names
  assert "Datra retains one unnamed native do declaration"
    (case unnamed of
      [member] -> case dependentDeclarationBindingImplementation member of
        EvaluatedDependentDeclarationImplementation
            (Types.NativeDependentDeclarationHook
              Types.ExpressionBlockDeclarationHook) -> True
        _ -> False
      _ -> False)
  mapM_ (assertNamedType host) names
  assertEqual "complete family retains the unnamed descriptor" 21
    (length complete)
  let openHost name = either (fail . show) pure $
        evaluateClosedWithDeclarations [declaration]
          (ScopedExpression (identifierReference "Datra") (identifierReference name))
      argument = AST.dependentArgumentType "x" testAnyExpr
      declarationExpression = DeclarationExpression DependentDeclaration
        { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString "x")
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = natural 1
        }
  opened <- openHost "ExpressionBlock"
  assertEqual "Datra opens through the ordinary declaration-family boundary"
    (Right "ExpressionBlock")
    (Types.canonicalValueText opened)
  argumentCategory <- openHost "Argument"
  declarationCategory <- openHost "DeclarationExpression"
  assertEqual "Argument retains the argument AST contract"
    [Types.SyntaxCaptureAccepted argument, Types.SyntaxCaptureRejected]
    (map (Types.prepareSyntaxCapture argumentCategory) [argument, declarationExpression])
  assertEqual "DeclarationExpression captures raw declarations and defers non-declarations to semantic evaluation"
    [Types.NotSyntaxCapture, Types.SyntaxCaptureAccepted declarationExpression]
    (map (Types.prepareSyntaxCapture declarationCategory) [argument, declarationExpression])
  where
    assertNamedType host name =
      case testNamedAccessValue host name of
        Left failure -> assertFailure
          ("Datra named export " <> name <> " was unavailable: " <> show failure)
        Right value -> assertEqual
          ("Datra named export renders through canonical declaration presentation: " <> name)
          (Right name)
          (Types.canonicalValueText value)

testPresentationBoundary :: IO ()
testPresentationBoundary = do
  let block = Types.makeExpressionBlockValue
        (Types.makeExpressionBlock [] [] (natural 4))
      containingBlock = Types.makeAtlasMap Types.singleAtlasPage [Types.naturalValue 1, block]
      valDeclaration = DependentDeclaration
        (literalIdentifierExpression (SimpleIdentifierString "Seven"))
        []
        (natural 7)
      selectedVal = evaluateClosedWithDeclarations
        [sourceDependentDeclarationBinding valDeclaration]
        (IdentifierReference (SimpleIdentifierString "Seven"))
      ruleDeclaration = DependentDeclaration
        (literalIdentifierExpression (SimpleIdentifierString "TransparentSeven"))
        [DeclarationRule]
        (natural 7)
      selectedRule = evaluateClosedWithDeclarations
        [sourceDependentDeclarationBinding ruleDeclaration]
        (IdentifierReference (SimpleIdentifierString "TransparentSeven"))
      multiWordVal = DependentDeclaration
        (IdentifierExpressionBody
          (AtlasMap [AsciiStringLiteral "A", AsciiStringLiteral "B"]))
        []
        (natural 7)
      collidingVal = DependentDeclaration
        (IdentifierExpressionBody
          (EitherType (AsciiStringLiteral "A") (AsciiStringLiteral "B")))
        []
        (natural 7)
  named <- either (fail . show) pure selectedVal
  assert "declaration presentation is selected before semantic fallback"
    (case Types.selectValuePresentation named of
      Right (Types.DeclarationPresentation _) ->
        Types.canonicalValueText named == Right "Seven"
      _ -> False)
  assert "closed blocks have typed presentation failure"
    (Types.selectValuePresentation block
      == Left
        (TemporaryCanonicalPresentationUnavailable
          Types.ExpressionBlockValueKind))
  assert "presentation-less compounds fail eagerly"
    (case Types.selectValuePresentation containingBlock of
      Left (TemporaryCanonicalPresentationUnavailable Types.MapValueKind) ->
        True
      _ -> False)
  assert "source declarations own canonical presentation by default"
    (case selectedVal of
      Right selected ->
        Types.canonicalValueText selected == Right "Seven"
          && Types.interpretedExplicitOrdinal selected
            == Types.interpretedExplicitOrdinal (Types.naturalValue 7)
      Left _ -> False)
  assert "rule declarations opt out of owning canonical presentation"
    (case selectedRule of
      Right selected ->
        Types.canonicalValueText selected == Right "7"
      Left _ -> False)
  let withMultiWordVal = evaluateClosedWithDeclarations
        [sourceDependentDeclarationBinding multiWordVal]
  assertEqual "multi-word declaration renders its unquoted canonical phrase"
    (Right "A B")
    (withMultiWordVal (identifierReference "A B") >>= Types.canonicalValueText)
  let withCollidingVal = evaluateClosedWithDeclarations
        [sourceDependentDeclarationBinding collidingVal]
  assertEqual "the colliding declaration proof remains deferred until demanded"
    (Right (Just 0)) (Types.interpretedInteger <$> withCollidingVal (natural 0))
  case withCollidingVal (identifierReference "A") of
    Left (Types.NonInjectiveDeclaration
      (Types.DeclarationValueCollision (Just ("A", "B")) (Just "7") _)) -> pure ()
    Left failure -> assertFailure
      ("colliding declaration produced the wrong failure: " <> show failure)
    Right _ -> assertFailure "colliding declaration unexpectedly produced a value"

testIdentifierMismatchDiagnostics :: IO ()
testIdentifierMismatchDiagnostics = do
  let canonicalRanges =
        [ sourceDependentDeclarationBinding DependentDeclaration
            { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString "r1_10")
            , dependentDeclarationModifierApplications = []
            , dependentDeclarationImplementation = vnr 1 10
            }
        , sourceDependentDeclarationBinding DependentDeclaration
            { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString "r5_20")
            , dependentDeclarationModifierApplications = []
            , dependentDeclarationImplementation = vnr 5 20
            }
        ]
      evaluateWithCanonicalRanges =
        evaluateClosedWithDeclarations (testRangeBindings <> canonicalRanges)
  assert "identifier value diagnostics retain the nested evaluated values"
    (case evaluateWithCanonicalRanges
        ((~>)
          (AST.dependentArgumentType "x" (natural 12))
          (AST.dependentArgumentType "x" (identifierReference "r1_10"))) of
      Left (GivenValueOutsideTypeAnnotation expected given) ->
        expected == "r1_10" && given == "12"
      _ -> False)
  assert "intermediate annotation diagnostics retain the evaluated target"
    (case evaluateWithCanonicalRanges
        ((~>)
          ((~>)
            (AST.dependentArgumentType "x" (natural 8))
            (AST.dependentArgumentType "x" (identifierReference "r5_20")))
          (AST.dependentArgumentType "x" (identifierReference "r1_10"))) of
      Left (IntermediateTypeAnnotationOutsideTarget expected given) ->
        expected == "r1_10" && given == "r5_20"
      _ -> False)
  range <- either (fail . show) pure (Types.valuedNaturalRangeValue 1 10)
  let rawRange = evaluatedDependentDeclarationBinding
        (DependentDeclaration
          (literalIdentifierExpression (SimpleIdentifierString "raw_range"))
          [DeclarationRule]
          (Types.InterpretedDependentDeclarationValue range))
      mismatch = (AST.dependentArgumentType "x" (natural 12)) ~>
        (AST.dependentArgumentType "x" (identifierReference "raw_range"))
  assert "an unavailable presentation keeps the original specification failure"
    (case evaluateClosedWithDeclarations [rawRange] mismatch of
      Left (AtlasMapFederationOperationRefuted
          AtlasMapFederationSpecificationHasNoMatchingMember) -> True
      _ -> False)

testRendering :: (?stdScope :: StandardLibraryScope) => IO ()
testRendering = do
  ordinalModules <- requireOrdinalLibraryModules
  expectValue
      "root map rendering"
      (AtlasMap [natural 1, natural 2]) $ \value ->
    assert "root maps use the canonical presentation"
      (renderInterpretedValue value == "(1; 2)")
  expectValue
      "singleton arithmetic map"
      (AtlasMap [(AST.+) (natural 2) (natural 2)]) $ \value ->
    assert "singleton maps render as their sole canonical value"
      (renderInterpretedValue value == "4")
  expectValue "formulation Ellipsis" (...) $ \value ->
    assert "literal Ellipsis retains formulation syntax"
      (renderInterpretedValue value == "...")
  expectValueWithModules ordinalModules
      "explicit omega"
      (ordinalSum (...) (natural 0)) $ \value ->
    assert "explicit omega is distinguished from the formulation"
      (renderInterpretedValue value == "... + 0")
  expectValueWithModules ordinalModules
      "second explicit ordinal power"
      (ordinalExponent (...) (natural 2)) $ \value ->
    assert "higher ordinal powers render canonically"
      (renderInterpretedValue value == "... ^ 2 + 0")
  expectValueWithModules ordinalModules
      "zero multiplication"
      (ordinalSum
        (ordinalProduct (...) (natural 0))
        (natural 2)) $ \value ->
    assert "arithmetic results return to their minimal rank"
      (renderInterpretedValue value == "2")
  expectValue
      "map containing a canonical range"
      (AtlasMap
        [ (<.>)
            ((<..>) (natural 2) (natural 5))
            ((..+) (natural 5))
        ]) $ \value ->
    assert "singleton range maps render without enumeration or delimiters"
      (renderInterpretedValue value == "2..")
  mapM_ assertCanonicalMapRoundTrip
    [ AtlasMap [natural 1, natural 2]
    , AtlasMap
        [ AtlasMap [natural 1, natural 2]
        , AtlasMap [natural 3, natural 4]
        ]
    , MapExpansion
        (AtlasMap [natural 1, natural 2])
        (AtlasMap [natural 3, natural 4])
    ]
  where
    assertCanonicalMapRoundTrip expressionValue =
      case evaluateClosedExpression expressionValue of
        Left rejection ->
          fail ("map construction was rejected: " <> show rejection)
        Right original -> do
          let rendered = renderInterpretedValue original
          parsed <- parseProductionSource ("(" <> rendered <> "\n)")
          case parsed of
              Left message ->
                fail
                  ("canonical map did not parse: "
                    <> renderParseFailure message)
              Right roundTripExpression ->
                case evaluateClosedExpression roundTripExpression of
                  Left rejection ->
                    fail
                      ("canonical map round trip was rejected: "
                        <> show rejection)
                  Right roundTripped ->
                    assert
                      "rendered map nesting uniquely determines cardinality"
                      ( Types.interpretedCanonicalResult original
                          == Types.interpretedCanonicalResult roundTripped
                        && pageCountNat (interpretedMap original)
                          == pageCountNat
                            (interpretedMap roundTripped)
                      )

parseProductionSource :: (?stdScope :: StandardLibraryScope) => String -> IO (Either ParseFailure Expression)
parseProductionSource source =
  pure (parseSourceIn ?stdScope "test/DatraInterpretingTests.hs" source)

testMaps :: (?stdScope :: StandardLibraryScope) => IO ()
testMaps = do
  expectSourceRejection
    "redundant binary concatenation"
    "1, 2"
    (== RedundantConcatenation)
  expectSourceRejection
    "redundant trailing concatenation"
    "(1; 2),"
    (== RedundantConcatenation)
  expectSourceRejection
    "a trailing comma delegates to its binary concatenation"
    "1, 2,"
    (== RedundantConcatenation)
  expectSourceRejection
    "a trailing comma is redundant after an atomic value"
    "1,"
    (== RedundantConcatenation)
  expectSourceValue
      "a trailing comma splices a variadic family"
      "Args Int," $ \_ ->
    pure ()
  expectSourceValue
      "concatenation can flatten a nested sequence"
      "(1; 2), 3" $ \value ->
    assert "a structurally distinct concatenation is accepted"
      (renderInterpretedValue value == "(1; 2; 3)")
  expectSourceValue
      "optional names preserve a concatenation boundary"
      "(a? : Nat), (b? : Nat)" $ \value ->
    assert "optional names remain distinct from a sequence"
      (renderInterpretedValue value == "a? : Nat, b? : Nat")
  expectSourceValue
      "a trailing comma is optional after binary concatenation"
      "(a? : Nat), (b? : Nat)," $ \_ ->
    pure ()
  expectSourceValue
      "nonredundant concatenation supports subfederation"
      "((1; 2), 3) of ((1; 2), 3)" $ \value ->
    assert "subfederation sees the accepted concatenation"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "nonredundant concatenation supports specification"
      "((1; 2), 3) ~> ((1; 2), 3)" $ \value ->
    assert "specification sees the accepted concatenation"
      (renderInterpretedValue value == "(1; 2; 3)")
  expectValue
      "unary maps are structural identities"
      (AtlasMap [AtlasMap [natural 1]]) $ \value ->
    assert "repeated unary wrapping adds no genuine page"
      ( interpretedValueKind value == NaturalValueKind
        && pageCountNat (interpretedMap value) == 1
        && renderInterpretedValue value == "1"
      )
  expectValue
      "unary operands do not raise sequence cardinality"
      (AtlasMap
        [ AtlasMap [natural 1]
        , AtlasMap [natural 2]
        ]) $ \value ->
    assert "a sequence of unary operands has one new genuine page"
      ( pageCountNat (interpretedMap value) == 2
        && renderInterpretedValue value == "(1; 2)"
      )
  expectValue
      "empty sequence members normalize away"
      (AtlasMap
        [ AtlasMap []
        , natural 1
        , AtlasMap []
        ]) $ \value ->
    assert "only exact empty maps are sequence identities"
      ( interpretedValueKind value == NaturalValueKind
        && renderInterpretedValue value == "1"
      )
  expectValue
      "ASCII-string concatenation"
      ((<.>) (AsciiStringLiteral "ab") (AsciiStringLiteral "_1")) $ \value ->
    assert "ordinary concatenation remembers its ASCII-string result"
      ( interpretedValueKind value == AsciiStringValueKind
        && pageCountNat (interpretedMap value) == 2
        && interpretedMapFinalOrderType (interpretedMap value)
          == finiteOrdinal 4
        && renderInterpretedValue value == "$ab_1"
      )
  expectValue
      "empty ASCII-string concatenation"
      ((<.>) (AsciiStringLiteral "") (AsciiStringLiteral "")) $ \value ->
    assert "concatenating empty strings remains an empty ASCII string"
      ( interpretedValueKind value == AsciiStringValueKind
        && pageCountNat (interpretedMap value) == 0
        && renderInterpretedValue value == "\"\""
      )
  expectValue
      "operator sequence"
      (natural 1 <:> natural 2) $ \value ->
    assert "sequential AST syntax constructs a two-position map"
      ( pageCountNat (interpretedMap value) == 2
        && interpretedMapFinalOrderType (interpretedMap value)
          == finiteOrdinal 2
      )
  let compoundSequence =
        MapSequence
          [ (<..>) (natural 1) (natural 4)
          , AsciiStringLiteral "ab"
          ]
  expectValue "sequence preserves compound operands" compoundSequence $ \value ->
    assert "each sequence operand occupies exactly one final-page position"
      ( interpretedMapFinalOrderType (interpretedMap value)
          == finiteOrdinal 2
        && renderInterpretedValue value == "(1..4; $ab)"
      )
  expectValue
      "sequence access returns a compound operand intact"
      ((<@>) compoundSequence (natural 0)) $ \value ->
    assert "access does not flatten the selected sequence operand"
      (renderInterpretedValue value == "1..4")
  expectValue
      "sequence preserves compound operands"
      ((<:>)
        ((<..>) (natural 1) (natural 4))
        (AsciiStringLiteral "ab")) $ \value ->
    assert "sequence retains one position per operand"
      (interpretedMapFinalOrderType (interpretedMap value)
        == finiteOrdinal 2)
  expectValue
      "operator expansion"
      ((natural 1 <:> natural 2) <+> (natural 3 <:> natural 4)) $ \value ->
    assert "expansion AST syntax introduces one additional map level"
      (pageCountNat (interpretedMap value) == 3)
  let nested =
        AtlasMap
          [ AtlasMap [natural 1, natural 2]
          , AtlasMap [natural 3, natural 4]
          ]
  expectValue "nested map" nested $ \value -> do
    let valueMap = interpretedMap value
        values =
          map
            (\position ->
              renderInterpretedValue
                <$> interpretedMapValueAt valueMap (finiteOrdinal position))
            [0 .. 2]
    assert "nested map has the requested three-page cardinality"
      (pageCountNat valueMap == 3)
    assert "nested sequence operands remain distinct final-page values"
      (values == [Just "(1; 2)", Just "(3; 4)", Nothing])
    assert "nested maps retain their sequence boundaries when rendered"
      (renderInterpretedValue value == "((1; 2); (3; 4))")
  let leftNested =
        AtlasMap
          [ AtlasMap [natural 1, natural 2]
          , natural 3
          ]
      rightNested =
        AtlasMap
          [ natural 1
          , AtlasMap [natural 2, natural 3]
          ]
  expectValue "left-nested map" leftNested $ \leftValue ->
    expectValue "right-nested map" rightNested $ \rightValue ->
      assert "binary map nesting remains non-associative"
        ( pageCountNat (interpretedMap leftValue) == 3
          && pageCountNat (interpretedMap rightValue) == 3
          && renderInterpretedValue leftValue == "((1; 2); 3)"
          && renderInterpretedValue rightValue == "(1; (2; 3))"
        )
  expectValue
      "map concatenation"
      ((<.>)
        (AtlasMap [natural 1, natural 2])
        (AtlasMap [natural 3])) $ \value ->
    assert "map concatenation appends final-page order types"
      (interpretedMapFinalOrderType (interpretedMap value)
        == finiteOrdinal 3)

testAtlasMapFederations :: IO ()
testAtlasMapFederations = do
  expectRangeValue
      "a structured map retains NaturalRange syntax"
      (AtlasMap [natural 2, nr 2 10]) $ \value ->
    assert "NaturalRange structure survives a sequential product"
      ( interpretedValueKind value == MapValueKind
        && interpretedMapFinalOrderType (interpretedMap value) == finiteOrdinal 2
        && either (const False) (matchesRangeExpression (natural 2))
            (Types.accessValues value (Types.naturalValue 0))
        && either (const False) (matchesRangeExpression (nr 2 10))
            (Types.accessValues value (Types.naturalValue 1))
      )
  let coalitionSequence =
        AtlasMap [vir 1 3, vir 4 6]
      coalitionConcatenation =
        (<.>) (vir 1 3) (vir 4 6)
  expectRangeValue
      "a sequence of coalitions retains its map boundary"
      coalitionSequence $ \value ->
    assert "coalition components retain two positional slots"
      ( interpretedMapFinalOrderType (interpretedMap value) == finiteOrdinal 2
        && either (const False) (matchesRangeExpression (vir 1 3))
            (Types.accessValues value (Types.naturalValue 0))
        && either (const False) (matchesRangeExpression (vir 4 6))
            (Types.accessValues value (Types.naturalValue 1))
      )
  expectRangeValue
      "a coalition sequence differs from its concatenation"
      (AST.equal coalitionSequence coalitionConcatenation) $ \value ->
    assert "semicolon maps preserve higher cardinality"
      (hasBoolean False value)
  expectRangeValue
      "disjoint NaturalRange concatenation"
      ((<.>) (nr 2 5) (nr 6 9)) $ \value ->
    assert "disjoint finite NaturalRanges form a federation"
      ( interpretedValueKind value == RangeConcatenationValueKind
        && either (const False) (const True)
            (evaluateWithTestRanges ((<..>) (natural 2) (natural 5)) >>= (`Types.specifyValues` value))
        && either (const False) (const True)
            (evaluateWithTestRanges ((<..>) (natural 6) (natural 9)) >>= (`Types.specifyValues` value))
      )
  expectRangeValue
      "descending disjoint NaturalRange concatenation"
      ((<.>) (nr 9 6) (nr 5 2)) $ \value ->
    assert "NaturalRange disjointness ignores traversal direction"
      ( interpretedValueKind value == RangeConcatenationValueKind
        && either (const False) (const True)
            (evaluateWithTestRanges ((<..>) (natural 9) (natural 6)) >>= (`Types.specifyValues` value))
        && either (const False) (const True)
            (evaluateWithTestRanges ((<..>) (natural 5) (natural 2)) >>= (`Types.specifyValues` value))
      )
  expectRangeValue
      "finite then disjoint up NaturalRange"
      ((<.>) (nr 2 5) (nru 6)) $ \value ->
    assert "a finite domain below an up domain is disjoint"
      ( interpretedValueKind value == RangeConcatenationValueKind
        && either (const False) (const True)
            (evaluateWithTestRanges ((<..>) (natural 2) (natural 5)) >>= (`Types.specifyValues` value))
        && either (const False) (const True)
            (evaluateWithTestRanges ((..+) (natural 6)) >>= (`Types.specifyValues` value))
      )
  assert "overlapping finite NaturalRanges have a collision witness"
    (case evaluateWithTestRanges
        ((<.>) (nr 2 5) (nr 3 6)) of
      Left
          (AtlasMapFederationOperationRefuted
            (AtlasMapFederationConcatenationCollision 3)) -> True
      _ -> False)
  assert "a shared NaturalRange endpoint is overlap"
    (case evaluateWithTestRanges
        ((<.>) (nr 2 5) (nru 5)) of
      Left
          (AtlasMapFederationOperationRefuted
            (AtlasMapFederationConcatenationCollision 5)) -> True
      _ -> False)
  assert "two up NaturalRanges always overlap"
    (case evaluateWithTestRanges
        ((<.>)
          (nru 2)
          (nru 20)) of
      Left
          (AtlasMapFederationOperationRefuted
            (AtlasMapFederationConcatenationCollision 20)) -> True
      _ -> False)
  expectRangeValue
      "disjoint ValuedNaturalRange concatenation"
      ((<.>) (vnr 2 5) (vnr 6 9)) $ \value ->
    assert "disjoint valued ranges form a federation"
      ( either (const False) (const True) (Types.specifyValues (Types.naturalValue 3) value)
        && either (const False) (const True) (Types.specifyValues (Types.naturalValue 7) value)
      )
  assert "overlapping ValuedNaturalRanges have a collision witness"
    (case evaluateWithTestRanges
        ((<.>) (vnr 2 5) (vnr 4 8)) of
      Left
          (AtlasMapFederationOperationRefuted
            (AtlasMapFederationConcatenationCollision 4)) -> True
      _ -> False)
  assert "NaturalRange and ValuedNaturalRange singleton Atlases can collide"
    (case evaluateWithTestRanges
        ((<.>) (nr 2 5) (vnr 5 8)) of
      Left
          (AtlasMapFederationOperationRefuted
            (AtlasMapFederationConcatenationCollision 5)) -> True
      _ -> False)
  assert "unknown structured concatenation is undecidable, not refuted"
    (case evaluateWithTestRanges
        ((<.>)
          (nr 2 4 <:> nr 8 10)
          (nr 20 22 <:> nr 30 32)) of
      Left
          (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure
              AtlasMapFederationConcatenation)) -> True
      _ -> False)

testAccess :: (?stdScope :: StandardLibraryScope) => IO ()
testAccess = do
  ordinalModules <- requireOrdinalLibraryModules
  let threeValues =
        MapSequence [natural 1, natural 2, natural 3]
      fiveValues = AtlasMap (map natural [0 .. 4])
      sequenceSpecification =
        (~>)
          (AtlasMap [natural 2, natural 3])
          (AtlasMap [testNaturalType, testNaturalType])
      expectRangeAccess label expectedKind sourceValue selectionValue expected =
        expectRangeValue label ((<@>) sourceValue selectionValue) $ \value ->
          assert label
            ( interpretedValueKind value == expectedKind
              && renderInterpretedValue value == expected
            )
      expectOrdinalRangeAccess
          label expectedKind sourceValue selectionValue expected =
        expectValueWithModules ordinalModules label
          ((<@>) sourceValue selectionValue) $ \value ->
            assert label
              ( interpretedValueKind value == expectedKind
                && renderInterpretedValue value == expected
              )
  expectValue
      "access projects one specification fiber"
      ((<@>) sequenceSpecification (natural 0)) $ \value ->
    assert "the selected source and target remain related"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value == "2 ~> from 0 up"
      )
  expectValue
      "range access projects specification fibers"
      ((<@>)
        sequenceSpecification
        ((<..>) (natural 0) (natural 2))) $ \value ->
    assert "a specification range retains both selected fibers"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "(2; 3) ~> (from 0 up; from 0 up)"
      )
  expectRangeValue
      "natural up range access"
      ((<@>) threeValues (nru 1)) $ \value ->
    assert "natural range access clips up to the largest fitting range"
      (renderInterpretedValue value == "(2; 3)")
  expectRangeValue
      "bounded natural range access"
      ((<@>) threeValues (nr 1 10)) $ \value ->
    assert "bounded natural range access clips its inclusive target"
      (renderInterpretedValue value == "(2; 3)")
  expectRangeValue
      "descending natural range access"
      ((<@>) threeValues (nr 10 0)) $ \value ->
    assert "descending natural range access clips its inclusive origin"
      (renderInterpretedValue value == "(3; 2; 1)")
  expectRangeValue
      "empty natural range access"
      ((<@>) threeValues (nru 10)) $ \value ->
    assert "natural range access always has its empty federation member"
      (renderInterpretedValue value == "()")
  expectValue
      "concrete range access clips its upper boundary"
      ((<@>) fiveValues ((<..>) (natural 3) (natural 10))) $ \value ->
    assert "only existing ascending positions remain"
      (renderInterpretedValue value == "(3; 4)")
  expectValue
      "descending concrete range access clips its origin"
      ((<@>) fiveValues ((<..>) (natural 10) (natural 2))) $ \value ->
    assert "descending traversal order survives clipping"
      (renderInterpretedValue value == "(4; 3)")
  expectValue
      "wholly out-of-bounds concrete range access is empty"
      ((<@>) fiveValues ((..+) (natural 10))) $ \value ->
    assert "an absent concrete tail clips to empty"
      (renderInterpretedValue value == "()")
  expectValue
      "every concrete range clips against an empty source"
      ((<@>) (AtlasMap []) ((..+) (natural 0))) $ \value ->
    assert "an empty source produces an empty result"
      (renderInterpretedValue value == "()")
  assert "valued ranges remain exact access insertions"
    (case evaluateWithTestRanges
        ((<@>) fiveValues (vnr 3 10)) of
      Left (AccessRejected (AccessPositionOutOfBounds _ _)) -> True
      _ -> False)
  expectRangeValue
      "a sequential selector map preserves separate access results"
      ((<@>)
        threeValues
        (AtlasMap [natural 0, nru 1])) $ \value ->
    assert "head and tail access retains a semantic coalization boundary"
      ( renderInterpretedValue value == "(1; >< (2; 3))"
        && case interpretedMapValueAt
            (interpretedMap value) (finiteOrdinal 1) of
          Just member ->
            case Types.interpretedCanonicalResult member of
              Types.CanonicalCoalization _ -> True
              _ -> False
          Nothing -> False
      )
  expectValue
      "an empty clipped sequence component keeps its position"
      ((<@>)
        (AtlasMap [natural 1])
        (AtlasMap [natural 0, ((..+) (natural 1))])) $ \value ->
    assert "head and empty tail remain two sequence positions"
      ( renderInterpretedValue value == "(1; >< ())"
        && case interpretedMapValueAt
            (interpretedMap value) (finiteOrdinal 1) of
          Just member ->
            case Types.interpretedCanonicalResult member of
              Types.CanonicalCoalization _ -> True
              _ -> False
          Nothing -> False
      )
  expectValue
      "overlapping sequence selectors clip independently"
      ((<@>)
        threeValues
        (AtlasMap
          [ ((<..>) (natural 0) (natural 2))
          , ((<..>) (natural 1) (natural 10))
          ])) $ \value ->
    assert "sequence overlap preserves both coalition results"
      (renderInterpretedValue value == "(>< (1; 2); >< (2; 3))")
  expectRangeValue
      "a concatenated selector map concatenates access results"
      ((<@>)
        threeValues
        ((<.>) (natural 0) (nru 1))) $ \value ->
    assert "comma access flattens the selected head and tail"
      (renderInterpretedValue value == "(1; 2; 3)")
  expectValue
      "concrete head and tail selectors clip and flatten"
      ((<@>)
        threeValues
        ((<.>)
          ((<..>) (natural 0) (natural 1))
          ((..+) (natural 1)))) $ \value ->
    assert "concrete comma selectors preserve selector order"
      (renderInterpretedValue value == "(1; 2; 3)")
  expectRangeValue
      "range-federation head and tail selectors clip and flatten"
      ((<@>)
        threeValues
        ((<.>) (nr 0 0) (nru 1))) $ \value ->
    assert "range comma selectors preserve selector order"
      (renderInterpretedValue value == "(1; 2; 3)")
  assert "an exact leaf rejects a mixed selector concatenation"
    (case evaluateWithTestRanges
        ((<@>)
          threeValues
          ((<.>)
            ((<..>) (natural 0) (natural 1))
            (vnr 1 10))) of
      Left (AccessRejected (AccessPositionOutOfBounds _ _)) -> True
      _ -> False)
  let stableConcatenationPrefix =
        (<.>)
          (natural 1)
          ((<.>)
            (natural 2)
            ((<.>) (natural 3) (nr 5 20)))
  expectRangeValue
      "access stays within a total concatenation prefix"
      ((<@>)
        stableConcatenationPrefix
        ((<..>) (natural 0) (natural 3))) $ \value ->
    assert "an uncertain suffix does not obscure a known prefix"
      (renderInterpretedValue value == "(1; 2; 3)")
  expectRangeValue
      "NaturalRange access stays within a total concatenation prefix"
      ((<@>) stableConcatenationPrefix (nr 0 2)) $ \value ->
    assert "federated selections use the same accessible regions"
      (renderInterpretedValue value == "(1; 2; 3)")
  expectRangeValue
      "valued range access flattens through concatenation"
      ((<@>)
        ((<.>) (vnr 1 3) (nr 5 20))
        (natural 0)) $ \value ->
    assert
      ("comma concatenation exposes the valued range members: got "
        <> renderInterpretedValue value)
      (renderInterpretedValue value == "1")
  let crossingUncertainSuffix = evaluateWithTestRanges
        ((<@>)
          stableConcatenationPrefix
          ((<..>) (natural 0) (natural 4)))
  assert
    ("access crossing an uncertain concatenation suffix is undecidable: got "
      <> either show renderInterpretedValue crossingUncertainSuffix)
    (case crossingUncertainSuffix of
      Left
          (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure
              AtlasMapFederationAccess)) -> True
      _ -> False)
  let valuedCoalitionSequence =
        AtlasMap
          [ natural 2
          , natural 3
          , vnr 1 20
          , natural 5
          ]
  expectRangeValue
      "a sequence containing a valued-range coalition supports open access"
      ((<@>) valuedCoalitionSequence (nru 0)) $ \value ->
    assert "open access preserves the valued-range coalition as one position"
      ( interpretedMapFinalOrderType (interpretedMap value) == finiteOrdinal 4
        && renderInterpretedValue value == "(2; 3; from 1 to 20; 5)"
      )
  expectRangeValue
      "bounded access slices a sequence of coalitions"
      ((<@>) valuedCoalitionSequence (nr 1 2)) $ \value ->
    assert "bounded access retains the selected valued-range coalition"
      (renderInterpretedValue value == "(3; from 1 to 20)")
  expectRangeValue
      "singleton access selects a valued-range coalition"
      ((<@>) valuedCoalitionSequence (natural 2)) $ \value ->
    assert "singleton access returns the selected coalition"
      (renderInterpretedValue value == "from 1 to 20")
  expectRangeValue
      "a valued range is its own coalition"
      ((<@>) (vnr 1 20) (nru 0)) $ \value ->
    assert "access preserves a standalone valued-range coalition"
      (renderInterpretedValue value == "from 1 to 20")
  expectRangeAccess
    "natural up access canonicalizes a bounded source range"
    RangeValueKind
    ((<..>) (natural 100) (natural 123))
    (nru 5)
    "105..123"
  expectRangeAccess
    "bounded natural access canonicalizes a source range"
    RangeValueKind
    ((<..>) (natural 100) (natural 123))
    (nr 5 10)
    "105..111"
  expectRangeAccess
    "descending natural access canonicalizes a source range"
    RangeValueKind
    ((<..>) (natural 100) (natural 123))
    (nr 10 5)
    "110..104"
  expectRangeAccess
    "natural up access preserves source range gaps"
    RangeConcatenationValueKind
    ((<.>)
      ((<..>) (natural 2) (natural 5))
      ((<..>) (natural 10) (natural 14)))
    (nru 1)
    "3..5, 10..14"
  expectRangeAccess
    "natural up access canonicalizes an open source range"
    RangeValueKind
    ((..+) (natural 10))
    (nru 5)
    "15.."
  expectRangeAccess
    "open range access stays an open range"
    RangeValueKind
    ((..+) (natural 10))
    ((..+) (natural 5))
    "15.."
  expectRangeAccess
    "bounded range access canonicalizes selected runs"
    RangeConcatenationValueKind
    ((<..>) (natural 2) (natural 20))
    ((<.>)
      ((<..>) (natural 3) (natural 8))
      ((<..>) (natural 11) (natural 13)))
    "5..10, 13..15"
  expectRangeAccess
    "an open selector crosses a finite source prefix"
    RangeValueKind
    ((<.>)
      ((<..>) (natural 2) (natural 4))
      ((..+) (natural 10)))
    ((..+) (natural 2))
    "10.."
  expectRangeAccess
    "source and selector concatenations stay range concatenations"
    RangeConcatenationValueKind
    ((<.>)
      ((<..>) (natural 2) (natural 4))
      ((..+) (natural 10)))
    ((<.>)
      ((<..>) (natural 2) (natural 5))
      ((..+) (natural 8)))
    "10..13, 16.."
  expectRangeAccess
    "ascending source with descending selection"
    RangeValueKind
    ((<..>) (natural 2) (natural 20))
    ((<..>) (natural 8) (natural 3))
    "10..5"
  expectRangeAccess
    "descending source with ascending selections"
    RangeConcatenationValueKind
    ((<..>) (natural 20) (natural 2))
    ((<.>)
      ((<..>) (natural 3) (natural 8))
      ((<..>) (natural 11) (natural 13)))
    "17..12, 9..7"
  expectRangeAccess
    "descending source and selection compose to ascending"
    RangeValueKind
    ((<..>) (natural 20) (natural 2))
    ((<..>) (natural 8) (natural 3))
    "12..17"
  expectRangeAccess
    "descending selection reverses source-component order"
    RangeConcatenationValueKind
    ((<.>)
      ((<..>) (natural 2) (natural 5))
      ((<..>) (natural 10) (natural 14)))
    ((<..>) (natural 6) (natural 1))
    "13..9, 4..3"
  expectRangeAccess
    "a descending result ending at zero uses the minus form"
    RangeValueKind
    ((<..>) (natural 0) (natural 10))
    ((..-) (natural 5))
    "5..-"
  expectRangeAccess
    "a selection crossing source ranges splits at the value gap"
    RangeConcatenationValueKind
    ((<.>)
      ((<..>) (natural 2) (natural 5))
      ((<..>) (natural 10) (natural 14)))
    ((<..>) (natural 1) (natural 6))
    "3..5, 10..13"
  expectRangeAccess
    "empty range-on-range access stays empty"
    MapValueKind
    ((<..>) (natural 2) (natural 20))
    ((<..>) (natural 5) (natural 5))
    "()"
  expectRangeAccess
    "bounded transfinite range access remains symbolic"
    RangeValueKind
    ((<..>) (natural 2) (...))
    ((<..>) (natural 3) (...))
    "5..(...)"
  expectOrdinalRangeAccess
    "open transfinite range access computes its limit boundary"
    RangeValueKind
    ((..+) (ordinalSum (...) (natural 2)))
    ((..+) (natural 3))
    "(... + 5)..(... * 2 + 0)"
  expectOrdinalRangeAccess
    "selection can do after an infinite source component"
    RangeValueKind
    ((<.>)
      ((..+) (natural 2))
      ((..+) (ordinalSum (...) (natural 10))))
    ((..+) (...))
    "(... + 10).."
  expectOrdinalRangeAccess
    "descending transfinite selection preserves finite-tail arithmetic"
    RangeValueKind
    ((<.>)
      ((..+) (natural 2))
      ((..+) (ordinalSum (...) (natural 10))))
    ((<..>)
      (ordinalSum (...) (natural 2))
      (ordinalSum (...) (natural 0)))
    "(... + 12)..(... + 10)"
  expectRangeAccess
    "a computed range result remains reusable as an insertion"
    RangeValueKind
    ((..+) (natural 0))
    ((<@>) ((..+) (natural 10)) ((..+) (natural 5)))
    "15.."
  expectValue
      "ASCII-string singleton access"
      ((<@>) (AsciiStringLiteral "abcd") (natural 2)) $ \value ->
    assert "ordinary access remembers its ASCII-string result"
      ( interpretedValueKind value == AsciiStringValueKind
        && interpretedMapFinalOrderType (interpretedMap value)
          == finiteOrdinal 1
        && renderInterpretedValue value == "$c"
      )
  expectValue
      "ASCII-string range access"
      ((<@>)
        (AsciiStringLiteral "abcd")
        ((<..>) (natural 1) (natural 3))) $ \value ->
    assert "range access retains the selected ASCII string"
      ( interpretedValueKind value == AsciiStringValueKind
        && renderInterpretedValue value == "$bc"
      )
  expectValue
      "empty ASCII-string access"
      ((<@>)
        (AsciiStringLiteral "abcd")
        ((<..>) (natural 1) (natural 1))) $ \value ->
    assert "empty access remains an empty ASCII string"
      ( interpretedValueKind value == AsciiStringValueKind
        && pageCountNat (interpretedMap value) == 0
        && renderInterpretedValue value == "\"\""
      )
  let source = AtlasMap (map natural [0 .. 9])
      insertion =
        (<.>)
          ((<..>) (natural 2) (natural 5))
          ((<..>) (natural 5) (natural 8))
  expectValue "range-concatenation access" ((<@>) source insertion) $ \value -> do
    let valueMap = interpretedMap value
        selected =
          map
            (\position ->
              interpretedMapValueAt valueMap (finiteOrdinal position)
                >>= naturalOrdinal)
            [0 .. 6]
    assert "access follows concatenated insertion order"
      (selected == map Just [2 .. 7] <> [Nothing])
    assert "finite access renders its selected result values"
      (renderInterpretedValue value == "(2; 3; 4; 5; 6; 7)")
  assert "range overlap is rejected before clipping"
    (case evaluateClosedExpression
        ((<@>)
          (AtlasMap [natural 0])
          ((<.>)
            ((<..>) (natural 3) (natural 10))
            ((<..>) (natural 4) (natural 12)))) of
      Left
          (RangeConcatenationRejected
            (SuperEllipsisRangesOverlap _ _ _ _)) -> True
      _ -> False)
  let computedConcatenation =
        (<@>)
          ((<.>)
            ((<..>) (natural 0) (natural 2))
            ((<..>) (natural 4) (natural 6)))
          ((..+) (natural 0))
  expectValue
      "computed concatenated ranges retain their clipping policies"
      ((<@>) (AtlasMap (map natural [0 .. 4])) computedConcatenation) $ \value ->
    assert "each computed selector leaf clips independently"
      (renderInterpretedValue value == "(0; 1; 4)")
  expectValue
      "empty access"
      ((<@>)
        (AtlasMap [])
        ((<..>) (natural 3) (natural 3))) $ \value ->
    assert "empty maps and ranges are accepted by access"
      ( pageCountNat (interpretedMap value) == 0
        && interpretedMapFinalOrderType (interpretedMap value)
          == finiteOrdinal 0
      )
  assert "Infinity cannot be accessed at its own boundary"
    (case evaluateClosedExpression ((<@>) (...) (...)) of
      Left
          (AccessRejected
            (AccessPositionOutOfBounds position orderType)) ->
        position == omega && orderType == omega
      _ -> False)
  expectValue
      "cofinal formulation range access"
      ((<@>) (...) ((..+) (natural 5))) $ \value ->
    assert "a cofinal formulation tail canonicalizes as the formulation"
      ( interpretedValueKind value == FormulationValueKind
        && renderInterpretedValue value == "..."
      )
  assert "Infinity is an index, not a full-prefix range selector"
    (case evaluateClosedExpression ((<@>) ((..+) (natural 10)) (...)) of
      Left
          (AccessRejected
            (AccessPositionOutOfBounds position orderType)) ->
        position == omega && orderType == omega
      _ -> False)
  expectRangeValue
      "a sequence wrapper preserves its range operand"
      ((<@>)
        (AtlasMap [((..+) (natural 2))])
        (nru 0)) $ \value ->
    assert "sequence access returns the range operand without flattening it"
      (renderInterpretedValue value == "2..")
  expectValue
      "an open selector beyond a finite sequence clips to empty"
      ((<@>)
        (AtlasMap [natural 42, ((..+) (natural 2))])
        ((..+) (natural 5))) $ \value ->
    assert "a concrete open range is no longer a strict infinite insertion"
      (renderInterpretedValue value == "()")
  expectRangeValue
      "NaturalRange accessed by NaturalRange"
      ((<@>) (nr 2 10) (nru 1)) $ \value ->
    assert "NaturalRange access returns a NaturalRange"
      (renderInterpretedValue value == "range 3 to 10")
  expectRangeValue
      "up NaturalRange accessed by NaturalRange"
      ((<@>)
        (nru 2)
        (nru 5)) $ \value ->
    assert "open NaturalRange access stays open"
      (renderInterpretedValue value == "range 7 up")
  expectRangeValue
      "descending NaturalRange accessed in reverse"
      ((<@>) (nr 10 2) (nr 3 1)) $ \value ->
    assert "NaturalRange access composes traversal directions"
      (renderInterpretedValue value == "range 7 to 9")
  expectRangeValue
      "NaturalRange access with no fitting member"
      ((<@>)
        (nr 2 4)
        (nru 10)) $ \value ->
    assert "the empty result is the common NaturalRange access member"
      (renderInterpretedValue value == "()")
  expectRangeValue
      "NaturalRange accessed by empty ordinary range"
      ((<@>)
        (nr 2 10)
        ((<..>) (natural 0) (natural 0))) $ \value ->
    assert "empty selection succeeds on every federation member"
      (renderInterpretedValue value == "()")
  expectRangeValue
      "clipped concrete access is total over NaturalRange"
      ((<@>)
        (nr 2 10)
        ((<..>) (natural 0) (natural 1))) $ \value ->
    assert "the empty and singleton pointwise results form a NaturalRange"
      (renderInterpretedValue value == "range 2 to 2")
  assert "exact valued-range access still sees the empty counterexample"
    (case evaluateWithTestRanges
        ((<@>) (nr 2 10) (vnr 0 0)) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationAccessHasEmptyCounterexample) -> True
      _ -> False)
  let concatenatedNaturalRanges =
        (<.>) (nr 1 10) (nr 20 30)
  assert "nonempty access into concatenated NaturalRanges is refuted explicitly"
    (case evaluateWithTestRanges
        ((<@>) concatenatedNaturalRanges (natural 5)) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationAccessHasEmptyCounterexample) -> True
      _ -> False)
  expectRangeValue
      "whole-range access is total over concatenated NaturalRanges"
      ((<@>) concatenatedNaturalRanges (nru 0)) $ \value ->
    assert "every source member is preserved pointwise"
      (renderInterpretedValue value
        == "range 1 to 10, range 20 to 30")
  expectRangeValue
      "empty access into concatenated NaturalRanges still succeeds"
      ((<@>)
        concatenatedNaturalRanges
        ((<..>) (natural 0) (natural 0))) $ \value ->
    assert "empty selection succeeds on every concatenated federation member"
      (renderInterpretedValue value == "()")
  expectRangeValue
      "sequence access preserves structured federation operands"
      ((<@>)
        (nr 2 5 <:> nr 8 10)
        ((<..>) (natural 0) (natural 2))) $ \value ->
    assert "sequence access never flattens operand federations"
      (renderInterpretedValue value
        == "(range 2 to 5; range 8 to 10)")

testSpecification :: IO ()
testSpecification = do
  let expectSpecification label source target =
        expectRangeValue label ((~>) source target) $ \value ->
          assert label (matchesRangeSpecification source target value)
      expectNoMember label source target =
        assert label
          (case evaluateWithTestRanges ((~>) source target) of
            Left
                (AtlasMapFederationOperationRefuted
                  AtlasMapFederationSpecificationHasNoMatchingMember) -> True
            _ -> False)
      boundedRange = (<..>) (natural 2) (natural 5)
      rangeConcatenation =
        (<.>) boundedRange ((..+) (natural 8))
      rangeSequence =
        AtlasMap [boundedRange, AsciiStringLiteral "a"]
      compositeSequenceSource =
        AtlasMap [AsciiStringLiteral "a", natural 50]
      compositeSequenceTarget =
        AtlasMap [AsciiStringLiteral "a", testNaturalType]
      compositeSequenceIntermediate =
        AtlasMap
          [ AsciiStringLiteral "a"
          , vnr 1 100
          ]
      compositeExpansionSource =
        MapExpansion
          (AtlasMap [AsciiStringLiteral "a"])
          (AtlasMap [natural 50])
      compositeExpansionTarget =
        MapExpansion
          (AtlasMap [AsciiStringLiteral "a"])
          (AtlasMap [testNaturalType])
      compositeExpansionIntermediate =
        MapExpansion
          (AtlasMap [AsciiStringLiteral "a"])
          (AtlasMap [vnr 1 100])
      compositeSequencedSource =
        MapSequence
          [ AsciiStringLiteral "a"
          , natural 3
          , natural 4
          , natural 5
          ]
      compositeSequencedTarget =
        MapSequence
          [ AsciiStringLiteral "a"
          , testNaturalType
          , testNaturalType
          , testNaturalType
          ]
      compositeSequencedIntermediate =
        MapSequence
          [ AsciiStringLiteral "a"
          , vnr 1 100
          , vnr 1 100
          , vnr 1 100
          ]
  let expectIdentity label expressionValue expectedKind =
        expectValue label ((~>) expressionValue expressionValue) $ \value ->
          assert label
            ( interpretedValueKind value == expectedKind
              && matchesRangeExpression expressionValue value
            )
  expectValue "ASCII string self-specification" ((~>) (AsciiStringLiteral "a") (AsciiStringLiteral "a")) $ \value ->
    assert "ASCII string self-specification"
      ( interpretedValueKind value == AsciiStringValueKind
        && renderInterpretedValue value == "\"a\""
      )
  expectValue "natural self-specification" ((~>) (natural 2) (natural 2)) $ \value ->
    assert "natural self-specification"
      ( interpretedValueKind value == NaturalValueKind
        && renderInterpretedValue value == "2"
      )
  expectIdentity
    "range self-specification"
    boundedRange
    RangeValueKind
  expectIdentity
    "range concatenation self-specification"
    rangeConcatenation
    RangeConcatenationValueKind
  expectIdentity
    "sequence self-specification"
    rangeSequence
    MapValueKind
  expectValue
      "non-total federation identity specification"
      ((~>) testNaturalType testNaturalType) $ \value ->
    assert "non-total federation identity specification preserves Nat"
      ( interpretedValueKind value == RangeValueKind
        && matchesRangeExpression testNaturalType value
      )
  expectValue
      "specification composed with its target identity"
      ((~>) ((~>) (natural 5) testNaturalType) testNaturalType) $ \value ->
    assert "the target identity leaves a general specification unchanged"
      (matchesRangeSpecification (natural 5) testNaturalType value)
  expectNoMember
    "different singleton total maps do not specify each other"
    (AsciiStringLiteral "a")
    (AsciiStringLiteral "b")
  expectSpecification
    "sequence federation selects members pointwise"
    compositeSequenceSource
    compositeSequenceTarget
  expectSpecification
    "sequenced federation selects members pointwise"
    compositeSequencedSource
    compositeSequencedTarget
  expectValue
      "expansion federation selects members pointwise"
      ((~>) compositeExpansionSource compositeExpansionTarget) $ \value ->
    assert "expansion specification is defined"
      (interpretedValueKind value == SpecificationValueKind)
  expectRangeValue
      "sequence subfederations compose pointwise"
      ((~>)
        ((~>) compositeSequenceSource compositeSequenceIntermediate)
        compositeSequenceTarget) $ \value ->
    assert "sequence composition retains the final target"
      (matchesRangeSpecification compositeSequenceSource compositeSequenceTarget value)
  expectRangeValue
      "long sequence subfederations compose pointwise"
      ((~>)
        ((~>)
          compositeSequencedSource
          compositeSequencedIntermediate)
        compositeSequencedTarget) $ \value ->
    assert "long sequence composition retains the final target"
      (matchesRangeSpecification compositeSequencedSource compositeSequencedTarget value)
  expectRangeValue
      "expansion subfederations compose pointwise"
      ((~>)
        ((~>) compositeExpansionSource compositeExpansionIntermediate)
        compositeExpansionTarget) $ \value ->
    assert "expansion composition retains a specification"
      (interpretedValueKind value == SpecificationValueKind)
  assert "composite subfederations report a missing component"
    (case evaluateWithTestRanges
        ((~>)
          ((~>) compositeSequenceSource compositeSequenceIntermediate)
          (AtlasMap [AsciiStringLiteral "b", testNaturalType])) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationSubfederationHasMissingMember) -> True
      _ -> False)
  expectSpecification
    "bounded ascending range specification"
    boundedRange
    (nr 0 10)
  expectSpecification
    "bounded descending range specification"
    ((<..>) (natural 5) (natural 2))
    (nr 10 0)
  expectSpecification
    "open range specification"
    ((..+) (natural 2))
    (nru 0)
  expectSpecification
    "empty range specification"
    ((<..>) (natural 0) (natural 0))
    (nr 5 8)
  expectSpecification
    "flat total Atlas map specification"
    (AtlasMap [natural 2, natural 3, natural 4])
    (nr 0 10)
  expectSpecification
    "EllipsisNatural specification into a ValuedNaturalRange"
    (natural 2)
    (vnr 0 5)
  expectSpecification
    "computed EllipsisNatural specification into a ValuedNaturalRange"
    ((AST.+) (natural 1) (natural 1))
    (vnr 0 5)
  expectSpecification
    "EllipsisNatural specification into a descending ValuedNaturalRange"
    (natural 2)
    (vnr 5 0)
  expectSpecification
    "EllipsisNatural specification into Nat"
    (natural 2)
    testNaturalType
  expectRangeValue
      "ValuedNaturalRange subfederation specification composition"
      ((~>)
        ((~>) (natural 2) (vnr 2 5))
        testNaturalType) $ \value ->
    assert "Nat composition erases the intermediate valued range"
      (matchesRangeSpecification (natural 2) testNaturalType value)
  expectRangeValue
      "ValuedNaturalRange inclusion ignores traversal direction"
      ((~>)
        ((~>) (natural 2) (vnr 2 5))
        (vnr 5 0)) $ \value ->
    assert "valued subfederation composition retains the final direction"
      (matchesRangeSpecification (natural 2) (vnr 5 0) value)
  expectRangeValue
      "NaturalRange subfederation specification composition"
      ((~>)
        ((~>)
          ((<..>) (natural 2) (natural 3))
          (nr 2 5))
        (nr 2 8)) $ \value ->
    assert "composition erases the intermediate subfederation"
      (matchesRangeSpecification ((<..>) (natural 2) (natural 3)) (nr 2 8) value)
  expectRangeValue
      "finite NaturalRange subfederation of an up NaturalRange"
      ((~>)
        ((~>)
          ((<..>) (natural 3) (natural 5))
          (nr 2 5))
        (nru 0)) $ \value ->
    assert "finite-to-up composition is canonicalized"
      (matchesRangeSpecification ((<..>) (natural 3) (natural 5)) (nru 0) value)
  expectRangeValue
      "up NaturalRange subfederation composition"
      ((~>)
        ((~>)
          ((..+) (natural 3))
          (nru 2))
        (nru 0)) $ \value ->
    assert "up-to-up composition is canonicalized"
      (matchesRangeSpecification ((..+) (natural 3)) (nru 0) value)
  expectRangeValue
      "descending NaturalRange subfederation composition"
      ((~>)
        ((~>)
          ((<..>) (natural 5) (natural 2))
          (nr 6 1))
        (nr 8 0)) $ \value ->
    assert "descending composition preserves the original source"
      (matchesRangeSpecification ((<..>) (natural 5) (natural 2)) (nr 8 0) value)
  expectRangeValue
      "singleton NaturalRange subfederation changes direction"
      ((~>)
        ((~>)
          ((<..>) (natural 2) (natural 3))
          (nr 2 2))
        (nr 5 0)) $ \value ->
    assert "a singleton federation belongs to either direction"
      (matchesRangeSpecification ((<..>) (natural 2) (natural 3)) (nr 5 0) value)
  expectNoMember
    "range outside the target NaturalRange is a counterexample"
    ((<..>) (natural 2) (natural 5))
    (nr 3 10)
  expectNoMember
    "open range cannot select a finite NaturalRange member"
    ((..+) (natural 2))
    (nr 0 10)
  expectNoMember
    "a noncontiguous total map has no NaturalRange member"
    (AtlasMap [natural 2, natural 4])
    (nr 0 10)
  expectNoMember
    "a one-page natural has no identity-pagination NaturalRange member"
    (natural 2)
    (nr 0 10)
  expectNoMember
    "a value outside a ValuedNaturalRange is a counterexample"
    (natural 6)
    (vnr 0 5)
  expectNoMember
    "a range is not an EllipsisNatural value member"
    ((<..>) (natural 2) (natural 3))
    (vnr 0 5)
  assert "a NaturalRange federation is not itself a TotalAtlasMap"
    (case evaluateWithTestRanges
        ((~>) (nr 2 5) (nr 0 10)) of
      Left (ExpectedTotalAtlasMap RangeValueKind) -> True
      _ -> False)
  expectNoMember
    "a different singleton total target has no matching member"
    ((<..>) (natural 2) (natural 5))
    ((<..>) (natural 0) (natural 10))
  assert "composition rejects an intermediate federation with a missing member"
    (case evaluateWithTestRanges
        ((~>)
          ((~>)
            ((<..>) (natural 2) (natural 4))
            (nr 2 5))
          (nr 2 3)) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationSubfederationHasMissingMember) -> True
      _ -> False)
  assert "composition rejects incompatible NaturalRange directions"
    (case evaluateWithTestRanges
        ((~>)
          ((~>)
            ((<..>) (natural 2) (natural 3))
            (nr 2 5))
          (nr 5 2)) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationSubfederationHasMissingMember) -> True
      _ -> False)
  assert "an up intermediate federation is not finite"
    (case evaluateWithTestRanges
        ((~>)
          ((~>)
            ((..+) (natural 3))
            (nru 2))
          (nr 0 10)) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationSubfederationHasMissingMember) -> True
      _ -> False)
  assert "an unknown subfederation relation remains undecided"
    (case evaluateWithTestRanges
        ((~>)
          ((~>)
            ((<..>) (natural 2) (natural 3))
            (nr 2 5))
          ((<..>) (natural 0) (natural 10))) of
      Left
          (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure
              AtlasMapFederationSubfederation)) -> True
      _ -> False)
  assert "NaturalRange and ValuedNaturalRange are distinct federation families"
    (case evaluateWithTestRanges
        ((~>)
          ((~>) (natural 2) (vnr 0 5))
          (nr 0 5)) of
      Left
          (AtlasMapFederationOperationRefuted
            AtlasMapFederationSubfederationHasMissingMember) -> True
      _ -> False)

testIdentifiers :: (?stdScope :: StandardLibraryScope) => IO ()
testIdentifiers = do
  ordinalModules <- requireOrdinalLibraryModules
  expectSourceValue
      "an inferred assignment may still bind a non-total value"
      "x := Nat" $ \value ->
    assert "the non-total assignment remains a federation"
      (not (Types.interpretedValueHasTotalMap value))
  expectSourceValue
      "dependent argument matching uses the supplied specification"
      "($\"abc2..9\" : range 1 to 30) of ($\"abc%(it)\" : range 0 up)" $
    \value -> assert "the matching name belongs to the instantiated name fiber"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "one supplied specification can admit another matching identifier"
      "($\"abc5..20\" : range 1 to 30) of ($\"abc%(it)\" : range 0 up)" $
    \value -> assert "the dependent name fiber may contain multiple names"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "a name outside the instantiated dependent fiber is rejected"
      "($\"abc0..9\" : range 1 to 30) of ($\"abc%(it)\" : range 0 up)" $
    \value -> assert "name matching uses the supplied specification's image"
      (renderInterpretedValue value == "false")
  expectSourceValue
      "a dependent argument has a canonical source representation"
      "$\"abc%(it)\" : range 0 up" $ \value ->
    assert "the canonical form retains the identifier expression and annotation"
      (renderInterpretedValue value == "$\"abc%(it)\" : range 0 up")
  expectSourceRejection
    "repeated dependent-name holes retain ordinary template ambiguity"
    "$\"%(it)%(it)\" : Nat"
    (== AmbiguousStringTemplate)
  expectSourceValue
      "dependent argument name access instantiates the name expression"
      "($\"abc%(it)\" : range 0 up) [0]" $ \value ->
    assert "the zero fiber is the name federation at the annotation"
      (renderInterpretedValue value == "\"abc%(range 0 up)\"")
  expectSourceValue
      "a dependent argument assignment renders its selected name"
      "$\"n%(it)\" : Nat := 5" $ \value ->
    assert "the assignment binds it after validating the given value"
      (renderInterpretedValue value == "n5 : Nat := 5")
  expectSourceValue
      "dependent arguments participate in specification"
      "($\"n5\" : 5) ~> ($\"n%(it)\" : Nat)" $
    \value -> assert "dependent argument specification retains a witness"
      (interpretedValueKind value == SpecificationValueKind)
  expectSourceValue
      "dependent arguments participate in reverse specification"
      "($\"n%(it)\" : Nat) <~ ($\"n5\" : 5)" $
    \value -> assert "reverse specification retains the dependent name witness"
      (interpretedValueKind value == SpecificationValueKind)
  expectSourceValue
      "dependent argument specification index zero is the complete name"
      "(($\"n5\" : 5) ~> ($\"n%(it)\" : Nat)) [0]" $ \value ->
    assert "the name projection uses the retained dependent-name witness"
      (renderInterpretedValue value == "$n5")
  expectSourceValue
      "dependent argument specification index one is the underlying witness"
      "(($\"n5\" : 5) ~> ($\"n%(it)\" : Nat)) [1]" $ \value ->
    assert "the payload projection retains the underlying specification"
      (renderInterpretedValue value == "5 ~> Nat")
  expectSourceValue
      "reverse dependent specification has the same name projection"
      "(($\"n%(it)\" : Nat) <~ ($\"n5\" : 5)) [0]" $ \value ->
    assert "projection is independent of specification spelling direction"
      (renderInterpretedValue value == "$n5")
  expectSourceValue
      "reverse dependent specification has the same payload projection"
      "(($\"n%(it)\" : Nat) <~ ($\"n5\" : 5)) [1]" $ \value ->
    assert "reverse spelling retains the underlying specification"
      (renderInterpretedValue value == "5 ~> Nat")
  expectSourceValue
      "an optional dependent argument accepts its named branch"
      "($\"abc2..9\" : range 1 to 30) of ($\"abc%(it)\"? : range 0 up)" $
    \value -> assert "the named optional branch matches dependently"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "an optional dependent argument accepts its unnamed branch"
      "(range 1 to 30) of ($\"abc%(it)\"? : range 0 up)" $
    \value -> assert "the unnamed optional branch remains the annotation"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "an optional dependent argument specifies its named branch"
      "($\"n5\" : 5) ~> ($\"n%(it)\"? : Nat)" $
    \value -> assert "the named optional branch retains a specification witness"
      (interpretedValueKind value == SpecificationValueKind)
  expectSourceValue
      "a named optional dependent specification exposes its complete name"
      "(($\"n5\" : 5) ~> ($\"n%(it)\"? : Nat)) [0]" $ \value ->
    assert "the selected named branch retains its name witness"
      (renderInterpretedValue value == "$n5")
  expectSourceValue
      "a named optional dependent specification exposes its payload"
      "(($\"n5\" : 5) ~> ($\"n%(it)\"? : Nat)) [1]" $ \value ->
    assert "the selected named branch retains its underlying witness"
      (renderInterpretedValue value == "5 ~> Nat")
  expectSourceValue
      "an optional dependent argument specifies its unnamed branch"
      "5 ~> ($\"n%(it)\"? : Nat)" $
    \value -> assert "the unnamed optional branch retains a specification witness"
      (interpretedValueKind value == SpecificationValueKind)
  let contextualIt = contextualAccess ContextualIt
      directName = DependentArgument
        (IdentifierExpressionBody
          (testStringTemplate
            [ templateLiteral "x"
            , TemplateInterpolation contextualIt
            ]))
        (Just testNaturalType)
      nestedEquivalentName = DependentArgument
        (IdentifierExpressionBody
          (testStringTemplate
            [ TemplateInterpolation
              (testStringTemplate
                [ templateLiteral "x"
                , TemplateInterpolation contextualIt
                ])
            ]))
        (Just testNaturalType)
  assert "different dependent expressions are not assumed disjoint"
    (case evaluateClosedExpression
        (AST.eitherType directName nestedEquivalentName) of
      Left EitherAlternativesNotDistinct -> True
      _ -> False)
  mapM_ (\name -> mapM_ (\source ->
      expectSourceValue source source $ \value ->
        assert source (renderInterpretedValue value == "true"))
      [ "$" <> name <> " = (" <> name <> " : ())"
      , "$" <> name <> " of (" <> name <> " : ())"
      , "(" <> name <> " : ()) of $" <> name
      , "($" <> name <> " ~> (" <> name <> " : ())) = $" <> name
      ]) ["abc", "Value", "_private", "Nothing"]
  mapM_ (\name ->
      let source =
            "($" <> name <> " ~> (" <> name <> "? : ())) of ("
              <> name <> "? : ())"
      in expectSourceValue source source $ \value ->
        assert source (renderInterpretedValue value == "true"))
    ["abc", "Value", "Nothing"]
  let identifier identifierString typeAnnotation =
        DependentArgument
          (literalIdentifierExpression (SimpleIdentifierString identifierString))
          (Just typeAnnotation)
      assignment identifierString typeAnnotation givenValue =
        MapSpecification givenValue
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString identifierString))
            (Just typeAnnotation))
      xNatural = identifier "x" testNaturalType
      xAssignment = assignment "x" testNaturalType (natural 5)
      valueUnit = identifier "Value" (AtlasMap [])
      equivalentSpecification =
        (identifier "x" (natural 5)) ~> xNatural
  case ( evaluateClosedExpression xAssignment
       , evaluateClosedExpression equivalentSpecification
       ) of
    (Right assignmentValue, Right specificationValue) ->
      assert "assignment and equivalent specification share one canonical form"
        ( renderInterpretedValue assignmentValue
            == renderInterpretedValue specificationValue
          && renderInterpretedValue assignmentValue
            == "x : from 0 up := 5"
        )
    (Left rejection, _) ->
      fail ("assignment construction was rejected: " <> show rejection)
    (_, Left rejection) ->
      fail ("equivalent specification was rejected: " <> show rejection)
  expectValue
      "assignment equals its equivalent specification"
      (AST.equal xAssignment equivalentSpecification) $ \value ->
    assert "shared canonical spelling denotes equal values"
      (renderInterpretedValue value == "true")
  expectValue
      "quoted reserved identifier"
      (identifier "Str" testNaturalType) $ \value ->
    assert "reserved identifier names render with their full-string spelling"
      (renderInterpretedValue value == "Str : from 0 up")
  expectValue "unit identifier" valueUnit $ \value ->
    assert "a unit identifier canonicalizes to its identifier string"
      ( interpretedValueKind value == AsciiStringValueKind
        && renderInterpretedValue value == "$Value"
      )
  expectValue
      "unit identifier string equality"
      (AST.equal (AsciiStringLiteral "Value") valueUnit) $ \value ->
    assert "identifier strings and unit identifiers are definitionally equal"
      (renderInterpretedValue value == "true")
  expectValue "simple identifier type" xNatural $ \value ->
    assert "identifier types retain their two-position map view"
      ( interpretedValueKind value == DependentArgumentTypeValueKind
        && pageCountNat (interpretedMap value) == 2
        && interpretedMapFinalOrderType (interpretedMap value)
          == finiteOrdinal 2
        && renderInterpretedValue value == "x : from 0 up"
      )
  let xFive = identifier "x" (natural 5)
  expectValue "total simple identifier type" xFive $ \value ->
    assert "a simple identifier over a total map keeps canonical type syntax"
      ( interpretedValueKind value == DependentArgumentTypeValueKind
        && renderInterpretedValue value == "x : 5"
      )
  expectValue
      "total identifier addition"
      (AST.equal
        ((AST.+) xFive (identifier "y" (natural 10)))
        (natural 15)) $ \value ->
    assert "total numerical identifier maps participate in addition"
      (renderInterpretedValue value == "true")
  expectSourceValue
      "numerical assignment coercion"
      "(x : Int := 12) * 5 = 60" $ \value ->
    assert "an identifier exposes its numerical specification to arithmetic"
      (renderInterpretedValue value == "true")
  expectValue
      "total identifiers in finite numerical operators"
      (AST.equal
        ((AST.*)
          ((AST.-) (identifier "y" (natural 10)) xFive)
          (identifier "z" (natural 2)))
        (natural 10)) $ \value ->
    assert "subtraction and multiplication share identifier coercion"
      (renderInterpretedValue value == "true")
  expectValue
      "total identifiers in exponentiation"
      (AST.equal
        ((AST.^) xFive (identifier "power" (natural 2)))
        (natural 25)) $ \value ->
    assert "exponentiation shares identifier coercion"
      (renderInterpretedValue value == "true")
  expectValue
      "total identifier unary minus"
      (AST.equal (AST.minus xFive) (AST.minus (natural 5))) $ \value ->
    assert "unary minus shares identifier coercion"
      (renderInterpretedValue value == "true")
  let omegaSquared = ordinalExponent (...) (natural 2)
  expectValueWithModules ordinalModules
      "transfinite identifier addition"
      (AST.equal
        (ordinalSum
          (identifier "x" omegaSquared)
          (identifier "y" (natural 1)))
        (ordinalSum omegaSquared (natural 1))) $ \value ->
    assert "higher-rank identifiers retain ordinal arithmetic"
      (renderInterpretedValue value == "true")
  expectValue
      "identifier string access"
      ((<@>) xNatural (natural 0)) $ \value ->
    assert "position zero projects the identifier string"
      ( interpretedValueKind value == AsciiStringValueKind
        && renderInterpretedValue value == "$x"
      )
  expectValue
      "identifier value access"
      ((<@>) xNatural (natural 1)) $ \value ->
    assert "position one projects the wrapped federation"
      (renderInterpretedValue value == "from 0 up")
  expectValue
      "whole identifier access"
      ((<@>)
        xNatural
        ((<..>) (natural 0) (natural 2))) $ \value ->
    assert "selecting both positions preserves identifier provenance"
      (renderInterpretedValue value == "x : from 0 up")
  expectValue "full assignment" xAssignment $ \value ->
    assert "assignment remains a marked specification"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value == "x : from 0 up := 5"
      )
  expectValue
      "identifier specification canonicalizes as assignment"
      ((~>) (identifier "x" (natural 5)) xNatural) $ \value ->
    assert "the equivalent identifier specification uses assignment syntax"
      (renderInterpretedValue value == "x : from 0 up := 5")
  expectValue
      "assignment specification into its own target"
      ((~>)
        (assignment "a" testNaturalType (natural 5))
        (identifier "a" testNaturalType)) $ \value ->
    assert "composition with the assignment target preserves the assignment"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value == "a : from 0 up := 5"
      )
  expectRangeValue
      "assignment widens through identifier subfederations"
      ((~>)
        (assignment "a" (vnr 0 10) (natural 5))
        (identifier "a" testNaturalType)) $ \value ->
    assert "identifier composition retains canonical assignment syntax"
      (renderInterpretedValue value == "a : from 0 up := 5")
  let d28 = identifier "d" (natural 28)
      d25To35 = assignment "d" (vnr 25 35) (natural 28)
      d20To40 = assignment "d" (vnr 20 40) (natural 28)
      d0To100 = identifier "d" (vnr 0 100)
  expectRangeValue
      "assignment chain widens through nested valued ranges"
      ((~>) ((~>) ((~>) d28 d25To35) d20To40) d0To100) $ \value ->
    assert "nested assignment specifications retain the original value"
      (renderInterpretedValue value == "d : from 0 to 100 := 28")
  expectValue
      "assignment identifier-string access"
      ((<@>) xAssignment (natural 0)) $ \value ->
    assert "the identifier-string fiber is an identity specification and coerces"
      (renderInterpretedValue value == "$x")
  expectValue
      "assignment value access"
      ((<@>) xAssignment (natural 1)) $ \value ->
    assert "the value fiber is the underlying specification"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value == "5 ~> from 0 up"
      )
  let sequenceSource =
        AtlasMap [identifier "x" (natural 5), identifier "y" (natural 6)]
      sequenceTarget =
        AtlasMap [identifier "x" testNaturalType, identifier "y" testNaturalType]
  expectValue
      "identifier sequence access"
      ((<@>) sequenceTarget (natural 0)) $ \value ->
    assert "sequence access preserves the selected identifier type"
      (renderInterpretedValue value == "x : from 0 up")
  expectValue
      "identifier sequence specification"
      ((~>) sequenceSource sequenceTarget) $ \value ->
    assert "identifier selection composes pointwise through sequences"
      ( interpretedValueKind value == SpecificationValueKind
        && renderInterpretedValue value
          == "(x : 5; y : 6) ~> (x : from 0 up; y : from 0 up)"
      )
  assert "different identifier strings do not specify each other"
    (case evaluateClosedExpression
        ((~>)
          (identifier "x" (natural 5))
          (identifier "y" testNaturalType)) of
      Left (IdentifierStringMismatch expected given) ->
        expected == "$y" && given == "$x"
      _ -> False)
  assert "assignment widening reports a mismatched identifier string"
    (case evaluateClosedExpression
        ((~>)
          (identifier "b" (natural 10))
          (identifier "a" testNaturalType)) of
      Left (IdentifierStringMismatch expected given) ->
        expected == "$a" && given == "$b"
      _ -> False)
  assert "an identifier value outside its annotation gets a direct type error"
    (case evaluateWithTestRanges
        ((~>)
          (identifier "x" (natural 12))
          (identifier "x" (vnr 1 10))) of
      Left (GivenValueOutsideTypeAnnotation expected given) ->
        expected == "from 1 to 10" && given == "12"
      _ -> False)
  assert "a failed annotation widening reports the intermediate annotation"
    (case evaluateWithTestRanges
        ((~>)
          ((~>)
            (identifier "x" (natural 8))
            (identifier "x" (vnr 5 20)))
          (identifier "x" (vnr 1 10))) of
      Left (IntermediateTypeAnnotationOutsideTarget expected given) ->
        expected == "from 1 to 10"
          && given == "from 5 to 20"
      _ -> False)
  assert "an assignment outside its annotation gets a direct type error"
    (case evaluateClosedExpression
        (assignment
          "a"
          testNaturalType
          (SuperEllipsisRange (natural 1) (natural 3))) of
      Left (GivenValueOutsideTypeAnnotation expected given) ->
        expected == "from 0 up" && given == "1..3"
      _ -> False)

testDependentIdentifierFibres :: IO ()
testDependentIdentifierFibres = do
  case ( evaluateExpressionInScope testEvalScope (natural 5)
       , evaluateExpressionInScope testEvalScope testNaturalType
       ) of
    (Right five, Right naturals) -> do
      n5Str <- either (fail . show) pure (Strings.stringValue "n5")
      let dependentArgumentString val =
            Strings.stringValue $ case Types.interpretedSemanticResult val of
              Types.CanonicalExplicit _ ordinalValue ->
                maybe "transfinite" (("n" <>) . show)
                  (naturalAtOrdinal ordinalValue)
              _ -> "natural"
          ruleIdentity = Just (testStringTemplate [templateLiteral "n", TemplateInterpolation (identifierReference "it")])
          namesLang = Strings.stringLangValue (Strings.langConcat [Strings.langLiteral (maybe (error "empty") id (Strings.nonEmptyFromText "n")), Strings.langStr])
          source =
            Types.dependentArgumentTemplateTypeValue
              ruleIdentity n5Str dependentArgumentString five
          target =
            Types.dependentArgumentTemplateTypeValue
              ruleIdentity namesLang dependentArgumentString naturals
      case Types.accessValues source (Types.naturalValue 0) of
        Left rejection ->
          fail
            ("dependent argument string access was rejected: "
              <> show rejection)
        Right value ->
          assertEqual "direct access returns the name at the supplied witness"
            (canonicalString "n5") (Types.interpretedSemanticResult value)
      case Types.specifyValues source target of
        Left rejection ->
          fail
            ("dependent argument specification was rejected: "
              <> show rejection)
        Right specification -> do
          assert "dependent arguments use the root specification rule"
            (interpretedValueKind specification == SpecificationValueKind)
          case Types.accessValues specification (Types.naturalValue 0) of
            Left rejection ->
              fail
                ("dependent argument specification access was rejected: "
                  <> show rejection)
            Right projectedName ->
              assertEqual "specification projects the matched name at that witness"
                (canonicalString "n5") (Types.interpretedSemanticResult projectedName)
    _ -> fail "dependent argument setup failed"

testTypedRejections :: (?stdScope :: StandardLibraryScope) => IO ()
testTypedRejections = do
  ordinalModules <- requireOrdinalLibraryModules
  assert "non-ASCII programmatic string literals are rejected"
    (case evaluateClosedExpression (AsciiStringLiteral "λ") of
      Left (InvalidAsciiStringCharacter 'λ') -> True
      _ -> False)
  assert "maps are rejected as numerical operands with a specific side"
    (case evaluateClosedExpression
        ((AST.+) (AtlasMap [natural 0, natural 1]) (natural 1)) of
      Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
      _ -> False)
  assert "non-total identifiers are rejected as numerical operands"
    (case evaluateClosedExpression
        ((AST.+) (AST.dependentArgumentType "x" testNaturalType) (natural 1)) of
      Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
      _ -> False)
  assert "computed non-natural values are rejected as exponents"
    (case evaluateWithModules ordinalModules
        ((AST.^)
          (natural 2)
          (ordinalSum (...) (natural 0))) of
      Left (ExpectedNaturalExponent ExplicitOrdinalValueKind) -> True
      _ -> False)
  expectValue
      "out-of-bounds concrete range access clips"
      ((<@>)
        (AtlasMap (map natural [0 .. 2]))
        ((<..>)
          (natural 2)
          (natural 5))) $ \value ->
    assert "the existing suffix remains"
      (renderInterpretedValue value == "2")
  assert "infinite-rank access reports the map order type"
    (case evaluateClosedExpression
        ((<@>)
          (AtlasMap (map natural [0 .. 2]))
          (...)) of
      Left
          (AccessRejected
            (AccessPositionOutOfBounds position mapOrderType)) ->
        position == omega && mapOrderType == finiteOrdinal 3
      _ -> False)
  expectValue
      "ordinary open ranges clip against finite maps"
      ((<@>)
        (MapSequence [natural 1, natural 2, natural 3])
        ((..+) (natural 1))) $ \value ->
    assert "the available tail is selected"
      (renderInterpretedValue value == "(2; 3)")
  assert "overlapping access ranges retain the exact overlap rejection"
    (case evaluateClosedExpression
        ((<@>)
          (AtlasMap (map natural [0 .. 9]))
          ((<.>)
            ((<..>)
              (natural 2)
              (natural 5))
            ((<..>)
              (natural 4)
              (natural 7)))) of
      Left
          (RangeConcatenationRejected
            (SuperEllipsisRangesOverlap _ _ lower upper)) ->
        lower == finiteOrdinal 4 && upper == finiteOrdinal 5
      _ -> False)

testLocatedRejection :: IO ()
testLocatedRejection = do
  let sourceSpan =
        SourceSpan
          "test/DatraInterpretingTests.hs"
          (SourcePosition 4 1 5)
          (SourcePosition 10 1 11)
      expressionValue =
        (AST.+) (AtlasMap [natural 0, natural 1]) (natural 1)
  assert "typed interpretation errors retain their supplied source span"
    (case evaluateClosedLocatedExpression (Located sourceSpan expressionValue) of
      Left
          (DatraError
            (Just actualSpan)
            (FunctionEvaluationFailed NoApplicableFunctionAlternative)) ->
        actualSpan == sourceSpan
      _ -> False)
  assert "English interpretation errors are localized only at display time"
    (case evaluateClosedLocatedExpression (Located sourceSpan expressionValue) of
      Left valueError ->
        renderDatraError English valueError
          == "test/DatraInterpretingTests.hs:1:5: no function alternative accepts the arguments\n"
              <> "  syntax-only alternatives require their AST pattern"
      Right _ -> False)
  assert "Romanian interpretation errors are localized only at display time"
    (case evaluateClosedLocatedExpression (Located sourceSpan expressionValue) of
      Left valueError ->
        renderDatraError Romanian valueError
          == "test/DatraInterpretingTests.hs:1:5: nicio alternativă de funcție nu acceptă argumentele\n"
              <> "  alternativele exclusiv sintactice necesită șablonul lor AST"
      Right _ -> False)
  let ambiguousTemplate =
        testStringTemplate
          [ TemplateInterpolation testNaturalType
          , TemplateInterpolation testNaturalType
          ]
      spanPrefix = "test/DatraInterpretingTests.hs:1:5: "
      canonicalRanges =
        [ sourceDependentDeclarationBinding DependentDeclaration
            { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString "nat")
            , dependentDeclarationModifierApplications = []
            , dependentDeclarationImplementation = testNaturalType
            }
        , sourceDependentDeclarationBinding DependentDeclaration
            { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString "r1_10")
            , dependentDeclarationModifierApplications = []
            , dependentDeclarationImplementation = vnr 1 10
            }
        , sourceDependentDeclarationBinding DependentDeclaration
            { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString "r5_20")
            , dependentDeclarationModifierApplications = []
            , dependentDeclarationImplementation = vnr 5 20
            }
        ]
      evaluateLocatedWithCanonicalRanges expr =
        Bifunctor.first (atSourceSpan sourceSpan)
          (evaluateExpressionInScope
            (extendDependentDeclarations (testRangeBindings <> canonicalRanges) testEvalScope)
            expr)
  assert "string-template ambiguity has a specific English diagnostic"
    (case evaluateLocatedWithCanonicalRanges ambiguousTemplate of
      Left valueError ->
        renderDatraError English valueError
          == spanPrefix <> "ambiguous string template\n"
              <> "  the template does not map each source configuration to a unique string"
      Right _ -> False)
  assert "string-template ambiguity has a specific Romanian diagnostic"
    (case evaluateLocatedWithCanonicalRanges ambiguousTemplate of
      Left valueError ->
        renderDatraError Romanian valueError
          == spanPrefix <> "șablon de șir ambiguu\n"
              <> "  șablonul nu mapează fiecare configurație sursă la un șir unic"
      Right _ -> False)
  let invalidAssignment =
        MapSpecification
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "a"))
            (Just (AST.minus (natural 1))))
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "a"))
            (Just (identifierReference "nat")))
  assert "assignment mismatches have a concise English diagnostic"
    (case evaluateLocatedWithCanonicalRanges invalidAssignment of
      Left valueError ->
        renderDatraError English valueError
          == spanPrefix <> "the given value is outside the type annotation\n"
              <> "  expected: nat\n"
              <> "  given: -1"
      Right _ -> False)
  assert "assignment mismatches have a concise Romanian diagnostic"
    (case evaluateLocatedWithCanonicalRanges invalidAssignment of
      Left valueError ->
        renderDatraError Romanian valueError
          == spanPrefix <> "valoarea dată este în afara adnotării de tip\n"
              <> "  așteptat: nat\n"
              <> "  dat: -1"
      Right _ -> False)
  let mismatchedIdentifier =
        (~>)
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "b"))
            (Just (natural 10)))
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "a"))
            (Just testNaturalType))
  assert "identifier mismatches show expected and given identifier strings"
    (case evaluateLocatedWithCanonicalRanges mismatchedIdentifier of
      Left valueError ->
        renderDatraError English valueError
          == spanPrefix <> "the identifier string does not match\n"
              <> "  expected: $a\n"
              <> "  given: $b"
      Right _ -> False)
  let valueOutsideIdentifierAnnotation =
        (~>)
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "x"))
            (Just (natural 12)))
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "x"))
            (Just (identifierReference "r1_10")))
  assert "identifier membership errors show canonical expected and given values"
    (case evaluateLocatedWithCanonicalRanges valueOutsideIdentifierAnnotation of
      Left valueError ->
        renderDatraError English valueError
          == spanPrefix <> "the given value is outside the type annotation\n"
              <> "  expected: r1_10\n"
              <> "  given: 12"
      Right _ -> False)
  let incompatibleIntermediateAnnotation =
        (~>)
          ((~>)
            (DependentArgument
              (literalIdentifierExpression (SimpleIdentifierString "x"))
              (Just (natural 8)))
            (DependentArgument
              (literalIdentifierExpression (SimpleIdentifierString "x"))
              (Just (identifierReference "r5_20"))))
          (DependentArgument
            (literalIdentifierExpression (SimpleIdentifierString "x"))
            (Just (identifierReference "r1_10")))
  assert "failed annotation widening identifies the intermediate federation"
    (case evaluateLocatedWithCanonicalRanges incompatibleIntermediateAnnotation of
      Left valueError ->
        renderDatraError English valueError
          == spanPrefix <> "the intermediate type annotation does not fit in the target type annotation\n"
              <> "  expected: r1_10\n"
              <> "  given: r5_20"
      Right _ -> False)
  let overlapExpression =
        (<@>)
          (AtlasMap (map natural [0 .. 9]))
          ((<.>)
            ((<..>)
              (natural 2)
              (natural 5))
            ((<..>)
              (natural 4)
              (natural 7)))
  assert "overlap diagnostics use source range notation and half-open bounds"
    (case evaluateClosedLocatedExpression (Located sourceSpan overlapExpression) of
      Left valueError ->
        renderDatraError English valueError
          == spanPrefix <> "cannot use overlapping ranges to access a map\n"
              <> "  first range: 2..5\n"
              <> "  second range: 4..7\n"
              <> "  overlap: 4..5 (upper bound excluded)"
      Right _ -> False)
  assert "Romanian overlap diagnostics use Datra range notation"
    (case evaluateClosedLocatedExpression (Located sourceSpan overlapExpression) of
      Left valueError ->
        renderDatraError Romanian valueError
          == spanPrefix <> "intervalele suprapuse nu pot fi folosite pentru a accesa o hartă\n"
              <> "  primul interval: 2..5\n"
              <> "  al doilea interval: 4..7\n"
              <> "  suprapunere: 4..5 (limita superioară este exclusă)"
      Right _ -> False)


testNamedAccess :: (?stdScope :: StandardLibraryScope) => IO ()
testNamedAccess = do
  mapM_ (\(source, expected) -> expectSourceValue source source $ \value ->
      assert (source <> " preserves the selected field") (renderInterpretedValue value == expected))
    [ ("{a : Nat := 5; b : Str}.a", "5 ~> Nat")
    , ("{b : Str; a : Nat := 5}.a", "5 ~> Nat")
    , ("{a? : Nat := 5; b : Str}.a", "5 ~> Nat")
    , ( "({b:8;2} ~> {a?:Nat:=2;b?:Nat}).b"
      , "8 ~> Nat"
      )
    , ("{a:Nat:=5;b:Str}.a of Nat", "true")
    , ("{a:Nat:=5;b:Str}.a ~> Int", "5 ~> " <> sourceIntType)
    , ("(x:3, {a:5;b:8}).b", "8")
    , ("{a:5;b:8}.(a + b)", "13")
    , ( "{a:5;b:8}.(left : a; right : b)"
      , "(left : 5; right : 8)"
      )
    ]
  mapM_ (\(source, expected) ->
      expectSourceRejection source source (== UnknownIdentifier expected))
    [ ("{a:2;b:3}.missing", "missing")
    , ("{}.a", "a")
    ]
  expectSourceRejection "overlapping named fields" "{a:2;a:3}.a" $ \case
    Types.OverlappingNames overlap -> Types.nameOverlapWitness overlap == Just "a"
    _ -> False

testDependentIdentifierRuleIdentity :: IO ()
testDependentIdentifierRuleIdentity = do
  let forwardRule = IdentifierExpressionBody
        (testStringTemplate
          [ templateLiteral "p_"
          , TemplateInterpolation (identifierReference "it")
          ])
      reversedRule = IdentifierExpressionBody
        (MapConcatenation
          (AsciiStringLiteral "p_")
          (testStringTemplate
            [ TemplateInterpolation (identifierReference "it")
            ]))
      family rule = DependentArgument rule . Just
      widerBound = vnr 0 4
      narrowerBound = vnr 0 2
      evaluate = either (fail . show) pure . evaluateWithTestRanges
  wider <- evaluate (family forwardRule widerBound)
  narrower <- evaluate (family forwardRule narrowerBound)
  other <- evaluate (family reversedRule widerBound)
  zero <- evaluate (family forwardRule (natural 0))
  widerSample <- either (fail . show) pure (Types.accessValues wider (Types.naturalValue 0))
  otherSample <- either (fail . show) pure (Types.accessValues other (Types.naturalValue 0))
  assertEqual "the wide sample is identical for both rules"
    (Types.interpretedSemanticResult widerSample)
    (Types.interpretedSemanticResult otherSample)
  assertEqual "the same closed rule proves inclusion under bound restriction"
    (Types.DecisionProved ()) (Types.decideValueSubfederation narrower wider)
  assertEqual "the inverse widening direction has a missing witness"
    Types.DecisionRefuted (Types.decideValueSubfederation wider narrower)
  assertEqual "identical samples do not make different rules equivalent"
    Types.DecisionUndecidable (Types.decideValueSubfederation wider other)
  _ <- either (fail . show) pure (Types.specifyValues narrower wider)
  case Types.specifyValues wider narrower of
    Left (Types.AtlasMapFederationOperationRefuted _) -> pure ()
    Left failure -> assertFailure (show failure)
    Right _ -> assertFailure "a larger identifier family specified as a strict subset"
  optional <- evaluate (constructDependentArgument forwardRule True (Just widerBound) Nothing)
  _ <- either (fail . show) pure (Types.specifyValues zero optional)
  zeroName <- either (fail . show) pure (Types.accessValues zero (Types.naturalValue 0))
  assertEqual "the selected name is evaluated at the witness"
    (Right (Types.interpretedSemanticResult zeroName))
    (Types.interpretedSemanticResult <$> Types.makeIdentifierExpressionFromString "p_0")

testNamedMapCollisionBeforePayload :: IO ()
testNamedMapCollisionBeforePayload = do
  let binding name body = sourceDependentDeclarationBinding DependentDeclaration
        { dependentDeclarationHead = literalIdentifierExpression (SimpleIdentifierString name)
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = body
        }
      shared = "shared"
      missing = "missing_payload"
      project entries = do
        family <- either (fail . show) pure
          (dependentDeclarationFamilyValueForBindings Types.rootEvaluationIdentity entries)
        view <- maybe (fail "expected a named declaration view") pure
          (Types.interpretedDependentDeclarationFamily family)
        either (fail . show) pure (Types.coalizeDependentDeclarationFamily view)
          >>= maybe (fail "expected a coalized declaration view") pure
  left <- project [binding shared (identifierReference missing), binding "broken" (identifierReference missing)]
  right <- project [binding shared (natural 7), binding "available" (natural 11)]
  concatenated <- either (fail . show) pure (Types.concatenateValues left right)
  let ordered = Types.makeFlatAtlasMap [left, right]
  mapM_ (\source -> do
      case testNamedAccessValue source shared of
        Left (OverlappingNames overlap) ->
          assertEqual "the colliding name is known before either body runs"
            (Just shared) (Types.nameOverlapWitness overlap)
        Left failure -> assertFailure (show failure)
        Right value -> assertFailure (renderInterpretedValue value)
      case testNamedAccessValue source "broken" of
        Left failure -> assertEqual "the selected body retains its failure" (UnknownIdentifier missing) failure
        Right value -> assertFailure (renderInterpretedValue value)
      available <- either (fail . show) pure (testNamedAccessValue source "available")
      assertEqual "an unrelated failing body stays deferred"
        (Types.interpretedSemanticResult (Types.naturalValue 11))
        (Types.interpretedSemanticResult available))
    [concatenated, ordered]
  let rowFailure = UnknownIdentifier "missing_checked_row"
      checked = Types.makeCheckedLazyMapValue (finiteOrdinal 1) (const (Left rowFailure))
  case testNamedAccessValue checked "unindexed" of
    Left failure -> assertEqual "unnamed lazy maps reject named access in O(1) without forcing rows"
      (UnknownIdentifier "unindexed") failure
    Right value -> assertFailure (renderInterpretedValue value)
