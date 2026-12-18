module Datra.Interpreter.DatraTypeLawTests
  ( datraTypeLawTests
  ) where

import Datra.TestSupport
import DatraTypes
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (..)
  , interpretedCanonicalResult
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit
  ( Assertion
  , assertEqual
  , assertFailure
  , testCase
  )

data DatraTypeExample = DatraTypeExample
  { exampleName :: String
  , exampleSource :: String
  }

datraTypeLawTests :: StandardLibraryScope -> TestTree
datraTypeLawTests stdScope =
  testGroup "Datra type laws"
    [ testGroup "standard-library declarations"
        (map (datraTypeExampleTests stdScope) standardLibraryTypeExamples)
    , testGroup "composite capability propagation"
        (map (datraTypeExampleTests stdScope) compositeTypeExamples)
    , extensionalEqualityTests stdScope
    , skipCoercionTests stdScope
    , neverLawsTests stdScope
    ]

-- Adding a standard-library type requires placing it in this table.  The
-- shared checks make specification and subfederation mandatory and force an
-- explicit decision about whether its string representation is canonical.
standardLibraryTypeExamples :: [DatraTypeExample]
standardLibraryTypeExamples =
  [ canonical "Any" "Any"
  , canonical "Never" "Never"
  , canonical "Nat" "Nat"
  , canonical "Int" "Int"
  , canonical "Str" "Str"
  , canonical "IdenStr" "IdenStr"
  , canonical "Bool" "Bool"
  , canonical "private Expr primitive" "Datra.Expr"
  , canonical "private dependent-argument primitive"
      "Datra.Argument"
  , canonical "private declaration primitive"
      "Datra.DeclarationExpression"
  , canonical "private Block primitive" "Datra.Block"
  , canonical "Ordinal" "Ordinal"
  , canonical "Char" "Char"
  , canonical "Infinity" "Infinity"
  , canonical "Range" "Range"
  , canonical "ValuedRange" "ValuedRange"
  ]

compositeTypeExamples :: [DatraTypeExample]
compositeTypeExamples =
  [ canonical "ordered canonical map" "(Nat; Int)"
  , canonical "positional skip sentinel" "*"
  , canonical "overlapping coalition sequence"
      "(from 2 to 5; from 4 to 8)"
  , canonical "canonical federation" "Nat | Str"
  , canonical "simple identifier" "value : Nat"
  , canonical "total do/yield block" "do yield 11"
  , canonical "function" "Nat -> Nat"
  , canonical "map containing a syntax category"
      "(Nat; Datra.Expr)"
  , canonical "federation containing a function" "Nat | (Nat -> Nat)"
  ]

canonical :: String -> String -> DatraTypeExample
canonical = DatraTypeExample

datraTypeExampleTests :: StandardLibraryScope -> DatraTypeExample -> TestTree
datraTypeExampleTests stdScope example =
  testGroup (exampleName example)
    [ programCaseIn stdScope "reflexive subfederation and self-specification"
        (unlines
          [ "yield ((" <> source <> ") of (" <> source <> ");"
          , "  ((" <> source <> ") ~> (" <> source
              <> ")) of (" <> source <> "))"
          ])
        "(true; true)"
    , testCase "string capability" $ do
        value <- requireExpression stdScope source
        assertStringCapability stdScope value
    ]
  where
    source = exampleSource example

assertStringCapability
  :: StandardLibraryScope
  -> InterpretedValue
  -> Assertion
assertStringCapability stdScope value =
  case canonicalValueTextInScope hostScope value of
    Left rejection ->
      assertFailure ("canonical presentation failed: " <> show rejection)
    Right _ -> assertCanonicalRoundTrip stdScope value

assertCanonicalRoundTrip :: StandardLibraryScope -> InterpretedValue -> Assertion
assertCanonicalRoundTrip stdScope original = do
  let rendered = renderInterpretedValue original
  roundTripped <- requireExpression stdScope rendered
  assertEqual
    ("canonical rendering changed meaning: " <> rendered)
    (interpretedCanonicalResult original)
    (interpretedCanonicalResult roundTripped)

extensionalEqualityTests :: StandardLibraryScope -> TestTree
extensionalEqualityTests stdScope =
  testGroup "ordinary equality is mutual subfederation"
    [ testCase name (assertEqualityLaw stdScope left right expectedLeft expectedRight)
    | (name, left, right, expectedLeft, expectedRight) <-
        [ ("reordered federation", "0 | 1", "1 | 0", True, True)
        , ("proper numerical subtype", "from 0 to 3", "from 0 to 5", True, False)
        , ("disjoint primitive types", "Nat", "Str", False, False)
        , ("function signature", "Nat -> Nat", "Nat -> Nat", True, True)
        , ("block and yielded value", "do yield 5", "5", True, True)
        ]
    ]


skipCoercionTests :: StandardLibraryScope -> TestTree
skipCoercionTests stdScope =
  testGroup "skip numerical coercion"
    [ expressionCaseIn stdScope "skip has numerical value one"
        "* + 0 = 1"
        "true"
    , expressionCaseIn stdScope "coercion does not erase skip typing identity"
        "not (* of Nat) and not (1 of *)"
        "true"
    ]

neverLawsTests :: StandardLibraryScope -> TestTree
neverLawsTests stdScope =
  testGroup "Never laws"
    [ expressionCaseIn stdScope "Never is a subfederation of every type"
        "Never of (Nat; Str; (Nat -> Str))"
        "true"
    , expressionCaseIn stdScope "ordinary types are not subfederations of Never"
        "not (Nat of Never)"
        "true"
    , expressionCaseIn stdScope "Never is the identity of federation union"
        "(Nat | Never) = Nat"
        "true"
    , expressionFailureCaseIn stdScope "ordinary values cannot specify to Never"
        "1 ~> Never"
        (SourceEvaluationFailure
          (FunctionEvaluationFailed NoApplicableFunctionAlternative))
    ]

assertEqualityLaw
  :: StandardLibraryScope
  -> String
  -> String
  -> Bool
  -> Bool
  -> Assertion
assertEqualityLaw stdScope left right expectedLeft expectedRight = do
  leftInRight <- requireBoolean stdScope (parenthesize left <> " of " <> parenthesize right)
  rightInLeft <- requireBoolean stdScope (parenthesize right <> " of " <> parenthesize left)
  equal <- requireBoolean stdScope (parenthesize left <> " = " <> parenthesize right)
  assertEqual "left-to-right inclusion" expectedLeft leftInRight
  assertEqual "right-to-left inclusion" expectedRight rightInLeft
  assertEqual "equality agrees with mutual inclusion"
    (leftInRight && rightInLeft) equal

requireExpression :: StandardLibraryScope -> String -> IO InterpretedValue
requireExpression stdScope source = do
  case runExpressionIn stdScope source of
    Left failure -> assertFailure
      ("expression failed: " <> source <> ": " <> show failure)
    Right value -> pure value

requireBoolean :: StandardLibraryScope -> String -> IO Bool
requireBoolean stdScope source = do
  value <- requireExpression stdScope source
  case renderInterpretedValue value of
    "true" -> pure True
    "false" -> pure False
    rendered -> assertFailure
      ("expected Boolean result from " <> source <> ", got " <> rendered)

parenthesize :: String -> String
parenthesize source = "(" <> source <> ")"
