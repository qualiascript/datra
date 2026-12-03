module Datra.TestSupport
  ( SourceFailure (..)
  , expressionCase
  , expressionFailureCase
  , programCase
  , programFailureCase
  , runExpression
  , runProgram
  , evaluateClosedExpression
  , evaluateClosedLocatedExpression
  , evaluateClosedWithDeclarations
  , evaluateWithModules
  , executeWithModules
  , renderSemanticValue
  , renderInterpretedValue
  ) where

import DatraLanguage.AST (Expression)
import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.Diagnostics
  ( DatraError
  , Located (..)
  , atSourceSpan
  )
import DatraLanguage.Diagnostics.Application (ParseFailure)
import DatraTypes
  ( InterpretedValue
  , InterpretingError (InjectiveValueConstructionNotImplemented)
  )
import DatraTypes.Module (PreparedModules (..))
import DatraTypes.Scope (DependentDeclarationBinding)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , executeExpressionInScope
  )
import Evaluation.Module (installPreparedModules)
import Evaluation.Scope (extendDependentDeclarations, rootScope)
import Interpreting.Source
  ( StandardLibraryVisibility (AllStandardLibrary)
  , emptyPreparedModules
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  )
import Rendering
  ( renderInterpretedValueResult )
import Test.Tasty (TestName, TestTree)
import Test.Tasty.HUnit
  ( Assertion
  , assertEqual
  , assertFailure
  , testCase
  )

data SourceFailure
  = SourceParseFailure ParseFailure
  | SourceEvaluationFailure InterpretingError
  deriving (Eq, Show)

runExpression :: String -> IO (Either SourceFailure InterpretedValue)
runExpression source = do
  parsed <- parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    AllStandardLibrary emptyPreparedModules
    "test/Datra/TestSupport.hs" ("(" <> source <> "\n)")
  pure $ do
    expression <- first SourceParseFailure (locatedValue <$> parsed)
    first SourceEvaluationFailure (evaluateClosedExpression expression)

runProgram :: String -> IO (Either SourceFailure InterpretedValue)
runProgram source = do
  parsed <- parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    AllStandardLibrary emptyPreparedModules
    "test/Datra/TestSupport.hs" ("(begin\n" <> source <> "\n)")
  pure $ do
    expression <- first SourceParseFailure (locatedValue <$> parsed)
    first SourceEvaluationFailure
      (executeWithModules emptyPreparedModules expression)

evaluateClosedExpression
  :: Expression
  -> Either InterpretingError InterpretedValue
evaluateClosedExpression expression =
  evaluateExpressionInScope rootScope expression

evaluateClosedLocatedExpression
  :: Located Expression
  -> Either (DatraError InterpretingError) InterpretedValue
evaluateClosedLocatedExpression (Located sourceSpan expressionValue) =
  Bifunctor.first (atSourceSpan sourceSpan)
    (evaluateExpressionInScope
      rootScope
      expressionValue)

evaluateClosedWithDeclarations
  :: [DependentDeclarationBinding]
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateClosedWithDeclarations declarations expression =
  evaluateExpressionInScope
    (extendDependentDeclarations declarations rootScope)
    expression

evaluateWithModules
  :: PreparedModules
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateWithModules modules expression = do
  evaluateExpressionInScope
    (installPreparedModules modules rootScope) expression

executeWithModules
  :: PreparedModules
  -> Expression
  -> Either InterpretingError InterpretedValue
executeWithModules modules expression = do
  executeExpressionInScope
    (installPreparedModules modules rootScope) expression

renderSemanticValue
  :: InterpretedValue
  -> Either InterpretingError String
renderSemanticValue = first
  (const InjectiveValueConstructionNotImplemented)
  . renderInterpretedValueResult

-- Test assertions are intentionally strict: requesting presentation for an
-- unmigrated value fails the test immediately instead of inventing text.
renderInterpretedValue :: InterpretedValue -> String
renderInterpretedValue value = case renderInterpretedValueResult value of
  Right rendered -> rendered
  Left failure -> error
    ("test requested unavailable canonical presentation: " <> show failure)

expressionCase :: TestName -> String -> String -> TestTree
expressionCase name source expected =
  testCase name (runExpression source >>= assertRendered expected)

programCase :: TestName -> String -> String -> TestTree
programCase name source expected =
  testCase name (runProgram source >>= assertRendered expected)

expressionFailureCase
  :: TestName
  -> String
  -> SourceFailure
  -> TestTree
expressionFailureCase name source expected =
  testCase name
    (runExpression source >>= assertFailureResult name expected)

programFailureCase
  :: TestName
  -> String
  -> SourceFailure
  -> TestTree
programFailureCase name source expected =
  testCase name
    (runProgram source >>= assertFailureResult name expected)

assertRendered
  :: Show failure
  => String
  -> Either failure InterpretedValue
  -> Assertion
assertRendered expected result =
  case result of
    Left failure -> assertFailure ("unexpected failure: " <> show failure)
    Right value -> assertEqual "rendered Datra value"
      expected (renderInterpretedValue value)

assertFailureResult
  :: (Eq failure, Show failure)
  => String
  -> failure
  -> Either failure InterpretedValue
  -> Assertion
assertFailureResult label expected result =
  case result of
    Left failure -> assertEqual label expected failure
    Right value -> assertFailure
      (label <> ": unexpectedly produced " <> renderInterpretedValue value)

first :: (left -> right) -> Either left value -> Either right value
first transform = either (Left . transform) Right
