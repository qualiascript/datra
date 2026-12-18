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
  , renderInterpretedValue
  , renderInterpretedValueInScope
  , renderParseFailure
  , parseDatraWithSourceName
  , parseDatraAstWithSourceName
  , assertAstRoundTripWithSourceName
  , ref
  , templateLiteral
  , testStringTemplate
  , hostDoExpression
  , hostBinding
  , hostScope
  , evaluatedDependentDeclaration
  , testNamedAccessValue
  , testAnyExpr
  , testTrueExpr
  , testFalseExpr
  , testBoolExpr
  , testNothingExpr
  , testConditional
  ) where

import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import DatraHost (datraDeclaration, datraHostScope, doHead)
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (..)
  , DependentDeclaration (..)
  , Expression (..)
  , IdentifierExpression (IdentifierExpressionBody)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation (..)
  , literalIdentifierExpression
  , stringTemplateExpression
  )
import DatraLanguage.Diagnostics
  ( DatraError
  , Located (..)
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application (ParseFailure)
import DatraLanguage.Diagnostics.Localization
  ( Locale (English)
  , renderDatraError
  )
import DatraLanguage.Pretty (renderExpression)
import DatraTypes
  ( EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue)
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , demandNamedMember
  , dependentDeclarationFamilyNamespace
  , interpretedDependentDeclarationFamily
  , namedMemberValue
  , selectNamedNamespaceMember
  )
import DatraTypes.Module (PreparedModules (..))
import DatraTypes.Scope (DependentDeclarationBinding, Scope)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , executeExpressionInScope
  )
import Evaluation.Module (installPreparedModules)
import Evaluation.Scope
  ( evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Interpreting.Source
  ( StandardLibraryVisibility (AllStandardLibrary)
  , emptyPreparedModules
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  )
import Parsing (parseDatraRawLocatedWithSourceName)
import Runtime (evaluateLocatedInScope)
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
    "test/Datra/TestSupport.hs" ("(do\n" <> source <> "\n)")
  pure $ do
    expression <- first SourceParseFailure (locatedValue <$> parsed)
    first SourceEvaluationFailure
      (executeWithModules emptyPreparedModules expression)

hostBinding :: DependentDeclarationBinding
hostBinding = either (error . show) id datraDeclaration

hostScope :: Scope
hostScope = either (error . show) id datraHostScope

evaluateClosedExpression
  :: Expression
  -> Either InterpretingError InterpretedValue
evaluateClosedExpression expression =
  evaluateExpressionInScope hostScope expression

evaluateClosedLocatedExpression
  :: Located Expression
  -> Either (DatraError InterpretingError) InterpretedValue
evaluateClosedLocatedExpression = evaluateLocatedInScope hostScope

evaluateClosedWithDeclarations
  :: [DependentDeclarationBinding]
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateClosedWithDeclarations declarations expression =
  evaluateExpressionInScope
    (extendDependentDeclarations declarations hostScope)
    expression

evaluateWithModules
  :: PreparedModules
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateWithModules modules expression = do
  evaluateExpressionInScope
    (installPreparedModules modules hostScope) expression

executeWithModules
  :: PreparedModules
  -> Expression
  -> Either InterpretingError InterpretedValue
executeWithModules modules expression = do
  executeExpressionInScope
    (installPreparedModules modules hostScope) expression

-- Test assertions are intentionally strict: requesting presentation for an
-- unmigrated value fails the test immediately instead of inventing text.
renderInterpretedValueInScope :: Scope -> InterpretedValue -> String
renderInterpretedValueInScope scope value = case canonicalValueTextInScope scope value of
  Right rendered -> rendered
  Left failure -> error
    ("test requested unavailable canonical presentation: " <> show failure)

renderInterpretedValue :: InterpretedValue -> String
renderInterpretedValue = renderInterpretedValueInScope hostScope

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

renderParseFailure :: ParseFailure -> String
renderParseFailure = renderDatraError English . withoutSourceSpan

parseDatraWithSourceName :: FilePath -> String -> Either ParseFailure Expression
parseDatraWithSourceName sourceName source = do
  Located _ parsed <- parseDatraRawLocatedWithSourceName sourceName source
  pure (case parsed of
    SyntaxBoundary value -> value
    value -> value)

parseDatraAstWithSourceName :: FilePath -> String -> Either ParseFailure Expression
parseDatraAstWithSourceName sourceName source =
  locatedValue <$> parseDatraAstLocatedWithSourceName sourceName source

assertAstRoundTripWithSourceName :: FilePath -> String -> String -> IO ()
assertAstRoundTripWithSourceName sourceName label renderedAst =
  case renderExpression <$> parseDatraAstWithSourceName sourceName renderedAst of
    Left message ->
      fail
        (label <> ": emitted AST could not be parsed: "
          <> renderParseFailure message)
    Right roundTripped
      | roundTripped == renderedAst -> pure ()
      | otherwise ->
          fail
            ( label
                <> ": AST round trip changed "
                <> show renderedAst
                <> " to "
                <> show roundTripped
            )

ref :: String -> Expression
ref = IdentifierReference . SimpleIdentifierString

templateLiteral :: String -> StringTemplateInterpolation Expression
templateLiteral = TemplateLiteral

testStringTemplate :: [StringTemplateInterpolation Expression] -> Expression
testStringTemplate = stringTemplateExpression

hostDoExpression
  :: [DependentDeclaration Expression Expression]
  -> Expression
  -> Expression
hostDoExpression declarations yielded =
  DeclarationBranchApplication
    (DeclarationBranchReference doHead 0 (Just (CallerProvider (ref "Datra"))))
    [MapSequence (map DeclarationExpression declarations), yielded]

evaluatedDependentDeclaration
  :: String
  -> InterpretedValue
  -> DependentDeclarationBinding
evaluatedDependentDeclaration name value =
  evaluatedDependentDeclarationBinding
    (DependentDeclaration
      (literalIdentifierExpression (SimpleIdentifierString name))
      []
      (InterpretedDependentDeclarationValue value))

testNamedAccessValue
  :: InterpretedValue
  -> String
  -> Either InterpretingError InterpretedValue
testNamedAccessValue value name =
  case interpretedDependentDeclarationFamily value of
    Nothing -> Left (UnknownIdentifier name)
    Just family -> do
      matched <- selectNamedNamespaceMember (dependentDeclarationFamilyNamespace family) name
      case matched of
        Nothing -> Left (UnknownIdentifier name)
        Just lazy -> namedMemberValue <$> demandNamedMember lazy

testAnyExpr :: Expression
testAnyExpr = ScopedExpression (ref "Datra") (ref "Any")

testTrueExpr :: Expression
testTrueExpr = DependentArgument
  (literalIdentifierExpression (SimpleIdentifierString "True"))
  (Just (EllipsisNatural 1))

testFalseExpr :: Expression
testFalseExpr = DependentArgument
  (literalIdentifierExpression (SimpleIdentifierString "False"))
  (Just (EllipsisNatural 0))

testBoolExpr :: Expression
testBoolExpr = EitherType testFalseExpr testTrueExpr

testNothingExpr :: Expression
testNothingExpr = DependentArgument
  (IdentifierExpressionBody (OptionalType (AsciiStringLiteral "Nothing")))
  (Just (AtlasMap []))

testConditional :: Expression -> Expression -> Expression -> Expression
testConditional condition thenBranch elseBranch =
  FunctionApplication
    (EitherType
      (FunctionApplication
        (FunctionTypeExpression testTrueExpr testAnyExpr)
        (hostDoExpression [] thenBranch))
      (FunctionApplication
        (FunctionTypeExpression testFalseExpr testAnyExpr)
        (hostDoExpression [] elseBranch)))
    condition
