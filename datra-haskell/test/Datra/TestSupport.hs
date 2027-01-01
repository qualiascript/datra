module Datra.TestSupport
  ( SourceFailure (..)
  , StandardLibraryScope
  , loadStandardLibraryScope
  , parseSourceIn
  , expressionCaseIn
  , expressionFailureCaseIn
  , programCaseIn
  , programFailureCaseIn
  , runExpressionIn
  , runProgramIn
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
  , stdNaturalLiteral
  , templateLiteral
  , testStringTemplate
  , testNameLang
  , testStaticHeadName
  , hostDoExpression
  , hostBinding
  , hostScope
  , evaluatedDependentDeclaration
  , sourceDeclarationBinding
  , testBlockEntry
  , blockEntryHead
  , blockEntryImpl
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
  ( BranchCapture (..)
  , DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (..)
  , DependentDeclaration
  , Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation (..)
  , declareValue
  , literalIdentifierExpression
  , staticStringTemplate
  , stringTemplateExpression
  )
import Datra.TestSyntax (asciiString, ident, natural)
import Numeric.Natural (Natural)
import DatraTypes.Strings qualified as Strings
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
  ( InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , demandNamedMember
  , dependentDeclarationFamilyNamespace
  , interpretedDependentDeclarationFamily
  , namedMemberValue
  , selectNamedNamespaceMember
  )
import DatraLanguage.AST.Surface (openSyntaxGroup)
import DatraLanguage.DependentDeclaration (BlockAdmission (..), BlockEntry, admitBlockDeclaration, foldBlockEntry)
import DatraLanguage.SlotIndex (zeroSlot)
import DatraTypes.Module (PreparedModules)
import DatraTypes.Scope (DependentDeclarationBinding, Scope)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , executeExpressionInScope
  )
import Evaluation.Module (installPreparedModules)
import Evaluation.Scope
  ( blockEntryBinding
  , evaluatedDeclarationBinding
  , extendDependentDeclarations
  )
import Evaluation.Scope.Presentation (canonicalValueTextInScope)
import Interpreting.Source
  ( StandardLibraryVisibility (AllStandardLibrary)
  , emptyPreparedModules
  , parseDatraSourceLocatedInScope
  )
import Parsing (parseDatraRawLocatedWithSourceName)
import Runtime (evaluateLocatedInScope)
import StandardLibrary (standardLibraryScope)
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

type StandardLibraryScope = Either ParseFailure Scope

loadStandardLibraryScope :: IO StandardLibraryScope
loadStandardLibraryScope = standardLibraryScope AllStandardLibrary

parseSourceIn
  :: StandardLibraryScope
  -> FilePath
  -> String
  -> Either ParseFailure Expression
parseSourceIn stdScope sourceName source = do
  scope <- stdScope
  locatedValue <$> parseDatraSourceLocatedInScope scope sourceName source

runExpressionIn
  :: StandardLibraryScope
  -> String
  -> Either SourceFailure InterpretedValue
runExpressionIn stdScope source = do
  scope <- first SourceParseFailure stdScope
  expression <- first SourceParseFailure
    (parseSourceIn stdScope "test/Datra/TestSupport.hs" ("(" <> source <> "\n)"))
  first SourceEvaluationFailure (evaluateExpressionInScope scope expression)

runProgramIn
  :: StandardLibraryScope
  -> String
  -> Either SourceFailure InterpretedValue
runProgramIn stdScope source = do
  scope <- first SourceParseFailure stdScope
  expression <- first SourceParseFailure
    (parseSourceIn stdScope "test/Datra/TestSupport.hs" ("(do\n" <> source <> "\n)"))
  first SourceEvaluationFailure (executeExpressionInScope scope expression)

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

expressionCaseIn
  :: StandardLibraryScope
  -> TestName
  -> String
  -> String
  -> TestTree
expressionCaseIn stdScope name source expected =
  testCase name (assertRenderedIn stdScope expected (runExpressionIn stdScope source))

programCaseIn
  :: StandardLibraryScope
  -> TestName
  -> String
  -> String
  -> TestTree
programCaseIn stdScope name source expected =
  testCase name (assertRenderedIn stdScope expected (runProgramIn stdScope source))

expressionFailureCaseIn
  :: StandardLibraryScope
  -> TestName
  -> String
  -> SourceFailure
  -> TestTree
expressionFailureCaseIn stdScope name source expected =
  testCase name
    (assertFailureResultIn stdScope name expected (runExpressionIn stdScope source))

programFailureCaseIn
  :: StandardLibraryScope
  -> TestName
  -> String
  -> SourceFailure
  -> TestTree
programFailureCaseIn stdScope name source expected =
  testCase name
    (assertFailureResultIn stdScope name expected (runProgramIn stdScope source))

assertRenderedIn
  :: Show failure
  => StandardLibraryScope
  -> String
  -> Either failure InterpretedValue
  -> Assertion
assertRenderedIn stdScope expected result =
  case result of
    Left failure -> assertFailure ("unexpected failure: " <> show failure)
    Right value -> assertEqual "rendered Datra value"
      expected (renderInterpretedValueInScope (either (const hostScope) id stdScope) value)

assertFailureResultIn
  :: (Eq failure, Show failure)
  => StandardLibraryScope
  -> String
  -> failure
  -> Either failure InterpretedValue
  -> Assertion
assertFailureResultIn stdScope label expected result =
  case result of
    Left failure -> assertEqual label expected failure
    Right value -> assertFailure
      (label <> ": unexpectedly produced "
        <> renderInterpretedValueInScope (either (const hostScope) id stdScope) value)

first :: (left -> right) -> Either left value -> Either right value
first transform = either (Left . transform) Right

renderParseFailure :: ParseFailure -> String
renderParseFailure = renderDatraError English . withoutSourceSpan

parseDatraWithSourceName :: FilePath -> String -> Either ParseFailure Expression
parseDatraWithSourceName sourceName source = do
  Located _ parsed <- parseDatraRawLocatedWithSourceName sourceName source
  pure (maybe parsed id (openSyntaxGroup parsed))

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
ref = IdentifierReference . ident

-- | Rewritten AST shape produced by @std.datra@'s
-- @def $"%(Datra.NaturalLiteral)"@ declaration.
stdNaturalLiteral :: Natural -> Expression
stdNaturalLiteral value =
  DeclarationBranchApplication
    (DeclarationBranchReference
      (IdentifierExpression
        (testStringTemplate
          [TemplateInterpolation (ScopedExpression (ref "Datra") (ref "NaturalLiteral"))]))
      zeroSlot
      Nothing)
    [ExpressionBranchCapture (asciiString (show value))]

templateLiteral :: String -> StringTemplateInterpolation Expression
templateLiteral text =
  case Strings.nonEmptyFromText text of
    Just literal -> TemplateLiteral literal
    Nothing -> error ("Datra.TestSupport.templateLiteral: invalid Datra literal " <> show text)

testStringTemplate :: [StringTemplateInterpolation Expression] -> Expression
testStringTemplate = stringTemplateExpression

testNameLang :: String -> Strings.NonEmptyStringLang
testNameLang text =
  case Strings.nonEmptyFromText text of
    Just literal -> Strings.nonEmptyLangLiteral literal
    Nothing -> error ("Datra.TestSupport.testNameLang: invalid Datra identifier " <> show text)

testStaticHeadName :: Expression -> Maybe SimpleIdentifierString
testStaticHeadName (IdentifierExpression (StringTemplate body)) =
  case staticStringTemplate body of
    Just (Just literal) -> Just (SimpleIdentifierString literal)
    _ -> Nothing
testStaticHeadName _ = Nothing

hostDoExpression
  :: [DependentDeclaration Expression]
  -> Expression
  -> Expression
hostDoExpression declarations yielded =
  DeclarationBranchApplication
    (DeclarationBranchReference (either (error . show) id doHead) zeroSlot (Just (CallerProvider (ref "Datra"))))
    [BlockBranchCapture (AtlasMap (map DeclarationExpression declarations)), ExpressionBranchCapture yielded]

evaluatedDependentDeclaration
  :: String
  -> InterpretedValue
  -> DependentDeclarationBinding
evaluatedDependentDeclaration name value =
  evaluatedDeclarationBinding
    (literalIdentifierExpression (ident name))
    value

testBlockEntry
  :: DependentDeclaration Expression
  -> BlockEntry Expression
testBlockEntry decl = case admitBlockDeclaration decl of
  AdmittedBlockEntry entry -> entry
  InvalidBlockEntryModifiers {} -> error ("Datra.TestSupport.testBlockEntry: invalid modifiers in " <> show decl)
  RejectedBlockEntry -> error ("Datra.TestSupport.testBlockEntry: rejected block declaration " <> show decl)

blockEntryHead :: BlockEntry Expression -> Expression
blockEntryHead = foldBlockEntry (\headExpr _ _ -> headExpr)

blockEntryImpl :: BlockEntry Expression -> Expression
blockEntryImpl = foldBlockEntry (\_ _ impl -> impl)

sourceDeclarationBinding
  :: DependentDeclaration Expression
  -> DependentDeclarationBinding
sourceDeclarationBinding = blockEntryBinding . testBlockEntry

testNamedAccessValue
  :: InterpretedValue
  -> String
  -> Either InterpretingError InterpretedValue
testNamedAccessValue value name =
  case interpretedDependentDeclarationFamily value of
    Nothing -> Left (UnknownIdentifier name)
    Just family -> case Strings.nonEmptyFromText name of
      Nothing -> Left (UnknownIdentifier name)
      Just candidate -> do
        matched <- selectNamedNamespaceMember (dependentDeclarationFamilyNamespace family) candidate
        case matched of
          Nothing -> Left (UnknownIdentifier name)
          Just lazy -> namedMemberValue <$> demandNamedMember lazy

testAnyExpr :: Expression
testAnyExpr = ScopedExpression (ref "Datra") (ref "Any")

testTrueExpr :: Expression
testTrueExpr = Equality (natural 0) (natural 0)

testFalseExpr :: Expression
testFalseExpr = Equality (natural 0) (natural 1)

testBoolExpr :: Expression
testBoolExpr = EitherType testFalseExpr testTrueExpr

testNothingExpr :: Expression
testNothingExpr = DeclarationExpression
  (declareValue (OptionalType (literalIdentifierExpression (ident "Nothing"))) (AtlasMap []))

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
