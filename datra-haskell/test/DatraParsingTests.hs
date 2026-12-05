{-# LANGUAGE PostfixOperators #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}

module DatraParsingTests (main) where

import Data.Char (chr, toUpper)
import Data.Either (isLeft)
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.List (find, isInfixOf, isPrefixOf)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression (..)
  , DependentDeclaration (..)
  , IdentifierExpression (..)
  , GenericArgument (..)
  , GenericPolarity (..)
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation (..)
  , pattern FunctionType
  , dependentDeclarationIsCanonicalValue
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsLet
  , expressionChildren
  , literalIdentifierExpression
  , literalIdentifierName
  , normalizeExpression
  , rewriteChildren
  , toOperatorExpression
  )
import DatraLanguage.Pretty (renderExpression)
import DatraLanguage.DependentDeclaration
  ( DeclarationModifier (..)
  , applyDeclarationModifier
  , dependentDeclaration
  , dependentDeclarationBranches
  , dependentDeclarationBranchHead
  , dependentDeclarationBranchOrdinal
  , dependentDeclarationBranchTemplate
  )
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
import DatraLanguage.AST.Reserved qualified as Reserved
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt, ContextualThis), contextualAccessAt )
import DatraLanguage.ConcreteSyntax (sourceSpace)
import DatraLanguage.Diagnostics
  ( DatraError (datraErrorReason)
  , Located (Located, locatedValue)
  , SourcePosition (SourcePosition)
  , SourceSpan (SourceSpan)
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReport (..)
  , LiteralTemplateParseFailure (..)
  , ParseFailure (..)
  , SyntaxRewriteFailure (..)
  )
import DatraLanguage.Diagnostics.Localization
  ( Locale (English)
  , renderDatraError
  )
import DatraLanguage.Identifier qualified as Identifier
import DatraHost (datraDeclaration)
import Interpreting.Source
  ( StandardLibraryVisibility
      (AllStandardLibrary, NoStandardLibrary)
  , emptyPreparedModules
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  )
import Parsing
  ( parseDatraRawLocatedWithSourceName
  , parseSourceExpression
  )
import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import DatraTypes.FunctionType
  ( GenericBinder (..)
  , genericBinders
  , genericLiteralNames
  , FunctionTypeIdentifier (..)
  , PreparedFunctionDomain (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , functionTypeIdentifiers
  , prepareFunctionDomain
  )
import DatraTypes
  ( EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlock (..)
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , SyntaxCategory (BlockAST, DeclarationAST)
  , asciiStringValue
  , anyTypeValue
  , canonicalValueText
  , interpretedExpressionBlock
  , moduleEvaluationIdentity
  , namedAccessValue
  , naturalTypeValue
  , naturalValue
  , optionalValue
  , simpleIdentifierTypeValue
  , syntaxCategoryTypeValue
  )
import DatraTypes.Scope
  ( Scope (scopeDependentDeclarationLayers)
  , declarationGroupMembers
  , dependentDeclarationLayerMembers
  , ScopedDependentDeclaration
  , DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (..)
  , scopedDeclarationBinding
  , scopedDeclarationOccurrence
  )
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings
  , evaluateExpressionInScope
  , executeExpressionBlock
  , executeExpressionInScope
  , syntaxExpressionType
  , syntaxEvaluator
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import DatraTypes.Evaluation (BlockExecutionResult (..))
import DatraTypes.Module (ModuleImportMode (..), PreparedModules (..))
import DatraTypes.Module.Source (ModuleSource (..))
import Evaluation.Declaration (DeclarationCapture (..))
import Evaluation.Module (installPreparedModules, prepareModule)
import Evaluation.Scope
  ( dependentDeclarationSingletonName
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , reserveDeclarationOccurrences
  , rootScope
  , scopeDependentDeclarationBranches
  , scopedDependentDeclarationBranchDeclaration
  , sourceDependentDeclarationBinding
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , dependentDeclarationsForValue
  , predeclareDependentDeclarationLets
  , publishDeclaration
  )
import SyntaxRewriting (SyntaxEvaluator (..), rewriteStandaloneSyntax)
import SyntaxRewriting.Types
  ( candidateContinuationScope
  , completeCandidateContinuation
  , initialCandidateContinuation
  , rebaseCandidateContinuation
  )
import StringInterpolation
  ( DependentSlot (..)
  , DeclarativeCapture (..)
  , DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , captureDescriptor
  , declarationBranchApplication
  , declarationBranchMatcherPlan
  )
import StringInterpolation.Matching
  ( CaptureExtent (..)
  , DeclarativeMatch (..)
  , MatchedCapture (..)
  , enumerateDeclarativeMatcherSelections
  )
import Numeric (showHex)
import System.IO.Unsafe (unsafePerformIO)
import Hedgehog qualified as H
import Hedgehog.Gen qualified as Gen
import Hedgehog.Range qualified as Range
import Test.Tasty (TestTree, defaultMain, testGroup)
import Test.Tasty.Hedgehog (testProperty)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)

-- | Observe publication of an exact fixture declaration without evaluating it.
publishedLiteralDeclaration :: String -> Scope -> Maybe ScopedDependentDeclaration
publishedLiteralDeclaration name =
  find ((== Just name) . dependentDeclarationSingletonName)
    . concatMap dependentDeclarationLayerMembers . scopeDependentDeclarationLayers

main :: IO ()
main = defaultMain testTree

renderParseFailure :: ParseFailure -> String
renderParseFailure = renderDatraError English . withoutSourceSpan

testSourceName :: FilePath
testSourceName = "test/DatraParsingTests.hs"

parseDatra :: String -> Either ParseFailure Expression
parseDatra source = do
  Located _ parsed <-
    parseDatraRawLocatedWithSourceName testSourceName source
  pure (case parsed of
    SyntaxBoundary value -> value
    value -> value)

parseDatraAst :: String -> Either ParseFailure Expression
parseDatraAst source = locatedValue <$>
  parseDatraAstLocatedWithSourceName testSourceName source

testTree :: TestTree
testTree =
  testGroup "Datra parser"
    [ testCase "brace separator semantics" testBraceSeparatorSemantics
    , testCase "generic AST representation" testGenericAstRepresentation
    , testCase "dependent declaration modifier projection"
        testDependentDeclarationModifierProjection
    , testCase "generic source parsing" testGenericSourceParsing
    , testCase "dependent declaration precedence"
        testDependentDeclarationPrecedence
    , testCase "dependent declaration branch operations"
        testDependentDeclarationBranchOperations
    , testCase "declaration-owned rewriting"
        testDeclarationOwnedRewriting
    , testCase "normalization visits selectors without rewriting them as children"
        testStructuralNormalization
    , testGroup "rewrite stack scope transitions"
        [ testCase "ordinary declarations wake earlier uses"
            testRewritePublicationOrder
        , testCase "map sequences publish declarations left to right"
            testRewriteMapSequencePublication
        , testCase "sequence composition preserves grouped operands"
            testRewriteGroupedOperands
        , testCase "finalized map publications stop at a nested function"
            testRewritePublicationAcrossContainers
        , testCase "let declarations are visible block-wide"
            testRewriteBlockWideLet
        , testCase "block-wide let predeclaration has a productive layer"
            testRewriteBlockWideLetProductivity
        , testCase "publication retains distinct same-name declarations for admission"
            testRewritePublicationOverlap
        , testCase "a collapsed singleton sequence publishes its child once"
            testRewriteSingletonSequencePublication
        , testCase "replaying a finalized let preserves its reserved occurrence"
            testRewriteRebasedLetPublication
        , testCase "rewrite admission uses evaluated declaration name images"
            testRewriteAdmissionNameImages
        , testCase "admission retains the cause of a preceding declaration-producing attempt"
            testRewriteAdmissionBlockedPublication
        , testCase "function bodies publish declarations before their result"
            testRewriteFunctionBodyScope
        , testCase "function bodies publish only complete declarations"
            testRewriteCompleteFunctionDeclaration
        , testCase "maybe bodies use an isolated declaration frame"
            testRewriteMaybeBodyIsolation
        , testCase "scoped sources open only after finalization"
            testRewriteFinalizedScopedSource
        , testCase "a scoped source with residual syntax observes the full expression"
            testRewriteScopedSourceWithResidual
        , testCase "held scoped sources wait for finalization"
            testRewriteHeldScopedSource
        , testCase "a held qualified provider resumes with the published caller scope"
            testHeldQualifiedProvider
        , testCase "deferred captures do not advance"
            testDeferredCaptureDoesNotAdvance
        , testCase "capture wake-up preserves the completed prefix"
            testCaptureWakePreservesCompletedPrefix
        , testCase "outer publication does not enter a nested frame"
            testRewriteNestedPublicationIsolation
        , testCase "non-openable scoped sources stay closed"
            testRewriteInvalidScopedSource
        , testCase "actual capture children own local effects"
            testActualCaptureChildEffects
        , testCase "template capture names stay template-local"
            testTemplateCaptureNameIsNotLexical
        , testCase "evaluated named arguments reach later captures"
            testNamedArgumentCaptureContinuation
        , testCase "evaluated named arguments reach downstream children"
            testNamedArgumentOrdinaryContinuation
        , testCase "a refuted operand match leaves the source operands separate"
            testRefutedOperandMatch
        , testCase "an accepted operand match leaves its residual argument"
            testAcceptedOperandMatch
        , testCase "an operand match wakes with the function's named bindings"
            testHeldOperandMatch
        , testCase "an accepted prefix resumes application before the next line"
            testAcceptedApplicationBeforeLineBreak
        , testCase "branch observations retain the selected lexical provider"
            testSelectedBranchObservation
        , testCase "rewriting checks capture schemas in the declaration's scope"
            testRewriteLexicalCaptureSchema
        , testCase "a selected return is observed once on publication"
            testSelectedReturnObservationReuse
        , testCase "terminal rewrite rejection preserves its cause and type evidence"
            testTerminalRewriteRejectionEvidence
        , testCase "a capture target is observed once on publication"
            testCaptureTargetObservationReuse
        , testCase "a deferred capture value reaches the selected branch"
            testCaptureValueObservationReuse
        , testCase "a final child has no unobserved named-argument effect"
            testFinalChildDoesNotDemandNamedArguments
        , testCase "rejected candidates discard local continuations"
            testRejectedCandidateContinuationRollback
        , testCase "absent optional captures add no continuation effect"
            testAbsentOptionalCaptureContinuation
        , testCase "logical line breaks match template whitespace"
            testMultilineCandidateWhitespace
        , testCase "host syntax captures remain structural"
            testHostSyntaxCapturesRemainStructural
        , testCase "host block capture keeps all declarations in one slot"
            testHostBlockCaptureSlots
        , testCase "nested host blocks retain the opened declaration provider"
            testNestedHostBlockProvider
        , testCase "provider qualification keeps captures in the caller's scope"
            testProviderQualifiedBlock
        , testCase "provider qualification leaves contextual depths unchanged"
            testProviderQualifiedContextualDepth
        , testCase "an explicit provider selects the callee through a same-head open"
            testQualifiedBranchWithSameHeadOpen
        , testCase "module preparation keeps the opened provider of the Std block"
            testHostModuleBlockProvider
        , testCase "source declarations forward structural block and yield captures"
            testDelegatedBlockCapture
        , testCase "forwarded capture uses the declaration that proves the name"
            testForwardedCaptureLexicalSelection
        , testCase "a parenthesized optional schema keeps an unnamed capture slot"
            testUnnamedOptionalBlockCapture
        ]
    , testGroup "template parsing"
        [ testCase "quoted string templates" testStringTemplateParsing
        , testCase "literal templates" testLiteralTemplateParsing
        , testCase "literal-template diagnostics"
            testLiteralTemplateDiagnostics
        ]
    , testCase "identifier operator AST syntax"
        assertIdentifierOperatorAstSyntax
    , testCase "dependent arguments and argumentative maps"
        testRenamedArgumentConcepts
    , testCase "dependent comment syntax" testDependentCommentSyntax
    , testCase "syntax separator elision" testSyntaxSeparatorElision
    , testCase "unresolved postfix syntax" testUnresolvedPostfixSyntax
    , testCase "template captures keep grouped ASTs and split at their own delimiters"
        testStructuralTemplateCaptures
    , testCase "syntax regressions" regressionTests
    , testGroup "properties"
        [ testProperty "rendered ASTs parse canonically" propAstRoundTrip
        , testProperty "natural maps parse in order" propNaturalMapParsing
        ]
    ]

testDependentDeclarationBranchOperations :: IO ()
testDependentDeclarationBranchOperations = do
  let expressionCapture = ref "_Expr"
      namedCapture = DependentArgument
        (literalIdentifierExpression (SimpleIdentifierString "item"))
        (Just expressionCapture)
      leftTemplate =
        [ templateLiteral "left "
        , StringTemplateInterpolation expressionCapture
        ]
      rightTemplate =
        [ templateLiteral "right "
        , StringTemplateInterpolation expressionCapture
        ]
      declaration = DependentDeclaration
        { dependentDeclarationHead = IdentifierExpressionBody
            (EitherType
              (testStringTemplate leftTemplate)
              (testStringTemplate rightTemplate))
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = ref "implementation"
        }
      branches = dependentDeclarationBranches declaration
  assertEqual "one descriptor owns matcher and evaluator capture structure"
    (DependentSlot
      (Just (SimpleIdentifierString "item"))
      expressionCapture)
    (captureDescriptor (SyntaxBoundary namedCapture))
  assertEqual "branch alternatives retain source order"
    [0, 1]
    (map dependentDeclarationBranchOrdinal branches)
  assertEqual "every branch retains its complete declaration head"
    (replicate 2 (dependentDeclarationHead declaration))
    (map dependentDeclarationBranchHead branches)
  assertEqual "branch templates are derived from the head"
    [leftTemplate, rightTemplate]
    (map (NonEmpty.toList . dependentDeclarationBranchTemplate) branches)
  case branches of
    leftBranch : _ -> do
      assertEqual "branch matcher is derived without implementation semantics"
        (LiteralExpressionMatcher
          (LiteralExpressionPattern
            [ LiteralExpressionPatternLiteral "left "
            , LiteralExpressionPatternCapture
                (TargetCapture (DependentSlot Nothing expressionCapture))
            ]))
        (declarationBranchMatcherPlan leftBranch)
      let reference = DeclarationBranchReference (dependentDeclarationHead declaration) 0 Nothing
          application = declarationBranchApplication Nothing leftBranch [ref "captured"]
      assertEqual "dependent syntax applies its selected branch"
        (DeclarationBranchApplication reference [ref "captured"]) application
      assertAstRoundTrip "selected declaration branch" (renderExpression application)
    [] -> assertFailure "dependent declaration produced no branches"

  let simpleDeclaration = DependentDeclaration
        { dependentDeclarationHead = IdentifierExpressionBody
            (AsciiStringLiteral "apply")
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = ref "implementation"
        }
  case dependentDeclarationBranches simpleDeclaration of
    [simpleBranch] -> do
      assertEqual "simple names derive identifier application matching"
        (IdentifierApplicationMatcher
          (IdentifierApplicationPattern
            (ref "apply")
            AnyExpressionCapture))
        (declarationBranchMatcherPlan simpleBranch)
      assertEqual "simple names apply their ordinary identifier"
        (FunctionApplication (ref "apply") (ref "argument"))
        (declarationBranchApplication Nothing simpleBranch [ref "argument"])
    actual -> assertFailure
      ("simple declaration produced unexpected branches: " <> show actual)

testDeclarationOwnedRewriting :: IO ()
testDeclarationOwnedRewriting = do
  let expressionCapture = ref "_Expr"
      template =
        [ templateLiteral "left "
        , StringTemplateInterpolation expressionCapture
        ]
      declaration = DependentDeclaration
        { dependentDeclarationHead = IdentifierExpressionBody
            (testStringTemplate template)
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = ref "implementation"
        }
      source = UnresolvedApplication [ref "left", ref "captured"]
      evaluate _ _ = Right anyTypeValue
      expected = DeclarationBranchApplication
        (DeclarationBranchReference (dependentDeclarationHead declaration) 0 Nothing)
        [ref "captured"]
  case publishDependentDeclaration
      (DeclarationExpression declaration)
      rootScope of
    Nothing -> assertFailure "declaration was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("declaration-owned rewrite failed: " <> show failure)
      Right actual -> assertEqual
        "rewriting applies the selected declaration branch"
        expected actual

testStructuralNormalization :: IO ()
testStructuralNormalization = do
  let first = AsciiStringLiteral "first"
      second = AsciiStringLiteral "second"
      third = AsciiStringLiteral "third"
      reference = DeclarationBranchReference
        (IdentifierExpressionBody (SyntaxBoundary (EitherType (EitherType first second) third))) 1 Nothing
      normalizedReference = DeclarationBranchReference
        (IdentifierExpressionBody (EitherType first (EitherType second third))) 1 Nothing
      capture = Coalization (SyntaxBoundary (MapSequence [ref "value"]))
      selected = DeclarationBranchApplication reference [AtlasMap [], capture]
      normalized = DeclarationBranchApplication normalizedReference
        [AtlasMap [], Coalization (ref "value")]
      declaration = (valueRule "local")
        { dependentDeclarationImplementation = ReverseMapSpecification NaturalType selected }
      normalizedDeclaration = declaration
        { dependentDeclarationImplementation = MapSpecification normalized NaturalType }
      body = FunctionBody [declaration] selected
  assertEqual "the selector is metadata for executable expression traversal"
    [AtlasMap [], capture] (expressionChildren selected)
  assertEqual "a function-body declaration is one rewrite child"
    [DeclarationExpression declaration, selected] (rewriteChildren body)
  assertEqual "canonical normalization retains the selector ordinal and capture slots"
    (FunctionBody [normalizedDeclaration] normalized) (normalizeExpression body)

testRewritePublicationOrder :: IO ()
testRewritePublicationOrder = do
  let rule = syntaxRule [] "apply"
  assertRewritten
    "ordinary declarations affect only later source children"
    (AtlasMap
      [ rawSyntaxCall "apply" (natural 1)
      , DeclarationExpression rule
      , rawSyntaxCall "apply" (natural 1)
      ])
    (AtlasMap
      [ ordinaryCall "apply" (natural 1)
      , DeclarationExpression rule
      , declaredSyntaxCall rule (natural 1)
      ])

testRewriteMapSequencePublication :: IO ()
testRewriteMapSequencePublication = do
  let rule = syntaxRule [] "apply"
  assertRewritten
    "map sequences use the same ordered declaration continuation as maps"
    (MapSequence
      [ DeclarationExpression rule
      , rawSyntaxCall "apply" (natural 1)
      ])
    (MapSequence
      [ DeclarationExpression rule
      , declaredSyntaxCall rule (natural 1)
      ])

testRewriteGroupedOperands :: IO ()
testRewriteGroupedOperands = mapM_ check
  [ ("a; (b; c)", AtlasMap [ref "a", nested])
  , ("a; b; c", AtlasMap [ref "a", ref "b", ref "c"])
  , ("a; (); (b)", AtlasMap [ref "a", ref "b"])
  , ("a; >< (b; c)", AtlasMap [ref "a", Coalization nested])
  ]
  where
    nested = AtlasMap [ref "b", ref "c"]
    check (source, expected) = do
      located <- either (fail . show) pure
        (parseDatraRawLocatedWithSourceName "grouped operands" source)
      assertRewritten source (locatedValue located) expected
      assertAstRoundTrip source (renderExpression expected)

testRewritePublicationAcrossContainers :: IO ()
testRewritePublicationAcrossContainers = do
  let shared = syntaxRule [] "shared"
      local = syntaxRule [] "local"
      value = natural 1
  assertRewritten
    "the parent consumes map publications while a function retains its own"
    (AtlasMap
      [ MapSequence [DeclarationExpression shared, natural 9]
      , FunctionBody [local] (rawSyntaxCall "local" value)
      , rawSyntaxCall "shared" value
      , rawSyntaxCall "local" value
      ])
    (AtlasMap
      [ DeclarationExpression shared
      , natural 9
      , FunctionBody [local] (declaredSyntaxCall local (natural 1))
      , declaredSyntaxCall shared (natural 1)
      , ordinaryCall "local" value
      ])

testRewriteBlockWideLet :: IO ()
testRewriteBlockWideLet = do
  let rule = syntaxRule [DeclarationLet] "apply"
  assertRewritten
    "let declarations remain visible throughout their containing block"
    (AtlasMap
      [ rawSyntaxCall "apply" (natural 1)
      , DeclarationExpression rule
      ])
    (AtlasMap
      [ declaredSyntaxCall rule (natural 1)
      , DeclarationExpression rule
      ])

testRewriteBlockWideLetProductivity :: IO ()
testRewriteBlockWideLetProductivity = do
  let declarations =
        [ (valueRule ("rule" <> show index))
            { dependentDeclarationModifierApplications = [DeclarationLet] }
        | index <- [0 :: Int .. 499]
        ]
      (allocated, occurrenceAt) = reserveDeclarationOccurrences (length declarations) rootScope
      scope = predeclareDependentDeclarationLets
        (zipWith (DeclarationPublication . occurrenceAt) [0 ..] declarations) allocated
  assertBool "the final predeclared let is reachable without a scope thunk"
    (case publishedLiteralDeclaration "rule499" scope of
      Just _ -> True
      Nothing -> False)

testRewritePublicationOverlap :: IO ()
testRewritePublicationOverlap = do
  let first = (valueRule "item")
        { dependentDeclarationModifierApplications = [DeclarationLet]
        , dependentDeclarationImplementation = ref "missingFirstBody"
        }
      second = first { dependentDeclarationImplementation = ref "missingSecondBody" }
      entries = map DeclarationExpression [first, second]
  assertRewriteOverlap (Just "item") (AtlasMap entries)
  assertRewriteOverlap (Just "item") (FunctionBody [first, second] (natural 0))
  assertRewriteOverlap (Just "item") (AtlasMap (map (AtlasMap . pure) entries))

testRewriteSingletonSequencePublication :: IO ()
testRewriteSingletonSequencePublication = do
  let declaration = DeclarationExpression (valueRule "item")
  assertRewritten "flattened declaration publishes its existing occurrence"
    (AtlasMap [MapSequence [AtlasMap [declaration]], natural 1])
    (AtlasMap [declaration, natural 1])

testRewriteRebasedLetPublication :: IO ()
testRewriteRebasedLetPublication = do
  let provisional = (valueRule "item")
        { dependentDeclarationModifierApplications = [DeclarationLet] }
      finalized = provisional { dependentDeclarationImplementation = natural 2 }
      (allocated, occurrenceAt) = reserveDeclarationOccurrences 1 rootScope
      occurrence = occurrenceAt 0
      reserved = predeclareDependentDeclarationLets
        [DeclarationPublication occurrence provisional] allocated
      withNamedBinding = extendDependentDeclarations
        [evaluatedDependentDeclaration "unrelated" (naturalValue 1)] reserved
      continuation = completeCandidateContinuation
        [DeclarationPublication occurrence finalized] []
        (initialCandidateContinuation reserved)
      rebased = candidateContinuationScope
        (rebaseCandidateContinuation withNamedBinding continuation)
      replayed = candidateContinuationScope
        (rebaseCandidateContinuation rebased continuation)
      occurrences = map (scopedDeclarationOccurrence . scopedDependentDeclarationBranchDeclaration)
        (scopeDependentDeclarationBranches replayed)
  assertEqual "the reserved occurrence survives exactly once" 1
    (length (filter (== occurrence) occurrences))
  case evaluateExpressionInScope replayed (ref "item") of
    Right value -> assertEqual "the finalized implementation is selected"
      (canonicalValueText (naturalValue 2)) (canonicalValueText value)
    Left failure -> assertFailure ("could not evaluate the finalized let: " <> show failure)

testRewriteAdmissionNameImages :: IO ()
testRewriteAdmissionNameImages = do
  let template domain = (valueRule "unused")
        { dependentDeclarationHead = IdentifierExpressionBody (testStringTemplate
            [templateLiteral "item ", StringTemplateInterpolation domain])
        , dependentDeclarationImplementation = ref "missingTemplateBody"
        }
      literal = (valueRule "item 2")
        { dependentDeclarationImplementation = ref "missingLiteralBody" }
      later = (valueRule "domain")
        { dependentDeclarationModifierApplications = [DeclarationLet]
        , dependentDeclarationImplementation = ValuedNaturalRange 0 4
        }
  assertRewriteOverlap (Just "item 2") (AtlasMap
    (map DeclarationExpression [template (ref "domain"), literal, later]))
  assertRewriteOverlap Nothing (AtlasMap (map DeclarationExpression
    [template (ValuedNaturalRangeUpwards 0), template (ValuedNaturalRangeUpwards 10)]))

testRewriteAdmissionBlockedPublication :: IO ()
testRewriteAdmissionBlockedPublication = do
  let declarationType = ref "declaration_type"
      missing = "missing_transform"
      requested = "item_domain"
      transform = "transform"
      scope = extendDependentDeclarations
        [evaluatedDependentDeclaration "declaration_type" (syntaxCategoryTypeValue DeclarationAST)]
        rootScope
      rule resultType = DeclarationExpression ((valueRule transform)
        { dependentDeclarationImplementation = FunctionApplication
            (FunctionTypeExpression declarationType resultType) (ref missing) })
      attempt name = rawSyntaxCall transform
        (DeclarationExpression ((valueRule name)
          { dependentDeclarationImplementation = ValuedNaturalRange 0 4 }))
      template = DeclarationExpression ((valueRule "template")
        { dependentDeclarationHead = IdentifierExpressionBody (testStringTemplate
            [templateLiteral "item ", StringTemplateInterpolation (ref requested)]) })
      literal = DeclarationExpression (valueRule "item 8")
      expect description name entries = case rewriteStandaloneSyntax syntaxEvaluator scope (AtlasMap entries) of
        Left (DeclarationAdmissionFailure failure) ->
          assertEqual description (UnknownIdentifier name) failure
        Left failure -> assertFailure (description <> ": " <> show failure)
        Right actual -> assertFailure (description <> " unexpectedly rewrote " <> show actual)
  expect "an earlier declaration transform contributes its actual cause" missing
    [rule declarationType, attempt requested, template, literal]
  expect "an ungrouped sequence tail sees the preceding failure before its own admission" missing
    [rule declarationType, attempt requested, MapSequence [template, literal]]
  expect "explicit grouping separates the earlier failure from admission" requested
    [rule declarationType, attempt requested, SyntaxBoundary (MapSequence [template, literal])]
  expect "an ordinary consumer cannot supply declaration provenance" requested
    [rule AnyType, attempt requested, template, literal]
  expect "a failed attempt for another name stays independent" requested
    [rule declarationType, attempt "other_domain", template, literal]
  expect "a later ordinary attempt stays outside the schema's lexical position" requested
    [rule declarationType, template, attempt requested, literal]

assertRewriteOverlap :: Maybe String -> Expression -> IO ()
assertRewriteOverlap witness source =
  case rewriteStandaloneSyntax syntaxEvaluator rootScope source of
    Left (DeclarationAdmissionFailure (OverlappingNames overlap)) ->
      assertEqual "admission conflict witness" witness (nameOverlapWitness overlap)
    Left failure -> assertFailure ("unexpected rewrite failure: " <> show failure)
    Right _ -> assertFailure "rewriting admitted overlapping declarations"

testRewriteFunctionBodyScope :: IO ()
testRewriteFunctionBodyScope = do
  let rule = syntaxRule [] "apply"
  assertRewritten
    "function declarations remain visible to the result"
    (FunctionBody [rule] (rawSyntaxCall "apply" (natural 1)))
    (FunctionBody [rule] (declaredSyntaxCall rule (natural 1)))

testRewriteCompleteFunctionDeclaration :: IO ()
testRewriteCompleteFunctionDeclaration = do
  let helper = syntaxRule [] "helper"
      capture name = testStringTemplate
        [ templateLiteral (name <> " ")
        , StringTemplateInterpolation (ref "_Expr")
        ]
      declaration = DependentDeclaration
        { dependentDeclarationHead = IdentifierExpressionBody
            (EitherType (capture "first") (capture "second"))
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation =
            rawSyntaxCall "helper" (natural 1)
        }
      rewrittenDeclaration = declaration
        { dependentDeclarationImplementation =
            declaredSyntaxCall helper (natural 1) }
      rewrittenResult = case reverse
          (dependentDeclarationBranches declaration) of
        branch : _ -> declarationBranchApplication Nothing branch [natural 2]
        [] -> error "multi-rule declaration has no branch"
  assertRewritten
    "a declaration head and implementation finalize as one function-body child"
    (FunctionBody [helper, declaration]
      (rawSyntaxCall "second" (natural 2)))
    (FunctionBody [helper, rewrittenDeclaration] rewrittenResult)

testRewriteMaybeBodyIsolation :: IO ()
testRewriteMaybeBodyIsolation = do
  let rule = syntaxRule [] "apply"
  assertRewritten
    "declarations finalized inside the optional operand do not enter the body"
    (MaybeThen
      (AtlasMap [DeclarationExpression rule])
      (rawSyntaxCall "apply" (natural 1)))
    (MaybeThen
      (DeclarationExpression rule)
      (ordinaryCall "apply" (natural 1)))

testRewriteFinalizedScopedSource :: IO ()
testRewriteFinalizedScopedSource = do
  let namespace = ref "namespace"
      rule = syntaxRule [] "inside"
      family = either (error . show) id
        (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "finalized-scoped-source")
          [evaluatedSyntaxRule rule])
      evaluate selected expressionValue
        | expressionValue == namespace = Right family
        | otherwise = stackTestType selected expressionValue
      scoped = ScopedExpression namespace
        (rawSyntaxCall "inside" (natural 1))
      outside = rawSyntaxCall "inside" (natural 1)
  case rewriteTestSyntax evaluate rootScope
      (AtlasMap [scoped, outside]) of
    Left failure -> assertFailure
      ("scoped-source rewrite failed: " <> show failure)
    Right actual -> assertEqual
      "the finalized source opens declarations only for its scoped body"
      (AtlasMap
        [ ScopedExpression namespace (openedSyntaxCall (EnclosingProvider 0) rule (natural 1))
        , ordinaryCall "inside" (natural 1)
        ])
      actual

testRewriteScopedSourceWithResidual :: IO ()
testRewriteScopedSourceWithResidual = do
  let opener = (syntaxRule [] "open")
        { dependentDeclarationHead = IdentifierExpressionBody (testStringTemplate
            [ templateLiteral "open "
            , StringTemplateInterpolation (natural 1)
            , templateLiteral " end"
            ]) }
      bodyRule = syntaxRule [] "inside"
      rawSource = UnresolvedApplication [ref "open", natural 1, ref "end", ref "tail"]
      fullSource = FunctionApplication (declaredSyntaxCall opener (natural 1)) (ref "tail")
      source = ScopedExpression rawSource (rawSyntaxCall "inside" (natural 1))
      expected = ScopedExpression fullSource (openedSyntaxCall (EnclosingProvider 0) bodyRule (natural 1))
  family <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "scoped-body")
      [evaluatedSyntaxRule bodyRule])
  let evaluate selected expressionValue
        | expressionValue == fullSource = Right family
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration (DeclarationExpression opener) rootScope of
    Nothing -> assertFailure "the opener was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure ("opening the complete source failed: " <> show failure)
      Right actual -> assertEqual "the matched prefix leaves its suffix in the opened source"
        expected actual

testRewriteHeldScopedSource :: IO ()
testRewriteHeldScopedSource = do
  let sourceRule = syntaxRule [DeclarationLet] "open"
      bodyRule = syntaxRule [] "inside"
      unlockRule = valueRule "unlock"
      rawSource = rawSyntaxCall "open" (natural 1)
      finalizedSource = declaredSyntaxCall sourceRule (natural 1)
      family = either (error . show) id
        (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "deferred-scoped-source")
          [evaluatedSyntaxRule bodyRule])
      evaluate selected expressionValue
        | expressionValue == finalizedSource =
            syntaxExpressionType selected (ref "unlock") >> Right family
        | otherwise = stackTestType selected expressionValue
      source = AtlasMap
        [ ScopedExpression rawSource
            (rawSyntaxCall "inside" (natural 1))
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
      expected = AtlasMap
        [ ScopedExpression finalizedSource
            (openedSyntaxCall (EnclosingProvider 0) bodyRule (natural 1))
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
  case rewriteTestSyntax evaluate rootScope source of
    Left failure -> assertFailure
      ("held scoped-source rewrite failed: " <> show failure)
    Right actual -> assertEqual
      "the body waits for its source to finalize and open"
      expected actual

testHeldQualifiedProvider :: IO ()
testHeldQualifiedProvider = do
  let sourceRule = syntaxRule [DeclarationLet] "open"
      bodyRule = syntaxRule [] "inside"
      unlockRule = valueRule "unlock"
      unlocked = ref "unlock"
      rawSource = rawSyntaxCall "open" (natural 1)
      finalizedSource = declaredSyntaxCall sourceRule (natural 1)
  family <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "held-provider")
      [evaluatedSyntaxRule bodyRule])
  let evaluate selected expressionValue
        | expressionValue == finalizedSource =
            syntaxExpressionType selected unlocked >> Right family
        | expressionValue == unlocked = syntaxExpressionType selected unlocked
        | otherwise = stackTestType selected expressionValue
      source = AtlasMap
        [ ProviderQualifiedExpression rawSource (rawSyntaxCall "inside" unlocked)
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
      expected = AtlasMap
        [ openedSyntaxCall (CallerProvider finalizedSource) bodyRule unlocked
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
  actual <- either (fail . show) pure (rewriteTestSyntax evaluate rootScope source)
  assertEqual "captures see the caller publication that woke the provider" expected actual

testDeferredCaptureDoesNotAdvance :: IO ()
testDeferredCaptureDoesNotAdvance = do
  let rule = deferredCaptureRule
        "deferred_capture" ["_Expr", "unlock", "_Expr"]
      first = ref "first"
      waiting = ref "waiting"
      final = ref "final"
      source = AtlasMap
        [ deferredCaptureCall "deferred_capture"
            [first, waiting, final]
        , DeclarationExpression (valueRule "unlock")
        ]
      evaluate selected expressionValue
        | expressionValue == first = Right anyTypeValue
        | expressionValue == waiting = Right (naturalValue 0)
        | expressionValue == final =
            case publishedLiteralDeclaration "unlock" selected of
              Just _ -> Right anyTypeValue
              Nothing -> error
                "a deferred capture advanced before its target was published"
        | expressionValue == ref "unlock" =
            syntaxExpressionType selected expressionValue
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression rule) rootScope of
    Nothing -> assertFailure "deferred capture rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("deferred capture rewrite failed: " <> show failure)
      Right (AtlasMap [rewritten, DeclarationExpression _]) ->
        assertEqual "the deferred candidate resumes after publication"
          (declaredSyntaxCallWithCaptures rule [first, waiting, final]) rewritten
      Right actual -> assertFailure
        ("deferred capture produced an unexpected shape: " <> show actual)

testCaptureWakePreservesCompletedPrefix :: IO ()
testCaptureWakePreservesCompletedPrefix = do
  let rule = deferredCaptureRule
        "prefix_capture" ["_Expr", "unlock"]
      completed = ref "completed"
      waiting = ref "waiting"
      source = AtlasMap
        [ deferredCaptureCall "prefix_capture" [completed, waiting]
        , DeclarationExpression (valueRule "unlock")
        ]
      evaluate selected expressionValue
        | expressionValue == completed =
            case publishedLiteralDeclaration "unlock" selected of
              Nothing -> Right anyTypeValue
              Just _ -> error
                "wake-up replayed an already completed capture"
        | expressionValue == waiting = Right (naturalValue 0)
        | expressionValue == ref "unlock" =
            syntaxExpressionType selected expressionValue
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression rule) rootScope of
    Nothing -> assertFailure "prefix capture rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("capture-prefix rewrite failed: " <> show failure)
      Right (AtlasMap [rewritten, DeclarationExpression _]) ->
        assertEqual "wake-up resumes the retained candidate frame"
          (declaredSyntaxCallWithCaptures rule [completed, waiting]) rewritten
      Right actual -> assertFailure
        ("capture-prefix rewrite produced an unexpected shape: "
          <> show actual)

testRewriteNestedPublicationIsolation :: IO ()
testRewriteNestedPublicationIsolation = do
  let sourceRule = syntaxRule [DeclarationLet] "open"
      bodyRule = syntaxRule [] "inside"
      unlockRule = valueRule "unlock"
      rawSource = rawSyntaxCall "open" (natural 1)
      finalizedSource = declaredSyntaxCall sourceRule (natural 1)
      family = either (error . show) id
        (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "published-scoped-source")
          [evaluatedSyntaxRule bodyRule])
      evaluate selected expressionValue
        | expressionValue == finalizedSource =
            syntaxExpressionType selected (ref "unlock") >> Right family
        | otherwise = stackTestType selected expressionValue
      nested = AtlasMap
        [ ScopedExpression rawSource
            (rawSyntaxCall "inside" (natural 1))
        ]
      source = AtlasMap
        [ nested
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
  case rewriteTestSyntax evaluate rootScope source of
    Left (ScopedSourceOpenFailed _ _) -> pure ()
    Left failure -> assertFailure
      ("nested publication isolation reported the wrong failure: "
        <> show failure)
    Right actual -> assertFailure
      ("an outer publication leaked into a suspended nested frame: "
        <> show actual)

testRewriteInvalidScopedSource :: IO ()
testRewriteInvalidScopedSource = do
  let source = natural 0
      scoped = ScopedExpression source
        (rawSyntaxCall "inside" (natural 1))
  case rewriteTestSyntax stackTestType rootScope scoped of
    Left (ScopedSourceOpenFailed actual _) ->
      assertEqual "the finalized source is retained in the diagnostic"
        source actual
    Left failure -> assertFailure
      ("non-openable scoped source reported the wrong failure: "
        <> show failure)
    Right actual -> assertFailure
      ("non-openable scoped source silently retained its outer scope: "
        <> show actual)

testActualCaptureChildEffects :: IO ()
testActualCaptureChildEffects = mapM_ assertTarget
  ["_Block", "_Expr", "_Alias"]
  where
    innerRule = syntaxRule [] "inside"
    captured = AtlasMap [DeclarationExpression innerRule]
    yielded = rawSyntaxCall "inside" (natural 1)
    assertTarget target = do
      let outerRule = captureContinuationRule
            ("scope_" <> drop 1 target) target
          source = captureContinuationCall outerRule captured yielded
          expectedApplication = declaredSyntaxCallWithCaptures outerRule
            [ref "captured", ref "yielded"]
          evaluate selected expressionValue
            | isInsideCall expressionValue = case
                publishedLiteralDeclaration "inside" selected of
              Just _ -> Right anyTypeValue
              Nothing -> Left (UnknownIdentifier "inside")
            | otherwise = stackTestType selected expressionValue
      case publishDependentDeclaration
          (DeclarationExpression outerRule)
          rootScope of
        Nothing -> assertFailure "capture continuation rule was not published"
        Just scope -> case rewriteTestSyntax evaluate scope source of
          Left failure -> assertFailure
            ("actual capture effect failed for " <> target <> ": "
              <> show failure)
          Right actual -> case (expectedApplication, actual) of
            ( DeclarationBranchApplication expectedDescriptor _
              , DeclarationBranchApplication actualDescriptor
                  [_actualCaptured, actualYielded]
              ) -> do
                assertEqual "the outer declaration remains selected"
                  expectedDescriptor actualDescriptor
                case actualYielded of
                  DeclarationBranchApplication _
                      [EllipsisNatural 1] -> pure ()
                  _ -> assertFailure
                    ("the actual captured child, not " <> target
                      <> ", failed to select its local declaration: "
                      <> show actualYielded)
            _ -> assertFailure
              ("capture continuation produced an unexpected shape: "
                <> show actual)

    isInsideCall expressionValue = case expressionValue of
      UnresolvedApplication
          (IdentifierReference (SimpleIdentifierString "inside") : _) -> True
      _ -> any isInsideCall (expressionChildren expressionValue)

testTemplateCaptureNameIsNotLexical :: IO ()
testTemplateCaptureNameIsNotLexical = do
  let outerRule = captureContinuationRule "template_local" "_Block"
      captured = AtlasMap []
      probe = ref "probe"
      source = captureContinuationCall outerRule captured probe
      expectedApplication = declaredSyntaxCallWithCaptures outerRule
        [ref "captured", ref "yielded"]
      evaluate selected expressionValue
        | expressionValue == probe = case
            publishedLiteralDeclaration "_b" selected of
          Nothing -> Right anyTypeValue
          Just _ -> Left (UnknownIdentifier "_b")
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      rootScope of
    Nothing -> assertFailure "template-local capture rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("template-local capture rewrite failed: " <> show failure)
      Right actual -> case (expectedApplication, actual) of
        ( DeclarationBranchApplication expectedDescriptor _
          , DeclarationBranchApplication actualDescriptor [_, actualYielded]
          ) -> do
            assertEqual "the template-local declaration remains selected"
              expectedDescriptor actualDescriptor
            assertEqual
              "the template name is not installed in the next capture's scope"
              probe actualYielded
        _ -> assertFailure
          ("template-local capture produced an unexpected shape: "
            <> show actual)
testNamedArgumentCaptureContinuation :: IO ()
testNamedArgumentCaptureContinuation = do
  let outerRule = captureContinuationRule "named_continuation" "_Expr"
      captured = ref "named"
      probe = ref "probe"
      source = captureContinuationCall outerRule captured probe
      expectedDescriptor = case declaredSyntaxCallWithCaptures outerRule
          [ref "captured", ref "yielded"] of
        DeclarationBranchApplication descriptor _ -> descriptor
        _ -> error "named continuation rule did not build an application"
      namedType = simpleIdentifierTypeValue "next" anyTypeValue
      evaluate selected expressionValue
        | expressionValue == captured = Right namedType
        | expressionValue == probe = case
            publishedLiteralDeclaration "next" selected of
          Just _ -> Right anyTypeValue
          Nothing -> Left (UnknownIdentifier "next")
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      rootScope of
    Nothing -> assertFailure "named continuation rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("named argument continuation failed: " <> show failure)
      Right (DeclarationBranchApplication actualDescriptor [_, actualYielded]) -> do
        assertEqual "the named continuation declaration remains selected"
          expectedDescriptor actualDescriptor
        assertEqual "the later capture remains the yielded operand"
          probe actualYielded
      Right actual -> assertFailure
        ("named argument continuation produced an unexpected shape: "
          <> show actual)
testNamedArgumentOrdinaryContinuation :: IO ()
testNamedArgumentOrdinaryContinuation = do
  let rule = syntaxRule [] "use"
      named = ref "named"
      probe = ref "probe"
      source = FunctionApplication named (rawSyntaxCall "use" probe)
      expected = FunctionApplication named
        (declaredSyntaxCall rule probe)
      namedType = simpleIdentifierTypeValue "next" anyTypeValue
      evaluate selected expressionValue
        | expressionValue == named = Right namedType
        | expressionValue == probe = case
            publishedLiteralDeclaration "next" selected of
          Just _ -> Right anyTypeValue
          Nothing -> Left (UnknownIdentifier "next")
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression rule)
      rootScope of
    Nothing -> assertFailure "downstream named-argument rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("ordinary named-argument continuation failed: " <> show failure)
      Right actual -> assertEqual
        "a finalized named-argument view extends downstream structural children"
        expected actual

testRefutedOperandMatch :: IO ()
testRefutedOperandMatch = do
  let operand = AsciiStringLiteral "wrong type"
      source = [ref "outer", ref "use", operand, ref "end", ref "tail"]
      evaluate _ (AsciiStringLiteral literal) = asciiStringValue literal
      evaluate _ _ = naturalTypeValue
  actual <- rewriteApplicationOperand evaluate (UnresolvedApplication source)
  assertEqual "the failed match does not group the raw operands"
    (foldl FunctionApplication (ref "outer") (drop 1 source)) actual

testAcceptedOperandMatch :: IO ()
testAcceptedOperandMatch = do
  let operand = natural 2
      outer = ref "outer"
      trailing = ref "tail"
      source = [outer, ref "use", operand, ref "end", trailing]
      evaluate selected expressionValue
        | expressionValue == outer =
            simpleIdentifierTypeValue "operand_type" <$> naturalTypeValue
        | expressionValue == ref "operand_type" =
            case publishedLiteralDeclaration "operand_type" selected of
              Just _ -> naturalTypeValue
              Nothing -> Left (UnknownIdentifier "operand_type")
        | expressionValue == operand = Right (naturalValue 2)
        | otherwise = naturalTypeValue
  actual <- rewriteApplicationOperand evaluate (UnresolvedApplication source)
  assertEqual "the matcher consumes through end and keeps the original capture"
    (FunctionApplication
      (FunctionApplication outer (declaredSyntaxCall applicationOperandRule operand))
      trailing)
    actual

testHeldOperandMatch :: IO ()
testHeldOperandMatch = do
  let outer = ref "outer"
      operand = natural 2
      residual = deferredCaptureRule "tail" ["unlock"]
      unlock = DeclarationExpression (valueRule "unlock")
      source = AtlasMap
        [ UnresolvedApplication [outer, ref "use", operand, ref "end", ref "tail", natural 3]
        , unlock
        ]
      evaluate selected expressionValue
        | expressionValue == outer =
            simpleIdentifierTypeValue "operand_type" <$> naturalTypeValue
        | expressionValue == ref "operand_type" = do
            requireName selected "operand_type"
            requireName selected "unlock"
            naturalTypeValue
        | expressionValue == ref "unlock" =
            requireName selected "unlock" >> naturalTypeValue
        | otherwise = case expressionValue of
            EllipsisNatural value -> Right (naturalValue value)
            _ -> naturalTypeValue
      requireName selected name = case publishedLiteralDeclaration name selected of
        Just _ -> Right ()
        Nothing -> Left (UnknownIdentifier name)
  scope <- maybe (fail "residual rule was not published") pure
    (publishDependentDeclaration (DeclarationExpression residual) rootScope)
  actual <- rewriteApplicationOperandIn evaluate scope source
  assertEqual "both the held match and the residual argument use the updated scope"
    (AtlasMap
      [ FunctionApplication
          (FunctionApplication outer (declaredSyntaxCall applicationOperandRule operand))
          (declaredSyntaxCall residual (natural 3))
      , unlock
      ])
    actual

testAcceptedApplicationBeforeLineBreak :: IO ()
testAcceptedApplicationBeforeLineBreak = do
  let trailing = ref "tail"
      source = UnresolvedApplication
        [ref "use", natural 2, ref "end", trailing, LineBreak, ref "after", natural 3]
      evaluate _ (EllipsisNatural value) = Right (naturalValue value)
      evaluate _ _ = naturalTypeValue
  actual <- rewriteApplicationOperand evaluate source
  assertEqual "the continuation applies the trailing argument on the first line only"
    (MapSequence
      [ FunctionApplication (declaredSyntaxCall applicationOperandRule (natural 2)) trailing
      , ordinaryCall "after" (natural 3)
      ])
    actual

testSelectedBranchObservation :: IO ()
testSelectedBranchObservation = do
  target <- either (fail . show) pure naturalTypeValue
  let lexical = extendDependentDeclarations
        [evaluatedDependentDeclaration "operand_type" target] rootScope
      provider = extendDependentDeclarations
        [sourceDependentDeclarationBinding applicationOperandRule] lexical
      replacement = applicationOperandRule
        { dependentDeclarationImplementation = natural 1 }
      caller = extendDependentDeclarations
        [sourceDependentDeclarationBinding replacement] provider
      unavailableSource = ref "synthetic_caller_operand"
      application = declaredSyntaxCall applicationOperandRule unavailableSource
  chosen <- case scopeDependentDeclarationBranches provider of
    branch : _ -> pure branch
    [] -> fail "provider has no selected branch"
  observed <- either (fail . show) pure
    (invokeSyntaxBranch syntaxEvaluator caller chosen application
      [(Just target, ValueCapture unavailableSource (naturalValue 2))])
  assertEqual "the selected provider receives the observed argument"
    (Right "0") (canonicalValueText observed)

testRewriteLexicalCaptureSchema :: IO ()
testRewriteLexicalCaptureSchema = do
  target <- either (fail . show) pure naturalTypeValue
  shadow <- either (fail . show) pure (asciiStringValue "shadowing schema")
  let lexical = extendDependentDeclarations
        [evaluatedDependentDeclaration "operand_type" target] rootScope
      provider = extendDependentDeclarations
        [sourceDependentDeclarationBinding applicationOperandRule] lexical
      caller = extendDependentDeclarations
        [evaluatedDependentDeclaration "operand_type" shadow] provider
      raw = UnresolvedApplication [ref "use", natural 2, ref "end"]
      expected = declaredSyntaxCall applicationOperandRule (natural 2)
  actual <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator caller raw)
  assertEqual "the caller's same-name binding leaves the declared schema intact"
    expected actual
  decoded <- either (fail . show) (pure . locatedValue)
    (parseDatraAstLocatedWithSourceName "lexical-capture.ast" (renderExpression actual))
  result <- either (fail . show) pure (evaluateExpressionInScope caller decoded)
  assertEqual "canonical branch invocation uses the same lexical schema"
    (Right "0") (canonicalValueText result)

testSelectedReturnObservationReuse :: IO ()
testSelectedReturnObservationReuse = do
  observedAfterPublication <- newIORef 0
  let rule = syntaxRule [DeclarationLet] "deferred_return"
      source = AtlasMap
        [ rawSyntaxCall "deferred_return" (natural 1)
        , DeclarationExpression (valueRule "unlock")
        , DeclarationExpression rule
        ]
      evaluator = SyntaxEvaluator
        { observeSyntaxExpression = stackTestType
        , observeSyntaxTarget = \_ _ _ _ -> Right anyTypeValue
        , invokeSyntaxBranch = \scope _ _ _ ->
            observeAfterUnlock observedAfterPublication scope
        }
      expected = AtlasMap
        [ declaredSyntaxCall rule (natural 1)
        , DeclarationExpression (valueRule "unlock")
        , DeclarationExpression rule
        ]
  actual <- either (fail . show) pure
    (rewriteStandaloneSyntax evaluator rootScope source)
  assertEqual "the return observation lets the waiting branch finish" expected actual
  readIORef observedAfterPublication >>= assertEqual
    "publication checks and subsequent acceptance share the observation" 1

testTerminalRewriteRejectionEvidence :: IO ()
testTerminalRewriteRejectionEvidence = do
  let ruleName = "blocked_rule"
      providerName = "rules"
      missingName = "missing_rule_result"
      rule = syntaxRule [] ruleName
      binding = sourceDependentDeclarationBinding rule
      argument = SyntaxBoundary (AtlasMap [])
      phrase = rawSyntaxCall ruleName argument
      ordinary = FunctionApplication (ref ruleName) (AtlasMap [])
      evaluator = syntaxEvaluator
        { observeSyntaxTarget = \_ _ _ _ -> Right anyTypeValue
        , observeSyntaxExpression = \environment expression ->
            if expression == ordinary
              then Right anyTypeValue
              else observeSyntaxExpression syntaxEvaluator environment expression
        , invokeSyntaxBranch = \_ _ _ _ -> Left (UnknownIdentifier missingName)
        }
  provider <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity providerName) [binding])
  let environment = extendDependentDeclarations
        [binding, evaluatedDependentDeclaration providerName provider] rootScope
      qualified = ProviderQualifiedExpression (ref providerName) (SyntaxBoundary phrase)
  case rewriteStandaloneSyntax evaluator environment qualified of
    Left failure@(RejectedSyntaxCandidates attempts) -> do
      let reports = map datraErrorReason attempts
      assertBool "the settled return keeps the missing identifier as a typed cause"
        (any (elem (UnknownIdentifier missingName) . rejectedCandidateCauses) reports)
      assertBool "an unavailable input presentation stays in the same report"
        (any (any unavailable . rejectedCandidateInputs) reports)
      assertBool "the localized diagnostic includes the rejected candidate's cause"
        (missingName `isInfixOf` renderDatraError English (withoutSourceSpan failure))
    Left failure -> assertFailure ("unexpected qualified rewrite failure: " <> show failure)
    Right actual -> assertFailure ("a qualified call unexpectedly succeeded: " <> show actual)
  assertEqual "an unqualified ordinary fallback can still succeed"
    (Right ordinary) (rewriteStandaloneSyntax evaluator environment phrase)
  let failedFallback = evaluator
        { observeSyntaxExpression = \caller expression ->
            if expression == ordinary
              then Left (UnknownIdentifier missingName)
              else observeSyntaxExpression evaluator caller expression
        }
  case rewriteStandaloneSyntax failedFallback environment phrase of
    Left (RejectedSyntaxCandidates attempts) ->
      assertBool "failure of the whole fallback retains the candidate's cause"
        (any (elem (UnknownIdentifier missingName) . rejectedCandidateCauses . datraErrorReason)
          attempts)
    Left failure -> assertFailure ("unexpected ordinary rewrite failure: " <> show failure)
    Right actual -> assertFailure ("the failed fallback hid the candidate failure: " <> show actual)
  where
    unavailable (_, Left (TemporaryCanonicalPresentationUnavailable _)) = True
    unavailable _ = False

testCaptureTargetObservationReuse :: IO ()
testCaptureTargetObservationReuse = do
  observedAfterPublication <- newIORef 0
  let rule = deferredCaptureRule "deferred_target" ["unlock"]
      argument = natural 0
      publication = DeclarationExpression (valueRule "unlock")
      source = AtlasMap
        [deferredCaptureCall "deferred_target" [argument], publication]
      evaluator = SyntaxEvaluator
        { observeSyntaxExpression = stackTestType
        , observeSyntaxTarget = \scope _ _ _ ->
            observeAfterUnlock observedAfterPublication scope
        , invokeSyntaxBranch = \_ _ _ _ -> Right anyTypeValue
        }
  scope <- maybe (fail "the capture rule was not published") pure
    (publishDependentDeclaration (DeclarationExpression rule) rootScope)
  actual <- either (fail . show) pure
    (rewriteStandaloneSyntax evaluator scope source)
  assertEqual "the stored observation lets the waiting capture finish"
    (AtlasMap [declaredSyntaxCallWithCaptures rule [argument], publication])
    actual
  readIORef observedAfterPublication >>= assertEqual
    "wake-up and capture acceptance share the same target observation" 1

testCaptureValueObservationReuse :: IO ()
testCaptureValueObservationReuse = do
  observedAfterPublication <- newIORef 0
  let rule = deferredCaptureRule "deferred_value" ["expected"]
      argument = ref "unlock"
      publication = DeclarationExpression (valueRule "unlock")
      source = AtlasMap
        [deferredCaptureCall "deferred_value" [argument], publication]
      evaluator = SyntaxEvaluator
        { observeSyntaxExpression = \scope expressionValue ->
            if expressionValue == argument
              then observeAfterUnlock observedAfterPublication scope
              else stackTestType scope expressionValue
        , observeSyntaxTarget = \_ _ _ _ -> Right anyTypeValue
        , invokeSyntaxBranch = \_ _ _ captures -> case captures of
            [(_, ValueCapture sourceValue _)] | sourceValue == argument ->
              Right anyTypeValue
            _ -> Left (UnknownIdentifier "unlock")
        }
  scope <- maybe (fail "the capture rule was not published") pure
    (publishDependentDeclaration (DeclarationExpression rule) rootScope)
  actual <- either (fail . show) pure
    (rewriteStandaloneSyntax evaluator scope source)
  assertEqual "the branch receives the resolved value of the identifier"
    (AtlasMap [declaredSyntaxCallWithCaptures rule [argument], publication])
    actual
  readIORef observedAfterPublication >>= assertEqual
    "the actual capture's value is observed once and reused at invocation" 1

-- The observer has a pure interface. Count calls in this fixture without
-- changing the production evaluator or relying on trace output.
{-# NOINLINE observeAfterUnlock #-}
observeAfterUnlock :: IORef Int -> Scope -> Either InterpretingError InterpretedValue
observeAfterUnlock counter scope = unsafePerformIO $
  case publishedLiteralDeclaration "unlock" scope of
    Nothing -> pure (Left (UnknownIdentifier "unlock"))
    Just _ -> do
      atomicModifyIORef' counter (\count -> (count + 1, ()))
      pure (Right anyTypeValue)

applicationOperandRule :: DependentDeclaration Expression Expression
applicationOperandRule = DependentDeclaration
  { dependentDeclarationHead = IdentifierExpressionBody
      (testStringTemplate
        [ templateLiteral "use "
        , StringTemplateInterpolation (ref "operand_type")
        , templateLiteral " end"
        ])
  , dependentDeclarationModifierApplications = []
  , dependentDeclarationImplementation = natural 0
  }

rewriteApplicationOperand
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> IO Expression
rewriteApplicationOperand evaluate = rewriteApplicationOperandIn evaluate rootScope

rewriteApplicationOperandIn
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> IO Expression
rewriteApplicationOperandIn evaluate base source = do
  scope <- maybe (fail "operand rule was not published") pure
    (publishDependentDeclaration (DeclarationExpression applicationOperandRule) base)
  either (fail . show) pure
    (rewriteTestSyntax evaluate scope source)

testFinalChildDoesNotDemandNamedArguments :: IO ()
testFinalChildDoesNotDemandNamedArguments = do
  let finalChild = ref "final"
      source = AtlasMap [finalChild]
      evaluate _ expressionValue
        | expressionValue == finalChild =
            error "the final child type was evaluated for an unobserved effect"
        | otherwise = Right anyTypeValue
  case rewriteTestSyntax evaluate rootScope source of
    Left failure -> assertFailure
      ("final-child rewrite failed: " <> show failure)
    Right actual -> assertEqual
      "a child with no downstream observer does not materialize bindings"
      finalChild actual

testRejectedCandidateContinuationRollback :: IO ()
testRejectedCandidateContinuationRollback = do
  let outerRule = captureContinuationRuleWithYieldTarget
        "reject_continuation" "_Block" "_Reject"
      innerRule = syntaxRule [] "inside"
      captured = AtlasMap [DeclarationExpression innerRule]
      rejectedCapture = ref "mismatch"
      attempted = captureContinuationCall outerRule captured rejectedCapture
      outside = rawSyntaxCall "inside" (natural 1)
      source = AtlasMap [attempted, outside]
      naturalType = either (error . show) id naturalTypeValue
      textValue = either (error . show) id (asciiStringValue "mismatch")
      evaluate selected expressionValue
        | expressionValue == ref "_Reject" = Right naturalType
        | expressionValue == rejectedCapture = Right textValue
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      rootScope of
    Nothing -> assertFailure "rejecting continuation rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("rejecting candidate prevented ordinary fallback: " <> show failure)
      Right (AtlasMap [_attemptedFallback, actualOutside]) ->
        assertEqual
          "declarations seen only by the rejected candidate do not leak"
          (ordinaryCall "inside" (natural 1)) actualOutside
      Right actual -> assertFailure
        ("rejecting candidate produced an unexpected outer shape: "
          <> show actual)

testAbsentOptionalCaptureContinuation :: IO ()
testAbsentOptionalCaptureContinuation = do
  let name = "optional_continuation"
      outerRule = DependentDeclaration
        { dependentDeclarationHead = IdentifierExpressionBody
            (testStringTemplate
              [ templateLiteral (name <> " ")
              , StringTemplateInterpolation
                  (AST.dependentArgumentType "_b" (OptionalType (ref "_Block")))
              , templateLiteral " yield "
              , StringTemplateInterpolation (ref "_Expr")
              ])
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationImplementation = natural 0
        }
      probe = ref "probe"
      source = UnresolvedApplication [ref name, ref "yield", probe]
      expected = declaredSyntaxCallWithCaptures outerRule [AtlasMap [], probe]
      evaluate selected expressionValue
        | expressionValue == OptionalType (ref "_Block") =
            optionalValue (syntaxCategoryTypeValue BlockAST)
        | expressionValue == probe = case
            ( publishedLiteralDeclaration "_b" selected
            , publishedLiteralDeclaration "inside" selected
            ) of
          (Nothing, Nothing) -> Right anyTypeValue
          _ -> Left (UnknownIdentifier "optional capture leaked")
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      rootScope of
    Nothing -> assertFailure "optional continuation rule was not published"
    Just scope -> case rewriteTestSyntax evaluate scope source of
      Left failure -> assertFailure
        ("absent optional continuation failed: " <> show failure)
      Right actual ->
        assertEqual "the selected branch keeps the empty capture slot"
          expected actual

testMultilineCandidateWhitespace :: IO ()
testMultilineCandidateWhitespace = do
  let outerRule = captureContinuationRule "multiline_continuation" "_Expr"
      first = AsciiStringLiteral "first\nsecond"
      yielded = natural 2
      source = UnresolvedApplication
        [ ref "multiline_continuation"
        , first
        , LineBreak
        , ref "yield"
        , yielded
        ]
      expected = declaredSyntaxCallWithCaptures outerRule [first, yielded]
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      rootScope of
    Nothing -> assertFailure "multiline continuation rule was not published"
    Just scope -> case rewriteTestSyntax stackTestType scope source of
      Left failure -> assertFailure
        ("multiline continuation failed: " <> show failure)
      Right actual -> assertEqual
        "logical layout matches a template gap while the captured string keeps its newline"
        expected actual

testHostSyntaxCapturesRemainStructural :: IO ()
testHostSyntaxCapturesRemainStructural = do
  raw <- case parseDatra "begin x := 7; yield this" of
    Left failure -> assertFailure (renderParseFailure failure) >> pure Skip
    Right parsed -> pure parsed
  host <- case datraDeclaration of
    Left failure -> assertFailure (show failure) >> pure
      (error "unavailable Datra host declaration")
    Right declaration -> pure declaration
  let scope = extendDependentDeclarations [host] rootScope
      evaluate selected expressionValue
        | expressionValue == ref "this" =
            error "the _Expr capture was semantically evaluated"
        | directBlockCapture expressionValue =
            error "the _Block capture was semantically evaluated"
        | otherwise = syntaxExpressionType selected expressionValue
  case rewriteTestSyntax evaluate scope raw of
    Left failure -> assertFailure
      ("host structural rewrite failed: " <> show failure)
    Right rewritten -> assertBool
      "the host declaration rewrites the raw begin phrase"
      (rewritten /= raw)
  where
    directBlockCapture expressionValue = case expressionValue of
      ReverseMapSpecification (EllipsisNatural 7) (DependentArgument name _)
        | literalIdentifierName name == Just (SimpleIdentifierString "x") ->
            True
      _ -> False

testHostBlockCaptureSlots :: IO ()
testHostBlockCaptureSlots = do
  host <- expectRight datraDeclaration
  let scope = extendDependentDeclarations [host] rootScope
  rewritten <- rewriteFixture scope source
  case rewritten of
    ScopedExpression _ (DeclarationBranchApplication _ [block, yielded]) -> do
      assertEqual "the block slot contains both declarations"
        2 (length (expressionChildren block))
      assertEqual "the yield occupies its own slot" (ref "this") yielded
    actual -> assertFailure ("unexpected capture slots: " <> show actual)
  decoded <- expectRight (parseDatraAstLocatedWithSourceName
    "capture-slots.ast" (renderExpression rewritten))
  mapM_ (assertMembers scope) [rewritten, locatedValue decoded]
  oneLine <- rewriteFixture scope "datra.(begin x := \"ok\" yield this)"
  oneLineValue <- expectRight (executeExpressionInScope scope oneLine)
  assertEqual "the block keeps the declaration before an inline yield"
    (Right "\"ok\"") (namedAccessValue oneLineValue "x" >>= canonicalValueText)
  omittedBlock <- rewriteFixture scope "datra.(begin yield \"scalar\")"
  case (rewritten, omittedBlock) of
    ( ScopedExpression _ (DeclarationBranchApplication supplied _)
      , ScopedExpression _ (DeclarationBranchApplication omitted [AtlasMap [], result])
      ) -> do
        assertEqual "omitting the native block retains the same branch" supplied omitted
        assertEqual "the omitted slot contains an empty map before the yield"
          (AsciiStringLiteral "scalar") result
    _ -> assertFailure ("expected the same native branch with an empty block: " <> show omittedBlock)
  omittedValue <- expectRight (executeExpressionInScope scope omittedBlock)
  assertEqual "the absent block alternative yields its one capture"
    (Right "\"scalar\"") (canonicalValueText omittedValue)
  where
    source = unlines
      [ "datra.("
      , "    begin"
      , "        x := \"a\""
      , "        y := \"b\""
      , "    yield this"
      , ")"
      ]
    rewriteFixture scope fixture = do
      raw <- expectRight (parseDatraRawLocatedWithSourceName "capture-slots" fixture)
      expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
    assertMembers scope expressionValue = do
      value <- expectRight (executeExpressionInScope scope expressionValue)
      assertEqual "the block exports x" (Right "\"a\"")
        (namedAccessValue value "x" >>= canonicalValueText)
      assertEqual "the block exports y" (Right "\"b\"")
        (namedAccessValue value "y" >>= canonicalValueText)
    expectRight outcome = either (fail . show) pure outcome

testForwardedCaptureLexicalSelection :: IO ()
testForwardedCaptureLexicalSelection = do
  host <- expectRight datraDeclaration
  let provider = extendDependentDeclarations [host] rootScope
      carried = DeclarationExpression ((valueRule "forwarded")
        { dependentDeclarationImplementation = AsciiStringLiteral "retained" })
      capture = DependentDeclarationBinding
        (literalIdentifierExpression (SimpleIdentifierString "input")) []
        (BoundDeclarationSyntax provider carried)
      captureScope = extendDependentDeclarations [capture] provider
      possibleShadow = (valueRule "unused")
        { dependentDeclarationHead = IdentifierExpressionBody (StringTemplate
            (StringTemplateInterpolation (AsciiStringLiteral "in") :|
              [StringTemplateInterpolation (ValuedNaturalRange 2 3)])) }
      nonmatching = extendDependentDeclarations
        [sourceDependentDeclarationBinding possibleShadow] captureScope
      matching = extendDependentDeclarations
        [evaluatedDependentDeclaration "input" (naturalValue 99)] captureScope
  raw <- expectRight (parseDatraRawLocatedWithSourceName "forwarding"
    "datra@(begin yield this)")
  rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator provider (locatedValue raw))
  invocation <- case rewritten of
    DeclarationBranchApplication reference [AtlasMap [], yielded] ->
      pure (DeclarationBranchApplication reference [ref "input", yielded])
    _ -> fail ("expected the native begin branch, got " <> renderExpression rewritten)
  decoded <- expectRight (parseDatraAstLocatedWithSourceName "forwarding.ast"
    (renderExpression invocation))
  mapM_ (\expression -> do
    result <- expectRight (executeExpressionInScope nonmatching expression)
    assertEqual "a refuted nearer template leaves the original capture visible"
      (Right "\"retained\"") (namedAccessValue result "forwarded" >>= canonicalValueText)
    case executeExpressionInScope matching expression of
      Left failure -> assertEqual "a proved nearer binding shadows the capture"
        (FunctionEvaluationFailed NoApplicableFunctionAlternative) failure
      Right _ -> assertFailure "a shadowed capture reached the native branch")
    [invocation, locatedValue decoded]
  where
    expectRight result = either (fail . show) pure result

capturedInputNames :: EvaluatedExpressionBlock -> [Maybe SimpleIdentifierString]
capturedInputNames = map (literalIdentifierName . dependentDeclarationBindingHead . scopedDeclarationBinding)
  . evaluatedExpressionBlockInputs

testNestedHostBlockProvider :: IO ()
testNestedHostBlockProvider = do
  host <- expectRight datraDeclaration
  shadow <- expectRight (asciiStringValue "caller shadow")
  let scope = extendDependentDeclarations [host] rootScope
      caller = extendDependentDeclarations
        [evaluatedDependentDeclaration "datra" shadow] rootScope
  assertFixture scope caller "(begin" [] 1
  assertFixture scope caller "datra.(begin" [SimpleIdentifierString "datra"] 0
  where
    assertFixture scope caller opener names providers = do
      let fixture = unlines
            [ "datra.("
            , "    begin"
            , "        x := \"outer value\""
            , "    yield " <> opener
            , "        y := \"unused\""
            , "    yield x)"
            , ")"
            ]
      raw <- expectRight (parseDatraRawLocatedWithSourceName "nested-host" fixture)
      rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
      decoded <- expectRight (parseDatraAstLocatedWithSourceName
        "nested-host.ast" (renderExpression rewritten))
      mapM_ (assertNested scope caller names providers) [rewritten, locatedValue decoded]
    assertNested scope caller names providers expressionValue = do
      constructed <- expectRight (evaluateExpressionInScope scope expressionValue)
      outer <- expectBlock constructed
      assertEqual "explicit lexical roots are retained as evaluated declarations"
        (map Just names) (capturedInputNames outer)
      assertEqual "an enclosing provider is retained as a complete group"
        providers (length (evaluatedExpressionBlockProviders outer))
      completed <- expectRight (executeExpressionBlock caller [] outer)
      inner <- expectBlock (blockExecutionValue completed)
      result <- expectRight (executeExpressionBlock caller [] inner)
      assertEqual "the inner block runs only at its own execution boundary"
        (Right "\"outer value\"") (canonicalValueText (blockExecutionValue result))
    expectBlock value = maybe (fail "expected an expression block") pure
      (interpretedExpressionBlock value)
    expectRight outcome = either (fail . show) pure outcome

testProviderQualifiedBlock :: IO ()
testProviderQualifiedBlock = do
  host <- expectRight datraDeclaration
  emptyProvider <- expectRight
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "empty-provider") [])
  let scope = extendDependentDeclarations
        [host, evaluatedDependentDeclaration "empty" emptyProvider] rootScope
      caller = extendDependentDeclarations
        [evaluatedDependentDeclaration "datra" (naturalValue 99)] rootScope
      source = unlines
        [ "datra@(begin"
        , "    _Expr := \"caller binding\""
        , "yield datra@(begin yield _Expr))"
        ]
  raw <- expectRight (parseDatraRawLocatedWithSourceName "provider-qualification" source)
  rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
  case rewritten of
    DeclarationBranchApplication reference _ ->
      assertEqual "the branch retains its explicit provider"
        (Just (CallerProvider (ref "datra"))) (declarationReferenceProvider reference)
    _ -> assertFailure ("expected a qualified branch application, got " <> show rewritten)
  let canonical = renderExpression rewritten
  assertBool "the AST uses the @ operator for provider identity" ("(@" `isPrefixOf` canonical)
  decoded <- expectRight (parseDatraAstLocatedWithSourceName "provider-qualification.ast" canonical)
  mapM_ (\expression -> do
    outer <- expectRight (evaluateExpressionInScope scope expression) >>= expectBlock
    assertEqual "the nested provider is retained once"
      [Just (SimpleIdentifierString "datra")] (capturedInputNames outer)
    inner <- expectRight (executeExpressionBlock caller [] outer)
      >>= expectBlock . blockExecutionValue
    completed <- expectRight (executeExpressionBlock caller [] inner)
    assertEqual "the capture sees the caller's binding despite a host member with the same name"
      (Right "\"caller binding\"") (canonicalValueText (blockExecutionValue completed)))
    [rewritten, locatedValue decoded]
  unmatched <- expectRight (parseDatraRawLocatedWithSourceName "provider-qualification"
    "datra.(empty@(begin yield \"ambient form\"))")
  case rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue unmatched) of
    Left (ScopedSourceOpenFailed (IdentifierReference (SimpleIdentifierString "empty"))
        (FunctionEvaluationFailed NoApplicableFunctionAlternative)) -> pure ()
    _ -> assertFailure "a missing provider branch must not select the ambient begin rule"
  where
    expectBlock value = maybe (fail "expected an expression block") pure
      (interpretedExpressionBlock value)
    expectRight result = either (fail . show) pure result

testProviderQualifiedContextualDepth :: IO ()
testProviderQualifiedContextualDepth = do
  host <- expectRight datraDeclaration
  let contextual = extendConstantContextualScope ContextualIt (naturalValue 33)
        (extendConstantContextualScope ContextualIt (naturalValue 22)
          (extendConstantContextualScope ContextualThis (naturalValue 11) rootScope))
      scope = extendDependentDeclarations [host] contextual
      testDepth role expected = do
        let source = ProviderQualifiedExpression (ref "datra") (SyntaxBoundary
              (UnresolvedApplication [ref "begin", ref "yield", contextualAccessAt role 1]))
        rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope source)
        decoded <- expectRight (parseDatraAstLocatedWithSourceName "provider-depth.ast"
          (renderExpression rewritten))
        mapM_ (\expression -> do
          value <- expectRight (executeExpressionInScope scope expression)
          assertEqual "qualification preserves the caller's contextual depth"
            (Right expected) (canonicalValueText value)) [rewritten, locatedValue decoded]
  testDepth ContextualThis "11"
  testDepth ContextualIt "22"
  where
    expectRight result = either (fail . show) pure result

testQualifiedBranchWithSameHeadOpen :: IO ()
testQualifiedBranchWithSameHeadOpen = do
  host <- expectRight datraDeclaration
  provider <- case dependentDeclarationBindingImplementation host of
    EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue value) ->
      pure value
    _ -> fail "expected the evaluated Datra host input"
  members <- declarationGroupMembers <$> expectRight (dependentDeclarationsForValue provider)
  sameHead <- expectRight (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "other")
    (map (replaceNative . scopedDeclarationBinding) members))
  let scope = extendDependentDeclarations
        [host, evaluatedDependentDeclaration "other" sameHead] rootScope
  raw <- expectRight (parseDatraRawLocatedWithSourceName
    "same-head-provider" "other.(datra@(begin yield \"selected\"))")
  rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
  decoded <- expectRight (parseDatraAstLocatedWithSourceName "same-head-provider.ast"
    (renderExpression rewritten))
  result <- expectRight (executeExpressionInScope scope (locatedValue decoded))
  assertEqual "the explicitly selected callee survives another open with the same head"
    (Right "\"selected\"") (canonicalValueText result)
  current <- router "inner-router" provider
  outer <- expectRight (dependentDeclarationFamilyValueForBindings
    (moduleEvaluationIdentity "outer-open")
    (evaluatedDependentDeclaration "routing" current
      : map (replaceNative . scopedDeclarationBinding) members))
  routing <- router "outer-router" outer
  let routingScope = extendDependentDeclarations
        [evaluatedDependentDeclaration "routing" routing] rootScope
  shadowed <- expectRight (parseDatraRawLocatedWithSourceName
    "same-source-provider"
    "(routing.current).((routing.current)@(begin yield \"computed\"))")
  selected <- expectRight (rewriteStandaloneSyntax syntaxEvaluator routingScope (locatedValue shadowed))
  canonical <- expectRight (parseDatraAstLocatedWithSourceName "same-source-provider.ast"
    (renderExpression selected))
  mapM_ (assertComputedProvider routingScope) [selected, locatedValue canonical]
  decoy <- router "decoy-router" sameHead
  retainedHost <- expectRight (dependentDeclarationFamilyValueForBindings
    (moduleEvaluationIdentity "retained-host")
    (evaluatedDependentDeclaration "routing" decoy : map scopedDeclarationBinding members))
  computed <- router "computed-router" retainedHost
  let computedScope = extendDependentDeclarations
        [evaluatedDependentDeclaration "routing" computed] rootScope
      blockSource = "(routing.current).(begin yield (begin yield \"retained\"))"
  delayed <- expectRight (parseDatraRawLocatedWithSourceName "retained-provider" blockSource)
  prepared <- expectRight (rewriteStandaloneSyntax syntaxEvaluator computedScope (locatedValue delayed))
  decodedBlock <- expectRight (parseDatraAstLocatedWithSourceName "retained-provider.ast"
    (renderExpression prepared))
  mapM_ (assertRetainedProvider computedScope) [prepared, locatedValue decodedBlock]
  case prepared of
    ScopedExpression source (DeclarationBranchApplication _ [_, yielded]) -> do
      let function = ScopedExpression source (FunctionBody [] yielded)
      portable <- expectRight (parseDatraAstLocatedWithSourceName "provider-function.ast"
        (renderExpression function))
      mapM_ (assertFunctionProvider computedScope) [function, locatedValue portable]
    _ -> assertFailure "expected the computed open to contain the selected begin application"
  where
    router identity value = expectRight (dependentDeclarationFamilyValueForBindings
      (moduleEvaluationIdentity identity) [evaluatedDependentDeclaration "current" value])
    assertComputedProvider scope expressionValue = do
      result <- expectRight (executeExpressionInScope scope expressionValue)
      assertEqual "the qualified computation resolves its caller's routing declaration"
        (Right "\"computed\"") (canonicalValueText result)
    assertRetainedProvider scope expressionValue = do
      outer <- expectRight (evaluateExpressionInScope scope expressionValue) >>= expectBlock
      assertEqual "the closure keeps only the opened provider group"
        (0, 1) (length (evaluatedExpressionBlockInputs outer),
          length (evaluatedExpressionBlockProviders outer))
      inner <- expectRight (executeExpressionBlock rootScope [] outer)
        >>= expectBlock . blockExecutionValue
      result <- expectRight (executeExpressionBlock rootScope [] inner)
      assertEqual "the delayed branch uses the already opened provider"
        (Right "\"retained\"") (canonicalValueText (blockExecutionValue result))
    assertFunctionProvider scope expressionValue = do
      function <- expectRight (evaluateExpressionInScope scope expressionValue)
      case canonicalValueText function of
        Left (TemporaryCanonicalPresentationUnavailable _) -> pure ()
        _ -> assertFailure "a function with a runtime-only provider claimed a canonical value form"
      result <- expectRight (executeExpressionInScope scope (FunctionApplication expressionValue (natural 0)))
      assertEqual "the function retains its lexical provider when invoked"
        (Right "\"retained\"") (canonicalValueText result)
    expectBlock value = maybe (fail "expected an expression block") pure
      (interpretedExpressionBlock value)
    replaceNative binding = case dependentDeclarationBindingImplementation binding of
      EvaluatedDependentDeclarationImplementation NativeDependentDeclarationHook {} ->
        binding { dependentDeclarationBindingImplementation =
          EvaluatedDependentDeclarationImplementation
            (InterpretedDependentDeclarationValue (naturalValue 99)) }
      _ -> binding
    expectRight outcome = either (fail . show) pure outcome

testHostModuleBlockProvider :: IO ()
testHostModuleBlockProvider = do
  host <- expectRight "load host" datraDeclaration
  let scope = extendDependentDeclarations [host] rootScope
      fixture = unlines
        [ "datra.("
        , "    begin"
        , "        Std := (begin"
        , "            member := \"exported\""
        , "            later := (begin yield \"nested result\")"
        , "        yield this)"
        , "    yield this"
        , ")"
        ]
  raw <- expectRight "parse module" (parseDatraRawLocatedWithSourceName "provider.std" fixture)
  rewritten <- expectRight "rewrite module" (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
  outer <- expectRight "execute outer block"
    (executeExpressionInScope scope rewritten)
  nested <- expectRight "select Std" (namedAccessValue outer "Std")
  case interpretedExpressionBlock nested of
    Nothing -> assertFailure "Std did not retain its inner block"
    Just inner -> do
      innerResult <- expectRight "execute Std" (executeExpressionBlock scope [] inner)
      assertEqual "Std exposes its local declaration" (Right "\"exported\"")
        (namedAccessValue (blockExecutionValue innerResult) "member" >>= canonicalValueText)
  let source = ModuleSource "provider.std" rewritten
  unqualified <- expectRight "prepare unqualified module" (prepareModule UnqualifiedModuleImport scope source)
  qualified <- expectRight "prepare qualified module" (prepareModule QualifiedModuleImport scope source)
  let evaluateExport prepared =
        evaluateExpressionInScope (installPreparedModules (PreparedModules [prepared]) rootScope)
      exported prepared expressionValue =
        evaluateExport prepared expressionValue >>= canonicalValueText
      qualifiedMember = ScopedExpression (ref "Std") . ref
  assertEqual "unqualified import executes the retained Std block"
    (Right "\"exported\"") (exported unqualified (ref "member"))
  assertEqual "qualified import preserves the outer declaration"
    (Right "\"exported\"") (exported qualified (qualifiedMember "member"))
  mapM_ (\(prepared, member) -> do
    pending <- expectRight "select nested block" (evaluateExport prepared member)
    block <- maybe (fail "module preparation executed the nested block") pure
      (interpretedExpressionBlock pending)
    completed <- expectRight "explicitly execute nested block"
      (executeExpressionBlock rootScope [] block)
    assertEqual "nested block yields only on explicit execution"
      (Right "\"nested result\"") (canonicalValueText (blockExecutionValue completed)))
    [(unqualified, ref "later"), (qualified, qualifiedMember "later")]
  where
    expectRight stage outcome = either (fail . ((stage <> " failed with ") <>) . show) pure outcome

testDelegatedBlockCapture :: IO ()
testDelegatedBlockCapture = do
  host <- expectRight "load host" datraDeclaration
  let scope = extendDependentDeclarations [host] rootScope
      fixture body = unlines
        ([ "datra.("
         , "    begin"
         , "        `do %(_b : _Block?) yield %(_e : _Expr)` := begin _b yield _e"
         ] <> body <> [")"])
      delegate yielded = fixture
        [ "    yield (do"
        , "        x := \"forwarded\""
        , "    yield " <> yielded <> ")"
        ]
      run source check = do
        raw <- expectRight "parse delegate" (parseDatraRawLocatedWithSourceName "delegate" source)
        rewritten <- expectRight "rewrite delegate"
          (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
        case rewritten of
          ScopedExpression _ (DeclarationBranchApplication _ [entry, _])
            | Just declaration <- singleDeclaration entry
            , DeclarationBranchApplication _ [block, yieldValue] <-
                dependentDeclarationImplementation declaration ->
                  assertEqual "rewrite preserves the selected host call in the implementation"
                    [ref "_b", ref "_e"] [block, yieldValue]
          _ -> assertFailure ("expected a structurally rewritten delegate, got " <> renderExpression rewritten)
        decoded <- expectRight "decode delegate AST" (parseDatraAstLocatedWithSourceName
          "delegate.ast" (renderExpression rewritten))
        mapM_ (\(origin, expression) -> expectRight ("execute " <> origin <> " outer block")
          (executeExpressionInScope scope expression) >>= check)
          [("rewritten", rewritten), ("canonical", locatedValue decoded)]
  run (fixture ["    yield \"unused\""]) $ \value ->
    assertEqual "an unused delegate does not run its implementation"
      (Right "\"unused\"") (canonicalValueText value)
  run (delegate "x") $ \value -> do
    yielded <- executeBlock scope value
    assertEqual "the forwarded declarations bind inside the forwarded yield"
      (Right "\"forwarded\"") (canonicalValueText yielded)
  mapM_ (\invocation -> run (fixture ["    yield (" <> invocation <> ")"]) $ \value -> do
    yielded <- executeBlock scope value
    assertEqual "an omitted or written empty block forwards through the same named slot"
      (Right "\"empty\"") (canonicalValueText yielded))
    ["do yield \"empty\"", "do () yield \"empty\""]
  run (delegate "(begin yield x)") $ \value -> do
    yieldedBlock <- executeBlock scope value
    yielded <- executeBlock scope yieldedBlock
    assertEqual "a block-producing expression remains a block until executed"
      (Right "\"forwarded\"") (canonicalValueText yielded)
  where
    singleDeclaration (AtlasMap [entry]) = singleDeclaration entry
    singleDeclaration (MapSequence [entry]) = singleDeclaration entry
    singleDeclaration (SyntaxBoundary entry) = singleDeclaration entry
    singleDeclaration entry = dependentDeclaration entry
    executeBlock scope value = do
      inner <- maybe (fail "delegate did not produce an expression block") pure
        (interpretedExpressionBlock value)
      blockExecutionValue <$> expectRight "execute delegated block"
        (executeExpressionBlock scope [] inner)
    expectRight stage = either (\failure -> fail (stage <> " failed with " <> show failure)) pure

testUnnamedOptionalBlockCapture :: IO ()
testUnnamedOptionalBlockCapture = do
  host <- expectRight datraDeclaration
  let scope = extendDependentDeclarations [host] rootScope
      fixture call = unlines
        ([ "datra.("
         , "    begin"
         , "        `fixture %(_Block?) yield %(_value : _Expr)` := \"accepted\""
         ] <> call <> [")"])
      run call = do
        raw <- expectRight (parseDatraRawLocatedWithSourceName "optional-slot" (fixture call))
        rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
        decoded <- expectRight (parseDatraAstLocatedWithSourceName "optional-slot.ast"
          (renderExpression rewritten))
        sourceBlock <- verify scope rewritten
        canonicalBlock <- verify scope (locatedValue decoded)
        assertEqual "canonical execution preserves the block slot"
          (normalizeExpression sourceBlock) (normalizeExpression canonicalBlock)
        pure sourceBlock
  absent <- run ["    yield (fixture yield \"argument\")"]
  explicitEmpty <- run ["    yield (fixture () yield \"argument\")"]
  supplied <- run
    [ "    yield (fixture"
    , "        member := \"present\""
    , "        other := \"also present\""
    , "    yield \"argument\")"
    ]
  assertEqual "an omitted block is an empty map" (AtlasMap []) absent
  assertEqual "written emptiness uses the same slot" absent explicitEmpty
  assertEqual "both declarations stay inside the first slot" 2 (length (expressionChildren supplied))
  where
    verify scope expression = case expression of
      ScopedExpression _ (DeclarationBranchApplication _
          [_, DeclarationBranchApplication reference [block, AsciiStringLiteral "argument"]]) -> do
        assertEqual "the same branch consumes both slots" 0 (declarationReferenceBranch reference)
        value <- expectRight (executeExpressionInScope scope expression)
        assertEqual "the declaration implementation is selected"
          (Right "\"accepted\"") (canonicalValueText value)
        pure block
      _ -> fail ("expected the block and result captures, got " <> renderExpression expression)
    expectRight outcome = either (fail . show) pure outcome

assertRewritten :: String -> Expression -> Expression -> IO ()
assertRewritten description source expected =
  case rewriteTestSyntax stackTestType rootScope source of
    Left failure -> assertFailure
      (description <> " failed: " <> show failure)
    Right actual -> assertEqual description expected actual

rewriteTestSyntax
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteTestSyntax evaluate = rewriteStandaloneSyntax SyntaxEvaluator
  { observeSyntaxExpression = evaluate
  , observeSyntaxTarget = \scope _ _ -> evaluate scope
  , invokeSyntaxBranch = \scope _ expressionValue _ -> evaluate scope expressionValue
  }

stackTestType
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
stackTestType _ _ = Right anyTypeValue

publishDependentDeclaration :: Expression -> Scope -> Maybe Scope
publishDependentDeclaration expressionValue scope = do
  declaration <- dependentDeclaration expressionValue
  let (allocated, occurrenceAt) = reserveDeclarationOccurrences 1 scope
  pure (publishDeclaration (DeclarationPublication (occurrenceAt 0) declaration) allocated)

syntaxRule
  :: [DeclarationModifier]
  -> String
  -> DependentDeclaration Expression Expression
syntaxRule modifiers name = DependentDeclaration
  { dependentDeclarationHead = IdentifierExpressionBody
      (testStringTemplate
        [ templateLiteral (name <> " ")
        , StringTemplateInterpolation (natural 1)
        ])
  , dependentDeclarationModifierApplications = modifiers
  , dependentDeclarationImplementation = natural 0
  }

captureContinuationRule
  :: String
  -> String
  -> DependentDeclaration Expression Expression
captureContinuationRule name target =
  captureContinuationRuleWithYieldTarget name target "_Expr"

captureContinuationRuleWithYieldTarget
  :: String
  -> String
  -> String
  -> DependentDeclaration Expression Expression
captureContinuationRuleWithYieldTarget name target yieldTarget =
  DependentDeclaration
  { dependentDeclarationHead = IdentifierExpressionBody
      (testStringTemplate
        [ templateLiteral (name <> " ")
        , StringTemplateInterpolation
            (DependentArgument
              (literalIdentifierExpression (SimpleIdentifierString "_b"))
              (Just (ref target)))
        , templateLiteral " yield "
        , StringTemplateInterpolation (ref yieldTarget)
        ])
  , dependentDeclarationModifierApplications = []
  , dependentDeclarationImplementation = natural 0
  }

captureContinuationCall
  :: DependentDeclaration Expression Expression
  -> Expression
  -> Expression
  -> Expression
captureContinuationCall declaration captured yielded =
  case dependentDeclarationBranches declaration of
    branch : _ ->
      let literalHead = case dependentDeclarationBranchTemplate branch of
            StringTemplateInterpolation (AsciiStringLiteral name) :| _ -> name
            _ -> error "capture continuation rule has no literal head"
          ruleName = takeWhile (/= ' ') literalHead
      in UnresolvedApplication
        [ ref ruleName
        , captured
        , ref "yield"
        , yielded
        ]
    [] -> error "capture continuation rule produced no branch"

deferredCaptureRule
  :: String
  -> [String]
  -> DependentDeclaration Expression Expression
deferredCaptureRule name targets = DependentDeclaration
  { dependentDeclarationHead = IdentifierExpressionBody
      (testStringTemplate (templateLiteral (name <> " ") : slots targets))
  , dependentDeclarationModifierApplications = []
  , dependentDeclarationImplementation = natural 0
  }
  where
    slots [] = []
    slots [target] = [StringTemplateInterpolation (ref target)]
    slots (target : remaining) =
      StringTemplateInterpolation (ref target)
        : templateLiteral " then "
        : slots remaining

deferredCaptureCall :: String -> [Expression] -> Expression
deferredCaptureCall name captures =
  UnresolvedApplication (ref name : operands captures)
  where
    operands [] = []
    operands [capture] = [capture]
    operands (capture : remaining) =
      capture : ref "then" : operands remaining

valueRule :: String -> DependentDeclaration Expression Expression
valueRule name = DependentDeclaration
  { dependentDeclarationHead = literalIdentifierExpression
      (SimpleIdentifierString name)
  , dependentDeclarationModifierApplications = []
  , dependentDeclarationImplementation = natural 0
  }

evaluatedSyntaxRule
  :: DependentDeclaration Expression implementation
  -> DependentDeclarationBinding
evaluatedSyntaxRule declaration = DependentDeclarationBinding
  { dependentDeclarationBindingHead = dependentDeclarationHead declaration
  , dependentDeclarationBindingModifiers =
      dependentDeclarationModifierApplications declaration
  , dependentDeclarationBindingImplementation =
      EvaluatedDependentDeclarationImplementation
        (InterpretedDependentDeclarationValue anyTypeValue)
  }

rawSyntaxCall :: String -> Expression -> Expression
rawSyntaxCall name argument = UnresolvedApplication [ref name, argument]

ordinaryCall :: String -> Expression -> Expression
ordinaryCall name argument = FunctionApplication (ref name) argument

declaredSyntaxCall
  :: DependentDeclaration Expression Expression
  -> Expression
  -> Expression
declaredSyntaxCall declaration argument =
  declaredSyntaxCallWithCaptures declaration [argument]

openedSyntaxCall
  :: DeclarationBranchProvider Expression
  -> DependentDeclaration Expression Expression
  -> Expression
  -> Expression
openedSyntaxCall provider declaration argument = DeclarationBranchApplication
  (DeclarationBranchReference (dependentDeclarationHead declaration) 0 (Just provider))
  [argument]

declaredSyntaxCallWithCaptures
  :: DependentDeclaration Expression Expression
  -> [Expression]
  -> Expression
declaredSyntaxCallWithCaptures declaration = DeclarationBranchApplication
  (DeclarationBranchReference (dependentDeclarationHead declaration) 0 Nothing)

testStringTemplateParsing :: IO ()
testStringTemplateParsing = do
  assertTemplateParsed
    "quoted templates retain literal text around shared simple interpolation"
    "\"before %value after\""
    (testStringTemplate
      [ templateLiteral "before "
      , StringTemplateInterpolation (ref "value")
      , templateLiteral " after"
      ])
  assertTemplateParsed
    "quoted templates use the shared compound-interpolation parser"
    "\"sum: %(2 + 3)\""
    (testStringTemplate
      [ templateLiteral "sum: "
      , StringTemplateInterpolation
          (Addition (ref "2") (ref "3"))
      ])
  assertTemplateParsed
    "quoted-template escapes remain literal text"
    "\"\\%%value\""
    (testStringTemplate
      [ templateLiteral "%"
      , StringTemplateInterpolation (ref "value")
      ])

testLiteralTemplateParsing :: IO ()
testLiteralTemplateParsing = do
  assertTemplateParsed
    "literal-template sequences lower to string-federation branches"
    "`do %_Block? yield %_Expr`"
    (identifierTemplate
      [ [literal "do", space, capture "_Block", space,
          literal "yield", space, capture "_Expr"]
      , [literal "do", space, literal "yield", space, capture "_Expr"]
      ])
  assertTemplateParsed
    "literal-template alternatives reuse the ordinary string federation"
    "`verify %_Expr | hard %_Expr`"
    (identifierTemplate
      [ [literal "verify", space, capture "_Expr"]
      , [literal "hard", space, capture "_Expr"]
      ])
  assertTemplateParsed
    "literal-template groups preserve exact spaces in every branch"
    "`if %Bool then %_Expr (else %(_fallback : _Expr))?`"
    (identifierTemplate
      [ [ literal "if", space, capture "Bool", space, literal "then"
        , space, capture "_Expr", space, literal "else", space
        , StringTemplateInterpolation
            (AST.dependentArgumentType "_fallback" (ref "_Expr"))
        ]
      , [ literal "if", space, capture "Bool", space, literal "then"
        , space, capture "_Expr"
        ]
      ])
  assertTemplateParsed
    "literal-template symbolic components share string literal content"
    "`%Nat + %Nat`"
    (identifierTemplate
      [[capture "Nat", space, literal "+", space, capture "Nat"]])
  where
    identifierTemplate (first : remaining) = IdentifierExpression
      (foldl EitherType (stringBranch first) (map stringBranch remaining))
    identifierTemplate [] = error "test identifier template must be nonempty"
    stringBranch = testStringTemplate . foldr prepend []
    prepend
        (StringTemplateInterpolation (AsciiStringLiteral prefix))
        (StringTemplateInterpolation (AsciiStringLiteral suffix) : remaining) =
      StringTemplateInterpolation
        (AsciiStringLiteral (prefix <> suffix)) : remaining
    prepend part remaining = part : remaining
    literal = StringTemplateInterpolation . AsciiStringLiteral
    space = literal sourceSpace
    capture = StringTemplateInterpolation . ref

assertTemplateParsed :: String -> String -> Expression -> IO ()
assertTemplateParsed label source expected =
  case parseSourceExpression source of
    Left failure -> assertFailure
      (label <> ": unexpected parse failure: " <> renderParseFailure failure)
    Right actual -> assertEqual label expected actual

testLiteralTemplateDiagnostics :: IO ()
testLiteralTemplateDiagnostics = do
  assertTemplateFailure MixedTemplateLiteral "`do+yield`"
  mapM_ (assertTemplateFailure InvalidLiteralTemplateSpacing)
    [ "` do %_Expr`"
    , "`do  %_Expr`"
    , "`do\t%_Expr`"
    , "`do\n%_Expr`"
    , "`do %_Expr `"
    , "`do%_Expr`"
    ]
  mapM_ (assertTemplateFailure NullableLiteralTemplate)
    [ "`(whatever)?`"
    , "`a? b?`"
    , "`a | b?`"
    ]
  where
    assertTemplateFailure expected source =
      case parseSourceExpression source of
        Left (DatraLiteralTemplateParseFailure actual) ->
          assertEqual source expected actual
        Left failure -> assertFailure
          (source <> ": wrong parse failure: " <> renderParseFailure failure)
        Right actual -> assertFailure
          (source <> ": unexpectedly parsed as " <> show actual)

testRenamedArgumentConcepts :: IO ()
testRenamedArgumentConcepts = do
  assertParsed "dependent argument source form"
    "value : Int"
    (AST.dependentArgumentType "value" (ref "Int"))
  assertParsed "argumentative map source form"
    "{value : Int; 2}"
    (ArgumentativeMap
      [ AST.dependentArgumentType "value" (ref "Int")
      , natural 2
      ])

testDependentCommentSyntax :: IO ()
testDependentCommentSyntax = do
  let source = "(123 #this is a comment)"
  case parseDatraRawLocatedWithSourceName testSourceName source of
    Right (Located _ actual) -> assertEqual
      "the enclosing parenthesized boundary owns the comment extent"
      (SyntaxBoundary (ref "123"))
      actual
    Left failure -> assertFailure (renderParseFailure failure)
  parsedComment <- parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    NoStandardLibrary emptyPreparedModules testSourceName source
  case parsedComment of
    Right (Located _ actual) -> assertEqual
      "the first dependent rule reduces the comment member before later syntax"
      (ref "123")
      actual
    Left failure -> assertFailure (renderParseFailure failure)
  parsedLineComment <-
    parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
      NoStandardLibrary emptyPreparedModules testSourceName
      "(left # ignored to the line boundary\nright)"
  case parsedLineComment of
    Right (Located _ actual) -> assertEqual
      "a newline ends only the comment member"
      (ref "left" <:> ref "right")
      actual
    Left failure -> assertFailure (renderParseFailure failure)
  parsedOperatorComment <-
    parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
      NoStandardLibrary emptyPreparedModules testSourceName
      "(value # if and or not + ~> !!!)"
  case parsedOperatorComment of
    Right (Located _ actual) -> assertEqual
      "comment syntax has precedence over every spelling in its remainder"
      (ref "value")
      actual
    Left failure -> assertFailure (renderParseFailure failure)
  assertSameRaw "an earlier opening parenthesis leaves the close inside the comment"
    "(left\nright # ) ignored\nkept)" "(left\nright\nkept)"
  assertSameRaw "each nested group uses the line of its own opener"
    "(outer\n(inner # close the inner group) # ) inside the outer comment\nkept)"
    "(outer\n(inner)\nkept)"
  assertSameRaw "physical newlines in operator continuations still move the comment to another line"
    "(2 +\n3 # ) ignored\n)" "(2 +\n3\n)"
  assertSameRaw "an operator awaiting its operand ignores a later-line closing parenthesis in a comment"
    "(\n2 + # ) ignored\n3\n)" "(\n2 +\n3\n)"
  case parseRaw "(2 + # there is no right operand)\n3" of
    Left _ -> pure ()
    Right actual -> assertFailure ("an operator continued past its own group: " <> show actual)
  assertSameRaw "an opener on the same line leaves its closer for the following operator"
    "(left # stop here) + right" "(left) + right"
  assertSameRaw "braces and brackets stay inside line comments"
    "{item # } ignored\n}; entries[1 # ] ignored\n]" "{item\n}; entries[1\n]"
  assertSameRaw "CRLF moves the comment to a new physical line"
    "(left\r\nright # ) ignored\r\n)" "(left\r\nright\r\n)"
  assertSameRaw "a root comment consumes a closing parenthesis at EOF"
    "left # ) ignored" "left"
  case parseRaw "(left\nright # ) ignored at EOF" of
    Left _ -> pure ()
    Right actual -> assertFailure ("a commented close ended the group: " <> show actual)
  assertSameRaw "a multiline compound interpolation keeps a later-line closer in the comment"
    "\"a%(\n2 # ) ignored\n)b\""
    "\"a%(\n2\n)b\""
  assertSameRaw "same-line interpolation resumes string text after its close"
    "\"a%(2 # ignored)b\"" "\"a%(2)b\""
  assertSameRaw "a quoted text comment stays in string mode to the closing quote"
    "\"a# ) ignored\"" "\"a\""
  where
    parseRaw = fmap locatedValue . parseDatraRawLocatedWithSourceName testSourceName
    assertSameRaw label commented uncommented = do
      expected <- either (fail . renderParseFailure) pure (parseRaw uncommented)
      actual <- either (fail . renderParseFailure) pure (parseRaw commented)
      assertEqual label expected actual

testSyntaxSeparatorElision :: IO ()
testSyntaxSeparatorElision = do
  assertRaw
    "horizontal spacing is parser layout"
    "(left right)"
    (UnresolvedApplication [ref "left", ref "right"])
  assertRaw
    "ordinary application remains left associative"
    "(left middle right)"
    (UnresolvedApplication [ref "left", ref "middle", ref "right"])
  assertRaw
    "line syntax is retained before matching"
    "(left\nright)"
    (UnresolvedApplication [ref "left", LineBreak, ref "right"])
  assertParsedRewrite
    "horizontal syntax introduces application without a unit argument"
    "(left right)"
    (FunctionApplication (ref "left") (ref "right"))
  assertParsedRewrite
    "rewriting preserves ordinary left-associative application"
    "(left middle right)"
    (FunctionApplication
      (FunctionApplication (ref "left") (ref "middle"))
      (ref "right"))
  assertParsedRewrite
    "line syntax introduces a sequence without a unit member"
    "(left\nright)"
    (ref "left" <:> ref "right")
  assertParsedRewrite
    "repeated line syntax produces one flat sequence"
    "(left\nmiddle\nright)"
    (ref "left" <:> ref "middle" <:> ref "right")
  where
    assertRaw label source expected =
      case parseDatraRawLocatedWithSourceName testSourceName source of
        Right (Located _ actual) -> assertEqual label
          (SyntaxBoundary expected)
          actual
        Left failure -> assertFailure (renderParseFailure failure)
    assertParsedRewrite label source expected = do
      result <- parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
        NoStandardLibrary emptyPreparedModules testSourceName source
      case result of
        Right (Located _ actual) -> assertEqual label expected actual
        Left failure -> assertFailure (renderParseFailure failure)

testUnresolvedPostfixSyntax :: IO ()
testUnresolvedPostfixSyntax = do
  let compact = UnresolvedApplication
        [ref "Nat", UnresolvedSyntaxLiteral "++"]
      spaced = compact
      lineSeparated = UnresolvedApplication
        [ref "Nat", LineBreak, UnresolvedSyntaxLiteral "++"]
      punctuated = UnresolvedApplication
        [ref "hello", UnresolvedSyntaxLiteral "!!!!"]
      exact sourceText = LiteralExpressionMatcher
        (LiteralExpressionPattern
          [LiteralExpressionPatternLiteral sourceText])
      structural = LiteralExpressionMatcher
        (LiteralExpressionPattern
          [ LiteralExpressionPatternLiteral "Nat"
          , LiteralExpressionPatternLiteral "++"
          ])
      identifierApplication = IdentifierApplicationMatcher
        (IdentifierApplicationPattern
          (ref "Nat")
          AnyExpressionCapture)
  assertRaw "numeric-looking heads remain identifiers before declarations"
    "(2++)"
    (UnresolvedApplication [ref "2", UnresolvedSyntaxLiteral "++"])
  assertRaw "identifier-headed compact postfix syntax remains matchable"
    "(Nat++)" compact
  assertRaw "horizontal spacing does not add an AST operand"
    "(Nat ++)" spaced
  assertRaw "exact syntax is not restricted to a pure identifier"
    "(hello!!!!)" punctuated
  assertBool "insertion uses brackets instead of an infix at sign"
    (isLeft (parseSourceExpression "values @ index"))
  assertRaw "brackets keep a nested insertion together"
    "(values[indices[first]])"
    (MapAccess (ref "values") (MapAccess (ref "indices") (ref "first")))
  assertRaw "the at sign builds the provider-qualification AST"
    "(owner@(phrase))"
    (ProviderQualifiedExpression (ref "owner") (SyntaxBoundary (ref "phrase")))
  assertEqual "source rendering preserves provider qualification"
    "owner@(phrase)"
    (renderSourceExpression (ProviderQualifiedExpression (ref "owner") (ref "phrase")))
  assertRaw "postfix optional stops before a compact sequence separator"
    "(_Block?; _Expr -> _FunctionBody)"
    (FunctionType
      (AtlasMap [OptionalType (ref "_Block"), ref "_Expr"])
      (ref "_FunctionBody"))
  assertRaw "identifier postfix optional stops before a compact separator"
    "({$def?; $val?})"
    (ArgumentativeMap
      [ OptionalType (IdentifierExpression (AsciiStringLiteral "def"))
      , OptionalType (IdentifierExpression (AsciiStringLiteral "val"))
      ])
  assertBool "horizontal layout does not change exact application syntax"
    ( matches (exact "Nat++") compact
      && matches (exact "Nat++") spaced
      && not (matches (exact "Nat++") lineSeparated)
    )
  assertBool "horizontal layout is absent from exact source rendering"
    ( not (matches (exact "Nat ++") spaced)
      && not (matches (exact "Nat ++") compact)
    )
  assertBool "line breaks contribute an exact newline"
    ( matches (exact "Nat\n++") lineSeparated
      && not (matches (exact "Nat\n++") compact)
      && not (matches (exact "Nat\n++") spaced)
    )
  assertBool "exact syntax accepts arbitrary retained punctuation"
    (matches (exact "hello!!!!") punctuated)
  assertBool "literal-expression matching preserves the newline boundary"
    ( matches structural compact
      && matches structural spaced
      && not (matches structural lineSeparated)
    )
  assertBool "identifier application ends at a logical line break"
    ( matches identifierApplication compact
      && not (matches identifierApplication lineSeparated)
    )
  where
    matches rule = not . null
      . matchesFor rule
    assertRaw label source expected =
      case parseDatraRawLocatedWithSourceName testSourceName source of
        Right (Located _ parsed) ->
          assertEqual label (SyntaxBoundary expected) parsed
        Left failure -> assertFailure (renderParseFailure failure)

testStructuralTemplateCaptures :: IO ()
testStructuralTemplateCaptures = do
  grouped <- parseRegion "take (inside end other) end tail"
  let expectedGroup = SyntaxBoundary
        (UnresolvedApplication [ref "inside", ref "end", ref "other"])
      takeRegion = LiteralExpressionMatcher (LiteralExpressionPattern
        [LiteralExpressionPatternLiteral "take ", LiteralExpressionPatternCapture (),
          LiteralExpressionPatternLiteral " end"])
  assertEqual "a delimiter inside a group cannot terminate an outer capture"
    [( [MatchedCapture () expectedGroup ProperCaptureExtent], [ref "tail"] )]
    [ (declarativeMatchCaptures result, declarativeMatchRemaining result)
    | result <- matchesFor takeRegion grouped
    ]
  let fallback = LiteralExpressionMatcher (LiteralExpressionPattern
        [LiteralExpressionPatternLiteral "take ", LiteralExpressionPatternCapture ()])
  assertEqual "the earlier declaration keeps priority over a longer later match"
    [("delimited", [ref "tail"]), ("fallback", [])]
    [ (owner, declarativeMatchRemaining result)
    | (owner, result) <- take 2 (enumerateDeclarativeMatcherSelections
        [("delimited" :: String, takeRegion), ("fallback", fallback)] grouped)
    ]
  let groupedPattern = LiteralExpressionMatcher (LiteralExpressionPattern
        [LiteralExpressionPatternLiteral "take (", LiteralExpressionPatternCapture (),
          LiteralExpressionPatternLiteral ") end"])
  assertEqual "explicit template delimiters own the group around their capture"
    [[MatchedCapture () (UnresolvedApplication [ref "inside", ref "end", ref "other"]) ProperCaptureExtent]]
    (map declarativeMatchCaptures (matchesFor groupedPattern grouped))
  oneLine <- parseRegion "begin x := \"ok\" yield this"
  let beginRegion = LiteralExpressionMatcher (LiteralExpressionPattern
        [LiteralExpressionPatternLiteral "begin ", LiteralExpressionPatternCapture (),
          LiteralExpressionPatternLiteral " yield ", LiteralExpressionPatternCapture ()])
      declaration = MapSpecification (AsciiStringLiteral "ok")
        (DependentArgument (literalIdentifierExpression (SimpleIdentifierString "x")) Nothing)
  assertEqual "a delimiter in an assignment's application spine partitions the declaration and yield"
    [[MatchedCapture () declaration ProperCaptureExtent, MatchedCapture () (ref "this") ProperCaptureExtent]]
    (map declarativeMatchCaptures (matchesFor beginRegion oneLine))
  onOwnLine <- parseRegion "begin\n    x := begin _b yield _e\nyield this"
  let nestedDeclaration = MapSpecification
        (UnresolvedApplication [ref "begin", ref "_b", ref "yield", ref "_e"])
        (DependentArgument (literalIdentifierExpression (SimpleIdentifierString "x")) Nothing)
      wholeDeclarationBeforeYield match = case declarativeMatchCaptures match of
        [MatchedCapture () block _, MatchedCapture () yielded _] ->
          block == nestedDeclaration && yielded == ref "this"
        _ -> False
      onOwnLineMatches = matchesFor beginRegion onOwnLine
  assertBool "a declaration on its own line owns the delimiter in its implementation"
    (not (null onOwnLineMatches) && all wholeDeclarationBeforeYield onOwnLineMatches)
  withoutBlock <- parseRegion "begin yield this"
  let optionalRegion = LiteralExpressionMatcher (LiteralExpressionPattern
        [LiteralExpressionPatternLiteral "begin ", LiteralExpressionPatternLiteral " yield ",
          LiteralExpressionPatternCapture ()])
  assertEqual "adjacent literal segments share the gap of an omitted capture"
    [[MatchedCapture () (ref "this") ProperCaptureExtent]]
    (map declarativeMatchCaptures (matchesFor optionalRegion withoutBlock))
  let wholeRegion = LiteralExpressionMatcher (LiteralExpressionPattern
        [LiteralExpressionPatternLiteral "", LiteralExpressionPatternCapture ()])
  assertEqual "an empty literal does not make a whole capture proper"
    [[MatchedCapture () (ref "this") WholeCaptureExtent]]
    (map declarativeMatchCaptures (matchesFor wholeRegion (ref "this")))
  where
    parseRegion source = locatedValue <$> either (fail . show) pure
      (parseDatraRawLocatedWithSourceName "structural captures" source)

matchesFor :: DeclarativeMatcherPlan capture -> Expression -> [DeclarativeMatch capture]
matchesFor matcher = map snd . enumerateDeclarativeMatcherSelections [((), matcher)]

testGenericAstRepresentation :: IO ()
testGenericAstRepresentation = do
  let binder = GenericBinder
        { genericBinderPosition = 0
        , genericBinderArgument =
            genericArgument GenericProduct "_T" False (ref "IntLimit")
        , genericBinderNames = SimpleIdentifierString "_T" :| []
        }
      declaration = genericIntroduction binder
      reference = ref "_T"
      signature = FunctionTypeExpression
        (FunctionApplication (ref "Args") declaration)
        reference
      rawIntroduction = GenericIntroductionExpression
        (genericArgument GenericSum "T" True AnyType)
  assert "raw generic introductions retain polarity and optional public names"
    (renderSourceExpression rawIntroduction == "^T?")
  assert "resolved function types reconstruct the declaration anchor"
    (renderSourceExpression signature == "(Args (&_T :: IntLimit)) -> _T")
  assert "the bound appears only at its written introduction"
    (expressionChildren signature
      == [FunctionApplication (ref "Args") declaration, reference]
      && expressionChildren declaration == [ref "IntLimit"])
  assert "normalization preserves the ordered generic prefix"
    (normalizeExpression signature == signature)
  assertEqual
    "canonical function AST stores its introductions in the domain"
    "(-> (apply-func (ref $Args) (generic-introduction & (ref $_T) (ref $IntLimit))) (ref $_T))"
    (renderExpression signature)
  assertAstRoundTrip "generic function AST" (renderExpression signature)

testDependentDeclarationModifierProjection :: IO ()
testDependentDeclarationModifierProjection = do
  let declaration = (generatedDeclaration (natural 1))
        { dependentDeclarationModifierApplications =
            [DeclarationVal, DeclarationLet]
        }
  assertBool "let is derived from modifier applications"
    (dependentDeclarationIsLet declaration)
  assertBool "val is derived from modifier applications"
    (dependentDeclarationIsCanonicalValue declaration)
  assertBool "an absent def modifier remains absent"
    (not (dependentDeclarationIsDefinition declaration))

testGenericSourceParsing :: IO ()
testGenericSourceParsing = do
  unowned <- parseGenericSource "&T?"
  case unowned of
    GenericIntroductionExpression introduction ->
      assert "an unowned introduction remains a raw AST node"
        (introduction == genericArgument GenericProduct "T" True AnyType)
    other -> fail ("unexpected raw generic introduction: " <> show other)

  parsed <- parseGenericSource
    "{value? : &T? :: Any} -> T"
  case parsed of
    FunctionWithBinders [binder]
        (ArgumentativeMap
          [DependentArgument
            (IdentifierExpressionBody
              (OptionalType
                (AsciiStringLiteral "value")))
            (Just declaration)])
        reference -> do
      assert "optional generic name is stored on the simple identifier"
        (genericBinderArgument binder
          == genericArgument GenericProduct "T" True (ref "Any"))
      assert "the marked occurrence remains the generic introduction"
        (declaration == genericIntroduction binder)
      assert "the codomain occurrence is an ordinary identifier reference"
        (reference == ref "T")
      assert "optional naming does not wrap the declaration as an optional value"
        (case declaration of OptionalType {} -> False; _ -> True)
    other -> fail ("unexpected optional generic AST: " <> show other)

  privateParsed <- parseGenericSource
    "{Args (&_T :: IntLimit),} -> _T"
  case privateParsed of
    FunctionWithBinders [binder] domain reference -> do
      assert "private generic identifiers retain ordinary privacy spelling"
        (genericBinderArgument binder
          == genericArgument GenericProduct "_T" False (ref "IntLimit"))
      assert "private generic codomain references stay ordinary"
        (reference == ref "_T")
      case prepareFunctionDomain NonEmpty.head [binder] domain of
        PreparedFunctionDomain PreparedArgumentFunctionDomain
            [ PreparedGenericFunctionDomainMember preparedBinder
            , PreparedOrdinaryFunctionDomainMember _
            ] ->
          assert "argument domains expose generic binders as real prefix members"
            (preparedBinder == binder)
        prepared -> fail ("unexpected prepared argument domain: " <> show prepared)
    other -> fail ("unexpected private generic AST: " <> show other)

  ordered <- parseGenericSource
    "(a : _T; b : &_T) -> _T"
  case ordered of
    FunctionWithBinders [binder] domain _ ->
      case prepareFunctionDomain NonEmpty.head [binder] domain of
        PreparedFunctionDomain PreparedOrderedFunctionDomain
            [ PreparedGenericFunctionDomainMember preparedBinder
            , PreparedOrdinaryFunctionDomainMember _
            , PreparedOrdinaryFunctionDomainMember _
            ] ->
          assert "ordered domains retain generic prefix position"
            (preparedBinder == binder)
        prepared -> fail ("unexpected prepared ordered domain: " <> show prepared)
    other -> fail ("unexpected ordered generic AST: " <> show other)

  forwardDomainUse <- parseGenericSource
    "(x : T; y : ^T) -> Any"
  case forwardDomainUse of
    FunctionWithBinders [binder]
        domain@(SyntaxBoundary
          (AtlasMap
            [ DependentArgument
                (IdentifierExpressionBody
                  (AsciiStringLiteral "x"))
                (Just firstUse)
            , DependentArgument
                (IdentifierExpressionBody
                  (AsciiStringLiteral "y"))
                (Just declaration)
            ])) _ -> do
      assert "ordinary entries may use a generic before its written marker"
        ( firstUse == ref "T"
          && declaration == genericIntroduction binder
        )
      case prepareFunctionDomain NonEmpty.head [binder] domain of
        PreparedFunctionDomain PreparedOrderedFunctionDomain
            [ PreparedGenericFunctionDomainMember preparedBinder
            , PreparedOrdinaryFunctionDomainMember (DependentArgument
                (IdentifierExpressionBody
                  (AsciiStringLiteral "x"))
                (Just xType))
            , PreparedOrdinaryFunctionDomainMember (DependentArgument
                (IdentifierExpressionBody
                  (AsciiStringLiteral "y"))
                (Just yType))
            ] -> do
              assertEqual "the prefix retains the actual binder" binder preparedBinder
              assertEqual "both annotations use the same lexical witness" [ref "T", ref "T"] [xType, yType]
        prepared -> fail
          ("unexpected prepared forward-use domain: " <> show prepared)
    other -> fail ("unexpected forward generic use AST: " <> show other)

  sumParsed <- parseGenericSource
    "{value? : ^T? :: Any} -> Any"
  case sumParsed of
    FunctionWithBinders [binder] _ _ ->
      assert "sum generics use the same optional-name representation"
        (genericBinderArgument binder
          == genericArgument GenericSum "T" True (ref "Any"))
    other -> fail ("unexpected sum generic AST: " <> show other)

  mixed <- parseGenericSource
    "{a? : ^S; b? : &T; c? : ^U} -> Any"
  case mixed of
    FunctionWithBinders binders domain _ -> do
      assert "mixed generic prefixes retain source polarity order"
        (map (genericArgumentPolarity . genericBinderArgument) binders
          == [GenericSum, GenericProduct, GenericSum])
      case prepareFunctionDomain NonEmpty.head binders domain of
        PreparedFunctionDomain PreparedArgumentFunctionDomain members ->
          assert "mixed generic binders precede every ordinary domain member"
            ( map preparedPolarity (take 3 members)
                == map Just [GenericSum, GenericProduct, GenericSum]
              && all isOrdinary (drop 3 members)
            )
        prepared -> fail ("unexpected prepared mixed domain: " <> show prepared)
    other -> fail ("unexpected mixed generic AST: " <> show other)

  quoted <- parseGenericSource
    "{value? : &\"T-name\"?} -> Any"
  case quoted of
    FunctionWithBinders [binder] _ _ ->
      assert "quoted simple identifiers remain valid generic names"
        (genericBinderArgument binder
          == genericArgument GenericProduct "T-name" True AnyType)
    other -> fail ("unexpected quoted generic AST: " <> show other)

  structured <- parseGenericSource
    "{value? : &\"Type%(it)\"?} -> Any"
  case structured of
    FunctionTypeExpression domain _
      | [argument] <- genericBinders domain
      , IdentifierExpressionBody (StringTemplate _) <- genericArgumentName argument ->
          assertAstRoundTrip "generic identifier expressions round trip"
            (renderExpression structured)
    other -> fail ("unexpected structured generic AST: " <> show other)
  assertGenericRejected "private optional generic name is rejected"
    "{value? : &_T?} -> Any"
  duplicate <- parseGenericSource
    "{a? : &T; b? : ^T?} -> T"
  case duplicate of
    FunctionWithBinders [first, second] _ _ ->
      assert "duplicate generic declarations remain available to compilation"
        ( genericBinderArgument first
            == genericArgument GenericProduct "T" False AnyType
          && genericBinderArgument second
            == genericArgument GenericSum "T" True AnyType
          && genericBinderPosition first /= genericBinderPosition second
        )
    other -> fail ("duplicate generic declarations were not retained: "
      <> show other)

  collision <- parseGenericSource
    "{T? : Any; marker? : &T} -> (T : Any)"
  case collision of
    FunctionWithBinders [_]
        domain@(ArgumentativeMap
          [ DependentArgument
              (IdentifierExpressionBody
                (OptionalType (AsciiStringLiteral domainName)))
              (Just _)
          , DependentArgument
              (IdentifierExpressionBody (OptionalType _)) (Just _)
          ])
        codomain@(SyntaxBoundary
          (DependentArgument
            (IdentifierExpressionBody (AsciiStringLiteral codomainName))
            (Just _))) -> do
      assert "ordinary collision candidates remain declarations for semantic validation"
        ( domainName == "T"
          && codomainName == "T"
        )
      assertEqual "parsing classifies complete function-type scope identifiers"
        [ SimpleFunctionTypeIdentifier (SimpleIdentifierString "T")
        , SimpleFunctionTypeIdentifier (SimpleIdentifierString "marker")
        , SimpleFunctionTypeIdentifier (SimpleIdentifierString "T")
        ]
        (functionTypeIdentifiers domain <> functionTypeIdentifiers codomain)
    other -> fail ("generic collision candidates were not retained: "
      <> show other)

  nested <- parseGenericSource
    "{outer? : &T; inner? : ({value? : &T} -> T)} -> T"
  case nested of
    FunctionWithBinders [outerBinder] domain _ ->
      case
          [ innerBinder
          | FunctionWithBinders [innerBinder] _ _ <- descendants domain
          ] of
        [innerBinder] -> assert "nested functions each own their first generic slot"
          ( genericBinderArgument outerBinder == genericBinderArgument innerBinder
            && genericBinderPosition outerBinder == 0
            && genericBinderPosition innerBinder == 0
          )
        _ -> fail ("nested generic function was not preserved: " <> show domain)
    other -> fail ("unexpected nested generic AST: " <> show other)
  where
    descendants expressionValue =
      expressionValue : concatMap descendants (expressionChildren expressionValue)
    preparedPolarity member =
      case member of
        PreparedGenericFunctionDomainMember binder ->
          Just (genericArgumentPolarity (genericBinderArgument binder))
        PreparedOrdinaryFunctionDomainMember _ -> Nothing
    isOrdinary PreparedOrdinaryFunctionDomainMember {} = True
    isOrdinary _ = False

pattern FunctionWithBinders :: [GenericBinder (NonEmpty SimpleIdentifierString)] -> Expression -> Expression -> Expression
pattern FunctionWithBinders binders domain codomain <-
  FunctionTypeExpression domain@(testBinders -> binders) codomain

testBinders :: Expression -> [GenericBinder (NonEmpty SimpleIdentifierString)]
testBinders domain =
  [ GenericBinder position argument names
  | (position, argument) <- zip [0 ..] (genericBinders domain)
  , Just names <- [NonEmpty.nonEmpty (genericLiteralNames argument)]
  ]

genericArgument
  :: GenericPolarity
  -> String
  -> Bool
  -> Expression
  -> GenericArgument Expression
genericArgument polarity name optionalName bound = GenericArgument
  { genericArgumentPolarity = polarity
  , genericArgumentName = literalIdentifierExpression (SimpleIdentifierString name)
  , genericArgumentOptional = optionalName
  , genericArgumentBound = bound
  }

genericIntroduction :: GenericBinder (NonEmpty SimpleIdentifierString) -> Expression
genericIntroduction binder =
  GenericIntroductionExpression (genericBinderArgument binder)

parseGenericSource :: String -> IO Expression
parseGenericSource source =
  case parseDatra ("(" <> source <> "\n)") of
    Left failure -> fail
      ("unexpected generic parse failure: " <> renderParseFailure failure)
    Right expressionValue -> pure expressionValue

assertGenericRejected :: String -> String -> IO ()
assertGenericRejected label source =
  case parseDatra ("(" <> source <> "\n)") of
    Left _ -> pure ()
    Right expressionValue ->
      fail (label <> ": unexpectedly parsed as " <> show expressionValue)

testBraceSeparatorSemantics :: IO ()
testBraceSeparatorSemantics = do
  assertAstOutput "comma concatenates inside braces"
    "{1, 2}"
    (ArgumentativeMap [MapConcatenation (natural 1) (natural 2)])
  assertAstOutput "semicolon sequences argumentative-map members"
    "{1; 2}"
    (ArgumentativeMap [natural 1, natural 2])
  assertParsed "postfix comma remains inside argumentative-map syntax"
    "{Args Int,}"
    (ArgumentativeMap
      [MapConcatenation
        (FunctionApplication (ref "Args") (ref "Int")) (AtlasMap [])])
  assertParsed "postfix comma is the same operator in parentheses"
    "(Args Int,)"
    (MapConcatenation
      (FunctionApplication (ref "Args") (ref "Int")) (AtlasMap []))

testDependentDeclarationPrecedence :: IO ()
testDependentDeclarationPrecedence = do
  assertSourceExpression
    "literal template binds before dependent declaration assignment"
    source
    expected
  assertSourceExpressionRejected
    "the scalar identifier operator rejects Atlas operands"
    "$($hello; Int)"
  assertSourceExpressionNormalized
    "the scalar identifier operator accepts string expressions"
    "$($left, $right)"
    (IdentifierExpression
      (MapConcatenation
        (IdentifierExpression (AsciiStringLiteral "left"))
        (IdentifierExpression (AsciiStringLiteral "right"))))
  case dependentDeclaration expected of
    Just declaration ->
      let branches = dependentDeclarationBranches declaration
      in
      assertEqual
        "declaration branches retain dependent-declaration heads and order"
        [ (dependentDeclarationHead declaration, 0)
        , (dependentDeclarationHead declaration, 1)
        ]
        [ ( dependentDeclarationBranchHead branch
          , dependentDeclarationBranchOrdinal branch
          )
        | branch <- branches
        ]
    _ -> assertFailure "dependent declaration did not expose branches"
  where
    source = "`verify %_Expr | hard %_Expr` := body"
    expected = MapSpecification (ref "body")
      (DependentArgument
        (IdentifierExpressionBody
          (EitherType
            (sequenceValue "verify")
            (sequenceValue "hard")))
        Nothing)
    sequenceValue literal = testStringTemplate
      [ templateLiteral (literal <> sourceSpace)
      , StringTemplateInterpolation (ref "_Expr")
      ]
    assertSourceExpression label input wanted =
      case parseSourceExpression input of
        Left failure -> assertFailure (renderParseFailure failure)
        Right actual -> assertEqual label wanted actual
    assertSourceExpressionRejected label input =
      assertBool label (isLeft (parseSourceExpression input))
    assertSourceExpressionNormalized label input wanted =
      case parseSourceExpression input of
        Left failure -> assertFailure (renderParseFailure failure)
        Right actual -> assertEqual label
          (normalizeExpression wanted)
          (normalizeExpression actual)

regressionTests :: IO ()
regressionTests = do
  assert "compact underscore identifiers are private"
    (Identifier.isPrivateIdentifier "_private")
  assert "apostrophe identifiers are ordinary public identifiers"
    (not (Identifier.isPrivateIdentifier "'fixed"))
  assert "natural identifiers retain their full decimal language"
    (Identifier.identifierNaturalValue "007" == Just 7)
  assert "canonical natural decoding rejects leading zeroes"
    ( Identifier.canonicalNaturalValue "0" == Just 0
      && Identifier.canonicalNaturalValue "7" == Just 7
      && Identifier.canonicalNaturalValue "007" == Nothing
    )
  assert "quoted private names use the same privacy rule as compact names"
    (Identifier.isPrivateIdentifier "_ private")
  assert "quoted apostrophe names are ordinary public identifiers"
    (not (Identifier.isPrivateIdentifier "''not compact"))
  assertParsed "an explicit resource does not introduce surface this"
    "this" (ref "this")
  assertParsed "an explicit resource does not introduce surface it"
    "it" (ref "it")
  assertParsed "explicit contextual depth remains an ordinary application"
    "_this 2"
    (FunctionApplication
      (IdentifierReference (SimpleIdentifierString "_this"))
      (EllipsisNatural 2))
  assert "contextual depth renders as an ordinary application"
    ( renderSourceExpression
        (FunctionApplication
          (IdentifierReference (SimpleIdentifierString "_this"))
          (EllipsisNatural 2))
        == "_this 2"
    )
  assertAstOutput "function arrows associate right"
    "Int -> Int -> Int" (FunctionType (ref "Int") (FunctionType (ref "Int") (ref "Int")))
  assertAstOutput "application associates left before arithmetic"
    "f 2 3 + 4" (Addition
      (FunctionApplication (FunctionApplication (IdentifierReference (SimpleIdentifierString "f")) (natural 2)) (natural 3))
      (natural 4))
  assertAstOutput "left overload"
    "a << b"
    (Overload (ref "a") (ref "b"))
  assertAstOutput "right overload reverses operands"
    "a >> b"
    (Overload (ref "b") (ref "a"))
  assertAstOutput "safe overload"
    "a <<< b"
    (SafeOverload (ref "a") (ref "b"))
  assertAstOutput "reverse safe overload reverses operands"
    "a >>> b"
    (SafeOverload (ref "b") (ref "a"))
  assertAstOutput "fun expands to an inline fixed point"
    "fun 5"
    (Fun (natural 5))
  assertParsed "removed with keyword is an ordinary identifier"
    "with T" (FunctionApplication (ref "with") (ref "T"))
  assertParsed "removed for keyword is an ordinary identifier"
    "for T" (FunctionApplication (ref "for") (ref "T"))
  assertAstOutput "not equals"
    "a =/= b"
    (Inequality (ref "a") (ref "b"))
  assertAstOutput "skip is a distinct positional symbol"
    "*"
    Skip
  assertAstOutput "a parenthesized skip remains the skip atom"
    "(*)"
    Skip
  assertAstOutput "a parenthesized skip is an explicit function argument"
    "f (*)"
    (FunctionApplication (ref "f") Skip)
  assertRejected "a bare skip is ambiguous after a function" "f *"
  assertAstOutput "parenthesized skips multiply without application ambiguity"
    "(*) * (*)"
    (Multiplication Skip Skip)
  assertRejected "bare left skip is ambiguous with multiplication" "* * 7"
  assertRejected "bare right skip is ambiguous with multiplication" "7 * *"
  assertAstOutput "coalization keeps a map operand at the current level"
    ">< (1; 2)"
    (Coalization (AtlasMap [natural 1, natural 2]))
  assertAstOutput "skip composes in an ordered map"
    "(*, 3)"
    (MapConcatenation Skip (natural 3))
  assertAstOutput "skip composes in an argumentative map"
    "{*; 3}"
    (ArgumentativeMap [Skip, natural 3])
  assertAstOutput "comma concatenates inside an argumentative map"
    "{*, 3}"
    (ArgumentativeMap [MapConcatenation Skip (natural 3)])
  assertAstOutput "rank-zero formulation remains an ordinary value"
    "((...) ^ 0, 3)"
    (MapConcatenation
      (Exponentiation EllipsisLiteral (natural 0))
      (natural 3))
  mapM_ (\value -> assertAstRoundTrip "new syntax AST roundtrip" (renderExpression value))
    [ scopeAccess (ref "_this") "abc"
    , FunctionBody [] (IdentifierReference (SimpleIdentifierString "x"))
    , Overload (natural 1) (natural 2)
    , Coalization (AtlasMap [natural 1, natural 2])
    , datraRef ["add"]
    , GenericIntroductionExpression
        (genericArgument GenericProduct "T" True AnyType)
    , GenericIntroductionExpression
        (genericArgument GenericSum "T" False AnyType)
    ]
  assertAstOutput "eval is available as an ordinary user identifier"
    "eval : Nat" (AST.dependentArgumentType "eval" (ref "Nat"))
  assertAstOutput "eval identifier respects identifier boundaries"
    "evaluate : Nat" (AST.dependentArgumentType "evaluate" (ref "Nat"))
  assertAstOutput "argumentative map uses existing map arity"
    "{b := 8; 2}"
    (ArgumentativeMap [AST.assignment "b" (natural 8) (natural 8), natural 2])
  assertAstOutput "empty argumentative map" "{}" (ArgumentativeMap [])
  assertAstOutput "comma retains ordinary concatenation in braces"
    "{b := 8, 2}"
    (ArgumentativeMap
      [MapConcatenation
        (AST.assignment "b" (natural 8) (natural 8))
        (natural 2)])
  assertAstOutput "parenthesized concatenation remains one argument"
    "{(1, 2); 3}"
    (ArgumentativeMap [MapConcatenation (natural 1) (natural 2), natural 3])
  assertAstOutput "a trailing comma remains map concatenation"
    "{1, 2,}"
    (ArgumentativeMap
      [MapConcatenation
        (MapConcatenation (natural 1) (natural 2)) (AtlasMap [])])
  assertAstOutput "a unary trailing comma splices an argument federation"
    "{Args Int,}"
    (ArgumentativeMap
      [MapConcatenation
        (FunctionApplication (ref "Args") (ref "Int")) (AtlasMap [])])
  variadic <- parseGenericSource
    "{Args (&_T :: IntLimit),} -> _T?"
  case variadic of
    FunctionWithBinders [binder]
        (ArgumentativeMap [MapConcatenation
          (FunctionApplication (IdentifierReference (SimpleIdentifierString "Args"))
            declaration)
          (AtlasMap [])])
        (OptionalType reference) ->
      let expectedDeclaration = genericIntroduction binder
          expectedReference = ref "_T"
          actualDeclaration = case declaration of
            SyntaxBoundary value -> value
            value -> value
      in assertEqual
          "generic declarations compose with trailing argument splices"
          (expectedDeclaration, expectedReference)
          (actualDeclaration, reference)
    other -> fail ("unexpected generic variadic domain: " <> show other)
  assertAstOutput "unary argumentative map" "{2}" (ArgumentativeMap [natural 2])
  assertAstOutput "argumentative map supports newline separators"
    "{1\n2}" (ArgumentativeMap [natural 1, natural 2])
  assertParsed "argumentative map AST round trip"
    "{a? : Nat; b? : Str}"
    (ArgumentativeMap
      [ OptionalType (AST.dependentArgumentType "a" (ref "Nat"))
      , OptionalType (AST.dependentArgumentType "b" (ref "Str"))
      ])
  assertRejected "private argument names cannot be optional"
    "{_x? : Nat; y : Nat}"
  assertParsed "an unmarked multiline sequence remains ordinary syntax"
    "my_val := 5 ~>\n a := 2\nyield a"
    (AtlasMap
      [ MapSpecification
          (AST.assignment "my_val" (natural 5) (natural 5))
          (AST.assignment "a" (natural 2) (natural 2))
      , FunctionApplication (ref "yield") (ref "a")
      ])
  assertAstOutput "module remains an ordinary identifier"
    "module : Nat"
    (AST.dependentArgumentType "module" (ref "Nat"))
  assertParsed "let accepts an assigned declaration" "let x := 1"
    (modified DeclarationLet (AST.assignment "x" (natural 1) (natural 1)))
  assertParsed "val marks one assigned declaration" "val x := 1"
    (modified DeclarationVal (AST.assignment "x" (natural 1) (natural 1)))
  assertParsed "let composes outside val" "let val x := 1"
    (modified DeclarationLet (modified DeclarationVal
      (AST.assignment "x" (natural 1) (natural 1))))
  assertParsed "an incomplete begin form remains ordinary application syntax"
    "begin x : 1"
    (FunctionApplication
      (ref "begin")
      (AST.dependentArgumentType "x" (natural 1)))
  incompleteDo <- parseSource
    "(f := ({n? : Nat} -> () do verify n of Nat)\n)"
  assert "an incomplete do form is not expanded to a function body"
    (case incompleteDo of
      Right actual -> not (containsFunctionBody actual)
      Left _ -> False)
  newlineSignature <- parseSource
    "(f := ({n? : Nat} -> Nat\nyield n + 1)\n)"
  assert "a newline after a signature does not create a function body"
    (case newlineSignature of
      Right actual -> not (containsFunctionBody actual)
      Left _ -> False)
  let identityBody = FunctionBody [] (ref "value")
      optionalInput =
        ArgumentativeMap
          [OptionalType (AST.dependentArgumentType "value" (ref "Any"))]
      arrowBody input output = FunctionApplication
        (FunctionType input output)
        identityBody
      appliedBody input = FunctionApplication input identityBody
  assertParsed "a function body follows an explicit function type"
    "{value? : Any} -> Any do yield value"
    (arrowBody optionalInput (ref "Any"))
  assertParsed "a function body infers Any after a non-function type"
    "{value? : Any} do yield value"
    (appliedBody optionalInput)
  assertParsed "a host function body infers Any after a non-function type"
    "Nat datra.fun_body"
    (FunctionApplication (ref "Nat") (datraRef ["fun_body"]))
  assertParsed "a leading host member remains a standalone value"
    "datra.Any"
    (datraRef ["Any"])
  assertParsed "a parenthesized type retains its signature boundary"
    "(Nat) do yield value"
    (appliedBody (ref "Nat"))
  genericBody <- parseSource "((&T?) do yield value\n)"
  case genericBody of
    Right (FunctionApplication
        (GenericIntroductionExpression introduction) body) ->
      assert "a generic introduction remains an ordinary body application"
        ( body == identityBody
          && introduction
            == genericArgument GenericProduct "T" True AnyType
        )
    result -> fail ("unexpected generic function body: " <> show result)
  assertParsed "function domains accept forward specifications"
    "(Nat ~> Any) -> Any do yield value"
    (arrowBody
      (MapSpecification (ref "Nat") (ref "Any"))
      (ref "Any"))
  assertParsed "inferred function domains accept forward specifications"
    "(Nat ~> Any) do yield value"
    (appliedBody (MapSpecification (ref "Nat") (ref "Any")))
  assertParsed "function domains accept reverse specifications"
    "(Any <~ Nat) -> Any do yield value"
    (arrowBody
      (MapSpecification (ref "Nat") (ref "Any"))
      (ref "Any"))
  assertParsed "inferred function domains accept reverse specifications"
    "(Any <~ Nat) do yield value"
    (appliedBody (MapSpecification (ref "Nat") (ref "Any")))
  assertParsed "an explicit code-block codomain is preserved"
    "{value? : Any} -> Nat do yield value"
    (arrowBody optionalInput (ref "Nat"))
  assertParsed "an explicit coalized codomain owns the following body"
    "{value? : Any} -> >< (Nat; Nat) do yield value"
    (arrowBody optionalInput
      (Coalization (AtlasMap [ref "Nat", ref "Nat"])))
  categoryHole <- parseSource (unlines
    [ "(_Expr := Int"
    , "`take %_Expr` := (Int -> Int) datra.fun_body"
    , "take 7"
    , "take Infinity)"
    ])
  assert "a category hole uses its declared type implementation" $ case
      categoryHole of
    Right (AtlasMap [_, _, Fun (EllipsisNatural 7), final]) ->
      final == FunctionApplication (ref "take") (ref "Infinity")
    _ -> False
  typedCapture <- parseSource (unlines
    [ "(Capture := datra.Expr"
    , "CaptureAlias := Capture"
    , "`take %CaptureAlias` := (Any -> Any) datra.fun_body"
    , "take Infinity)"
    ])
  assert "AST capture behavior follows the interpolated value's type" $ case
      typedCapture of
    Right (AtlasMap values) -> case reverse values of
      Fun captured : _ -> captured == ref "Infinity"
      _ -> False
    _ -> False
  dependentCapture <- parseSource (unlines
    [ "(_Argument := datra._Argument"
    , "_Expr := datra.Expr"
    , "`gate %_Argument bound %_Expr body %Int` :="
        <> " ((Any; Any; Int) -> Int) datra.test.gate"
    , "gate x bound Int body x)"
    ])
  assert "a dependent argument capture is in scope for later typed captures" $ case
      dependentCapture of
    Right (AtlasMap [_, _, _, rewritten]) ->
      rewritten == FunctionApplication (ref "gate")
        (AtlasMap [ref "x", ref "Int", ref "x"])
    _ -> False
  let dependentArgumentTemplate = testStringTemplate
        [ templateLiteral "abc"
        , StringTemplateInterpolation
            (ref "it")
        ]
  contextualCapture <- parseSource (unlines
    [ "(_Argument := datra._Argument"
    , "`capture %_Argument` := (Any -> Any) datra.fun_body"
    , "capture \"abc%(it)\")"
    ])
  assert "a dependent argument capture does not introduce contextual it" $ case
      contextualCapture of
    Right (AtlasMap [_, _, Fun captured]) ->
      captured == dependentArgumentTemplate
    _ -> False
  optionalContextualCapture <- parseSource (unlines
    [ "(_Argument := datra._Argument"
    , "`capture %_Argument` := (Any -> Any) datra.fun_body"
    , "capture \"abc%(it)\"?)"
    ])
  assert "an optional dependent argument capture does not introduce contextual it" $
    case optionalContextualCapture of
      Right (AtlasMap [_, _, Fun captured]) ->
        captured == OptionalType dependentArgumentTemplate
      _ -> False
  dependentForms <- parseSource (unlines
      [ "(_Argument := datra._Argument"
      , "_Declaration := datra._Declaration"
      , "`captureId %_Argument` := (Any -> Any) datra.fun_body"
      , "`captureDeclaration %_Declaration` := (Any -> Any) datra.fun_body"
      , "captureId x"
      , "captureId (x : Int)"
      , "captureDeclaration x := 1"
      , "captureDeclaration x : Int"
      , "captureDeclaration x : Int := 1)"
      ])
  case dependentForms of
      Right (AtlasMap
          [ _, _, _, _, Fun identifier, Fun dependent, Fun declaration
          , unmatched, annotated
          ])
        | identifier == ref "x"
          && dependent == AST.dependentArgumentType "x" (ref "Int")
          && declaration == AST.assignment "x" (natural 1) (natural 1)
          && unmatched == FunctionApplication
            (ref "captureDeclaration")
            (AST.dependentArgumentType "x" (ref "Int"))
          && annotated == FunctionApplication
            (ref "captureDeclaration")
            (AST.assignment "x" (ref "Int") (natural 1)) -> pure ()
      actual -> assertFailure
        ("dependent argument expressions and declarations use distinct captures: "
          <> show actual)
  assert "reserved symbols have unique identifier strings"
    Reserved.reservedSymbolIdentifiersAreUnique
  assertParsed "val requires a declaration capture"
    "val _it" (FunctionApplication (ref "val") (ref "_it"))
  assertRejected "the removed external escape is rejected" "~~\"datra.Int\""
  assertRejected "previous external symbol is rejected" "!~\"datra.Int\""
  assertRejected "legacy external symbol is rejected" "!^\"datra.Int\""
  mapM_ (\name -> assertParsed ("library name is an ordinary identifier: " <> name)
    (name <> " : Nat") (AST.dependentArgumentType name (ref "Nat")))
    ["Nat", "Int", "Str", "IdenStr", "Bool", "true", "false", "nothing"]
  assertLocatedParse
  assertAstSyntax
  assertAstOutput
    "flat map"
    "(1; 2; 10)"
    (natural 1 <:> natural 2 <:> natural 10)
  assertAstOutput
    "nested map"
    "((1; 2);(3;4))"
    ((natural 1 <:> natural 2) <+> (natural 3 <:> natural 4))
  assertAstOutput
    "unary parentheses do not create map levels"
    "((Nat); (Nat))"
    (ref "Nat" <:> ref "Nat")
  assertAstOutput
    "left-nested map structure remains explicit"
    "((Nat; Nat); Nat)"
    ((ref "Nat" <:> ref "Nat") <+> ref "Nat")
  assertAstOutput
    "right-nested map structure remains explicit"
    "(Nat; (Nat; Nat))"
    (ref "Nat" <+> (ref "Nat" <:> ref "Nat"))
  assertAstOutput
    "comments and whitespace"
    "  (1; # retain the next value\n (2; 3)) # end\n"
    (natural 1 <+> (natural 2 <:> natural 3))
  assertAstOutput
    "empty nested maps are trimmed recursively"
    "(1; (( )  ); 2)"
    (natural 1 <:> natural 2)
  assertAstOutput
    "expansions are parenthesized at recursive depth"
    "(((1;2);(3;4));(5;6))"
    ( ((natural 1 <:> natural 2) <+> (natural 3 <:> natural 4))
        <+> (natural 5 <:> natural 6)
    )
  assertAstOutput
    "the empty map is retained at the root"
    "()"
    AST.emptyMap
  assertAstOutput
    "ellipsis literal"
    "(...)"
    (...)
  assertAstOutput
    "specification into a library range"
    "2..5 ~> range 0 up"
    ((natural 2 <..> natural 5) ~> rangeUpwards 0)
  assertAstOutput
    "bounded from call"
    "from 2 to 5"
    (fromTo 2 5)
  assertAstOutput
    "up from call"
    "from 2 up"
    (fromUpwards 2)
  assertParsed "unregistered keyword names parse as applications" "within 2 to 5"
    (foldl FunctionApplication (IdentifierReference (SimpleIdentifierString "within"))
      [natural 2, IdentifierReference (SimpleIdentifierString "to"), natural 5])
  assertParsed "the range library binding is an ordinary name" "range : Nat"
    (AST.dependentArgumentType "range" (ref "Nat"))
  assertAstOutput
    "the former valued-range prefix is available as an identifier"
    "within : Nat"
    (AST.dependentArgumentType "within" (ref "Nat"))
  assertAstOutput
    "Nat library reference"
    "Nat"
    (ref "Nat")
  assertAstOutput
    "Str library reference"
    "Str"
    (ref "Str")
  assertAstOutput
    "Int library reference"
    "Int"
    (ref "Int")
  assertAstOutput
    "descending open integer range"
    "range -1 down"
    (rangeDownwards (-1))
  assertAstOutput
    "bounded valued integer range"
    "from -3 to 4"
    (fromTo (-3) 4)
  assertAstOutput
    "unary numerical plus"
    "+6"
    (AST.plus (natural 6))
  assertAstOutput
    "unary integer negation"
    "-6"
    (AST.minus (natural 6))
  assertAstOutput
    "minus is an ordinary identifier rather than a word operator"
    "minus 6"
    (FunctionApplication (ref "minus") (natural 6))
  assertAstOutput
    "integer subtraction"
    "5 - 8"
    ((AST.-) (natural 5) (natural 8))
  assertAstOutput
    "false library reference"
    "false"
    (ref "false")
  assertAstOutput
    "nothing library reference"
    "nothing"
    (ref "nothing")
  assertAstOutput
    "Bool library reference"
    "Bool"
    (ref "Bool")
  assertAstOutput
    "Either surface operator"
    "False := 0 | True := 1"
    (AST.eitherType
      (AST.assignment "False" (natural 0) (natural 0))
      (AST.assignment "True" (natural 1) (natural 1)))
  assertAstOutput
    "Either is associative"
    "(0 | 1) | 2"
    (AST.eitherType
      (natural 0)
      (AST.eitherType (natural 1) (natural 2)))
  assertAstOutput
    "federation equality"
    "1 = 1"
    (AST.equal (natural 1) (natural 1))
  assertAstOutput
    "Maybe is an ordinary type application"
    "Maybe Nat"
    (FunctionApplication (ref "Maybe") (ref "Nat"))
  assertAstOutput
    "Maybe accepts a grouped type expression"
    "Maybe (Nat | Int)"
    (FunctionApplication (ref "Maybe")
      (AST.eitherType (ref "Nat") (ref "Int")))
  assertAstOutput "postfix optional aliases Maybe"
    "Nat?" (OptionalType (ref "Nat"))
  assertAstOutput "postfix optional accepts grouped types"
    "(Nat | Int)?"
    (OptionalType (AST.eitherType (ref "Nat") (ref "Int")))
  assertAstOutput "parenthesized postfix optional nests"
    "(Nat?)?" (OptionalType (OptionalType (ref "Nat")))
  assertAstOutput "bang is no longer a postfix list operator" "values!"
    (FunctionApplication (ref "values") (ref "!"))
  assertAstOutput "Maybe sequencing includes the list split"
    "values !? maximum _it"
    (MaybeThen
      (ref "values")
      (FunctionApplication (ref "maximum") (ref "_it")))
  assertAstOutput
    "optional identifier slot"
    "a? : Nat"
    (OptionalType
      (AST.dependentArgumentType "a" (ref "Nat")))
  assertParsed "ordinary library names can name fields" "Str : Nat"
    (AST.dependentArgumentType "Str" (ref "Nat"))
  assertAstOutput
    "reserved names can be explicit string literal expressions"
    "$\"Str\" : Nat"
    (AST.dependentArgumentType "Str" (ref "Nat"))
  assertAstOutput
    "contextual range words remain bare identifier expressions"
    "to : Nat"
    (AST.dependentArgumentType "to" (ref "Nat"))
  assertAstOutput
    "contextual range directions remain bare identifier expressions"
    "(up : Nat; down : Nat)"
    (AST.dependentArgumentType "up" (ref "Nat")
      <:> AST.dependentArgumentType "down" (ref "Nat"))
  assertAstOutput
    "uppercase built-in names remain bare identifier expressions"
    "False : Nat"
    (AST.dependentArgumentType "False" (ref "Nat"))
  assertAstOutput
    "explicit string literal expressions compose with optional syntax"
    "$\"Abc\"? : Nat"
    (OptionalType
      (AST.dependentArgumentType "Abc" (ref "Nat")))
  assertAstOutput
    "optional assigned identifier slot"
    "a? : Nat := 5"
    (OptionalType
      (AST.assignment "a" (ref "Nat") (natural 5)))
  let optionalIntegerSlots =
        MapConcatenation
          (OptionalType
            (AST.dependentArgumentType "a" (ref "Int")))
          (OptionalType
            (AST.dependentArgumentType "b" (ref "Int")))
      integerPair = MapConcatenation (natural 12) (natural 23)
  assertAstOutput
    "optional identifier slots are concatenation operands"
    "(a? : Int, b? : Int)"
    optionalIntegerSlots
  assertAstOutput
    "parenthesized optional identifier target preserves precedence"
    "12, 23 ~> (a? : Int, b? : Int)"
    (integerPair ~> optionalIntegerSlots)
  assertAstOutput
    "unparenthesized optional identifier target preserves precedence"
    "12, 23 ~> a? : Int, b? : Int"
    (integerPair ~> optionalIntegerSlots)
  assertAstOutput
    "named source member precedes an optional identifier target"
    "12, b := 23 ~> a? : Int, b? : Int"
    ( MapConcatenation
        (natural 12)
        (AST.assignment "b" (natural 23) (natural 23))
        ~> optionalIntegerSlots
    )
  let optionalAssigned identifierString value =
        OptionalType
          (AST.assignment
            identifierString (ref "Int") (natural value))
      optionalIdentifier identifierString =
        OptionalType
          (AST.dependentArgumentType identifierString (ref "Int"))
  assertAstOutput
    "parenthesized reverse specification stays in its concatenation slot"
    "a? : Int := 12, (b? : Int) <~ (b? : Int := 23)"
    (MapConcatenation
      (optionalAssigned "a" 12)
      (optionalAssigned "b" 23 ~> optionalIdentifier "b"))
  assertAstOutput
    "optional assignment sequence equals its canonical concatenation"
    ( "(a? : Int := 12; b? : Int := 23) = "
        <> "(a? : Int := 12, b? : Int := 23)"
    )
    (AST.equal
      (optionalAssigned "a" 12 <:> optionalAssigned "b" 23)
      (MapConcatenation
        (optionalAssigned "a" 12)
        (optionalAssigned "b" 23)))
  assertAstOutput
    "ternary conditional"
    "if true then 1 else -2"
    (AST.conditional
      (ref "true")
      (natural 1)
      (AST.minus (natural 2)))
  assertAstOutput
    "an unreferenced named condition value remains a value"
    "if valid (parsed : parse input) then accepted else fallback"
    (AST.conditional
      (FunctionApplication
        (ref "valid")
        (AST.dependentArgumentType "parsed"
          (FunctionApplication (ref "parse") (ref "input"))))
      (ref "accepted")
      (ref "fallback"))
  assertAstOutput
    "binary conditional defaults to unit"
    "if false then 1"
    (AST.conditionalWithoutElse (ref "false") (natural 1))
  assertAstOutput
    "natural value specified into Nat"
    "2 ~> Nat"
    (natural 2 ~> ref "Nat")
  assertParsed "unprefixed range words have ordinary application syntax" "2 to 5"
    (FunctionApplication (FunctionApplication (natural 2) (IdentifierReference (SimpleIdentifierString "to"))) (natural 5))
  assertParsed "unprefixed direction is an ordinary reference" "2 up"
    (FunctionApplication (natural 2) (IdentifierReference (SimpleIdentifierString "up")))
  assertAstOutput
    "specification can consume access on a concatenated source"
    "(1, 2)[range 0 up] ~> range 0 to 10"
    (((natural 1 <.> natural 2) <@> rangeUpwards 0) ~> rangeTo 0 10)
  assertAstOutput
    "specification chains associate through the intermediate federation"
    "2..3 ~> range 2 to 5 ~> range 2 to 8"
    ((natural 2 <..> natural 3) ~> rangeTo 2 5 ~> rangeTo 2 8)
  assertAstOutput
    "reverse specification reverses its operands"
    "range 2 to 5 <~ 2..3"
    ((natural 2 <..> natural 3) ~> rangeTo 2 5)
  assertAstOutput
    "reverse specification accepts parenthesized composite operands"
    "($a; Nat) <~ ($a; 50)"
    ( (AST.asciiString "a" <:> natural 50)
        ~> (AST.asciiString "a" <:> ref "Nat")
    )
  assertAstOutput
    "reverse specification accepts concatenated composite operands"
    "$a, range 1 to 10 <~ $a, 3, 4, 5"
    ( (AST.asciiString "a" <.> natural 3 <.> natural 4 <.> natural 5)
        ~> (AST.asciiString "a" <.> rangeTo 1 10)
    )
  assertAstOutput
    "reverse specification chains associate right"
    "range 2 to 8 <~ range 2 to 5 <~ 2..3"
    ((natural 2 <..> natural 3) ~> rangeTo 2 5 ~> rangeTo 2 8)
  assertAstOutput
    "reverse specification can consume access on a concatenated source"
    "range 0 to 10 <~ (1, 2)[range 0 up]"
    (((natural 1 <.> natural 2) <@> rangeUpwards 0) ~> rangeTo 0 10)
  assertAstOutput
    "a postfix range can precede reverse specification"
    "2.. <~ range 2 to 5"
    (rangeTo 2 5 ~> (natural 2 ..+))
  assertAstOutput
    "simple identifier type"
    "x : Nat"
    (AST.dependentArgumentType "x" (ref "Nat"))
  assertAstOutput
    "unit identifier equals its identifier string"
    "$Value = (Value : ())"
    (AST.equal
      (AST.asciiString "Value")
      (AST.dependentArgumentType "Value" AST.emptyMap))
  assertAstOutput
    "full identifier assignment"
    "x : Nat := 5"
    (AST.assignment "x" (ref "Nat") (natural 5))
  assertAstOutput
    "assignment specified into its identifier target"
    "(a : Nat := 5) ~> (a : Nat)"
    ( AST.assignment "a" (ref "Nat") (natural 5)
        ~> AST.dependentArgumentType "a" (ref "Nat")
    )
  assertAstOutput
    "reverse specification between different identifier strings"
    "(a : Nat) <~ (b := 10)"
    ( AST.assignment "b" (natural 10) (natural 10)
        ~> AST.dependentArgumentType "a" (ref "Nat")
    )
  assertAstOutput
    "reverse assignment chain widens nested annotations"
    ( "(d : from 0 to 100) <~ "
        <> "(d : from 20 to 40 := 28) <~ "
        <> "(d : from 25 to 35 := 28) <~ (d := 28)"
    )
    ( AST.assignment "d" (natural 28) (natural 28)
        ~> AST.assignment "d" (fromTo 25 35) (natural 28)
        ~> AST.assignment "d" (fromTo 20 40) (natural 28)
        ~> AST.dependentArgumentType "d" (fromTo 0 100)
    )
  assertAstOutput
    "reverse assignment chain accepts unparenthesized multiline operands"
    ( "d : range 10 to 100 <~\n"
        <> "    d : range 12 to 85 := 23..66 <~\n"
        <> "    d := 23..66"
    )
    ( AST.assignment
        "d"
        (natural 23 <..> natural 66)
        (natural 23 <..> natural 66)
        ~> AST.assignment
          "d"
          (rangeTo 12 85)
          (natural 23 <..> natural 66)
        ~> AST.dependentArgumentType "d" (rangeTo 10 100)
    )
  assertAstOutput
    "reverse assignment chain retains an incompatible intermediate annotation"
    ( "(x : from 1 to 10) <~ "
        <> "(x : from 5 to 20) <~ (x := 8)"
    )
    ( AST.assignment "x" (natural 8) (natural 8)
        ~> AST.dependentArgumentType "x" (fromTo 5 20)
        ~> AST.dependentArgumentType "x" (fromTo 1 10)
    )
  assertAstOutput
    "binary identifier assignment"
    "x := 5"
    (AST.assignment "x" (natural 5) (natural 5))
  assertAstOutput
    "redundant assignment type canonicalizes to binary syntax"
    "x : 5 := 5"
    (AST.assignment "x" (natural 5) (natural 5))
  assertAstOutput
    "access binds inside the assignment value"
    "x : Nat := (1; 2)[0]"
    ( AST.assignment
        "x"
        (ref "Nat")
        ((natural 1 <:> natural 2) <@> natural 0)
    )
  assertAstOutput
    "bracket access uses the identifier map view"
    "(x : Nat)[0]"
    (AST.dependentArgumentType "x" (ref "Nat") <@> natural 0)
  assertAstOutput
    "bracket access uses the assignment specification view"
    "(x : Nat := 5)[1]"
    (AST.assignment "x" (ref "Nat") (natural 5) <@> natural 1)
  assertAstOutput
    "unparenthesized access belongs to the identifier type operand"
    "x : Nat[0]"
    (AST.dependentArgumentType "x" (ref "Nat" <@> natural 0))
  assertAstOutput
    "identifier arithmetic operands compose without grouping"
    "x : 5 + y : 10 = 15"
    (AST.equal
      ((AST.+)
        (AST.dependentArgumentType "x" (natural 5))
        (AST.dependentArgumentType "y" (natural 10)))
      (natural 15))
  assertAstOutput
    "transfinite identifier arithmetic preserves precedence"
    "x : ...^2 + y : 1 = ...^2 + 1"
    (AST.equal
      ((AST.+)
        (AST.dependentArgumentType "x" ((AST.^) (...) (natural 2)))
        (AST.dependentArgumentType "y" (natural 1)))
      ((AST.+) ((AST.^) (...) (natural 2)) (natural 1)))
  assertAstOutput
    "identifier strings share canonical continuation characters"
    "A_0'z : Nat"
    (AST.dependentArgumentType "A_0'z" (ref "Nat"))
  assertAstOutput
    "parenthesized expression heads are deferred to string-subtype checking"
    "(2 + 2) : Nat := 4"
    (MapSpecification (natural 4)
      (DependentArgument
        (IdentifierExpressionBody
          (SyntaxBoundary ((AST.+) (natural 2) (natural 2))))
        (Just (ref "Nat"))))
  assertAstOutput
    "parenthesized names evaluate dependent declaration templates"
    "(abc) := 123"
    (MapSpecification (natural 123)
      (DependentArgument
        (IdentifierExpressionBody (SyntaxBoundary (ref "abc"))) Nothing))
  assertAstOutput
    "parenthesized names evaluate dependent argument templates"
    "(abc) : Nat"
    (DependentArgument
      (IdentifierExpressionBody (SyntaxBoundary (ref "abc")))
      (Just (ref "Nat")))
  assertAstOutput
    "bare names remain literal declarations"
    "abc := 123"
    (AST.assignment "abc" (natural 123) (natural 123))
  assertAstOutput
    "explicit literal-expression heads are accepted"
    "$x : Nat := 4"
    (MapSpecification (natural 4)
      (DependentArgument
        (IdentifierExpressionBody (AsciiStringLiteral "x"))
        (Just (ref "Nat"))))
  assertParsed "bare identifiers are references" "x" (IdentifierReference (SimpleIdentifierString "x"))
  assertParsed "apostrophe-prefixed identifiers are references"
    "'x" (IdentifierReference (SimpleIdentifierString "'x"))
  assertParsed "apostrophe prefixes may be followed by a digit"
    "'2x" (IdentifierReference (SimpleIdentifierString "'2x"))
  assertParsed "underscore prefixes may be followed by a digit"
    "_2x" (IdentifierReference (SimpleIdentifierString "_2x"))
  assertParsed "bare identifiers allow separated underscores"
    "my_pow" (IdentifierReference (SimpleIdentifierString "my_pow"))
  assertAstOutput "separated-underscore identifiers can be declared"
    "my_pow := 4" (AST.assignment "my_pow" (natural 4) (natural 4))
  assertParsed "bare identifiers allow consecutive underscores"
    "my__pow" (IdentifierReference (SimpleIdentifierString "my__pow"))
  assertParsed "bare identifiers allow a trailing underscore"
    "my_pow_" (IdentifierReference (SimpleIdentifierString "my_pow_"))
  assertParsed "a bare underscore is an identifier"
    "_" (ref "_")
  assertParsed "leading underscores are unrestricted"
    "__value" (ref "__value")
  assertParsed "underscore-apostrophe order is unrestricted"
    "_'value" (ref "_'value")
  assertParsed "a bare apostrophe is an identifier"
    "'" (ref "'")
  assertParsed "apostrophe-underscore order is unrestricted"
    "'_value" (ref "'_value")
  assertParsed "leading apostrophes are unrestricted"
    "''value" (ref "''value")
  assertRejected "an identifier cannot start with a digit" "345abc"
  assertParsed
    "SimpleIdentifierString produces an ASCII string literal"
    "$text"
    (AsciiStringLiteral "text")
  assertRejected
    "compact strings cannot be entirely numeric"
    "$12"
  assertRejected
    "compact strings cannot start with a digit"
    "$345abc"
  assertAstOutput
    "SimpleIdentifierString accepts all canonical continuation characters"
    "$A_0'z"
    (AST.asciiString "A_0'z")
  assertAstOutput
    "compact strings allow a leading underscore"
    "$_abc"
    (AST.asciiString "_abc")
  assertAstOutput
    "compact strings allow a single separating underscore"
    "$abc_def"
    (AST.asciiString "abc_def")
  assertAstOutput
    "compact strings allow consecutive underscores"
    "$abc__def"
    (AST.asciiString "abc__def")
  assertAstOutput
    "compact strings allow a trailing underscore"
    "$abc_"
    (AST.asciiString "abc_")
  assertAstOutput
    "compact strings allow doubled leading underscores"
    "$__abc"
    (AST.asciiString "__abc")
  assertAstOutput
    "a lone compact underscore is an identifier string"
    "$_"
    (AST.asciiString "_")
  assertAstOutput
    "standard strings may contain a trailing underscore"
    "\"abc_\""
    (AST.asciiString "abc_")
  assertAstOutput
    "StandardString canonicalizes to SimpleIdentifierString when possible"
    "\"text\""
    (AST.asciiString "text")
  assertAstOutput
    "StandardString supports the empty string"
    "\"\""
    (AST.asciiString "")
  assertAstOutput
    "StandardString escapes quote and backslash"
    "\"say \\\"hi\\\" and \\\\ path\""
    (AST.asciiString "say \"hi\" and \\ path")
  assertAstOutput
    "StandardString decodes and canonicalizes escaped newlines"
    "\"first\\nsecond\""
    (AST.asciiString "first\nsecond")
  assertAstOutput
    "StandardString accepts and canonicalizes hexadecimal byte escapes"
    "\"\\0\\8\\08\\09\\1f\\7F\\ff\""
    (AST.asciiString ['\0', '\8', '\8', '\9', '\31', '\127', '\255'])
  assertParsed
    "StandardString hexadecimal escapes select ASCII-map characters"
    "\"\\0\\8\\08\\09\\1f\\7F\\ff\""
    (AsciiStringLiteral ['\0', '\8', '\8', '\9', '\31', '\127', '\255'])
  assertAstOutput
    "StandardString canonicalizes a hexadecimal newline to its named escape"
    "\"\\0A\""
    (AST.asciiString "\n")
  assertAstOutput
    "StandardString leaves nonsyntactic keyboard-visible characters literal"
    "\" !\\%&'()*+,-./:;<=>?@^_`{|}~\""
    (AST.asciiString " !%&'()*+,-./:;<=>?@^_`{|}~")
  assertAstOutput
    "StandardString line comments retain their terminating newline"
    "\"Comment test#this is a comment!\n\""
    (AST.asciiString "Comment test\n")
  assertParsed
    "StandardString comments may terminate at the closing quote"
    "\"Hello#, world!\""
    (AsciiStringLiteral "Hello")
  assertAstOutput
    "StandardString comments ending at a quote retain canonical rendering"
    "\"Hello#, world!\""
    (AST.asciiString "Hello")
  assertAstOutput
    "StandardString escapes a literal hash"
    "\"literal \\# character\""
    (AST.asciiString "literal # character")
  assertAstOutput
    "StandardString leaves a literal dollar sign unescaped"
    "\"literal $ character\""
    (AST.asciiString "literal $ character")
  assertAstOutput
    "StandardString escapes a literal percent sign"
    "\"literal \\% character\""
    (AST.asciiString "literal % character")
  assertAstOutput
    "string template interpolates a compound expression"
    "\"example%(2 + 2)\""
    (testStringTemplate
      [ templateLiteral "example"
      , StringTemplateInterpolation
          (Addition (natural 2) (natural 2))
      ])
  assertParsed
    "simple numeric interpolation has string-template syntax"
    "\"%4\""
    (testStringTemplate [StringTemplateInterpolation (natural 4)])
  assertParsed
    "library names may be simple interpolations"
    "\"%Str\""
    (testStringTemplate [StringTemplateInterpolation (ref "Str")])
  assertParsed
    "IdenStr is available to string templates"
    "\"%IdenStr\""
    (testStringTemplate [StringTemplateInterpolation (ref "IdenStr")])
  assertRejected
    "the removed weak interpolation marker is rejected"
    "\"%!Str\""
  assertParsed
    "a question mark after simple interpolation is literal text"
    "\"%Int?\""
    (testStringTemplate
      [ StringTemplateInterpolation (ref "Int")
      , templateLiteral "?"
      ])
  assertParsed
    "Maybe interpolation uses an explicit expression"
    "\"%(Maybe Int)\""
    (testStringTemplate
      [StringTemplateInterpolation
        (FunctionApplication (ref "Maybe") (ref "Int"))])
  assertParsed
    "an escaped question mark remains text after a simple interpolation"
    "\"%Int\\?\""
    (testStringTemplate
      [ StringTemplateInterpolation (ref "Int")
      , templateLiteral "?"
      ])
  assertParsed
    "an escaped question mark is accepted as ordinary string text"
    "\"\\?\""
    (AsciiStringLiteral "?")
  assertParsed "simple interpolation can reference the lexical scope" "\"%abc\""
    (testStringTemplate [StringTemplateInterpolation (IdentifierReference (SimpleIdentifierString "abc"))])
  assertParsed
    "a compact string can itself be interpolated"
    "\"%$abc\""
    (testStringTemplate
      [StringTemplateInterpolation (AsciiStringLiteral "abc")])
  assertParsed
    "signed interpolation requires the compound form"
    "\"%(-10)\""
    (testStringTemplate
      [StringTemplateInterpolation (Minus (natural 10))])
  assertRejected
    "signed interpolation rejects the simple form"
    "\"%-10\""
  assertParsed
    "a nested quoted string is one simple interpolation"
    "\"hello, %\"world\"!\""
    (testStringTemplate
      [ templateLiteral "hello, "
      , StringTemplateInterpolation (AsciiStringLiteral "world")
      , templateLiteral "!"
      ])
  assertParsed
    "operators outside parentheses remain template text"
    "\"%2 + 2\""
    (testStringTemplate
      [ StringTemplateInterpolation (natural 2)
      , templateLiteral " + 2"
      ])
  assertParsed
    "interpolation comments terminate at the closing parenthesis"
    "\"a%(2 # ignored)b\""
    (testStringTemplate
      [ templateLiteral "a"
      , StringTemplateInterpolation (natural 2)
      , templateLiteral "b"
      ])
  assertParsed
    "interpolation comments terminate at newline without emitting it"
    "\"a%(2 # ignored\n)b\""
    (testStringTemplate
      [ templateLiteral "a"
      , StringTemplateInterpolation (natural 2)
      , templateLiteral "b"
      ])
  assertParsed
    "template comments ignore interpolation and retain their newline"
    "\"a# ignored %4\nb\""
    (AsciiStringLiteral "a\nb")
  assertParsed
    "escaped hashes and percents remain literal template text"
    "\"\\#\\%%4\""
    (testStringTemplate
      [ templateLiteral "#%"
      , StringTemplateInterpolation (natural 4)
      ])
  assertAstOutput
    "parentheses inside nested strings do not close interpolation"
    "\"x%(\"a)b\")y\""
    (testStringTemplate
      [ templateLiteral "x"
      , StringTemplateInterpolation (AsciiStringLiteral "a)b")
      , templateLiteral "y"
      ])
  assertAstOutput
    "nested grouping composes inside interpolation"
    "\"x%((2 + 3) * 4)y\""
    (testStringTemplate
      [ templateLiteral "x"
      , StringTemplateInterpolation
          (Multiplication
            (Addition (natural 2) (natural 3))
            (natural 4))
      , templateLiteral "y"
      ])
  assertRejected "an empty interpolation is rejected" "\"%()\""
  assertRejected
    "an unterminated interpolation is rejected"
    "\"%(2 + 2\""
  assertRejected
    "an unescaped percent without an interpolation is rejected"
    "\"literal % character\""
  assertAllHexadecimalAsciiEscapes
  assertAstOutput
    "StandardString preserves multiline leading and trailing characters"
    "(\"  first\nsecond  \")"
    (AST.asciiString "  first\nsecond  ")
  assertParsed
    "StandardString treats syntax and comments as literal contents"
    "(\"\\#;(value)\n$still_text\")"
    (AsciiStringLiteral "#;(value)\n$still_text")
  assertAstOutput
    "strings use the ordinary concatenation operator"
    "$ab, $cd"
    (AST.asciiString "ab" <.> AST.asciiString "cd")
  assertAstOutput
    "strings use the ordinary access operator"
    "$abcd[1..3]"
    (AST.asciiString "abcd" <@> (natural 1 <..> natural 3))
  assertAstOutput
    "bounded super-ellipsis range"
    "(2..10)"
    (natural 2 <..> natural 10)
  assertAstOutput
    "open super-ellipsis ranges"
    "(2..; 10..-)"
    ((natural 2 ..+) <:> (natural 10 ..-))
  assertAstOutput
    "a prefix range starts at zero"
    "(..10)"
    (natural 0 <..> natural 10)
  assertAstOutput
    "inclusive natural range"
    "range 2 to 5"
    (rangeTo 2 5)
  assertAstOutput
    "open inclusive natural range"
    "range 2 up"
    (rangeUpwards 2)
  assertAstOutput
    "natural range access"
    "(1, 2, 3)[range 1 up]"
    ((natural 1 <.> natural 2 <.> natural 3) <@> rangeUpwards 1)
  assertAstOutput
    "bracket access binds before arithmetic"
    "$a + $b[$c]"
    (AST.asciiString "a" AST.+ (AST.asciiString "b" <@> AST.asciiString "c"))
  assertAstOutput
    "grouping moves bracket access outside arithmetic"
    "($a + $b)[$c]"
    ((AST.asciiString "a" AST.+ AST.asciiString "b") <@> AST.asciiString "c")
  assertAstOutput
    "bracket access chains associate left"
    "$a[$b][$c]"
    ((AST.asciiString "a" <@> AST.asciiString "b") <@> AST.asciiString "c")
  assertAstOutput
    "module scope retains an ordinary concatenation RHS"
    "a.(b, c)"
    (ScopedExpression (ref "a")
      (MapConcatenation (ref "b") (ref "c")))
  assertAstOutput
    "module scope retains strings as ordinary RHS expressions"
    "a.(\"b\", c)"
    (ScopedExpression (ref "a")
      (MapConcatenation (AsciiStringLiteral "b") (ref "c")))
  assertAstOutput "module scope accepts an empty RHS map"
    "a.()" (ScopedExpression (ref "a") (AtlasMap []))
  assertAstOutput "module scope accepts an arithmetic RHS"
    "a.(b + c)" (ScopedExpression (ref "a") (Addition (ref "b") (ref "c")))
  assertAstOutput "short module scope lowers to an identifier selector"
    "a.b" (scopeAccess (ref "a") "b")
  assertAstOutput "quoted module selection requires an identifier expression"
    "a.$\"name.with.dots\""
    (scopeAccess (ref "a") "name.with.dots")
  assertRejected "a quoted string is not implicitly a scope selector"
    "a.\"name.with.dots\""
  assertAstOutput "lookup evaluates an identifier operand"
    "~a" (Lookup (ref "a"))
  assertAstOutput "lookup accepts a concrete string operand"
    "~\"a\"" (Lookup (AsciiStringLiteral "a"))
  assertAstOutput "lookup retains a string-template operand"
    "~\"arg%Nat\""
    (Lookup (testStringTemplate
      [ templateLiteral "arg"
      , StringTemplateInterpolation (ref "Nat")
      ]))
  assertAstOutput "lookup accepts a computed parenthesized operand"
    "~(a + b)" (Lookup (Addition (ref "a") (ref "b")))
  assertAstOutput "postfix selection applies to the lookup result"
    "~\"arg%Nat\"[0]"
    (MapAccess
      (Lookup (testStringTemplate
        [ templateLiteral "arg"
        , StringTemplateInterpolation (ref "Nat")
        ]))
      (natural 0))
  let tupleOperand = MapConcatenation (ref "a") (ref "b")
  assertAstOutput "a parenthesized map is one lookup operand"
    "~(a, b)" (Lookup tupleOperand)
  assertRejected "lookup needs an operand" "~"
  mapM_ (\(value, expected) -> do
      assert "source rendering preserves the lookup node"
        (renderSourceExpression value == expected)
      assertAstOutput "rendered lookup reparses" expected value)
    [ (Lookup (ref "a"), "~a")
    , (Lookup (AsciiStringLiteral "a"), "~$a")
    , (Lookup tupleOperand, "~(a , b)")
    , (MapAccess (Lookup (ref "a")) (natural 0), "~a[0]")
    , (Lookup (Addition (ref "a") (ref "b")), "~(a + b)")
    , (MapAccess (scopeAccess (ref "_this") "a") (natural 0), "_this.a[0]")
    , (MapAccess (scopeAccess (ref "other") "a") (natural 1), "other.a[1]")
    ]
  let alternatives = EitherType (AST.asciiString "up") (AST.asciiString "down")
  assertAstOutput "assignment retains its complete alternative value"
    "x := $up | $down"
    (MapSpecification alternatives
      (DependentArgument
        (IdentifierExpressionBody (AsciiStringLiteral "x")) Nothing))
  assert "assignment rendering does not regroup a federation"
    (renderSourceExpression
      (MapSpecification alternatives
        (DependentArgument
          (IdentifierExpressionBody (AsciiStringLiteral "x")) Nothing))
      == "x := $up | $down")
  assert "quoted scope selectors are represented explicitly"
    (renderSourceExpression
      (scopeAccess (ref "this") "___Std.Int")
      == "this.$\"___Std.Int\"")
  assertAstOutput
    "bracket insertion accepts another bracket access"
    "$a[$b[$c]]"
    (AST.asciiString "a" <@> (AST.asciiString "b" <@> AST.asciiString "c"))
  assertAstOutput
    "bracket insertion accepts a postfix range"
    "$a[1..]"
    (AST.asciiString "a" <@> (natural 1 ..+))
  assertAstOutput
    "bracket insertion accepts a range with an identifier boundary"
    "$a[0..n]"
    (AST.asciiString "a" <@> (natural 0 <..> ref "n"))
  assertAstOutput
    "bracket insertion accepts an explicitly constructed map"
    "$a[(1; 2)]"
    (AST.asciiString "a" <@> (natural 1 <:> natural 2))
  let headTailAccess =
        AST.asciiString "a"
          <@> AtlasMap [natural 0, rangeUpwards 1]
  assertAstOutput
    "bracket insertion accepts an inline selector map"
    "$a[0; range 1 up]"
    headTailAccess
  assertAstOutput
    "bracket insertion accepts the grouped selector map"
    "$a[(0; range 1 up)]"
    headTailAccess
  assertAstOutput
    "bracket access accepts an explicitly constructed map on the left"
    "(2; 3)[0]"
    ((natural 2 <:> natural 3) <@> natural 0)
  assertAstOutput
    "grouping permits bracket access on a whole specification"
    "((2; 3) ~> (Nat; Nat))[0]"
    ( ((natural 2 <:> natural 3)
        ~> (ref "Nat" <:> ref "Nat"))
        <@> natural 0
    )
  assertAstOutput
    "declared syntax does not cross newline AST boundaries"
    "range\n2\nto\n5"
    (AtlasMap [ref "range", natural 2, ref "to", natural 5])
  assertAstOutput
    "a prefix range greedily continues across a newline"
    "(..\n10)"
    (natural 0 <..> natural 10)
  assertAstOutput
    "a postfix range can end before a closing delimiter"
    "(2..\n)"
    (natural 2 ..+)
  assertAstOutput
    "bracket access can select from a grouped postfix range"
    "((...) ..)[5]"
    (((...) ..+) <@> natural 5)
  assertAstOutput
    "a postfix range ends before lower-precedence concatenation"
    "2.., 5"
    ((natural 2 ..+) <.> natural 5)
  assertAstOutput
    "Haskell arithmetic precedence"
    "(1 + 2 * 3 ^ 4)"
    (natural 1 AST.+ natural 2 AST.* natural 3 AST.^ natural 4)
  assertAstOutput
    "parentheses override arithmetic precedence"
    "((1 + 2) * 3)"
    ((natural 1 AST.+ natural 2) AST.* natural 3)
  assertAstOutput
    "right-nested addition keeps necessary parentheses"
    "(1 + (2 + 3))"
    (natural 1 AST.+ (natural 2 AST.+ natural 3))
  assertAstOutput
    "redundant parentheses are omitted"
    "(((1 + (2 * (3 ^ 4)))))"
    (natural 1 AST.+ natural 2 AST.* natural 3 AST.^ natural 4)
  assertAstOutput
    "range endpoints accept arithmetic expressions"
    "(1 + 2..3 * 4)"
    ((natural 1 AST.+ natural 2) <..> (natural 3 AST.* natural 4))
  assertAstOutput
    "range concatenation"
    "(1..3, 5..7)"
    ((natural 1 <..> natural 3) <.> (natural 5 <..> natural 7))
  assertParsed
    "a trailing comma concatenates an empty map"
    "(1,)"
    ((<.>)
      (natural 1)
      (AtlasMap []))
  assertAstOutput
    "a trailing comma retains its semantic value"
    "(1,)"
    (natural 1 <.> AST.emptyMap)
  assertAstOutput
    "a trailing comma works at the inferred map boundary"
    "1,"
    (natural 1 <.> AST.emptyMap)
  assertAstOutput
    "a trailing comma can precede a newline and closing delimiter"
    "(1, # no right operand\n)"
    (natural 1 <.> AST.emptyMap)
  assertAstOutput
    "a comma followed by an expression across a newline stays infix"
    "(1,\n2)"
    (natural 1 <.> natural 2)
  assertParsed
    "a trailing comma appends an empty map to an existing concatenation"
    "(1, 2,)"
    ((natural 1 <.> natural 2) <.> AST.emptyMap)
  assertAstOutput
    "an existing concatenation retains the postfix empty map"
    "(1, 2,)"
    ((natural 1 <.> natural 2) <.> AST.emptyMap)
  assertAstOutput
    "a trailing comma can precede a map separator"
    "(1,; 2)"
    ((natural 1 <.> AST.emptyMap) <:> natural 2)
  assertAstOutput
    "access consumes a concatenated range insertion"
    "...[1..3, 5..7]"
    ((...) <@> ((natural 1 <..> natural 3) <.> (natural 5 <..> natural 7)))
  assertAstOutput
    "parentheses can concatenate an access result"
    "(...[1], 2)"
    (((...) <@> natural 1) <.> natural 2)
  assertAstOutput
    "map expressions are concatenation operands"
    "((1; 2), (3; 4))"
    ((natural 1 <:> natural 2) <.> (natural 3 <:> natural 4))
  assertAstOutput
    "unary grouping does not manufacture map expansion"
    "((1 + 2); (3 * 4))"
    ((natural 1 AST.+ natural 2) <:> (natural 3 AST.* natural 4))
  assertAstOutput
    "outer map parentheses are inferred"
    "2 + 3"
    (natural 2 AST.+ natural 3)
  assertAstOutput
    "completed lines become map elements"
    "2\n3"
    (natural 2 <:> natural 3)
  assertAstOutput
    "a newline after an operator continues the expression"
    "2 +\n3\n4"
    ((natural 2 AST.+ natural 3) <:> natural 4)
  assertAstOutput
    "comments do not hide a required continuation"
    "2 + # continue addition\n3\n# blank comment line\n4"
    ((natural 2 AST.+ natural 3) <:> natural 4)
  assertAstOutput
    "blank lines do not create empty map elements"
    "\n# heading\n2\n\n# between values\n3\n"
    (natural 2 <:> natural 3)
  assertAstOutput
    "a semicolon separates a postfix range from the next map line"
    "2..;\n3..-"
    ((natural 2 ..+) <:> (natural 3 ..-))
  assertAstOutput
    "ellipsis is complete despite ending in dots"
    "...\n2"
    ((...) <:> natural 2)
  assertAstOutput
    "bounded range and concatenation operators continue across lines"
    "2..\n4,\n5.."
    ((natural 2 <..> natural 4) <.> (natural 5 ..+))
  assertAstOutput
    "an ambiguous postfix range greedily consumes a following operand"
    "(2..\n4)"
    (natural 2 <..> natural 4)
  assertAstOutput
    "exponentiation continues and remains right associative"
    "2 ^\n3 ^\n4"
    (natural 2 AST.^ natural 3 AST.^ natural 4)
  assertAstOutput
    "newlines separate expressions in an explicit map"
    "(2\n3)"
    (natural 2 <:> natural 3)
  assertAstOutput
    "newline inference applies independently to nested maps"
    "((1\n2)\n(3\n4))"
    ((natural 1 <:> natural 2) <+> (natural 3 <:> natural 4))
  assertAstOutput
    "separately parenthesized expressions form an implicit outer map"
    "(1)\n2"
    (natural 1 <:> natural 2)
  assertAstOutput
    "parentheses inside comments do not affect outer-map inference"
    "(1)\n2 # ) is only a comment"
    (natural 1 <:> natural 2)
  assertAstOutput
    "operator continuation also applies in explicit maps"
    "(2 +\n3\n4)"
    ((natural 2 AST.+ natural 3) <:> natural 4)
  assertAstOutput
    "newlines inside unfinished expressions are ignored"
    "(2 + \n 3)"
    (natural 2 AST.+ natural 3)
  assertAstOutput
    "multiline parenthesized expressions remain one expression"
    "(2 +\n3)\n4"
    ((natural 2 AST.+ natural 3) <:> natural 4)
  assertParsed
    "exponentiation associates right"
    "(2 ^ 3 ^ 4)"
    ((AST.^)
      (natural 2)
      ((AST.^) (natural 3) (natural 4)))
  assertParsed
    "addition associates left"
    "(1 + 2 + 3)"
    ((AST.+)
      ((AST.+) (natural 1) (natural 2))
      (natural 3))
  assertParsed
    "access associates left"
    "...[1][2]"
    ((<@>)
      ((<@>) (...) (natural 1))
      (natural 2))
  assertParsed
    "map is itself an expression"
    "((1; 2), (3; 4))[0]"
    ((<@>)
      ((<.>)
        (AtlasMap [natural 1, natural 2])
        (AtlasMap [natural 3, natural 4]))
      (natural 0))
  assertAstOutput
    "a single unparenthesized expression stays itself"
    "10"
    (natural 10)
  assertAstOutput
    "one trailing semicolon is ignored"
    "(1; 2; # trailing separator\n)"
    (natural 1 <:> natural 2)
  assertRejected "multiple trailing semicolons are rejected" "(1; 2;;)"
  assertRejected "SimpleIdentifierString rejects a missing body" "$"
  assertAstOutput "SimpleIdentifierString accepts a leading apostrophe"
    "$'bad" (AST.asciiString "'bad")
  assertRejected "SimpleIdentifierString rejects an apostrophe without a body" "$'"
  assertRejected "SimpleIdentifierString requires alphanumeric after apostrophe" "$'_bad"
  assertParsed "a hyphen terminates a compact string and starts subtraction" "$bad-name"
    (Subtraction (AsciiStringLiteral "bad") (IdentifierReference (SimpleIdentifierString "name")))
  assertRejected "StandardString rejects unsupported escapes" "\"bad\\t\""
  assertParsed "percent introduces a lexical interpolation" "\"bad%value\""
    (testStringTemplate [templateLiteral "bad", StringTemplateInterpolation (IdentifierReference (SimpleIdentifierString "value"))])
  assertRejected "StandardString rejects the obsolete dollar escape" "\"bad\\$value\""
  assertRejected "StandardString rejects an unterminated literal" "\"bad"
  assertRejected "ASCII strings reject characters outside the ASCII map" "\"λ\""
  assertRejected "multiple trailing commas are rejected" "(1,,)"
  assertRejected "standalone brackets are not an empty map" "[]"
  assertRejected "bracket access requires an insertion" "$a[]"
  assertRejected
    "multiple trailing commas after concatenation are rejected"
    "(1, 2,,)"
  assertRejected "empty entries in the middle are rejected" "(1;;2)"
  assertRejected "bounded ranges are non-associative" "(1..2..3)"
  assertRejected "prefix and postfix ranges cannot be chained" "(..2..)"
  assertRejected "adjacent range markers cannot be chained" "(1....2)"
  assertRejected "the old explicit plus spelling is rejected" "(1..+)"
  assertParsed "AST range pattern captures an origin expression" "range (1 + 2) to 5"
    (rangeCall "range" (Addition (natural 1) (natural 2)) (UpperBound (natural 5)))
  assertParsed "AST range pattern captures a target expression" "range 1 to (2 + 3)"
    (rangeCall "range" (natural 1) (UpperBound (Addition (natural 2) (natural 3))))
  assertParsed "range-like names remain whole references" "range1to2"
    (IdentifierReference (SimpleIdentifierString "range1to2"))
  assertAstOutput
    "parentheses permit an explicitly nested range"
    "((1..2)..)"
    ((natural 1 <..> natural 2) ..+)
  assertParsed
    "a parenthesized Ellipsis can be a postfix range argument"
    "((...)..)"
    ((..+) (...))
  assertAstOutput
    "a parenthesized Ellipsis can be a prefix range argument"
    "(..(...))"
    (natural 0 <..> (...))
  assertAstOutput
    "a parenthesized Ellipsis can be a bounded range argument"
    "((...)..2; 1..(...))"
    (((...) <..> natural 2) <:> (natural 1 <..> (...)))
  assertRejected
    "a bare Ellipsis cannot be a postfix range argument"
    "(... ..)"
  assertRejected
    "a bare Ellipsis cannot be a prefix range argument"
    "(.. ...)"
  assertRejected
    "a bare Ellipsis cannot be a bounded lower argument"
    "(... .. 2)"
  assertRejected
    "a bare Ellipsis cannot be a bounded upper argument"
    "(1.. ...)"
  assertRejected "addition requires a right operand" "(1 +)"
  assertRejected "parentheses must be balanced" "((1 + 2)"
  assertAstOutput
    "a prefix operator on the next line starts a new map member"
    "2\n+ 3"
    (natural 2 <:> AST.plus (natural 3))
  assertAstOutput
    "separate parenthesized maps form an implicit outer map"
    "(1)\n(2)"
    (natural 1 <:> natural 2)

assert :: String -> Bool -> IO ()
assert = assertBool

propAstRoundTrip :: H.Property
propAstRoundTrip = H.property $ do
  expressionValue <- H.forAll genExpression
  let rendered = renderExpression expressionValue
  case parseDatraAst rendered of
    Left message -> do
      H.footnote (renderParseFailure message)
      H.failure
    Right roundTripped -> renderExpression roundTripped H.=== rendered

propNaturalMapParsing :: H.Property
propNaturalMapParsing = H.property $ do
  values <- H.forAll
    (Gen.list (Range.linear 0 40) (Gen.integral (Range.linear 0 100000)))
  let source = "(" <> joinWith "; " (map show values) <> ")"
      expected = normalizeExpression (AtlasMap (map EllipsisNatural values))
  parsed <- H.evalIO (parseSource ("(" <> source <> "\n)"))
  parsed H.=== Right expected

genExpression :: H.Gen Expression
genExpression =
  Gen.recursive Gen.choice
    [ EllipsisNatural <$> Gen.integral (Range.linear 0 1000)
    , pure EllipsisLiteral
    , ref <$> Gen.element ["nothing", "true", "false", "Nat", "Int", "Str", "IdenStr", "Bool", "AST", "IntRange", "NatRange", "IntValRange", "NatValRange"]
    , IdentifierReference <$> genIdentifierString
    , pure (ref "_this")
    , datraRef <$> Gen.element
        [["add"], ["abs"], ["syntax", "if"]]
    , AsciiStringLiteral
        <$> Gen.list (Range.linear 0 24) (Gen.enum '\0' '\255')
    , genRangeExpression
    ]
    [ AtlasMap <$> Gen.list (Range.linear 0 6) genExpression
    , ArgumentativeMap <$> Gen.list (Range.linear 0 6) genExpression
    , pure Skip
    , MapSequence <$> Gen.list (Range.linear 0 6) genExpression
    , Gen.subterm2 genExpression genExpression FunctionType
    , Gen.subterm2 genExpression genExpression FunctionApplication
    , Gen.subterm2 genExpression genExpression ScopedExpression
    , Gen.subterm2 genExpression genExpression
        (\binding result -> FunctionBody [generatedDeclaration binding] result)
    , Gen.subterm genExpression (testStringTemplate . (:[]) . StringTemplateInterpolation)
    , Gen.subterm genExpression IdentifierExpression
    , Gen.subterm2 genExpression genExpression MapExpansion
    , Gen.subterm2 genExpression genExpression SuperEllipsisRange
    , Gen.subterm genExpression SuperEllipsisRangePlus
    , Gen.subterm genExpression SuperEllipsisRangeMinus
    , Gen.subterm2 genExpression genExpression Addition
    , Gen.subterm2 genExpression genExpression Subtraction
    , Gen.subterm genExpression Plus
    , Gen.subterm genExpression Minus
    , Gen.subterm2 genExpression genExpression Multiplication
    , Gen.subterm2 genExpression genExpression Exponentiation
    , Gen.subterm2 genExpression genExpression Equality
    , Gen.subterm2 genExpression genExpression Inequality
    , Gen.subterm2 genExpression genExpression EitherType
    , Gen.subterm2 genExpression genExpression MapConcatenation
    , Gen.subterm2 genExpression genExpression MapAccess
    , Gen.subterm2 genExpression genExpression MapSpecification
    , Gen.subterm2 genExpression genExpression Overload
    , Gen.subterm2 genExpression genExpression SafeOverload
    , DependentArgument
        <$> (literalIdentifierExpression <$> genIdentifierString)
        <*> (Just <$> genExpression)
    ]

genRangeExpression :: H.Gen Expression
genRangeExpression = rangeCall
  <$> Gen.element ["range", "from"]
  <*> endpoint
  <*> Gen.choice [UpperBound <$> endpoint, pure Upwards, pure Downwards]
  where
    endpoint = integer <$> Gen.integral (Range.linear (-1000) 1000)

genIdentifierString :: H.Gen SimpleIdentifierString
genIdentifierString = do
  prefix <- Gen.choice
    [ (: []) <$> Gen.element (['a' .. 'z'] <> ['A' .. 'Z'])
    , do
        first <- Gen.element ['_', '\'']
        second <- Gen.element
          (['a' .. 'z'] <> ['A' .. 'Z'] <> ['0' .. '9'])
        pure [first, second]
    ]
  rest <-
    Gen.list
      (Range.linear 0 12)
      (Gen.element
        (['_', '\'']
          <> ['a' .. 'z']
          <> ['A' .. 'Z']
          <> ['0' .. '9']))
  pure (SimpleIdentifierString (prefix <> rest))

joinWith :: String -> [String] -> String
joinWith _ [] = ""
joinWith _ [value] = value
joinWith separator (value : values) =
  value <> separator <> joinWith separator values

assertAllHexadecimalAsciiEscapes :: IO ()
assertAllHexadecimalAsciiEscapes = do
  mapM_ assertTwoDigitEscape [0 .. 255]
  mapM_ assertOneDigitEscape [0 .. 15]
  where
    assertTwoDigitEscape byteValue =
      assertHexadecimalEscape
        ("two-digit hexadecimal escape " <> hexadecimalByte byteValue)
        (hexadecimalByte byteValue)
        byteValue

    assertOneDigitEscape byteValue =
      assertHexadecimalEscape
        ("one-digit hexadecimal escape " <> hexadecimalDigit byteValue)
        (hexadecimalDigit byteValue)
        byteValue

    assertHexadecimalEscape label digits byteValue =
      assertParsed
        label
        ("\"\\" <> digits <> "\"")
        (AsciiStringLiteral [chr byteValue])

    hexadecimalByte byteValue =
      case hexadecimalDigit byteValue of
        [digit] -> ['0', digit]
        digits -> digits

    hexadecimalDigit byteValue =
      map toUpper (showHex byteValue "")

assertLocatedParse :: IO ()
assertLocatedParse = do
  result <- parseSourceLocated AllStandardLibrary testSourceName "(1; 2)"
  case result of
    Left message -> fail
      ("located parse unexpectedly failed: " <> renderParseFailure message)
    Right
        (Located
          (SourceSpan source start end)
          (AtlasMap [EllipsisNatural 1, EllipsisNatural 2])) ->
      assert
        "located parsing uses an in-memory source span"
        ( source == testSourceName
          && start == SourcePosition 0 1 1
          && end == SourcePosition 6 1 7
        )
    Right actual ->
      fail ("located parse returned an unexpected value: " <> show actual)

assertAstSyntax :: IO ()
assertAstSyntax = do
  assert "ASCII-string syntax chooses its canonical spelling"
    ( renderExpression (AST.asciiString "name_1") == "$name_1"
      && renderExpression (AST.asciiString "a\"b\\c\n")
        == "\"a\\\"b\\\\c\\n\""
    )
  assert "template rendering delimits a reference before a literal optional suffix"
    ( renderExpression
        (testStringTemplate
          [ StringTemplateInterpolation (ref "Int")
          , templateLiteral "?"
          ])
        == "\"%((ref $Int))?\""
    )
  assert "sequential and expansion symbols construct canonical AST nodes"
    ( renderExpression
        ((natural 1 <:> natural 2) <+> (natural 3 <:> natural 4))
        == "(<+> (<:> 1 2) (<:> 3 4))"
    )
  assert "empty and unary AST products normalize structurally"
    ( renderExpression (MapSequence [natural 1]) == "1"
      && renderExpression (MapExpansion (AtlasMap []) (natural 1)) == "1"
      && renderExpression (MapExpansion (natural 1) (AtlasMap [])) == "1"
    )
  assert "range, arithmetic, concatenation, and access symbols construct ASTs"
    ( renderExpression
        ( ((natural 1 AST.+ natural 2 AST.* natural 3) <..> (...))
            <.> ((natural 4 ..+) <@> (natural 5 ..-))
        )
        == "(<.> (<..> (+ 1 (* 2 3)) ...) (<@> (..+ 4) (..- 5)))"
    )
  assert "the specification symbol constructs its canonical AST node"
    ( renderExpression
        (((natural 2 <..> natural 5) ~> ref "Nat"))
        == "(~> (<..> 2 5) (ref $Nat))"
    )
  assertEqual
    "bounded from calls retain their checked captures"
    "(apply-func (ref $'from) (<:> 2 5))"
    (renderExpression (fromTo 2 5))
  assertEqual
    "directional from calls retain the private direction type"
    "(apply-func (ref $'from) (<:> 2 $up))"
    (renderExpression (fromUpwards 2))
  assert "library types render as identifier references"
    (renderExpression (ref "Nat") == "(ref $Nat)")

assertIdentifierOperatorAstSyntax :: IO ()
assertIdentifierOperatorAstSyntax = do
  assert "scalar literal expressions retain their AST symbol"
    (renderExpression (IdentifierExpression (ref "name"))
      == "($ (ref $name))")
  assert "identifier templates render through the shared string AST"
    ( renderExpression template == "($ \"hello %((ref $Int))\")"
      && renderSourceExpression template == "$\"hello %Int\""
    )
  where
    template = IdentifierExpression
      (testStringTemplate
        [ templateLiteral "hello"
        , templateLiteral sourceSpace
        , StringTemplateInterpolation (ref "Int")
        ])

assertAstOutput :: String -> String -> Expression -> IO ()
assertAstOutput label source expected = do
  result <- parseSource ("(" <> source <> "\n)")
  case result of
    Left message -> fail
      (label <> ": unexpected parse failure: " <> renderParseFailure message)
    Right actual
      | canonicalAst actual == canonicalAst expected ->
          assertAstRoundTrip label (renderExpression actual)
      | otherwise ->
          fail
            ( label
                <> ": expected "
                <> show (canonicalAst expected)
                <> ", got "
                <> show (canonicalAst actual)
            )
  where
    canonicalAst = toOperatorExpression . normalizeExpression

assertAstRoundTrip :: String -> String -> IO ()
assertAstRoundTrip label renderedAst =
  case renderExpression <$> parseDatraAst renderedAst of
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

assertRejected :: String -> String -> IO ()
assertRejected label source = do
  result <- parseSource ("(" <> source <> "\n)")
  case result of
    Left _ -> pure ()
    Right actual ->
      fail (label <> ": unexpectedly parsed as " <> show actual)

assertParsed :: String -> String -> Expression -> IO ()
assertParsed label source expected = do
  result <- parseSource ("(" <> source <> "\n)")
  case result of
    Left message -> fail
      (label <> ": unexpected parse failure: " <> renderParseFailure message)
    Right actual
      | actual == expected -> pure ()
      | otherwise ->
          fail
            ( label
                <> ": expected "
                <> show expected
                <> ", got "
                <> show actual
            )

parseSource :: String -> IO (Either ParseFailure Expression)
parseSource source =
  fmap locatedValue <$> parseSourceLocated AllStandardLibrary testSourceName source

parseSourceLocated
  :: StandardLibraryVisibility
  -> FilePath
  -> String
  -> IO (Either ParseFailure (Located Expression))
parseSourceLocated visibility =
  parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    visibility emptyPreparedModules

containsFunctionBody :: Expression -> Bool
containsFunctionBody FunctionBody {} = True
containsFunctionBody value = any containsFunctionBody (expressionChildren value)

-- Source expectations describe the emitted AST directly. Keep these independent
-- of the parser's syntax expansion so they can catch changes in that expansion.
ref :: String -> Expression
ref = IdentifierReference . SimpleIdentifierString

scopeAccess :: Expression -> String -> Expression
scopeAccess source name = ScopedExpression source
  (IdentifierReference (SimpleIdentifierString name))

templateLiteral :: String -> StringTemplateInterpolation Expression
templateLiteral = StringTemplateInterpolation . AsciiStringLiteral

testStringTemplate
  :: [StringTemplateInterpolation Expression]
  -> Expression
testStringTemplate parts =
  case NonEmpty.nonEmpty parts of
    Just nonEmptyParts -> StringTemplate nonEmptyParts
    Nothing -> error "test attempted to construct an empty string template"

modified :: DeclarationModifier -> Expression -> Expression
modified modifier expressionValue =
  case applyDeclarationModifier modifier expressionValue of
    Just result -> result
    Nothing -> error "test declaration modifier is invalid"

generatedDeclaration :: Expression -> DependentDeclaration Expression Expression
generatedDeclaration = DependentDeclaration
  (literalIdentifierExpression (SimpleIdentifierString "generated"))
  []

datraRef :: [String] -> Expression
datraRef = foldl scopeAccess (ref "datra")

integer :: Integer -> Expression
integer value
  | value < 0 = Minus (natural (fromInteger (negate value)))
  | otherwise = natural (fromInteger value)

rangeTo, fromTo :: Integer -> Integer -> Expression
rangeTo start end = rangeCall "range" (integer start) (UpperBound (integer end))
fromTo start end = rangeCall "from" (integer start) (UpperBound (integer end))

rangeUpwards, rangeDownwards, fromUpwards :: Integer -> Expression
rangeUpwards start = rangeCall "range" (integer start) Upwards
rangeDownwards start = rangeCall "range" (integer start) Downwards
fromUpwards start = rangeCall "from" (integer start) Upwards

data RangeEnd = UpperBound Expression | Upwards | Downwards

rangeCall :: String -> Expression -> RangeEnd -> Expression
rangeCall name start end = FunctionApplication
  (ref ('\'' : name))
  (AtlasMap [start, endpoint])
  where
    endpoint = case end of
      UpperBound value -> value
      Upwards -> AsciiStringLiteral "up"
      Downwards -> AsciiStringLiteral "down"
