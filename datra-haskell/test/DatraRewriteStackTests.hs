{-# LANGUAGE PatternSynonyms #-}

module DatraRewriteStackTests (main) where

import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef, writeIORef)
import Data.List (find, isInfixOf, isPrefixOf)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (isJust)
import Datra.TestSupport
  ( assertAstRoundTripWithSourceName
  , evaluatedDependentDeclaration
  , hostDoExpression
  , hostScope
  , parseDatraWithSourceName
  , ref
  , renderParseFailure
  , sourceDeclarationBinding
  , templateLiteral
  , testBlockEntry
  , testNameLang
  , testStaticHeadName
  , testStringTemplate
  )
import DatraHost (datraDeclaration)
import DatraLanguage.AST
  ( BranchCapture (..)
  , DeclarationBranchProvider (..)
  , DeclarationBranchReference (..)
  , DependentDeclaration
  , DependentDeclarationBody (..)
  , Expression (..)
  , LiteralTemplatePart (..)
  , SimpleIdentifierString
  , StringTemplateInterpolation (..)
  , addDeclarationModifier
  , addDeclarationModifiers
  , declareValue
  , dependentDeclarationBody
  , dependentDeclarationHead
  , expressionChildren
  , literalIdentifierExpression
  , normalizeExpression
  , staticStringTemplate
  )
import DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , groupSyntax
  , openSyntaxGroup
  , unresolvedSequence
  , pattern AccessExpression
  , pattern ReverseMapSpecification
  , pattern UnresolvedApplication
  )
import Datra.TestSyntax
  ( asciiString
  , contextualAccessAt
  , dependentArgumentType
  , ident
  , natural
  , optionalDependentType
  , staticNaturalLiteral
  )
import Datra.TestSyntax qualified as AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualIt, ContextualThis)
  )
import DatraLanguage.DependentDeclaration
  ( DeclarationModifier (..)
  , dependentDeclaration
  , dependentDeclarationBranches
  , dependentDeclarationBranchTemplate
  )
import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import DatraLanguage.Diagnostics
  ( DatraError (datraErrorReason)
  , Located (locatedValue)
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReport (..)
  , ParseFailure
  , SyntaxRewriteFailure (..)
  )
import DatraLanguage.Diagnostics.Localization
  ( Locale (English)
  , renderDatraError
  )
import DatraLanguage.Pretty (renderExpression)
import DatraLanguage.SlotIndex (nextSlot, slotOffset, zeroSlot)
import DatraTypes
  ( BooleanValueView (..)
  , Decision (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , EvaluatedExpressionBlock
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (..)
  , MapLengthFailure (IndeterminateMapLength)
  , PrimitiveFunctionBodyKind (ConditionalBody)
  , SymbolicTermF (..)
  , negativeInfinityLimit
  , positiveInfinityLimit
  , PresentationOutcome (PresentationUnavailable)
  , NameOverlap (..)
  , SlotBinding (UnnamedSlot)
  , SyntaxCategory (BlockAST)
  , ValuePresentation (DeclarationPresentation)
  , accessValues
  , anyTypeValue
  , booleanCondition
  , booleanNotValue
  , booleanOrValues
  , booleanTypeValue
  , booleanValue
  , canonicalValueText
  , classifyBooleanValue
  , coalizeDependentDeclarationFamily
  , coalizeValue
  , decideValueSubfederation
  , declarationExpressionTypeValue
  , eitherValue
  , equalValues
  , evaluatedExpressionBlockInputs
  , evaluatedExpressionBlockProviders
  , greaterOrEqualValues
  , greaterThanValues
  , identifierTypeValue
  , integerTypeValue
  , interpretedDependentDeclarationFamily
  , interpretedExpressionBlock
  , interpretedInhabitant
  , interpretedInteger
  , justValue
  , lessOrEqualValues
  , lessThanValues
  , makeBinderName
  , makeFlatAtlasMap
  , makeIntegerLimit
  , makePrimitiveFunctionBody
  , makeSyntaxExpressionValue
  , moduleEvaluationIdentity
  , namedSlotTypeValue
  , prepareDependentSlot
  , rootEvaluationIdentity
  , SlotNameRequirement (..)
  , makeNamedSlotBinding
  , specifyValues
  , subfederationValues
  , naturalTypeValue
  , naturalValue
  , nothingValue
  , rangeTypeValue
  , syntaxCategoryTypeValue
  , valuedNaturalRangeUpwardsValue
  , valuedNaturalRangeValue
  , valuedRangeTypeValue
  , valuesProveEqual
  )
import DatraTypes.Strings qualified as Strings
import DatraTypes.Module (ModuleImportMode (..), singletonPreparedModules)
import DatraTypes.Module.Source (ModuleSource (..))
import DatraTypes.Scope
  ( DependentDeclarationBinding
  , Scope
  , ScopedDependentDeclaration
  , declarationGroupMembers
  , scopedDeclarationEvidence
  , scopedDeclarationOccurrence
  )
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , invokeSyntaxBranch
  , makeSyntaxEvaluator
  , observeSyntaxExpression
  , observeSyntaxTarget
  )
import Evaluation.Declaration.Admission (declarationNameEvidenceFor)
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings
  , evaluateDeclarationScope
  , evaluateExpressionInScope
  , executeExpressionBlock
  , executeExpressionInScope
  , runEval
  )
import Evaluation.Syntax (syntaxEvaluator)
import Evaluation.Module (installPreparedModules, prepareModule)
import Evaluation.Scope
  ( AccessReceiverView (..)
  , accessReceiverView
  , bindOpenInhabitant
  , bindSyntaxSlot
  , evaluatedDeclarationBinding
  , evaluatedRuleHookBinding
  , extendDependentDeclarations
  , openIsolatedProvider
  , reserveDeclarationOccurrences
  , scopeDependentDeclarationBranches
  , scopeVisibleDeclarationCandidates
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationHead
  )
import Evaluation.Scope.Contextual (extendConstantContextualScope)
import Evaluation.Scope.Refinement
  ( ScopeRefinementOutcome (..)
  , TruthPolarity (..)
  , decideSubfederationInScope
  , evaluateConditionalCall
  , evaluateConditionalInScope
  , evaluateShortCircuitAnd
  , evaluateShortCircuitOr
  , imposeValueConditionInScope
  , refineValueInScope
  )
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , admitDeclarationFrame
  , installBlockPublications
  , installFrameLayer
  , tieFrameDeclarations
  )
import Parsing (parseDatraRawLocatedWithSourceName)
import Datra.TestSupport
  ( SourceFailure (..)
  , loadStandardLibraryScope
  , renderInterpretedValueInScope
  , runExpressionIn
  , runProgramIn
  )
import StringInterpolation.Exact (matchExactSegments)
import SyntaxRewriting (rewriteStandaloneSyntax)
import SyntaxRewriting.Types
  ( candidateContinuationScope
  , completeCandidateContinuation
  , initialCandidateContinuation
  , rebaseCandidateContinuation
  )
import System.IO.Unsafe (unsafePerformIO)
import Test.Tasty (TestTree, defaultMain, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure, testCase)

main :: IO ()
main = defaultMain testTree

testTree :: TestTree
testTree =
  testGroup "Datra rewrite stack"
    [ testGroup "core rewrite stack scope transitions"
        [ testCase "declaration-owned rewriting"
            testDeclarationOwnedRewriting
        , testCase "ordinary declarations wake earlier uses"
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
        , testCase "semicolon, newline, and terminated block capture regressions"
            testSemicolonNewlineAndTerminatedBlockRegressions
        ]
    , testGroup "rewrite stack regressions"
        [ testCase "non-let declarations do not wake earlier blocked slots"
            testNonLetDoesNotWakeEarlierSlot
        , testCase "multiline forward value let unblocks earlier specification across lines"
            testMultilineForwardValueLet
        , testCase "out-of-order finalization preserves source-order visibility and admission"
            testOutOfOrderSourceVisibility
        , testCase "non-let and let with the same name in one frame fail admission"
            testSameFrameNonLetAndLetOverlap
        , testCase "multiline forward prefix template let wakes earlier unresolved phrase"
            testMultilineForwardPrefixTemplateLet
        , testCase "multiline forward infix and circumfix template lets wake earlier phrases"
            testMultilineForwardInfixCircumfixTemplateLet
        , testCase "forward template lets cover optional names, optional values, specification, and subfederation"
            testForwardTemplateOptionalSpecSubfederation
        , testCase "unrelated let publications do not spuriously wake suspended nodes"
            testUnrelatedLetDoesNotWakeSuspended
        , testCase "do continuation stays isolated across line breaks and nested shadowing"
            testDoContinuationIsolationAndNesting
        , testCase "modifier captures do not prematurely publish unmodified declarations"
            testModifierCaptureNoPrematurePublication
        , testCase "unreferenced let bodies remain lazy during rewriting"
            testUnreferencedLetRemainsLazy
        , testCase "mutually referencing forward let templates and types resolve without deadlock"
            testMutualSelfReferentialLet
        , testCase "waking suspended nodes preserves intermediate scopes"
            testWakePreservesIntermediateScopes
        , testCase "forward let declaration modifiers resolve in do block capture"
            testForwardLetDeclarationModifierInDo
        , testCase "custom circumfix modifier invalid order reports written and canonical forms"
            testCustomCircumfixModifierInvalidOrder
        , testCase "modifier witness fallback reports modifier role lists"
            testModifierWitnessFallbackDiagnostic
        , testCase "whole-capture template does not steal local capture parameters"
            testWholeCaptureDoesNotStealCaptureParameter
        , testCase "mutually cyclic let templates resolve with and without explicit signatures"
            testCyclicLetWithAndWithoutSignature
        , testCase "coupled std-style cyclic range declarations resolve and wake earlier waiters"
            testCoupledStdStyleCycleAndUnrelatedWaiter
        , testCase "custom let modifier wrapping cyclic declarations settles and verifies"
            testCyclicCustomLetModifier
        , testCase "forward template head and alternation cycle settles via unified demands"
            testCyclicTemplateHeadAndAlternationDemands
        , testCase "cyclic let templates cover optional names, optional values, specification, and subfederation"
            testCyclicOptionalSpecAndSubfederation
        , testCase "speculative verification skips already-proved captures (delta-only refresh)"
            testDeltaOnlySpeculativeVerification
        , testCase "type mismatch inside a cyclic declaration rolls back speculation"
            testCyclicTypeMismatchRollsBack
        , testCase "competing template falls back when cyclic branch refutes at verification"
            testCompetingCyclicBranchRefutesAndSelectsFallback
        , testCase "non-let forward mutual cycle rolls back instead of bypassing lexical visibility"
            testNonLetForwardMutualCycleRollsBack
        , testCase "valid mutual cycle settles alongside an unrelated missing identifier"
            testValidCycleAlongsideGenuinelyMissingIdentifier
        , testCase "cyclic from/range hooks enforce finite origins, directional infinity exclusion, optional names, and bare direction captures"
            testRangeHooksAndCyclicStdBlock
        , testCase "speculative container propagates whole-frame admission error instead of rolling back"
            testSpeculationPropagatesWholeFrameAdmissionError
        , testCase "speculative container propagates verified block-capture and sibling block-capture admission errors"
            testSpeculationPropagatesBlockCaptureAdmissionError
        , testCase "enterLineSplit and enterUngroupedSequence preserve candidate rejections"
            testLineSplitAndUngroupedSplicePreserveRejections
        , testCase "verifyDeferredSlots refreshes ReadyTree selection/slotBindings and verifies partial progress"
            testVerifyDeferredSlotsRefreshesSelectionAndPartialProgress
        , testCase "candidate block-capture admission skips refuted candidates and enforces on wake"
            testCandidateBlockCaptureAdmissionDefersToAcceptAndEnforcesOnWake
        , testCase "Exact.matchExactSegments uses full-length trailing capture boundary and short-circuits empty matches"
            testExactTrailingCaptureBoundaryAndShortCircuit
        , testCase "installBlockPublications preserves AdmittedDeclarations on unaffected and partially stripped local layers"
            testInstallBlockPublicationsPreservesAdmittedLayers
        , testCase "unified cfRight splicing preserves source order before visited right slots"
            testUnifiedRightSlotSplicingPreservesOrder
        , testCase "commitMatchSequence losing rejections do not fail enclosing NoSelection container"
            testCommitMatchSequenceRejectionsIsolated
        , testCase "DemandPhraseSyntax wakes preserve RewriteQualifiedPhrase and SelectOperand boundaries"
            testDemandPhraseSyntaxGatedByPurpose
        , testCase "PlainContainer siblings neither force nor leak named bindings and nested speculated sequences enforce admission"
            testPlainContainerIsolationAndSpeculatedSequenceAdmission
        , testCase "WholeCaptureExtent non-matches skip without rejection for string and non-string rules while positive controls match"
            testWholeCaptureExtentNonMatchAndPositiveControl
        , testCase "comparison expressions evaluate operands concretely and suspend on forward let blockers"
            testComparisonOperandsEvaluatedAndWoken
        , testCase "ResolutionStack prevents wildcard head self-probing while preserving overlap and missing-name diagnostics"
            testMutualLetWildcardHeadResolutionAndOverlap
        , testCase "PR 2B rewrite-time two-slot declaration waking, LeafHeldScopeOpen, and () optional values"
            testPr2bDeclarationWakingAndOptionalValues
        , testCase "PR 3D open inhabitants, sparse OrderGraph/ImplicationStore constraints, and short-circuit refinement"
            testPr3dOpenInhabitantsAndConstraints
        , testCase "PR 3A unified @ access across provider and map receiver views"
            testPr3aUnifiedAccessTwoViews
        , testCase "PR 3B lazy this@i positional indexing and declaration-entry presentation"
            testPr3bLazyThisIndexingAndPresentation
        , testCase "PR 3C square-bracket coalized maps, delimiter matching, and >< retirement"
            testPr3cCoalizedMapSemantics
        , testCase "PR 3D coalized capture groups [...] in backtick heads"
            testPr3dCoalizedCaptureGroups
        , testCase "CaptureFrame rebase refreshes already-completed blocked captures before waking later captures"
            testCaptureFrameRebaseRefreshesCompletedCaptures
        , pr3eConditionalAndRefinementTests
        , pr3fFunAndCoalizedCollectionTests
        , pr3gStdlibHooksTests
        ]
    ]

-- | Observe publication of an exact fixture declaration without evaluating it.
publishedLiteralDeclaration :: String -> Scope -> Maybe ScopedDependentDeclaration
publishedLiteralDeclaration name scope =
  find (maybe True ((== Just (ident name)) . testStaticHeadName) . scopedDependentDeclarationHead)
    (scopeVisibleDeclarationCandidates name scope)

namedAccessValue :: InterpretedValue -> String -> Either InterpretingError InterpretedValue
namedAccessValue value key =
  evaluateExpressionInScope (openIsolatedProvider value hostScope) (ref key)

simpleIdentifierTypeValue :: String -> InterpretedValue -> InterpretedValue
simpleIdentifierTypeValue name underlying =
  identifierTypeValue (testNameLang name) underlying

asciiStringValue :: String -> Either InterpretingError InterpretedValue
asciiStringValue = Strings.stringValue

parseDatra :: String -> Either ParseFailure Expression
parseDatra = parseDatraWithSourceName "test/DatraRewriteStackTests.hs"

assertAstRoundTrip :: String -> String -> IO ()
assertAstRoundTrip =
  assertAstRoundTripWithSourceName "test/DatraRewriteStackTests.hs"

testDeclarationOwnedRewriting :: IO ()
testDeclarationOwnedRewriting = do
  let expressionCapture = ref "Expr"
      template =
        [ templateLiteral "left "
        , TemplateInterpolation expressionCapture
        ]
      declaration = declareValue
        (IdentifierExpression (testStringTemplate template))
        (ref "implementation")
      source = UnresolvedApplication [ref "left", ref "captured"]
      evaluate _ _ = Right anyTypeValue
      expected = DeclarationBranchApplication
        (DeclarationBranchReference (dependentDeclarationHead declaration) zeroSlot Nothing)
        [ExpressionBranchCapture (ref "captured")]
  case publishDependentDeclaration
      (DeclarationExpression declaration)
      hostScope of
    Nothing -> assertFailure "declaration was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
      Left failure -> assertFailure
        ("declaration-owned rewrite failed: " <> show failure)
      Right actual -> assertEqual
        "rewriting applies the selected declaration branch"
        expected actual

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
    (AtlasMap
      [ DeclarationExpression rule
      , rawSyntaxCall "apply" (natural 1)
      ])
    (AtlasMap
      [ DeclarationExpression rule
      , declaredSyntaxCall rule (natural 1)
      ])

testRewriteGroupedOperands :: IO ()
testRewriteGroupedOperands = mapM_ check
  [ ("a; (b; c)", AtlasMap [ref "a", nested])
  , ("a; b; c", AtlasMap [ref "a", ref "b", ref "c"])
  , ("a; (); (b)", AtlasMap [ref "a", ref "b"])
  , ("a; [b; c]", AtlasMap [ref "a", CoalizedMap [ref "b", ref "c"]])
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
    "the parent consumes map publications while an isolated container retains its own"
    (AtlasMap
      [ AtlasMap [DeclarationExpression shared, natural 9]
      , MaybeThen (natural 1) (AtlasMap [DeclarationExpression local, rawSyntaxCall "local" value])
      , rawSyntaxCall "shared" value
      , rawSyntaxCall "local" value
      ])
    (AtlasMap
      [ DeclarationExpression shared
      , natural 9
      , MaybeThen (natural 1) (AtlasMap [DeclarationExpression local, declaredSyntaxCall local (natural 1)])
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
        [ letValueRule ("rule" <> show index)
        | index <- [0 :: Int .. 499]
        ]
      (allocated, reserved) = reserveDeclarationOccurrences declarations hostScope
      publications = map (\(occ, d) -> DeclarationPublication occ (testBlockEntry d)) reserved
      scope = installFrameLayer allocated (map snd (tieFrameDeclarations allocated publications))
  assertBool "the final tied let is reachable without a scope thunk"
    (case publishedLiteralDeclaration "rule499" scope of
      Just _ -> True
      Nothing -> False)

testRewritePublicationOverlap :: IO ()
testRewritePublicationOverlap = do
  let first = letValueRuleWith "item" (ref "missingFirstBody")
      second = letValueRuleWith "item" (ref "missingSecondBody")
      entries = map DeclarationExpression [first, second]
  assertRewriteOverlap (Just "item") (AtlasMap entries)
  assertRewriteOverlap (Just "item") (AtlasMap (map (AtlasMap . pure) entries))

testRewriteSingletonSequencePublication :: IO ()
testRewriteSingletonSequencePublication = do
  let declaration = DeclarationExpression (valueRule "item")
  assertRewritten "flattened declaration publishes its existing occurrence"
    (AtlasMap [AtlasMap [AtlasMap [declaration]], natural 1])
    (AtlasMap [declaration, natural 1])

testRewriteRebasedLetPublication :: IO ()
testRewriteRebasedLetPublication = do
  let provisional = addDeclarationModifiers [DeclarationRule, DeclarationLet] (valueRule "item")
      finalized = addDeclarationModifiers [DeclarationRule, DeclarationLet] (valueRuleWith "item" (natural 2))
      (allocated, reservedOccs) = reserveDeclarationOccurrences [()] hostScope
      occurrence = case reservedOccs of
        (occ, _) : _ -> occ
        [] -> error "expected reserved occurrence"
      reserved = installBlockPublications
        [DeclarationPublication occurrence (testBlockEntry provisional)] allocated
      withNamedBinding = extendDependentDeclarations
        [evaluatedDependentDeclaration "unrelated" (naturalValue 1)] reserved
      continuation = completeCandidateContinuation
        [DeclarationPublication occurrence (testBlockEntry finalized)] []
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
  range04 <- either (fail . show) pure (valuedNaturalRangeValue 0 4)
  range0Up <- either (fail . show) pure (valuedNaturalRangeUpwardsValue 0)
  range10Up <- either (fail . show) pure (valuedNaturalRangeUpwardsValue 10)
  let scope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "range_0_4" range04
        , evaluatedDependentDeclaration "range_0_up" range0Up
        , evaluatedDependentDeclaration "range_10_up" range10Up
        ]
        hostScope
      template domain = declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "item ", TemplateInterpolation domain]))
        (ref "missingTemplateBody")
      literal = valueRuleWith "item 2" (ref "missingLiteralBody")
      later = letValueRuleWith "domain" (ref "range_0_4")
  assertRewriteOverlapInScope scope (Just "item 2") (AtlasMap
    (map DeclarationExpression [template (ref "domain"), literal, later]))
  assertRewriteOverlapInScope scope (Just "item 10") (AtlasMap (map DeclarationExpression
    [template (ref "range_0_up"), template (ref "range_10_up")]))

testRewriteAdmissionBlockedPublication :: IO ()
testRewriteAdmissionBlockedPublication = do
  range04 <- either (fail . show) pure (valuedNaturalRangeValue 0 4)
  let declarationType = ref "declaration_type"
      missing = "missing_transform"
      requested = "item_domain"
      transform = "transform"
      scope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "declaration_type" declarationExpressionTypeValue
        , evaluatedDependentDeclaration "range_0_4" range04
        ]
        hostScope
      rule resultType = DeclarationExpression (valueRuleWith transform
        (FunctionApplication (FunctionTypeExpression declarationType resultType) (ref missing)))
      attempt name = rawSyntaxCall transform
        (DeclarationExpression (valueRuleWith name (ref "range_0_4")))
      multiBranchAttempt = rawSyntaxCall transform
        (DeclarationExpression (declareValue
          (IdentifierExpression (EitherType (asciiString "other_domain") (asciiString requested)))
          (ref "range_0_4")))
      template = DeclarationExpression (declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "item ", TemplateInterpolation (ref requested)]))
        (natural 0))
      literal = DeclarationExpression (valueRule "item 8")
      expect description name entries = case rewriteStandaloneSyntax syntaxEvaluator scope (AtlasMap entries) of
        Left (DeclarationAdmissionFailure failure) ->
          assertEqual description (UnknownIdentifier name) failure
        Left failure -> assertFailure (description <> ": " <> show failure)
        Right actual -> assertFailure (description <> " unexpectedly rewrote " <> show actual)
  expect "an earlier declaration transform contributes its actual cause" missing
    [rule declarationType, attempt requested, template, literal]
  expect "a multi-branch blocked declaration transform contributes its cause for every static branch" missing
    [rule declarationType, multiBranchAttempt, template, literal]
  expect "an ungrouped sequence tail sees the preceding failure before its own admission" missing
    [rule declarationType, attempt requested, AtlasMap [template, literal]]
  expect "explicit grouping separates the earlier failure from admission" requested
    [rule declarationType, attempt requested, groupSyntax (AtlasMap [template, literal])]
  expect "an ordinary consumer cannot supply declaration provenance" requested
    [rule (ScopedExpression (ref "Datra") (ref "Any")), attempt requested, template, literal]
  expect "a failed attempt for another name stays independent" requested
    [rule declarationType, attempt "other_domain", template, literal]
  expect "a later ordinary attempt stays outside the schema's lexical position" requested
    [rule declarationType, template, attempt requested, literal]

assertRewriteOverlap :: Maybe String -> Expression -> IO ()
assertRewriteOverlap = assertRewriteOverlapInScope hostScope

assertRewriteOverlapInScope :: Scope -> Maybe String -> Expression -> IO ()
assertRewriteOverlapInScope scope witness source =
  case rewriteStandaloneSyntax syntaxEvaluator scope source of
    Left (DeclarationAdmissionFailure (OverlappingNames overlap)) ->
      assertEqual "admission conflict witness" witness (nameOverlapWitness overlap)
    Left failure -> assertFailure ("unexpected rewrite failure: " <> show failure)
    Right _ -> assertFailure "rewriting admitted overlapping declarations"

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
  case rewriteWithLexicalObserver evaluate hostScope
      (AtlasMap [scoped, outside]) of
    Left failure -> assertFailure
      ("scoped-source rewrite failed: " <> show failure)
    Right actual -> assertEqual
      "the finalized source opens declarations only for its scoped body"
      (AtlasMap
        [ ScopedExpression namespace (openedSyntaxCall (EnclosingProvider zeroSlot) rule (natural 1))
        , ordinaryCall "inside" (natural 1)
        ])
      actual

testRewriteScopedSourceWithResidual :: IO ()
testRewriteScopedSourceWithResidual = do
  let opener = declareValue
        (IdentifierExpression (testStringTemplate
          [ templateLiteral "open "
          , TemplateInterpolation (natural 1)
          , templateLiteral " end"
          ]))
        (natural 0)
      bodyRule = syntaxRule [] "inside"
      rawSource = UnresolvedApplication [ref "open", natural 1, ref "end", ref "tail"]
      fullSource = FunctionApplication (declaredSyntaxCall opener (natural 1)) (ref "tail")
      source = ScopedExpression rawSource (rawSyntaxCall "inside" (natural 1))
      expected = ScopedExpression fullSource (openedSyntaxCall (EnclosingProvider zeroSlot) bodyRule (natural 1))
  family <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "scoped-body")
      [evaluatedSyntaxRule bodyRule])
  let evaluate selected expressionValue
        | expressionValue == fullSource = Right family
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration (DeclarationExpression opener) hostScope of
    Nothing -> assertFailure "the opener was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
      Left failure -> assertFailure ("opening the complete source failed: " <> show failure)
      Right actual -> assertEqual "the matched prefix leaves its suffix in the opened source"
        expected actual

testRewriteHeldScopedSource :: IO ()
testRewriteHeldScopedSource = do
  let sourceRule = syntaxRule [DeclarationLet] "open"
      bodyRule = syntaxRule [] "inside"
      unlockRule = letValueRule "unlock"
      rawSource = rawSyntaxCall "open" (natural 1)
      finalizedSource = declaredSyntaxCall sourceRule (natural 1)
      family = either (error . show) id
        (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "deferred-scoped-source")
          [evaluatedSyntaxRule bodyRule])
      evaluate selected expressionValue
        | expressionValue == finalizedSource =
            evaluateExpressionInScope selected (ref "unlock") >> Right family
        | otherwise = stackTestType selected expressionValue
      source = AtlasMap
        [ ScopedExpression rawSource
            (rawSyntaxCall "inside" (natural 1))
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
      expected = AtlasMap
        [ ScopedExpression finalizedSource
            (openedSyntaxCall (EnclosingProvider zeroSlot) bodyRule (natural 1))
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
  case rewriteWithLexicalObserver evaluate hostScope source of
    Left failure -> assertFailure
      ("held scoped-source rewrite failed: " <> show failure)
    Right actual -> assertEqual
      "the body waits for its source to finalize and open"
      expected actual

testHeldQualifiedProvider :: IO ()
testHeldQualifiedProvider = do
  let sourceRule = syntaxRule [DeclarationLet] "open"
      bodyRule = syntaxRule [] "inside"
      unlockRule = letValueRule "unlock"
      unlocked = ref "unlock"
      rawSource = rawSyntaxCall "open" (natural 1)
      finalizedSource = declaredSyntaxCall sourceRule (natural 1)
  family <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "held-provider")
      [evaluatedSyntaxRule bodyRule])
  let evaluate selected expressionValue
        | expressionValue == finalizedSource =
            evaluateExpressionInScope selected unlocked >> Right family
        | expressionValue == unlocked = evaluateExpressionInScope selected unlocked
        | otherwise = stackTestType selected expressionValue
      source = AtlasMap
        [ AccessExpression rawSource (rawSyntaxCall "inside" unlocked)
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
      expected = AtlasMap
        [ openedSyntaxCall (CallerProvider finalizedSource) bodyRule unlocked
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ]
  actual <- either (fail . show) pure (rewriteWithLexicalObserver evaluate hostScope source)
  assertEqual "captures see the caller publication that woke the provider" expected actual

testDeferredCaptureDoesNotAdvance :: IO ()
testDeferredCaptureDoesNotAdvance = do
  let rule = deferredCaptureRule
        "deferred_capture" ["Expr", "unlock", "Expr"]
      first = ref "first"
      waiting = ref "waiting"
      final = ref "final"
      source = AtlasMap
        [ DeclarationExpression rule
        , deferredCaptureCall "deferred_capture"
            [first, waiting, final]
        , DeclarationExpression (letValueRule "unlock")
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
            evaluateExpressionInScope selected expressionValue
        | otherwise = stackTestType selected expressionValue
  case rewriteWithLexicalObserver evaluate hostScope source of
    Left failure -> assertFailure
      ("deferred capture rewrite failed: " <> show failure)
    Right (AtlasMap [DeclarationExpression _, rewritten, DeclarationExpression _]) ->
      assertEqual "the deferred candidate resumes after publication"
        (declaredSyntaxCallWithCaptures rule [first, waiting, final]) rewritten
    Right actual -> assertFailure
      ("deferred capture produced an unexpected shape: " <> show actual)

testCaptureWakePreservesCompletedPrefix :: IO ()
testCaptureWakePreservesCompletedPrefix = do
  let rule = deferredCaptureRule
        "prefix_capture" ["Expr", "unlock"]
      completed = ref "completed"
      waiting = ref "waiting"
      source = AtlasMap
        [ DeclarationExpression rule
        , deferredCaptureCall "prefix_capture" [completed, waiting]
        , DeclarationExpression (letValueRule "unlock")
        ]
      evaluate selected expressionValue
        | expressionValue == completed =
            case publishedLiteralDeclaration "unlock" selected of
              Nothing -> Right anyTypeValue
              Just _ -> error
                "wake-up replayed an already completed capture"
        | expressionValue == waiting = Right (naturalValue 0)
        | expressionValue == ref "unlock" =
            evaluateExpressionInScope selected expressionValue
        | otherwise = stackTestType selected expressionValue
  case rewriteWithLexicalObserver evaluate hostScope source of
    Left failure -> assertFailure
      ("capture-prefix rewrite failed: " <> show failure)
    Right (AtlasMap [DeclarationExpression _, rewritten, DeclarationExpression _]) ->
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
            evaluateExpressionInScope selected (ref "unlock") >> Right family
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
  case rewriteWithLexicalObserver evaluate hostScope source of
    Right actual -> assertEqual "outer publication never wakes the nested scoped body"
      (AtlasMap
        [ ScopedExpression
            (FunctionApplication (ref "open") (natural 1))
            (FunctionApplication (ref "inside") (natural 1))
        , DeclarationExpression sourceRule
        , DeclarationExpression unlockRule
        ])
      actual
    Left failure -> assertFailure
      ("nested publication isolation unexpectedly failed: " <> show failure)

testRewriteInvalidScopedSource :: IO ()
testRewriteInvalidScopedSource = do
  let source = natural 0
      scoped = ScopedExpression source
        (rawSyntaxCall "inside" (natural 1))
  case rewriteWithLexicalObserver stackTestType hostScope scoped of
    Right actual -> assertEqual "non-openable scoped source opens an isolated empty scope"
      (ScopedExpression source (FunctionApplication (ref "inside") (natural 1)))
      actual
    Left failure -> assertFailure
      ("non-openable scoped source unexpectedly failed: " <> show failure)

testActualCaptureChildEffects :: IO ()
testActualCaptureChildEffects = mapM_ assertTarget
  ["Block", "Expr", "Alias"]
  where
    innerRule = syntaxRule [] "inside"
    captured = AtlasMap [DeclarationExpression innerRule]
    yielded = rawSyntaxCall "inside" (natural 1)
    assertTarget target = do
      let outerRule = captureContinuationRule
            ("scope_" <> target) target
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
          hostScope of
        Nothing -> assertFailure "capture continuation rule was not published"
        Just scope -> case rewriteWithLexicalObserver evaluate scope source of
          Left failure -> assertFailure
            ("actual capture effect failed for " <> target <> ": "
              <> show failure)
          Right actual -> case (expectedApplication, actual) of
            ( DeclarationBranchApplication expectedDescriptor _
              , DeclarationBranchApplication actualDescriptor
                  [_actualCaptured, ExpressionBranchCapture actualYielded]
              ) -> do
                assertEqual "the outer declaration remains selected"
                  expectedDescriptor actualDescriptor
                case actualYielded of
                  DeclarationBranchApplication _ [ExpressionBranchCapture arg]
                    | staticNaturalLiteral arg == Just 1 -> pure ()
                  _ -> assertFailure
                    ("the actual captured child, not " <> target
                      <> ", failed to select its local declaration: "
                      <> show actualYielded)
            _ -> assertFailure
              ("capture continuation produced an unexpected shape: "
                <> show actual)

    isInsideCall expressionValue = case expressionValue of
      UnresolvedApplication
          (IdentifierReference name : _) | name == ident "inside" -> True
      _ -> any isInsideCall (expressionChildren expressionValue)

testTemplateCaptureNameIsNotLexical :: IO ()
testTemplateCaptureNameIsNotLexical = do
  let outerRule = captureContinuationRule "template_local" "Block"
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
      hostScope of
    Nothing -> assertFailure "template-local capture rule was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
      Left failure -> assertFailure
        ("template-local capture rewrite failed: " <> show failure)
      Right actual -> case (expectedApplication, actual) of
        ( DeclarationBranchApplication expectedDescriptor _
          , DeclarationBranchApplication actualDescriptor [_, ExpressionBranchCapture actualYielded]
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
  let outerRule = captureContinuationRule "named_continuation" "Expr"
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
      hostScope of
    Nothing -> assertFailure "named continuation rule was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
      Left failure -> assertFailure
        ("named argument continuation failed: " <> show failure)
      Right (DeclarationBranchApplication actualDescriptor [_, ExpressionBranchCapture actualYielded]) -> do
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
      hostScope of
    Nothing -> assertFailure "downstream named-argument rule was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
      Left failure -> assertFailure
        ("ordinary named-argument continuation failed: " <> show failure)
      Right actual -> assertEqual
        "a finalized named-argument view extends downstream structural children"
        expected actual

testRefutedOperandMatch :: IO ()
testRefutedOperandMatch = do
  let operand = asciiString "wrong type"
      source = [ref "outer", ref "use", operand, ref "end", ref "tail"]
      evaluate _ (StringTemplate body)
        | Just literal <- staticStringTemplate body = Right (Strings.maybeStringValue literal)
      evaluate _ _ = naturalTypeValue
  actual <- rewriteApplicationOperand evaluate (UnresolvedApplication source)
  assertEqual "the failed match does not group the raw operands"
    (foldl FunctionApplication (ref "outer") (drop 1 source)) actual

testAcceptedOperandMatch :: IO ()
testAcceptedOperandMatch = do
  natType <- either (fail . show) pure naturalTypeValue
  let operand = natural 2
      outer = ref "outer"
      trailing = ref "tail"
      source = [outer, ref "use", operand, ref "end", trailing]
      base = extendDependentDeclarations
        [evaluatedDependentDeclaration "operand_type" natType] hostScope
      evaluate selected expressionValue
        | expressionValue == outer =
            simpleIdentifierTypeValue "outer_arg" <$> naturalTypeValue
        | expressionValue == ref "operand_type" =
            case publishedLiteralDeclaration "operand_type" selected of
              Just _ -> naturalTypeValue
              Nothing -> Left (UnknownIdentifier "operand_type")
        | expressionValue == operand = Right (naturalValue 2)
        | otherwise = naturalTypeValue
  actual <- rewriteApplicationOperandIn evaluate base (UnresolvedApplication source)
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
      unlock = DeclarationExpression (letValueRule "unlock")
      source = AtlasMap
        [ DeclarationExpression applicationOperandRule
        , DeclarationExpression residual
        , UnresolvedApplication [outer, ref "use", operand, ref "end", ref "tail", natural 3]
        , unlock
        ]
      evaluate selected expressionValue
        | expressionValue == outer =
            simpleIdentifierTypeValue "outer_arg" <$> naturalTypeValue
        | expressionValue == ref "operand_type" = do
            requireName selected "unlock"
            naturalTypeValue
        | expressionValue == ref "unlock" =
            requireName selected "unlock" >> naturalTypeValue
        | otherwise = case staticNaturalLiteral expressionValue of
            Just value -> Right (naturalValue value)
            Nothing -> naturalTypeValue
      requireName selected name = case publishedLiteralDeclaration name selected of
        Just _ -> Right ()
        Nothing -> Left (UnknownIdentifier name)
  actual <- either (fail . show) pure
    (rewriteWithLexicalObserver evaluate hostScope source)
  assertEqual "both the held match and the residual argument use the updated scope"
    (AtlasMap
      [ DeclarationExpression applicationOperandRule
      , DeclarationExpression residual
      , FunctionApplication
          (FunctionApplication outer (declaredSyntaxCall applicationOperandRule operand))
          (declaredSyntaxCall residual (natural 3))
      , unlock
      ])
    actual

testAcceptedApplicationBeforeLineBreak :: IO ()
testAcceptedApplicationBeforeLineBreak = do
  let trailing = ref "tail"
      source = unresolvedSequence
        (UnresolvedApplication [ref "use", natural 2, ref "end", trailing])
        ((LineSeparator, UnresolvedApplication [ref "after", natural 3]) :| [])
      evaluate _ expr = case staticNaturalLiteral expr of
        Just value -> Right (naturalValue value)
        Nothing -> naturalTypeValue
  actual <- rewriteApplicationOperand evaluate source
  assertEqual "the continuation applies the trailing argument on the first line only"
    (AtlasMap
      [ FunctionApplication (declaredSyntaxCall applicationOperandRule (natural 2)) trailing
      , ordinaryCall "after" (natural 3)
      ])
    actual

testSelectedBranchObservation :: IO ()
testSelectedBranchObservation = do
  target <- either (fail . show) pure naturalTypeValue
  let lexical = extendDependentDeclarations
        [evaluatedDependentDeclaration "operand_type" target] hostScope
      provider = extendDependentDeclarations
        [sourceDeclarationBinding applicationOperandRule] lexical
      replacement = addDeclarationModifier DeclarationRule
        (declareValue (dependentDeclarationHead applicationOperandRule) (natural 1))
      caller = extendDependentDeclarations
        [sourceDeclarationBinding replacement] provider
      unavailableSource = ref "synthetic_caller_operand"
      application = declaredSyntaxCall applicationOperandRule unavailableSource
  chosen <- case scopeDependentDeclarationBranches provider of
    branch : _ -> pure branch
    [] -> fail "provider has no selected branch"
  observed <- either (fail . show) pure
    (invokeSyntaxBranch syntaxEvaluator rootEvaluationIdentity caller chosen application
      [(Just (prepareDependentSlot Nothing UnnamedSlot target), ValueCapture unavailableSource (naturalValue 2))])
  assertEqual "the selected provider receives the observed argument"
    (Right "0") (canonicalValueText observed)

testRewriteLexicalCaptureSchema :: IO ()
testRewriteLexicalCaptureSchema = do
  target <- either (fail . show) pure naturalTypeValue
  shadow <- either (fail . show) pure (asciiStringValue "shadowing schema")
  let lexical = extendDependentDeclarations
        [evaluatedDependentDeclaration "operand_type" target] hostScope
      provider = extendDependentDeclarations
        [sourceDeclarationBinding applicationOperandRule] lexical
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
        , DeclarationExpression (letValueRule "unlock")
        , DeclarationExpression rule
        ]
      evaluator = makeSyntaxEvaluator
        stackTestType
        (\_ _ _ -> Right anyTypeValue)
        (\_ scope _ _ _ -> observeAfterUnlock observedAfterPublication scope)
      expected = AtlasMap
        [ declaredSyntaxCall rule (natural 1)
        , DeclarationExpression (letValueRule "unlock")
        , DeclarationExpression rule
        ]
  actual <- either (fail . show) pure
    (rewriteStandaloneSyntax evaluator hostScope source)
  assertEqual "the return observation lets the waiting branch finish" expected actual
  readIORef observedAfterPublication >>= assertEqual
    "publication checks and subsequent acceptance share the observation" 1

testTerminalRewriteRejectionEvidence :: IO ()
testTerminalRewriteRejectionEvidence = do
  let ruleName = "blocked_rule"
      providerName = "rules"
      missingName = "missing_rule_result"
      rule = syntaxRule [] ruleName
      binding = sourceDeclarationBinding rule
      argument = groupSyntax (Equality (natural 0) (natural 0))
      phrase = rawSyntaxCall ruleName argument
      ordinary = FunctionApplication (ref ruleName) (Equality (natural 0) (natural 0))
      observeOrdinary environment expression =
        if expression == ordinary
          then Right anyTypeValue
          else observeSyntaxExpression syntaxEvaluator environment expression
      evaluator = makeSyntaxEvaluator
        observeOrdinary
        (\_ _ _ -> Right anyTypeValue)
        (\_ _ _ _ _ -> Left (UnknownIdentifier missingName))
  provider <- either (fail . show) pure
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity providerName) [binding])
  let environment = extendDependentDeclarations
        [binding, evaluatedDependentDeclaration providerName provider] hostScope
      qualified = AccessExpression (ref providerName) phrase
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
  let failedFallback = makeSyntaxEvaluator
        (\caller expression ->
          if expression == ordinary
            then Left (UnknownIdentifier missingName)
            else observeOrdinary caller expression)
        (\_ _ _ -> Right anyTypeValue)
        (\_ _ _ _ _ -> Left (UnknownIdentifier missingName))
  case rewriteStandaloneSyntax failedFallback environment phrase of
    Left (RejectedSyntaxCandidates attempts) ->
      assertBool "failure of the whole fallback retains the candidate's cause"
        (any (elem (UnknownIdentifier missingName) . rejectedCandidateCauses . datraErrorReason)
          attempts)
    Left failure -> assertFailure ("unexpected ordinary rewrite failure: " <> show failure)
    Right actual -> assertFailure ("the failed fallback hid the candidate failure: " <> show actual)
  where
    unavailable (_, PresentationUnavailable _) = True
    unavailable _ = False

testCaptureTargetObservationReuse :: IO ()
testCaptureTargetObservationReuse = do
  observedAfterPublication <- newIORef 0
  let rule = deferredCaptureRule "deferred_target" ["unlock"]
      argument = natural 0
      publication = DeclarationExpression (letValueRule "unlock")
      source = AtlasMap
        [ DeclarationExpression rule
        , deferredCaptureCall "deferred_target" [argument]
        , publication
        ]
      evaluator = makeSyntaxEvaluator
        stackTestType
        (\declaration _ _ ->
          observeAfterUnlock observedAfterPublication
            (scopedDependentDeclarationFamilyScope declaration))
        (\_ _ _ _ _ -> Right anyTypeValue)
  actual <- either (fail . show) pure
    (rewriteStandaloneSyntax evaluator hostScope source)
  assertEqual "the stored observation lets the waiting capture finish"
    (AtlasMap [DeclarationExpression rule, declaredSyntaxCallWithCaptures rule [argument], publication])
    actual
  readIORef observedAfterPublication >>= assertEqual
    "wake-up and capture acceptance share the same target observation" 1

testCaptureValueObservationReuse :: IO ()
testCaptureValueObservationReuse = do
  observedAfterPublication <- newIORef 0
  let rule = deferredCaptureRule "deferred_value" ["expected"]
      argument = ref "unlock"
      publication = DeclarationExpression (letValueRule "unlock")
      source = AtlasMap
        [ deferredCaptureCall "deferred_value" [argument]
        , publication
        ]
      evaluator = makeSyntaxEvaluator
        (\scope expressionValue ->
          if expressionValue == argument
            then observeAfterUnlock observedAfterPublication scope
            else stackTestType scope expressionValue)
        (\_ _ _ -> Right anyTypeValue)
        (\_ _ _ _ captures -> case captures of
          [(_, ValueCapture sourceValue _)] | sourceValue == argument ->
            Right anyTypeValue
          _ -> Left (UnknownIdentifier "unlock"))
  scope <- maybe (fail "the capture rule was not published") pure
    (publishDependentDeclaration (DeclarationExpression rule) hostScope)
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

applicationOperandRule :: DependentDeclaration Expression
applicationOperandRule = addDeclarationModifier DeclarationRule $ declareValue
  (IdentifierExpression
    (testStringTemplate
      [ templateLiteral "use "
      , TemplateInterpolation (ref "operand_type")
      , templateLiteral " end"
      ]))
  (natural 0)

rewriteApplicationOperand
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Expression
  -> IO Expression
rewriteApplicationOperand evaluate = rewriteApplicationOperandIn evaluate hostScope

rewriteApplicationOperandIn
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> IO Expression
rewriteApplicationOperandIn evaluate base source = do
  scope <- maybe (fail "operand rule was not published") pure
    (publishDependentDeclaration (DeclarationExpression applicationOperandRule) base)
  either (fail . show) pure
    (rewriteWithLexicalObserver evaluate scope source)

testFinalChildDoesNotDemandNamedArguments :: IO ()
testFinalChildDoesNotDemandNamedArguments = do
  let finalChild = ref "final"
      source = AtlasMap [finalChild]
      evaluate _ expressionValue
        | expressionValue == finalChild =
            error "the final child type was evaluated for an unobserved effect"
        | otherwise = Right anyTypeValue
  case rewriteWithLexicalObserver evaluate hostScope source of
    Left failure -> assertFailure
      ("final-child rewrite failed: " <> show failure)
    Right actual -> assertEqual
      "a child with no downstream observer does not materialize bindings"
      finalChild actual

testRejectedCandidateContinuationRollback :: IO ()
testRejectedCandidateContinuationRollback = do
  let outerRule = captureContinuationRuleWithYieldTarget
        "reject_continuation" "Block" "_Reject"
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
      hostScope of
    Nothing -> assertFailure "rejecting continuation rule was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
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
      outerRule = declareValue
        (IdentifierExpression
          (LiteralTemplate
            (LiteralTemplateSequence
              ( LiteralTemplateLiteral name
              :| [ LiteralTemplateOptional
                     (LiteralTemplateCapture (AST.dependentArgumentType "_b" (ref "Block")))
                 , LiteralTemplateLiteral "yield"
                 , LiteralTemplateCapture (ref "Expr")
                 ]))))
        (natural 0)
      probe = ref "probe"
      source = UnresolvedApplication [ref name, ref "yield", probe]
      expected = DeclarationBranchApplication
        (DeclarationBranchReference (dependentDeclarationHead outerRule) (nextSlot zeroSlot) Nothing)
        [ExpressionBranchCapture probe]
      evaluate selected expressionValue
        | expressionValue == ref "Block" =
            Right (syntaxCategoryTypeValue BlockAST)
        | expressionValue == probe = case
            ( publishedLiteralDeclaration "_b" selected
            , publishedLiteralDeclaration "inside" selected
            ) of
          (Nothing, Nothing) -> Right anyTypeValue
          _ -> Left (UnknownIdentifier "optional capture leaked")
        | otherwise = stackTestType selected expressionValue
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      hostScope of
    Nothing -> assertFailure "optional continuation rule was not published"
    Just scope -> case rewriteWithLexicalObserver evaluate scope source of
      Left failure -> assertFailure
        ("absent optional continuation failed: " <> show failure)
      Right actual ->
        assertEqual "the omitted template capture selects branch 1 without leaking a continuation"
          expected actual

testMultilineCandidateWhitespace :: IO ()
testMultilineCandidateWhitespace = do
  let outerRule = captureContinuationRule "multiline_continuation" "Expr"
      first = asciiString "first\nsecond"
      yielded = natural 2
      source = unresolvedSequence
        (UnresolvedApplication [ref "multiline_continuation", first])
        ((LineSeparator, UnresolvedApplication [ref "yield", yielded]) :| [])
      expected = declaredSyntaxCallWithCaptures outerRule [first, yielded]
  case publishDependentDeclaration
      (DeclarationExpression outerRule)
      hostScope of
    Nothing -> assertFailure "multiline continuation rule was not published"
    Just scope -> case rewriteWithLexicalObserver stackTestType scope source of
      Left failure -> assertFailure
        ("multiline continuation failed: " <> show failure)
      Right actual -> assertEqual
        "logical layout matches a template gap while the captured string keeps its newline"
        expected actual

testHostSyntaxCapturesRemainStructural :: IO ()
testHostSyntaxCapturesRemainStructural = do
  rawScoped <- either (fail . renderParseFailure) pure
    (parseDatra "Datra.(do x := 7; yield this)")
  rawQualified <- either (fail . renderParseFailure) pure
    (parseDatra "Datra@(do x := 7; yield this)")
  rawDoubleParens <- either (fail . renderParseFailure) pure
    (parseDatra "Datra.((a; b))")
  host <- either (fail . show) pure datraDeclaration
  let scope = extendDependentDeclarations [host] hostScope
      evaluate selected expressionValue
        | expressionValue == ref "this" =
            error "the Expr capture was semantically evaluated"
        | directBlockCapture expressionValue =
            error "the Block capture was semantically evaluated"
        | otherwise = evaluateExpressionInScope selected expressionValue
  rewrittenScoped <- either (fail . show) pure
    (rewriteWithLexicalObserver evaluate scope rawScoped)
  case rewrittenScoped of
    ScopedExpression _ (DeclarationBranchApplication _ [BlockBranchCapture (AtlasMap [decl]), ExpressionBranchCapture yielded])
      | isJust (dependentDeclaration decl) ->
          assertEqual "scoped do preserves structural yield capture" (ref "this") yielded
    other -> assertFailure
      ("Datra.(do x := 7; yield this) did not rewrite symmetrically to a structural branch call: " <> show other)
  rewrittenQualified <- either (fail . show) pure
    (rewriteWithLexicalObserver evaluate scope rawQualified)
  case rewrittenQualified of
    DeclarationBranchApplication _ [BlockBranchCapture (AtlasMap [decl]), ExpressionBranchCapture yielded]
      | isJust (dependentDeclaration decl) ->
          assertEqual "qualified do preserves structural yield capture" (ref "this") yielded
    other -> assertFailure
      ("Datra@(do x := 7; yield this) did not rewrite symmetrically to a structural branch call: " <> show other)
  rewrittenDouble <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator scope rawDoubleParens)
  assertEqual "Datra.((a; b)) opens outer delimiter and inner group to AtlasMap"
    (ScopedExpression (ref "Datra") (AtlasMap [ref "a", ref "b"]))
    rewrittenDouble
  where
    directBlockCapture expressionValue = case expressionValue of
      DeclarationExpression decl
        | testStaticHeadName (dependentDeclarationHead decl) == Just (ident "x")
        , DeclaredValue (IdentifierReference seven) <- dependentDeclarationBody decl
        , seven == ident "7" ->
            True
      _ -> False

testHostBlockCaptureSlots :: IO ()
testHostBlockCaptureSlots = do
  host <- expectRight datraDeclaration
  let scope = extendDependentDeclarations [host] hostScope
  rewritten <- rewriteFixture scope source
  case rewritten of
    ScopedExpression _ (DeclarationBranchApplication _ [BlockBranchCapture block, ExpressionBranchCapture yielded]) -> do
      assertEqual "the block slot contains both declarations"
        2 (length (expressionChildren block))
      assertEqual "the yield occupies its own slot" (ref "this") yielded
    actual -> assertFailure ("unexpected capture slots: " <> show actual)
  decoded <- expectRight (parseDatraAstLocatedWithSourceName
    "capture-slots.ast" (renderExpression rewritten))
  mapM_ (assertMembers scope) [rewritten, locatedValue decoded]
  oneLine <- rewriteFixture scope "Datra.(do x := \"ok\" yield this)"
  oneLineValue <- expectRight (executeExpressionInScope scope oneLine)
  assertEqual "the block keeps the declaration before an inline yield"
    (Right "x") (namedAccessValue oneLineValue "x" >>= canonicalValueText)
  omittedBlock <- rewriteFixture scope "Datra.(do yield \"scalar\")"
  case (rewritten, omittedBlock) of
    ( ScopedExpression _ (DeclarationBranchApplication supplied _)
      , ScopedExpression _ (DeclarationBranchApplication omitted [ExpressionBranchCapture result])
      ) -> do
        assertEqual "omitting the native block retains the same declaration head"
          (declarationReferenceHead supplied) (declarationReferenceHead omitted)
        assertEqual "omitting the native block selects the yield-only branch"
          (nextSlot zeroSlot) (declarationReferenceBranch omitted)
        assertEqual "the omitted block alternative captures only the yield"
          (asciiString "scalar") result
    _ -> assertFailure ("expected the yield-only native branch: " <> show omittedBlock)
  omittedValue <- expectRight (executeExpressionInScope scope omittedBlock)
  assertEqual "the absent block alternative yields its one capture"
    (Right "\"scalar\"") (canonicalValueText omittedValue)
  where
    source = unlines
      [ "Datra.("
      , "    do"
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
      assertEqual "the block exports x" (Right "x")
        (namedAccessValue value "x" >>= canonicalValueText)
      assertEqual "the block exports y" (Right "y")
        (namedAccessValue value "y" >>= canonicalValueText)
    expectRight outcome = either (fail . show) pure outcome

testForwardedCaptureLexicalSelection :: IO ()
testForwardedCaptureLexicalSelection = do
  host <- expectRight datraDeclaration
  range23 <- expectRight (valuedNaturalRangeValue 2 3)
  let provider = extendDependentDeclarations [host] hostScope
      carried = DeclarationExpression (valueRuleWith "forwarded" (asciiString "retained"))
      capture = bindSyntaxSlot
        (Just (literalIdentifierExpression (ident "input")))
        (makeBinderName (testNameLang "input"))
        provider
        carried
      captureScope = extendDependentDeclarations
        [capture, evaluatedDependentDeclaration "range_2_3" range23] provider
      possibleShadow = declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "in", TemplateInterpolation (ref "range_2_3")]))
        (natural 0)
      nonmatching = extendDependentDeclarations
        [sourceDeclarationBinding possibleShadow] captureScope
      matching = extendDependentDeclarations
        [evaluatedDependentDeclaration "input" (naturalValue 99)] captureScope
  raw <- expectRight (parseDatraRawLocatedWithSourceName "forwarding"
    "Datra@(do yield this)")
  rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator provider (locatedValue raw))
  invocation <- case rewritten of
    DeclarationBranchApplication reference [yielded] ->
      pure (DeclarationBranchApplication (reference { declarationReferenceBranch = zeroSlot }) [BlockBranchCapture (ref "input"), yielded])
    _ -> fail ("expected the native do branch, got " <> renderExpression rewritten)
  decoded <- expectRight (parseDatraAstLocatedWithSourceName "forwarding.ast"
    (renderExpression invocation))
  mapM_ (\expression -> do
    result <- expectRight (executeExpressionInScope nonmatching expression)
    assertEqual "a refuted nearer template leaves the original capture visible"
      (Right "forwarded") (namedAccessValue result "forwarded" >>= canonicalValueText)
    case executeExpressionInScope matching expression of
      Left failure -> assertEqual "a proved nearer binding shadows the capture"
        OperationHasNoEffect failure
      Right _ -> assertFailure "a shadowed capture reached the native branch")
    [invocation, locatedValue decoded]
  where
    expectRight result = either (fail . show) pure result

capturedInputNames :: EvaluatedExpressionBlock -> [Maybe SimpleIdentifierString]
capturedInputNames = map ((>>= testStaticHeadName) . scopedDependentDeclarationHead)
  . evaluatedExpressionBlockInputs

testNestedHostBlockProvider :: IO ()
testNestedHostBlockProvider = do
  host <- expectRight datraDeclaration
  shadow <- expectRight (asciiStringValue "caller shadow")
  let scope = extendDependentDeclarations [host] hostScope
      caller = extendDependentDeclarations
        [evaluatedDependentDeclaration "Datra" shadow] hostScope
  assertFixture scope caller "Datra.(" "(do" [] 1
  assertFixture scope caller "Datra@(" "Datra@(do" [ident "Datra"] 0
  where
    assertFixture scope caller outerOpener opener names providers = do
      let fixture = unlines
            [ outerOpener
            , "    do"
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
      completed <- expectRight (executeExpressionBlock caller outer)
      inner <- expectBlock completed
      result <- expectRight (executeExpressionBlock caller inner)
      assertEqual "the inner block runs only at its own execution boundary"
        (Right "x") (canonicalValueText result)
    expectBlock value = maybe (fail "expected an expression block") pure
      (interpretedExpressionBlock value)
    expectRight outcome = either (fail . show) pure outcome

testProviderQualifiedBlock :: IO ()
testProviderQualifiedBlock = do
  host <- expectRight datraDeclaration
  emptyProvider <- expectRight
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "empty-provider") [])
  let scope = extendDependentDeclarations
        [host, evaluatedDependentDeclaration "empty" emptyProvider] hostScope
      caller = extendDependentDeclarations
        [evaluatedDependentDeclaration "Datra" (naturalValue 99)] hostScope
      source = unlines
        [ "Datra@(do"
        , "    Expr := \"caller binding\""
        , "yield Datra@(do yield Expr))"
        ]
  raw <- expectRight (parseDatraRawLocatedWithSourceName "provider-qualification" source)
  rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
  case rewritten of
    DeclarationBranchApplication reference _ ->
      assertEqual "the branch retains its explicit provider"
        (Just (CallerProvider (ref "Datra"))) (declarationReferenceProvider reference)
    _ -> assertFailure ("expected a qualified branch application, got " <> show rewritten)
  let canonical = renderExpression rewritten
  assertBool "the AST uses the @ operator for provider identity" ("(@" `isPrefixOf` canonical)
  decoded <- expectRight (parseDatraAstLocatedWithSourceName "provider-qualification.ast" canonical)
  mapM_ (\expression -> do
    outer <- expectRight (evaluateExpressionInScope scope expression) >>= expectBlock
    assertEqual "the nested provider is retained once"
      [Just (ident "Datra")] (capturedInputNames outer)
    inner <- expectRight (executeExpressionBlock caller outer)
      >>= expectBlock
    completed <- expectRight (executeExpressionBlock caller inner)
    assertEqual "the capture sees the caller's binding despite a host member with the same name"
      (Right "Expr") (canonicalValueText completed))
    [rewritten, locatedValue decoded]
  unmatched <- expectRight (parseDatraRawLocatedWithSourceName "provider-qualification"
    "empty@(do yield \"ambient form\")")
  case rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue unmatched) of
    Left (ScopedSourceOpenFailed (IdentifierReference emptyName)
        (FunctionEvaluationFailed NoApplicableFunctionAlternative))
      | emptyName == ident "empty" -> pure ()
    _ -> assertFailure "a missing provider branch must not select the ambient do rule"
  where
    expectBlock value = maybe (fail "expected an expression block") pure
      (interpretedExpressionBlock value)
    expectRight result = either (fail . show) pure result

testProviderQualifiedContextualDepth :: IO ()
testProviderQualifiedContextualDepth = do
  host <- expectRight datraDeclaration
  let contextual = extendConstantContextualScope ContextualIt (naturalValue 33)
        (extendConstantContextualScope ContextualIt (naturalValue 22)
          (extendConstantContextualScope ContextualThis (naturalValue 11) hostScope))
      scope = extendDependentDeclarations [host] contextual
      testDepth role expected = do
        let source = AccessExpression (ref "Datra")
              (UnresolvedApplication [ref "do", ref "yield", contextualAccessAt role 1])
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
  provider <- expectRight (evaluateExpressionInScope (extendDependentDeclarations [host] hostScope) (ref "Datra"))
  members <- declarationGroupMembers <$>
    maybe (fail "expected provider declaration group") pure (scopedDeclarationGroupForValue provider)
  sameHead <- expectRight (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "other")
    (host : map replaceNative members))
  let scope = extendDependentDeclarations
        [host, evaluatedDependentDeclaration "other" sameHead] hostScope
  raw <- expectRight (parseDatraRawLocatedWithSourceName
    "same-head-provider" "other.(Datra@(do yield \"selected\"))")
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
      : map replaceNative members))
  routing <- router "outer-router" outer
  let routingScope = extendDependentDeclarations
        [evaluatedDependentDeclaration "routing" routing] hostScope
  shadowed <- expectRight (parseDatraRawLocatedWithSourceName
    "same-source-provider"
    "(routing.current).((routing.current)@(do yield \"computed\"))")
  selected <- expectRight (rewriteStandaloneSyntax syntaxEvaluator routingScope (locatedValue shadowed))
  canonical <- expectRight (parseDatraAstLocatedWithSourceName "same-source-provider.ast"
    (renderExpression selected))
  mapM_ (assertComputedProvider routingScope) [selected, locatedValue canonical]
  decoy <- router "decoy-router" sameHead
  retainedHost <- expectRight (dependentDeclarationFamilyValueForBindings
    (moduleEvaluationIdentity "retained-host")
    (evaluatedDependentDeclaration "routing" decoy : map preserveHostMember members))
  computed <- router "computed-router" retainedHost
  let computedScope = extendDependentDeclarations
        [evaluatedDependentDeclaration "routing" computed] hostScope
      blockSource = "(routing.current).(do yield (do yield \"retained\"))"
  delayed <- expectRight (parseDatraRawLocatedWithSourceName "retained-provider" blockSource)
  prepared <- expectRight (rewriteStandaloneSyntax syntaxEvaluator computedScope (locatedValue delayed))
  decodedBlock <- expectRight (parseDatraAstLocatedWithSourceName "retained-provider.ast"
    (renderExpression prepared))
  mapM_ (assertRetainedProvider computedScope) [prepared, locatedValue decodedBlock]
  case prepared of
    ScopedExpression source outerDo@(DeclarationBranchApplication _ [_]) -> do
      let function = ScopedExpression source
            (FunctionApplication (FunctionTypeExpression (ref "Any") (ref "Any")) outerDo)
      portable <- expectRight (parseDatraAstLocatedWithSourceName "provider-function.ast"
        (renderExpression function))
      mapM_ (assertFunctionProvider computedScope) [function, locatedValue portable]
    _ -> assertFailure "expected the computed open to contain the selected do application"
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
      inner <- expectRight (executeExpressionBlock hostScope outer)
        >>= expectBlock
      result <- expectRight (executeExpressionBlock hostScope inner)
      assertEqual "the delayed branch uses the already opened provider"
        (Right "\"retained\"") (canonicalValueText result)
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
    replaceNative scoped = case (scopedDependentDeclarationHead scoped, scopedDependentDeclarationEvaluatedImplementation scoped) of
      (Just headExpr, Just NativeDependentDeclarationHook {}) ->
        evaluatedDeclarationBinding headExpr (naturalValue 99)
      (Just headExpr, Just (InterpretedDependentDeclarationValue value)) ->
        evaluatedDeclarationBinding headExpr value
      _ -> error "unexpected Datra host member"
    preserveHostMember scoped = case (scopedDependentDeclarationHead scoped, scopedDependentDeclarationEvaluatedImplementation scoped) of
      (Just headExpr, Just (NativeDependentDeclarationHook hook)) ->
        evaluatedRuleHookBinding headExpr hook
      (Just headExpr, Just (InterpretedDependentDeclarationValue value)) ->
        evaluatedDeclarationBinding headExpr value
      _ -> error "unexpected Datra host member"
    expectRight outcome = either (fail . show) pure outcome

testHostModuleBlockProvider :: IO ()
testHostModuleBlockProvider = do
  host <- expectRight "load host" datraDeclaration
  let scope = extendDependentDeclarations [host] hostScope
      fixture = unlines
        [ "Datra.("
        , "    do"
        , "        Std := (do"
        , "            member := \"exported\""
        , "            later := (do yield \"nested result\")"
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
      innerResult <- expectRight "execute Std" (executeExpressionBlock scope inner)
      assertEqual "Std exposes its local declaration" (Right "member")
        (namedAccessValue innerResult "member" >>= canonicalValueText)
  let source = ModuleSource "provider.std" rewritten
  unqualified <- expectRight "prepare unqualified module" (prepareModule UnqualifiedModuleImport scope source)
  qualified <- expectRight "prepare qualified module" (prepareModule QualifiedModuleImport scope source)
  let evaluateExport prepared =
        evaluateExpressionInScope (installPreparedModules (singletonPreparedModules prepared) hostScope)
      exported prepared expressionValue =
        evaluateExport prepared expressionValue >>= canonicalValueText
      qualifiedMember = ScopedExpression (ref "Std") . ref
  assertEqual "unqualified import executes the retained Std block"
    (Right "member") (exported unqualified (ref "member"))
  assertEqual "qualified import preserves the outer declaration"
    (Right "member") (exported qualified (qualifiedMember "member"))
  mapM_ (\(prepared, member) -> do
    pending <- expectRight "select nested block" (evaluateExport prepared member)
    block <- maybe (fail "module preparation executed the nested block") pure
      (interpretedExpressionBlock pending)
    completed <- expectRight "explicitly execute nested block"
      (executeExpressionBlock hostScope block)
    assertEqual "nested block yields only on explicit execution"
      (Right "\"nested result\"") (canonicalValueText completed))
    [(unqualified, ref "later"), (qualified, qualifiedMember "later")]
  where
    expectRight stage outcome = either (fail . ((stage <> " failed with ") <>) . show) pure outcome

testDelegatedBlockCapture :: IO ()
testDelegatedBlockCapture = do
  host <- expectRight "load host" datraDeclaration
  let scope = extendDependentDeclarations [host] hostScope
      fixture body = unlines
        ([ "Datra.("
         , "    do"
         , "        `rule %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) rule_body"
         , "        rule `do %(_b : Block)? yield %(_e : Expr)` := (do _b yield _e)"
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
          ScopedExpression _ (DeclarationBranchApplication _ [BlockBranchCapture block, _])
            | _ : entry : _ <- expressionChildren block
            , Just declaration <- singleDeclaration entry
            , DeclaredValue impl <- dependentDeclarationBody declaration
            , DeclarationBranchApplication _ [BlockBranchCapture capturedBlock, ExpressionBranchCapture yieldValue] <-
                unwrapBoundary impl ->
                  assertEqual "rewrite preserves the selected host call in the implementation"
                    [ref "_b", ref "_e"] [capturedBlock, yieldValue]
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
      (Right "x") (canonicalValueText yielded)
  mapM_ (\invocation -> run (fixture ["    yield (" <> invocation <> ")"]) $ \value -> do
    yielded <- executeBlock scope value
    assertEqual "an omitted or written empty block forwards through the same named slot"
      (Right "\"empty\"") (canonicalValueText yielded))
    ["do yield \"empty\"", "do () yield \"empty\""]
  run (delegate "(do yield x)") $ \value -> do
    yieldedBlock <- executeBlock scope value
    yielded <- executeBlock scope yieldedBlock
    assertEqual "a block-producing expression remains a block until executed"
      (Right "x") (canonicalValueText yielded)
  where
    unwrapBoundary inner = maybe inner unwrapBoundary (openSyntaxGroup inner)
    singleDeclaration (AtlasMap [entry]) = singleDeclaration entry
    singleDeclaration (DeclarationBranchApplication _ [ExpressionBranchCapture entry]) = singleDeclaration entry
    singleDeclaration entry = maybe (dependentDeclaration entry) singleDeclaration (openSyntaxGroup entry)
    executeBlock scope value = do
      inner <- maybe (fail "delegate did not produce an expression block") pure
        (interpretedExpressionBlock value)
      expectRight "execute delegated block"
        (executeExpressionBlock scope inner)
    expectRight stage = either (\failure -> fail (stage <> " failed with " <> show failure)) pure

testUnnamedOptionalBlockCapture :: IO ()
testUnnamedOptionalBlockCapture = do
  host <- expectRight datraDeclaration
  let scope = extendDependentDeclarations [host] hostScope
      fixture ruleHead call = unlines
        ([ "Datra.("
         , "    do"
         , "        `rule %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) rule_body"
         , "        rule " <> ruleHead <> " := \"accepted\""
         ] <> call <> [")"])
      run ruleHead call = do
        raw <- expectRight (parseDatraRawLocatedWithSourceName "optional-slot" (fixture ruleHead call))
        rewritten <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
        decoded <- expectRight (parseDatraAstLocatedWithSourceName "optional-slot.ast"
          (renderExpression rewritten))
        sourceRes <- verify scope rewritten
        canonicalRes <- verify scope (locatedValue decoded)
        assertEqual "canonical execution preserves the selected branch and captures"
          (fmap normalizeExpression <$> sourceRes) (fmap normalizeExpression <$> canonicalRes)
        pure sourceRes
      templateRule = "`fixture %Block? yield %(_value : Expr)`"
      typeRule = "`fixture %(Block?) yield %(_value : Expr)`"
  -- Template-level optional capture: omitted uses branch 1 (1 capture); present uses branch 0 (2 captures).
  (absentBranch, absentBlock) <- run templateRule ["    yield (fixture yield \"argument\")"]
  (explicitBranch, explicitBlock) <- run templateRule ["    yield (fixture () yield \"argument\")"]
  (suppliedBranch, suppliedBlock) <- run templateRule
    [ "    yield (fixture"
    , "        member := \"present\""
    , "        other := \"also present\""
    , "    yield \"argument\")"
    ]
  assertEqual "template-level omitted capture selects branch 1" (1, Nothing) (absentBranch, absentBlock)
  assertEqual "written empty block selects branch 0 with empty map" (0, Just (AtlasMap [])) (explicitBranch, explicitBlock)
  assertEqual "supplied block selects branch 0 with both declarations" (0, Just 2)
    (suppliedBranch, length . expressionChildren <$> suppliedBlock)
  -- Type-level optional capture: always requires a syntactically present argument on branch 0.
  (typedEmptyBranch, typedEmptyBlock) <- run typeRule ["    yield (fixture () yield \"argument\")"]
  assertEqual "type-level %(Block?) accepts explicit empty map on branch 0"
    (0, Just (AtlasMap [])) (typedEmptyBranch, typedEmptyBlock)
  rawOmittedTyped <- expectRight (parseDatraRawLocatedWithSourceName "typed-omitted"
    (fixture typeRule ["    yield (fixture yield \"argument\")"]))
  rewrittenOmittedTyped <- expectRight (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue rawOmittedTyped))
  case executeExpressionInScope scope rewrittenOmittedTyped of
    Left (UnknownIdentifier "fixture") -> pure ()
    Left err -> fail ("type-level %(Block?) failed with unexpected error: " <> show err)
    Right _ -> fail "type-level %(Block?) must not syntactically omit its slot"
  where
    verify scope expression = case expression of
      ScopedExpression _ (DeclarationBranchApplication _
          [_, ExpressionBranchCapture (DeclarationBranchApplication reference captures)]) -> do
        value <- expectRight (executeExpressionInScope scope expression)
        assertEqual "the declaration implementation is selected"
          (Right "\"accepted\"") (canonicalValueText value)
        case captures of
          [ExpressionBranchCapture arg] | arg == asciiString "argument" ->
            pure (slotOffset (declarationReferenceBranch reference) :: Int, Nothing)
          [BlockBranchCapture block, ExpressionBranchCapture arg] | arg == asciiString "argument" ->
            pure (slotOffset (declarationReferenceBranch reference) :: Int, Just block)
          _ -> fail ("unexpected captures: " <> show captures)
      _ -> fail ("expected the block and result captures, got " <> renderExpression expression)
    expectRight outcome = either (fail . show) pure outcome

testSemicolonNewlineAndTerminatedBlockRegressions :: IO ()
testSemicolonNewlineAndTerminatedBlockRegressions = do
  host <- either (fail . show) pure datraDeclaration
  let baseScope = extendDependentDeclarations [host] hostScope
      parseAndRewrite scope source = do
        raw <- either (fail . renderParseFailure) pure
          (parseDatraRawLocatedWithSourceName "pre2a-regression" source)
        pure (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
      execIn scope source = do
        rewritten <- parseAndRewrite scope source >>= either (fail . show) pure
        pure (rewritten, executeExpressionInScope scope rewritten)

  -- 1. All three separators before `yield` (`;`, space, `\n`) and `do\nyield 1` succeed.
  mapM_ (\(label, src, expected) -> do
    (_, res) <- execIn baseScope src
    val <- either (fail . ((label <> ": ") <>) . show) pure res
    assertEqual label (Right expected) (canonicalValueText val))
    [ ("semicolon before yield", "Datra.(do a := \"one\"; b := \"two\"; yield b)", "b")
    , ("space before yield", "Datra.(do a := \"one\"; b := \"two\" yield b)", "b")
    , ("newline before yield", "Datra.(do a := \"one\"; b := \"two\"\nyield b)", "b")
    , ("newline after do (omitted block)", "Datra.(do\nyield \"ok\")", "\"ok\"")
    ]

  -- 2. `do; yield 1` does NOT match `do ... yield ...` (bare semicolon never matches PatSpace).
  (_, bareSemiRes) <- execIn baseScope "Datra.(do; yield \"bad\")"
  case bareSemiRes of
    Left _ -> pure ()
    Right val -> assertFailure ("do; yield unexpectedly succeeded: " <> show (canonicalValueText val))

  -- 3. `do x := 1; yield x; 99` terminates yield at `;`, whereas `yield (x; 99)` groups both.
  (rwSplit, _) <- execIn baseScope "Datra.(do x := \"one\"; yield x; \"trailing\")"
  case rwSplit of
    ScopedExpression _ (AtlasMap [DeclarationBranchApplication _ [_, ExpressionBranchCapture yielded], trailing]) -> do
      assertEqual "yield captures only x before trailing ;" (ref "x") yielded
      assertEqual "trailing element stays sibling after do" (asciiString "trailing") trailing
    other -> assertFailure ("expected (do x := \"one\"; yield x); \"trailing\", got: " <> show other)
  (rwGrouped, groupedRes) <- execIn baseScope "Datra.(do x := \"one\"; yield (x; \"trailing\"))"
  case rwGrouped of
    ScopedExpression _ (DeclarationBranchApplication _ [_, ExpressionBranchCapture (AtlasMap [firstItem, secondItem])]) -> do
      assertEqual "parenthesized yield preserves first item" (ref "x") firstItem
      assertEqual "parenthesized yield preserves second item" (asciiString "trailing") secondItem
    other -> assertFailure ("expected parenthesized yield AtlasMap, got: " <> show other)
  _ <- either (fail . show) pure groupedRes

  -- 4. Nested `do` inside declaration with trailing semicolon.
  (_, nestedSemiRes) <- execIn baseScope "Datra.(do a := \"outer\"; x := (do b := \"inner\"; yield b); yield a)"
  nestedSemiVal <- either (fail . show) pure nestedSemiRes
  assertEqual "nested do with trailing semicolon succeeds" (Right "a") (canonicalValueText nestedSemiVal)

  -- 5. `BlockAST` keeps a `FunctionApplication` as a single block item without shattering.
  let wrapBlockRule = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression (testStringTemplate
          [ templateLiteral "wrap_block "
          , TemplateInterpolation (dependentArgumentType "_b" (ScopedExpression (ref "Datra") (ref "Block")))
          , templateLiteral " end"
          ]))
        (asciiString "ok")
      wrapBlockScope = extendDependentDeclarations
        [sourceDeclarationBinding wrapBlockRule]
        baseScope
  rwFnApp <- parseAndRewrite wrapBlockScope "(wrap_block make_decl \"arg\" end)"
    >>= either (fail . show) pure
  case rwFnApp of
    DeclarationBranchApplication _ [BlockBranchCapture (AtlasMap [FunctionApplication fn arg])] -> do
      assertEqual "function head preserved" (ref "make_decl") fn
      assertEqual "argument preserved" (asciiString "arg") arg
    other -> assertFailure ("BlockAST shattered FunctionApplication in block capture: " <> show other)

  -- 6. Non-Block TerminatedSequence fallthrough: `(pair "a"; "b")` with both
  --    2-arg `pair %Any %Any` and 1-arg `pair %Any` matches 1-arg on `pair "a"`
  --    instead of emitting a false typed-hole error.
  let twoArgPair = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "pair ", TemplateInterpolation (ref "Any"), templateLiteral " ", TemplateInterpolation (ref "Any")]))
        (asciiString "two")
      oneArgPair = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "pair ", TemplateInterpolation (ref "Any")]))
        (asciiString "one")
      pairScope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Any" anyTypeValue
        , sourceDeclarationBinding twoArgPair
        , sourceDeclarationBinding oneArgPair
        ]
        baseScope
  rwPair <- parseAndRewrite pairScope "(pair \"a\"; \"b\")" >>= either (fail . show) pure
  case rwPair of
    AtlasMap [DeclarationBranchApplication _ [ExpressionBranchCapture a], b] -> do
      assertEqual "1-arg pair matched cleanly on first item" (asciiString "a") a
      assertEqual "second item preserved after semicolon" (asciiString "b") b
    other -> assertFailure ("(pair \"a\"; \"b\") did not fall through to 1-arg pair: " <> show other)

  -- 7. Non-Block infix/keyword rules (`true; and false`, `if c; then a`) do not match across `;`.
  boolType <- either (fail . show) pure booleanTypeValue
  let andDecl = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression (testStringTemplate
          [TemplateInterpolation (ref "Bool"), templateLiteral " and ", TemplateInterpolation (ref "Bool")]))
        (ref "true")
      ifDecl = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression (testStringTemplate
          [templateLiteral "if ", TemplateInterpolation (ref "Bool"), templateLiteral " then ", TemplateInterpolation (ref "Any")]))
        (asciiString "branch")
      logicScope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Bool" boolType
        , evaluatedDependentDeclaration "Any" anyTypeValue
        , evaluatedDependentDeclaration "true" (booleanValue True)
        , evaluatedDependentDeclaration "false" (booleanValue False)
        , sourceDeclarationBinding andDecl
        , sourceDeclarationBinding ifDecl
        ]
        baseScope
  rwSemiAnd <- parseAndRewrite logicScope "(true; and false)" >>= either (fail . show) pure
  case rwSemiAnd of
    AtlasMap [t, FunctionApplication a f]
      | t == ref "true", a == ref "and", f == ref "false" -> pure ()
    other -> assertFailure ("true; and false spuriously matched infix and: " <> show other)
  rwSemiIf <- parseAndRewrite logicScope "(if true; then \"a\")" >>= either (fail . show) pure
  assertEqual "if true; then \"a\" does not spuriously match if-then"
    (AtlasMap [FunctionApplication (ref "if") (ref "true"), FunctionApplication (ref "then") (asciiString "a")])
    rwSemiIf

-- ---------------------------------------------------------------------------
-- Rewrite stack regressions (stdlib-free)
-- ---------------------------------------------------------------------------

hostDoFixture :: [String] -> String -> String
hostDoFixture linesInBlock yielded = unlines $
  [ "Datra.("
  , "    do"
  , "        `let %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) let_body"
  , "        `def %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) def_body"
  , "        `rule %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) rule_body"
  ] <> map ("        " <>) linesInBlock <>
  [ "    yield " <> yielded
  , ")"
  ]

rewriteHostFixture :: [String] -> String -> IO (Scope, Either SyntaxRewriteFailure Expression)
rewriteHostFixture linesInBlock yielded = do
  host <- either (fail . show) pure datraDeclaration
  let scope = extendDependentDeclarations [host] hostScope
  raw <- either (fail . show) pure
    (parseDatraRawLocatedWithSourceName "stack-regression" (hostDoFixture linesInBlock yielded))
  pure (scope, rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))

testNonLetDoesNotWakeEarlierSlot :: IO ()
testNonLetDoesNotWakeEarlierSlot = do
  let rule = deferredCaptureRule "deferred_target" ["unlock"]
      argument = natural 0
      source = AtlasMap
        [ DeclarationExpression rule
        , deferredCaptureCall "deferred_target" [argument]
        , DeclarationExpression (valueRule "unlock")
        ]
      evaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == FunctionApplication (ref "deferred_target") argument
            then Left (UnknownIdentifier "deferred_target")
            else stackTestType scope expr)
        (\declaration _ _ ->
          case publishedLiteralDeclaration "unlock" (scopedDependentDeclarationFamilyScope declaration) of
            Just _ -> Right anyTypeValue
            Nothing -> Left (UnknownIdentifier "unlock"))
        (\_ _ _ _ _ -> Right anyTypeValue)
  case rewriteStandaloneSyntax evaluator hostScope source of
    Right actual -> assertEqual
      "an unmodified later non-let declaration does not wake an earlier blocked slot"
      (AtlasMap
        [ DeclarationExpression rule
        , FunctionApplication (ref "deferred_target") argument
        , DeclarationExpression (valueRule "unlock")
        ])
      actual
    Left failure -> assertFailure ("expected ordinary fallback without wake, got: " <> show failure)

testMultilineForwardValueLet :: IO ()
testMultilineForwardValueLet = do
  (scope, rewrittenResult) <- rewriteHostFixture
    [ "rule `accept %Target` := \"matched\""
    , "rule result := accept \"ok\""
    , "unrelated := \"middle\""
    , "let Target := \"ok\" | \"alt\""
    ]
    "result"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "multiline forward let unblocks earlier capture across right-nested lines"
    (Right "\"matched\"") (canonicalValueText executed)

testOutOfOrderSourceVisibility :: IO ()
testOutOfOrderSourceVisibility = do
  let rule = deferredCaptureRule "check_slot0" ["unlock"]
      afterRule = deferredCaptureRule "check_slot3" ["middle"]
      arg0 = ref "probe0"
      arg3 = ref "probe3"
      source = AtlasMap
        [ DeclarationExpression rule
        , deferredCaptureCall "check_slot0" [arg0]
        , DeclarationExpression (valueRule "middle")
        , DeclarationExpression (letValueRule "unlock")
        , DeclarationExpression afterRule
        , deferredCaptureCall "check_slot3" [arg3]
        ]
      evaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == arg0
            then case publishedLiteralDeclaration "middle" scope of
              Just _ -> error "slot 0 observed non-let declaration from later slot 1"
              Nothing -> Right anyTypeValue
            else stackTestType scope expr)
        (\declaration _ target ->
          let scope = scopedDependentDeclarationFamilyScope declaration
          in case target of
            t | t == ref "unlock" ->
              case publishedLiteralDeclaration "unlock" scope of
                Just _ -> Right anyTypeValue
                Nothing -> Left (UnknownIdentifier "unlock")
            t | t == ref "middle" ->
              case publishedLiteralDeclaration "middle" scope of
                Just _ -> Right anyTypeValue
                Nothing -> Left (UnknownIdentifier "middle")
            _ -> Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  actual <- either (fail . show) pure (rewriteStandaloneSyntax evaluator hostScope source)
  assertEqual "slot 0 wakes on slot 2 without seeing non-let slot 1 while slot 3 sees slot 1"
    (AtlasMap
      [ DeclarationExpression rule
      , declaredSyntaxCallWithCaptures rule [arg0]
      , DeclarationExpression (valueRule "middle")
      , DeclarationExpression (letValueRule "unlock")
      , DeclarationExpression afterRule
      , declaredSyntaxCallWithCaptures afterRule [arg3]
      ])
    actual

testSameFrameNonLetAndLetOverlap :: IO ()
testSameFrameNonLetAndLetOverlap = do
  assertRewriteOverlap (Just "x")
    (AtlasMap
      [ DeclarationExpression (valueRule "x")
      , DeclarationExpression (letValueRule "x")
      ])
  (_, surfaceResult) <- rewriteHostFixture
    [ "x := \"a\""
    , "let x := \"b\""
    ]
    "x"
  case surfaceResult of
    Left (DeclarationAdmissionFailure (OverlappingNames overlap)) ->
      assertEqual "same-frame surface non-let and let fail admission with overlap witness"
        (Just "x") (nameOverlapWitness overlap)
    Left failure -> assertFailure ("unexpected rewrite failure: " <> show failure)
    Right actual -> assertFailure
      ("same-frame non-let and let unexpectedly succeeded: " <> show actual)

testMultilineForwardPrefixTemplateLet :: IO ()
testMultilineForwardPrefixTemplateLet = do
  (scope, rewrittenResult) <- rewriteHostFixture
    [ "rule wrapped := wrap \"hi\""
    , "filler := \"middle\""
    , "let rule `wrap %(x : Expr)` := x"
    ]
    "wrapped"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "forward prefix template let wakes earlier phrase and evaluates"
    (Right "\"hi\"") (canonicalValueText executed)

testMultilineForwardInfixCircumfixTemplateLet :: IO ()
testMultilineForwardInfixCircumfixTemplateLet = do
  let runNested linesInInner yielded = do
        (scope, rewrittenResult) <- rewriteHostFixture
          ([ "inner := (do" ]
            <> map ("    " <>) linesInInner
            <> [ "yield " <> yielded <> ")" ])
          "inner"
        rewritten <- either (fail . show) pure rewrittenResult
        outerVal <- either (fail . show) pure (executeExpressionInScope scope rewritten)
        innerBlock <- maybe (fail "expected inner block") pure (interpretedExpressionBlock outerVal)
        innerDone <- either (fail . show) pure (executeExpressionBlock scope innerBlock)
        pure (canonicalValueText innerDone)

  execInfix <- runNested
    [ "rule a := \"left\""
    , "rule infixResult := a plus \"right\""
    , "let rule `%(x : Expr) plus %(y : Expr)` := y"
    ]
    "infixResult"
  assertEqual "forward infix template wakes even when leading token is already bound"
    (Right "\"right\"") execInfix

  execSym <- runNested
    [ "rule a := \"left\""
    , "rule symResult := a @@ \"sym\""
    , "let rule $\"%(x : Expr)@@ %(y : Expr)\" := y"
    ]
    "symResult"
  assertEqual "forward symbolic operator template wakes earlier unresolved syntax literal"
    (Right "\"sym\"") execSym

  execCircum <- runNested
    [ "rule circumfixResult := wrap_open \"inner\" wrap_close"
    , "let rule `wrap_open %(x : Expr) wrap_close` := x"
    ]
    "circumfixResult"
  assertEqual "forward circumfix template wakes earlier phrase"
    (Right "\"inner\"") execCircum

testForwardTemplateOptionalSpecSubfederation :: IO ()
testForwardTemplateOptionalSpecSubfederation = do
  -- 1. Optional name (a? : Tag) vs optional value (Tag?), tested separately.
  (scopeOptName, resOptName) <- rewriteHostFixture
    [ "rule optNamePresent := tag_opt_name (a := \"one\")"
    , "rule optNameAbsent := tag_opt_name \"one\""
    , "let rule `tag_opt_name %(a? : Tag)` := \"ok_name\""
    , "let Tag := \"one\" | \"two\""
    ]
    "this"
  rewrittenOptName <- either (fail . show) pure resOptName
  valOptName <- either (fail . show) pure (executeExpressionInScope scopeOptName rewrittenOptName)
  assertEqual "optional name accepts present name" (Right "\"ok_name\"")
    (namedAccessValue valOptName "optNamePresent" >>= canonicalValueText)
  assertEqual "optional name accepts omitted name" (Right "\"ok_name\"")
    (namedAccessValue valOptName "optNameAbsent" >>= canonicalValueText)

  (scopeOptVal, resOptVal) <- rewriteHostFixture
    [ "rule optValPresent := wrap_opt \"one\" end"
    , "rule optValAbsent := wrap_opt (Never?) end"
    , "rule optFragAbsent := wrap_opt_frag end"
    , "rule namedPresent := tag_named (x := \"one\")"
    , "let rule `wrap_opt %(_x : Tag?) end` := \"ok_val\""
    , "let rule `wrap_opt_frag %(_x : Tag)? end` := \"ok_frag\""
    , "let rule `tag_named %(x : Tag)` := x"
    , "let Tag := \"one\" | \"two\""
    ]
    "this"
  rewrittenOptVal <- either (fail . show) pure resOptVal
  valOptVal <- either (fail . show) pure (executeExpressionInScope scopeOptVal rewrittenOptVal)
  assertEqual "optional value accepts present value" (Right "\"ok_val\"")
    (namedAccessValue valOptVal "optValPresent" >>= canonicalValueText)
  assertEqual "optional value accepts explicit empty absence" (Right "\"ok_val\"")
    (namedAccessValue valOptVal "optValAbsent" >>= canonicalValueText)
  assertEqual "template-level optional capture accepts syntactic omission" (Right "\"ok_frag\"")
    (namedAccessValue valOptVal "optFragAbsent" >>= canonicalValueText)
  assertEqual "public named capture accepts named argument" (Right "\"one\"")
    (namedAccessValue valOptVal "namedPresent" >>= canonicalValueText)

  -- 2. Specification (~> and <~) with forward let target type.
  (scopeSpec, resSpec) <- rewriteHostFixture
    [ "rule fwd := (\"one\" ~> Tag)"
    , "rule rev := (Tag <~ \"two\")"
    , "let Tag := \"one\" | \"two\""
    ]
    "this"
  rewrittenSpec <- either (fail . show) pure resSpec
  valSpec <- either (fail . show) pure (executeExpressionInScope scopeSpec rewrittenSpec)
  fwdVal <- either (fail . show) pure (namedAccessValue valSpec "fwd")
  revVal <- either (fail . show) pure (namedAccessValue valSpec "rev")
  specTagVal <- either (fail . show) pure (namedAccessValue valSpec "Tag")
  oneVal <- either (fail . show) pure (asciiStringValue "one")
  twoVal <- either (fail . show) pure (asciiStringValue "two")
  expectedFwd <- either (fail . show) pure (specifyValues oneVal specTagVal)
  expectedRev <- either (fail . show) pure (specifyValues twoVal specTagVal)
  assertEqual "forward specification ~> matches specifying \"one\" into forward let Tag"
    (DecisionProved ()) (decideValueSubfederation fwdVal expectedFwd)
  assertEqual "forward specification ~> stays inside forward let Tag"
    (DecisionProved ()) (decideValueSubfederation fwdVal specTagVal)
  assertEqual "reverse specification <~ matches specifying \"two\" into forward let Tag"
    (DecisionProved ()) (decideValueSubfederation revVal expectedRev)
  assertEqual "reverse specification <~ stays inside forward let Tag"
    (DecisionProved ()) (decideValueSubfederation revVal specTagVal)

  -- 3. Subfederation against forward let union (accepted narrower value, rejected outsider).
  (scopeSub, resSub) <- rewriteHostFixture
    [ "rule subResult := only_tag \"one\""
    , "let rule `only_tag %(_x : Tag)` := _x"
    , "let Tag := \"one\" | \"two\""
    ]
    "this"
  rewrittenSub <- either (fail . show) pure resSub
  valSub <- either (fail . show) pure (executeExpressionInScope scopeSub rewrittenSub)
  subVal <- either (fail . show) pure (namedAccessValue valSub "subResult")
  tagVal <- either (fail . show) pure (namedAccessValue valSub "Tag")
  assertEqual "captured value is a subfederation of the forward let target"
    (DecisionProved ()) (decideValueSubfederation subVal tagVal)
  (_, resOutside) <- rewriteHostFixture
    [ "rule bad := only_tag \"three\""
    , "let rule `only_tag %(_x : Tag)` := _x"
    , "let Tag := \"one\" | \"two\""
    ]
    "bad"
  case resOutside of
    Left _ -> pure ()
    Right rewrittenBad ->
      case executeExpressionInScope scopeSub rewrittenBad of
        Left _ -> pure ()
        Right unexpected -> assertFailure
          ("non-subfederation value unexpectedly succeeded: " <> show (canonicalValueText unexpected))

testUnrelatedLetDoesNotWakeSuspended :: IO ()
testUnrelatedLetDoesNotWakeSuspended = do
  targetChecks <- newIORef (0 :: Int)
  let rule = deferredCaptureRule "waiter" ["unlock"]
      source = AtlasMap
        [ DeclarationExpression rule
        , deferredCaptureCall "waiter" [natural 0]
        , DeclarationExpression (letValueRule "unrelated_one")
        , DeclarationExpression (letValueRule "unrelated_two")
        , DeclarationExpression (letValueRule "unlock")
        ]
      evaluator = makeSyntaxEvaluator
        stackTestType
        (\declaration _ _ -> unsafePerformIO $ do
          atomicModifyIORef' targetChecks (\n -> (n + 1, ()))
          pure $ case publishedLiteralDeclaration "unlock" (scopedDependentDeclarationFamilyScope declaration) of
            Just _ -> Right anyTypeValue
            Nothing -> Left (UnknownIdentifier "unlock"))
        (\_ _ _ _ _ -> Right anyTypeValue)
  _ <- either (fail . show) pure (rewriteStandaloneSyntax evaluator hostScope source)
  readIORef targetChecks >>= assertEqual
    "target is checked once initially and once when unlock publishes (not on unrelated lets)"
    2

testDoContinuationIsolationAndNesting :: IO ()
testDoContinuationIsolationAndNesting = do
  -- LineBreak isolates do continuation declarations from the following line.
  (_, leakResult) <- rewriteHostFixture
    [ "first := (do inner := \"a\" yield inner)"
    , "second := inner"
    ]
    "second"
  case leakResult of
    Right rewritten -> do
      host <- either (fail . show) pure datraDeclaration
      let scope = extendDependentDeclarations [host] hostScope
      case executeExpressionInScope scope rewritten of
        Left (UnknownIdentifier "inner") -> pure ()
        Left otherErr -> assertFailure ("expected UnknownIdentifier inner, got: " <> show otherErr)
        Right value -> assertFailure ("expected inner to be unbound on the next line, got: " <> show (canonicalValueText value))
    Left failure -> assertFailure ("unexpected rewrite failure: " <> show failure)

  -- Nested do shadowing does not trigger false OverlappingNames.
  (scope, nestedResult) <- rewriteHostFixture
    [ "rule x := \"outer\""
    , "innerBlock := (do"
    , "    rule x := \"inner\""
    , "yield x)"
    ]
    "this"
  rewritten <- either (fail . show) pure nestedResult
  outerVal <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "outer binding stays outer" (Right "\"outer\"")
    (namedAccessValue outerVal "x" >>= canonicalValueText)
  innerBlockVal <- either (fail . show) pure (namedAccessValue outerVal "innerBlock")
  innerBlock <- maybe (fail "expected inner block") pure (interpretedExpressionBlock innerBlockVal)
  innerDone <- either (fail . show) pure (executeExpressionBlock scope innerBlock)
  assertEqual "nested do shadows x without conflict" (Right "\"inner\"")
    (canonicalValueText innerDone)

testModifierCaptureNoPrematurePublication :: IO ()
testModifierCaptureNoPrematurePublication = do
  (scope, rewrittenResult) <- rewriteHostFixture
    [ "rule `need %ForwardVal` := \"ok\""
    , "rule before := need \"v\""
    , "let rule ForwardVal := \"v\""
    , "rule after := ForwardVal"
    ]
    "this"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "modifier capture publishes modified let once without premature unmodified overlap"
    (Right "\"ok\"") (namedAccessValue executed "before" >>= canonicalValueText)
  assertEqual "subsequent sibling also sees the modified let"
    (Right "\"v\"") (namedAccessValue executed "after" >>= canonicalValueText)

testUnreferencedLetRemainsLazy :: IO ()
testUnreferencedLetRemainsLazy = do
  let exploding = letValueRuleWith "unused" (ref "explode")
      used = letValueRuleWith "used" (asciiString "ok")
      source = AtlasMap
        [ DeclarationExpression exploding
        , DeclarationExpression used
        , ref "used"
        ]
      evaluate selected expr
        | expr == ref "explode" = error "unreferenced let body was forced during rewrite"
        | otherwise = stackTestType selected expr
  rewritten <- either (fail . show) pure (rewriteWithLexicalObserver evaluate hostScope source)
  assertEqual "rewriting preserves unreferenced let without forcing its body" source rewritten

testMutualSelfReferentialLet :: IO ()
testMutualSelfReferentialLet = do
  (scope, rewrittenResult) <- rewriteHostFixture
    [ "let rule `tag %Target` := \"tagged\""
    , "let rule Alias := tag \"seed\""
    , "let Target := \"seed\" | \"alt\""
    , "rule sample := Alias"
    ]
    "sample"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "mutually referencing forward let template and type resolve cleanly"
    (Right "\"tagged\"") (canonicalValueText executed)

testWakePreservesIntermediateScopes :: IO ()
testWakePreservesIntermediateScopes = do
  let waitRule = deferredCaptureRule "wait_here" ["unlock"]
      localRule = syntaxRule [] "local_op"
      unlockDecl = DeclarationExpression (letValueRule "unlock")
      family = either (error . show) id
        (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "intermediate-ns")
          [evaluatedSyntaxRule localRule])
      -- Inside ScopedExpression, MaybeThen, and MapSpecification:
      -- wait_here blocks on outer `let unlock`, then wakes and its second capture
      -- (or sibling inside the same nested scope) must still see the intermediate scope!
      scopedWait = ScopedExpression (ref "ns")
        (AtlasMap
          [ deferredCaptureCall "wait_here" [natural 0]
          , rawSyntaxCall "local_op" (natural 1)
          ])
      maybeWait = MaybeThen (natural 1)
        (deferredCaptureCall "wait_here" [natural 0])
      declWait = AST.typedDeclaration "param"
        (ScopedExpression (ref "Datra") (ref "Any"))
        (deferredCaptureCall "wait_here" [natural 0])
      specWait = MapSpecification
        (natural 1)
        (deferredCaptureCall "wait_here" [natural 0])
      source = AtlasMap [DeclarationExpression waitRule, scopedWait, maybeWait, declWait, specWait, unlockDecl]
      evaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == ref "ns"
            then Right family
            else stackTestType scope expr)
        (\declaration _ target ->
          let scope = scopedDependentDeclarationFamilyScope declaration
          in if target == ref "unlock"
            then case publishedLiteralDeclaration "unlock" scope of
              Just _ -> Right anyTypeValue
              Nothing -> Left (UnknownIdentifier "unlock")
            else Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  actual <- either (fail . show) pure (rewriteStandaloneSyntax evaluator hostScope source)
  assertEqual "waking suspended nodes inside intermediate scopes preserves all local declarations"
    (AtlasMap
      [ DeclarationExpression waitRule
      , ScopedExpression (ref "ns")
          (AtlasMap
            [ FunctionApplication (ref "wait_here") (natural 0)
            , openedSyntaxCall (EnclosingProvider zeroSlot) localRule (natural 1)
            ])
      , MaybeThen (natural 1)
          (declaredSyntaxCallWithCaptures waitRule [natural 0])
      , AST.typedDeclaration "param"
          (ScopedExpression (ref "Datra") (ref "Any"))
          (declaredSyntaxCallWithCaptures waitRule [natural 0])
      , MapSpecification
          (natural 1)
          (declaredSyntaxCallWithCaptures waitRule [natural 0])
      , unlockDecl
      ])
    actual

  -- Also verify do continuation scope survives a wake-up on a later outer let!
  (fixtureScope, doWakeResult) <- rewriteHostFixture
    [ "rule `wait_do %OuterLet` := \"woke\""
    , "blockRes := (do"
    , "    rule local_v := \"kept\""
    , "    _ := wait_do \"ready\""
    , "yield local_v)"
    , "let OuterLet := \"ready\""
    ]
    "blockRes"
  rewrittenDo <- either (fail . show) pure doWakeResult
  outerBlockVal <- either (fail . show) pure (executeExpressionInScope fixtureScope rewrittenDo)
  innerBlock <- maybe (fail "expected blockRes") pure (interpretedExpressionBlock outerBlockVal)
  innerResult <- either (fail . show) pure (executeExpressionBlock fixtureScope innerBlock)
  assertEqual "waking inside a do block preserves earlier local declarations in yield"
    (Right "\"kept\"") (canonicalValueText innerResult)

testForwardLetDeclarationModifierInDo :: IO ()
testForwardLetDeclarationModifierInDo = do
  (scope, rewrittenResult) <- rewriteHostFixture
    [ "mark (promoted := \"from_forward_mod\")"
    , "let `mark %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) rule_body"
    ]
    "promoted"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "forward let declaration modifier resolves during both rewriting and do evaluation"
    (Right "\"from_forward_mod\"") (canonicalValueText executed)

testCustomCircumfixModifierInvalidOrder :: IO ()
testCustomCircumfixModifierInvalidOrder = do
  (_, result) <- rewriteHostFixture
    [ "`wrap_mod %(DeclarationExpression) end_mod` := (DeclarationExpression -> DeclarationExpression) rule_body"
    , "wrap_mod (let x := 7) end_mod"
    ]
    "this"
  assertEqual "custom circumfix modifier invalid order reports written and canonical forms"
    (Left
      (InvalidDependentDeclarationModifiers
        (Right (DeclarationPresentation (ident "wrap_mod let x := 7 end_mod")))
        (Right (DeclarationPresentation (ident "let wrap_mod x := 7 end_mod")))))
    result

testModifierWitnessFallbackDiagnostic :: IO ()
testModifierWitnessFallbackDiagnostic = do
  (_, result) <- rewriteHostFixture
    [ "rule `rule_wrap %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) rule_body"
    , "rule_wrap (let x := 7)"
    ]
    "this"
  assertEqual "modifier wrapper without 1-to-1 canonical witnesses falls back to role lists"
    (Left
      (InvalidDependentDeclarationModifiers
        (Left [DeclarationRule, DeclarationLet])
        (Left [DeclarationLet, DeclarationRule])))
    result

testWholeCaptureDoesNotStealCaptureParameter :: IO ()
testWholeCaptureDoesNotStealCaptureParameter = do
  (scope, rewrittenResult) <- rewriteHostFixture
    [ "let Target := \"x\""
    , "rule $\"%(Target)\" := \"stolen\""
    , "rule `id %(x : Expr)` := x"
    , "rule inside := id \"preserved\""
    , "rule outside := x"
    ]
    "this"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "local capture parameter shadows whole-capture template"
    (Right "\"preserved\"")
    (namedAccessValue executed "inside" >>= canonicalValueText)
  assertEqual "outside the template body the whole-capture template still matches"
    (Right "\"stolen\"")
    (namedAccessValue executed "outside" >>= canonicalValueText)

testCyclicLetWithAndWithoutSignature :: IO ()
testCyclicLetWithAndWithoutSignature = do
  -- 1. Cyclic let callable WITH explicit attached function signature.
  (scopeSig, resSig) <- rewriteHostFixture
    [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
    , "let `span %B to %Lim` := ({origin? : B; target? : Lim} -> ValuedRange) from_body"
    , "let Nat := span 0 to Infinity"
    , "let Lim := [Nat; $Complement?]"
    , "let B := Lim"
    , "rule sample := span 0 to 5"
    ]
    "this"
  rewrittenSig <- either (fail . show) pure resSig
  executedSig <- either (fail . show) pure (executeExpressionInScope scopeSig rewrittenSig)
  assertEqual "signatured cyclic let range evaluates to canonical valued range"
    (Right "span 0 to 5")
    (namedAccessValue executedSig "sample" >>= canonicalValueText)
  assertEqual "canonical cyclic Nat keeps its declaration presentation"
    (Right "Nat")
    (namedAccessValue executedSig "Nat" >>= canonicalValueText)

  -- 2. Cyclic let callable WITHOUT explicit signature (raw FunctionBody seeded via makeFunctionValue).
  (scopeNoSig, resNoSig) <- rewriteHostFixture
    [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
    , "let `span %B to %Lim` := from_body"
    , "let Nat := span 0 to Infinity"
    , "let Lim := [Nat; $Complement?]"
    , "let B := Lim"
    , "rule sample := span 0 to 5"
    ]
    "this"
  rewrittenNoSig <- either (fail . show) pure resNoSig
  executedNoSig <- either (fail . show) pure (executeExpressionInScope scopeNoSig rewrittenNoSig)
  assertEqual "signature-less cyclic let FunctionBody evaluates to canonical valued range"
    (Right "span 0 to 5")
    (namedAccessValue executedNoSig "sample" >>= canonicalValueText)

  -- 3. Signature-less cyclic let value template.
  (scopeRule, resRule) <- rewriteHostFixture
    [ "let rule `tag %B` := \"tagged\""
    , "let rule A := tag \"seed\""
    , "let B := A | \"seed\""
    ]
    "A"
  rewrittenRule <- either (fail . show) pure resRule
  executedRule <- either (fail . show) pure (executeExpressionInScope scopeRule rewrittenRule)
  assertEqual "signature-less cyclic rule template resolves cleanly"
    (Right "\"tagged\"") (canonicalValueText executedRule)

  -- 4. Minimal NaturalLiteral -> Nat <-> let Nat cycle without intermediate B/Lim.
  (scopeMin, resMin) <- rewriteHostFixture
    [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
    , "let rule `span %Any to %Any` := ({origin? : Any; target? : Any} -> ValuedRange) from_body"
    , "let Nat := span 0 to 5"
    ]
    "this"
  rewrittenMin <- either (fail . show) pure resMin
  executedMin <- either (fail . show) pure (executeExpressionInScope scopeMin rewrittenMin)
  assertEqual "minimal NaturalLiteral <-> let Nat cycle resolves without deadlock"
    (Right "Nat")
    (namedAccessValue executedMin "Nat" >>= canonicalValueText)

testCoupledStdStyleCycleAndUnrelatedWaiter :: IO ()
testCoupledStdStyleCycleAndUnrelatedWaiter = do
  (scope, res) <- rewriteHostFixture
    [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
    , "false := (False := 0)"
    , "let `from %IntLimit to %IntLimit` := ({origin? : IntLimit; target? : IntLimit} -> ValuedRange) from_body"
    , "let Nat := from 0 to Infinity"
    , "let IntLimit := [Nat; $Complement?]"
    , "rule bounded := from 0 to 10"
    ]
    "this"
  rewritten <- either (fail . show) pure res
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "earlier waiter false wakes cleanly via normal let publication"
    (Right "false")
    (namedAccessValue executed "false" >>= canonicalValueText)
  assertEqual "cyclic Nat settles and preserves canonical name"
    (Right "Nat")
    (namedAccessValue executed "Nat" >>= canonicalValueText)
  assertEqual "cyclic IntLimit settles and preserves canonical name"
    (Right "IntLimit")
    (namedAccessValue executed "IntLimit" >>= canonicalValueText)
  assertEqual "bounded range using cyclic from template evaluates canonically"
    (Right "from 0 to 10")
    (namedAccessValue executed "bounded" >>= canonicalValueText)

testCyclicCustomLetModifier :: IO ()
testCyclicCustomLetModifier = do
  (scope, res) <- rewriteHostFixture
    [ "`my_let %(DeclarationExpression)` := (DeclarationExpression -> DeclarationExpression) let_body"
    , "my_let rule `tag %B` := \"custom_ok\""
    , "my_let rule A := tag \"seed\""
    , "my_let B := A | \"seed\""
    ]
    "A"
  rewritten <- either (fail . show) pure res
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "custom let modifier wrapping cyclic declarations settles and verifies"
    (Right "\"custom_ok\"") (canonicalValueText executed)

testCyclicTemplateHeadAndAlternationDemands :: IO ()
testCyclicTemplateHeadAndAlternationDemands = do
  -- Declaration A uses `wrap` before `wrap` is declared (DemandPhraseSyntax),
  -- while `wrap`'s capture target references B which references A (DemandIdentifierName).
  (scope, res) <- rewriteHostFixture
    [ "let rule A := wrap \"seed\""
    , "let B := A | \"seed\""
    , "let rule `wrap %B` := \"wrapped\""
    ]
    "this"
  rewritten <- either (fail . show) pure res
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "forward template head and mutual target cycle settles cleanly"
    (Right "\"wrapped\"")
    (namedAccessValue executed "A" >>= canonicalValueText)

testCyclicOptionalSpecAndSubfederation :: IO ()
testCyclicOptionalSpecAndSubfederation = do
  -- Optional name (a? : B), optional value (B?) tested separately,
  -- specification (~> and <~), and subfederation (of) inside a cyclic let block.
  (scope, res) <- rewriteHostFixture
    [ "let rule `opt_name %(a? : B)` := \"ok_name\""
    , "let rule `opt_val %(_x : B?) end` := \"ok_val\""
    , "let rule `opt_frag %(_x : B)? end` := \"ok_frag\""
    , "let rule A := opt_name \"seed\""
    , "let rule NamedA := opt_name (a := \"seed\")"
    , "let rule PresentV := opt_val \"seed\" end"
    , "let rule AbsentV := opt_val (Never?) end"
    , "let rule OmittedFrag := opt_frag end"
    , "let B := A | \"seed\""
    , "rule specFwd := (\"seed\" ~> B)"
    , "rule specRev := (B <~ \"ok_name\")"
    ]
    "this"
  rewritten <- either (fail . show) pure res
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "cyclic optional name accepts omitted name"
    (Right "\"ok_name\"") (namedAccessValue executed "A" >>= canonicalValueText)
  assertEqual "cyclic optional name accepts present name"
    (Right "\"ok_name\"") (namedAccessValue executed "NamedA" >>= canonicalValueText)
  assertEqual "cyclic optional value accepts present value"
    (Right "\"ok_val\"") (namedAccessValue executed "PresentV" >>= canonicalValueText)
  assertEqual "cyclic optional value accepts explicit empty absence"
    (Right "\"ok_val\"") (namedAccessValue executed "AbsentV" >>= canonicalValueText)
  assertEqual "cyclic template-level optional capture accepts syntactic omission"
    (Right "\"ok_frag\"") (namedAccessValue executed "OmittedFrag" >>= canonicalValueText)
  bValue <- either (fail . show) pure (namedAccessValue executed "B")
  seedValue <- either (fail . show) pure (asciiStringValue "seed")
  okNameValue <- either (fail . show) pure (asciiStringValue "ok_name")
  assertEqual "seed is a subfederation of cyclic B"
    (DecisionProved ()) (decideValueSubfederation seedValue bValue)
  assertEqual "cyclic A result is a subfederation of cyclic B"
    (DecisionProved ()) (decideValueSubfederation okNameValue bValue)
  specFwdVal <- either (fail . show) pure (namedAccessValue executed "specFwd")
  specRevVal <- either (fail . show) pure (namedAccessValue executed "specRev")
  assertEqual "forward specification against cyclic B is subfederation of B"
    (DecisionProved ()) (decideValueSubfederation specFwdVal bValue)
  assertEqual "reverse specification against cyclic B is subfederation of B"
    (DecisionProved ()) (decideValueSubfederation specRevVal bValue)

testDeltaOnlySpeculativeVerification :: IO ()
testDeltaOnlySpeculativeVerification = do
  fastTargetCount <- newIORef (0 :: Int)
  fastValueCount <- newIORef (0 :: Int)
  let pairRule = deferredCaptureRule "pair" ["Fast", "NeedB"]
      useARule = deferredCaptureRule "use_a" ["NeedA"]
      declA = letValueRuleWith "A" (deferredCaptureCall "pair" [ref "fast_val", natural 1])
      declB = letValueRuleWith "B" (deferredCaptureCall "use_a" [natural 2])
      source = AtlasMap
        [ DeclarationExpression pairRule
        , DeclarationExpression useARule
        , DeclarationExpression declA
        , DeclarationExpression declB
        ]
      evaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == ref "fast_val"
            then unsafePerformIO $ do
              atomicModifyIORef' fastValueCount (\n -> (n + 1, ()))
              pure (Right anyTypeValue)
            else stackTestType scope expr)
        (\declaration _ target ->
          let scope = scopedDependentDeclarationFamilyScope declaration
          in case () of
            _ | target == ref "Fast" -> unsafePerformIO $ do
                  atomicModifyIORef' fastTargetCount (\n -> (n + 1, ()))
                  pure (Right anyTypeValue)
              | target == ref "NeedB" ->
                  case publishedLiteralDeclaration "B" scope of
                    Just _ -> Right anyTypeValue
                    Nothing -> Left (UnknownIdentifier "B")
              | target == ref "NeedA" ->
                  case publishedLiteralDeclaration "A" scope of
                    Just _ -> Right anyTypeValue
                    Nothing -> Left (UnknownIdentifier "A")
              | otherwise -> Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  actual <- either (fail . show) pure (rewriteStandaloneSyntax evaluator hostScope source)
  assertEqual "both mutually cyclic declarations settle cleanly"
    (AtlasMap
      [ DeclarationExpression pairRule
      , DeclarationExpression useARule
      , DeclarationExpression (letValueRuleWith "A"
          (declaredSyntaxCallWithCaptures pairRule [ref "fast_val", natural 1]))
      , DeclarationExpression (letValueRuleWith "B"
          (declaredSyntaxCallWithCaptures useARule [natural 2]))
      ])
    actual
  targetCount <- readIORef fastTargetCount
  valueCount <- readIORef fastValueCount
  assertEqual "already-proved capture target is NOT re-observed during speculative verification"
    1 targetCount
  assertEqual "already-proved capture value is NOT re-observed during speculative verification"
    1 valueCount

testCyclicTypeMismatchRollsBack :: IO ()
testCyclicTypeMismatchRollsBack = do
  (scope, res) <- rewriteHostFixture
    [ "let rule `only_b %B` := \"ok\""
    , "let A := only_b \"wrong\""
    , "let B := A | \"right\""
    ]
    "A"
  -- Verification must refute `"wrong" of ("ok" | "right")` and roll back speculation.
  -- After rollback, `only_b "wrong"` is rejected and falls back to ordinary application,
  -- which fails at execution because `only_b` is not a plain identifier.
  case res of
    Left _ -> pure ()
    Right rewritten ->
      case executeExpressionInScope scope rewritten of
        Left _ -> pure ()
        Right value -> assertFailure
          ("cyclic type mismatch unexpectedly succeeded with value: " <> show (canonicalValueText value))

testCompetingCyclicBranchRefutesAndSelectsFallback :: IO ()
testCompetingCyclicBranchRefutesAndSelectsFallback = do
  (scope, res) <- rewriteHostFixture
    [ "let rule `pick %B` := \"from_b\""
    , "let rule `pick %C` := \"from_c\""
    , "let rule A := pick \"c_val\""
    , "let B := A | \"b_val\""
    , "let C := \"c_val\""
    ]
    "A"
  rewritten <- either (fail . show) pure res
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  assertEqual "refuted cyclic branch rolls back and selects the valid competing branch"
    (Right "\"from_c\"") (canonicalValueText executed)

testNonLetForwardMutualCycleRollsBack :: IO ()
testNonLetForwardMutualCycleRollsBack = do
  (scope, res) <- rewriteHostFixture
    [ "let rule `tag %B` := \"tagged\""
    , "A := tag \"seed\""
    , "B := A | \"seed\""
    ]
    "A"
  -- Neither A nor B is `let`, so A cannot legally see B; speculative verification
  -- uses frameLayerScopeAt and MUST roll back instead of accepting the cycle.
  case res of
    Left _ -> pure ()
    Right rewritten ->
      case executeExpressionInScope scope rewritten of
        Left _ -> pure ()
        Right value -> assertFailure
          ("non-let forward mutual cycle bypassed lexical visibility with value: "
            <> show (canonicalValueText value))

testValidCycleAlongsideGenuinelyMissingIdentifier :: IO ()
testValidCycleAlongsideGenuinelyMissingIdentifier = do
  let useARule = deferredCaptureRule "use_a" ["NeedA"]
      useBRule = deferredCaptureRule "use_b" ["NeedB"]
      missingRule = deferredCaptureRule "use_missing" ["NeverDefined"]
      declA = letValueRuleWith "A" (deferredCaptureCall "use_b" [natural 1])
      declB = letValueRuleWith "B" (deferredCaptureCall "use_a" [natural 2])
      declBad = valueRuleWith "Bad" (deferredCaptureCall "use_missing" [natural 3])
      source = AtlasMap
        [ DeclarationExpression useARule
        , DeclarationExpression useBRule
        , DeclarationExpression missingRule
        , DeclarationExpression declA
        , DeclarationExpression declB
        , DeclarationExpression declBad
        ]
      evaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == FunctionApplication (ref "use_missing") (natural 3)
            then Left (UnknownIdentifier "use_missing")
            else stackTestType scope expr)
        (\declaration _ target ->
          let scope = scopedDependentDeclarationFamilyScope declaration
          in case () of
            _ | target == ref "NeedA" ->
                  case publishedLiteralDeclaration "A" scope of
                    Just _ -> Right anyTypeValue
                    Nothing -> Left (UnknownIdentifier "A")
              | target == ref "NeedB" ->
                  case publishedLiteralDeclaration "B" scope of
                    Just _ -> Right anyTypeValue
                    Nothing -> Left (UnknownIdentifier "B")
              | target == ref "NeverDefined" ->
                  Left (UnknownIdentifier "NeverDefined")
              | otherwise -> Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  actual <- either (fail . show) pure (rewriteStandaloneSyntax evaluator hostScope source)
  assertEqual "valid mutual cycle settles via partial progress while genuinely missing identifier falls back"
    (AtlasMap
      [ DeclarationExpression useARule
      , DeclarationExpression useBRule
      , DeclarationExpression missingRule
      , DeclarationExpression (letValueRuleWith "A" (declaredSyntaxCallWithCaptures useBRule [natural 1]))
      , DeclarationExpression (letValueRuleWith "B" (declaredSyntaxCallWithCaptures useARule [natural 2]))
      , DeclarationExpression (valueRuleWith "Bad" (FunctionApplication (ref "use_missing") (natural 3)))
      ])
    actual

testRangeHooksAndCyclicStdBlock :: IO ()
testRangeHooksAndCyclicStdBlock = do
  let stdRangePreamble =
        [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
        , "_Direction := $up | $down"
        , "let `from %Int (to %IntLimit | %_Direction)` := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> ValuedRange) from_body"
        , "let `range %Int (to %IntLimit | %_Direction)` := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> Range) range_body"
        , "let from_fn := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> ValuedRange) from_body"
        , "let range_fn := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> Range) range_body"
        , "let Nat := from 0 up"
        , "let NatLimit := from 0 to Infinity"
        , "let Int := [Nat; $Complement?]"
        , "let IntLimit := [NatLimit; $Complement?]"
        ]
  (scope, rewrittenResult) <- rewriteHostFixture
    (stdRangePreamble <>
      [ "dir := $up"
      , "rule f_bounded := from 2 to 5"
      , "rule f_up := from 0 up"
      , "rule f_to_inf := from 0 to Infinity"
      , "rule f_down := from 0 down"
      , "rule f_to_neginf := from 0 to (-Infinity)"
      , "rule f_named := from_fn {origin := 2; target := 5}"
      , "rule f_dir_var := from 0 dir"
      , "rule r_bounded := range 2 to 5"
      , "rule r_up := range 0 up"
      , "rule r_to_inf := range 0 to Infinity"
      , "rule r_down := range 0 down"
      , "rule r_to_neginf := range 0 to (-Infinity)"
      , "rule r_named := range_fn {origin := 2; direction := $up}"
      ])
    "this"
  rewritten <- either (fail . show) pure rewrittenResult
  executed <- either (fail . show) pure (executeExpressionInScope scope rewritten)
  let field name = either (\e -> fail (name <> ": " <> show e)) pure (namedAccessValue executed name)
      posInf = makeIntegerLimit positiveInfinityLimit
      negInf = makeIntegerLimit negativeInfinityLimit
  natVal <- field "Nat"
  natLimitVal <- field "NatLimit"
  intVal <- field "Int"
  intLimitVal <- field "IntLimit"
  fBounded <- field "f_bounded"
  fUp <- field "f_up"
  fToInf <- field "f_to_inf"
  fDown <- field "f_down"
  fToNegInf <- field "f_to_neginf"
  fNamed <- field "f_named"
  fDirVar <- field "f_dir_var"
  rBounded <- field "r_bounded"
  rUp <- field "r_up"
  rToInf <- field "r_to_inf"
  rDown <- field "r_down"
  rToNegInf <- field "r_to_neginf"
  rNamed <- field "r_named"

  assertEqual "Nat keeps canonical name" (Right "Nat") (canonicalValueText natVal)
  assertEqual "NatLimit keeps canonical name" (Right "NatLimit") (canonicalValueText natLimitVal)
  assertEqual "Int keeps canonical name" (Right "Int") (canonicalValueText intVal)
  assertEqual "IntLimit keeps canonical name" (Right "IntLimit") (canonicalValueText intLimitVal)
  assertEqual "from 2 to 5 canonical presentation" (Right "from 2 to 5") (canonicalValueText fBounded)
  assertEqual "from 0 dir resolves variable direction" (Right "from 0 up") (canonicalValueText fDirVar)
  assertEqual "named optional arguments construct bounded from range" (DecisionProved ()) (decideValueSubfederation fNamed fBounded)
  assertEqual "bounded from range equals named optional construction" (DecisionProved ()) (decideValueSubfederation fBounded fNamed)
  assertEqual "range 2 to 5 canonical presentation" (Right "range 2 to 5") (canonicalValueText rBounded)
  assertEqual "named optional arguments construct upward range of Range" (DecisionProved ()) (decideValueSubfederation rNamed rangeTypeValue)
  assertEqual "named optional upward range excludes +Infinity" DecisionRefuted (decideValueSubfederation posInf rNamed)

  -- up/down exclude +/-Infinity; to +/-Infinity include them
  assertEqual "from 0 up excludes +Infinity" DecisionRefuted (decideValueSubfederation posInf fUp)
  assertEqual "from 0 to Infinity includes +Infinity" (DecisionProved ()) (decideValueSubfederation posInf fToInf)
  assertEqual "from 0 down excludes -Infinity" DecisionRefuted (decideValueSubfederation negInf fDown)
  assertEqual "from 0 to -Infinity includes -Infinity" (DecisionProved ()) (decideValueSubfederation negInf fToNegInf)
  assertEqual "range 0 up excludes +Infinity" DecisionRefuted (decideValueSubfederation posInf rUp)
  assertEqual "range 0 to Infinity includes +Infinity" (DecisionProved ()) (decideValueSubfederation posInf rToInf)
  assertEqual "range 0 down excludes -Infinity" DecisionRefuted (decideValueSubfederation negInf rDown)
  assertEqual "range 0 to -Infinity includes -Infinity" (DecisionProved ()) (decideValueSubfederation negInf rToNegInf)
  assertEqual "Nat excludes +Infinity" DecisionRefuted (decideValueSubfederation posInf natVal)
  assertEqual "NatLimit includes +Infinity" (DecisionProved ()) (decideValueSubfederation posInf natLimitVal)
  assertEqual "Int excludes +Infinity" DecisionRefuted (decideValueSubfederation posInf intVal)
  assertEqual "Int excludes -Infinity" DecisionRefuted (decideValueSubfederation negInf intVal)
  assertEqual "IntLimit includes +Infinity" (DecisionProved ()) (decideValueSubfederation posInf intLimitVal)
  assertEqual "IntLimit includes -Infinity" (DecisionProved ()) (decideValueSubfederation negInf intLimitVal)

  -- Range vs ValuedRange membership and Infinity refutation
  assertEqual "from 2 to 5 of ValuedRange" (DecisionProved ()) (decideValueSubfederation fBounded valuedRangeTypeValue)
  assertEqual "from 2 to 5 not of Range" DecisionRefuted (decideValueSubfederation fBounded rangeTypeValue)
  assertEqual "range 2 to 5 of Range" (DecisionProved ()) (decideValueSubfederation rBounded rangeTypeValue)
  assertEqual "range 2 to 5 not of ValuedRange" DecisionRefuted (decideValueSubfederation rBounded valuedRangeTypeValue)
  assertEqual "Infinity not of Range" DecisionRefuted (decideValueSubfederation posInf rangeTypeValue)
  assertEqual "Infinity not of ValuedRange" DecisionRefuted (decideValueSubfederation posInf valuedRangeTypeValue)

  -- Infinite origins rejected for both from and range
  let assertInfiniteOriginRejected label callExpr = do
        (sc, rwRes) <- rewriteHostFixture stdRangePreamble callExpr
        rw <- either (fail . show) pure rwRes
        assertEqual label
          (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          (executeExpressionInScope sc rw >>= canonicalValueText)
  assertInfiniteOriginRejected "from rejects +Infinity origin" "from_fn (Infinity; $down)"
  assertInfiniteOriginRejected "from rejects -Infinity origin" "from_fn (-Infinity; $up)"
  assertInfiniteOriginRejected "range rejects +Infinity origin" "range_fn (Infinity; $down)"
  assertInfiniteOriginRejected "range rejects -Infinity origin" "range_fn (-Infinity; $up)"

  -- Bare-identifier direction capture rejects literal $up in template syntax
  (scDollar, rwDollarRes) <- rewriteHostFixture stdRangePreamble "from 0 $up"
  case rwDollarRes of
    Left _ -> pure ()
    Right rwDollar -> case executeExpressionInScope scDollar rwDollar of
      Left _ -> pure ()
      Right v -> assertFailure
        ("expected `from 0 $up` to be rejected by bare-identifier capture, got: "
          <> show (canonicalValueText v))

testSpeculationPropagatesWholeFrameAdmissionError :: IO ()
testSpeculationPropagatesWholeFrameAdmissionError = do
  (_, res) <- rewriteHostFixture
    [ "let rule `tag %B` := \"tagged\""
    , "let A := tag \"seed\""
    , "let B := A | \"seed\""
    , "dup := 1"
    , "dup := 2"
    ]
    "A"
  case res of
    Left (DeclarationAdmissionFailure (OverlappingNames _)) -> pure ()
    other -> assertFailure
      ("expected whole-frame DeclarationAdmissionFailure (OverlappingNames) instead of rollback, got: "
        <> show other)

testSpeculationPropagatesBlockCaptureAdmissionError :: IO ()
testSpeculationPropagatesBlockCaptureAdmissionError = do
  -- 1. Deferred speculative candidate with an invalid block capture propagates admission error directly.
  (_, deferredBlockErr) <- rewriteHostFixture
    [ "let rule `wrap %(_b : Block) with %B` := \"wrapped\""
    , "let A := wrap (x := 1; x := 2) with \"seed\""
    , "let B := A | \"seed\""
    ]
    "A"
  case deferredBlockErr of
    Left (DeclarationAdmissionFailure (OverlappingNames _)) -> pure ()
    other -> assertFailure
      ("expected verified block-capture DeclarationAdmissionFailure (OverlappingNames), got: "
        <> show other)

  -- 2. Non-deferred sibling `do` candidate accepted inside SpeculateContainerMode with duplicate
  --    declarations inside a PlainContainer (DeclarationExpression) propagates admission error.
  (_, siblingBlockErr) <- rewriteHostFixture
    [ "let rule `tag %B` := \"tagged\""
    , "let A := tag \"seed\""
    , "let B := (do"
    , "    dup := 1"
    , "    dup := 2"
    , "yield A) | \"seed\""
    ]
    "A"
  case siblingBlockErr of
    Left (DeclarationAdmissionFailure (OverlappingNames _)) -> pure ()
    other -> assertFailure
      ("expected sibling SpeculateContainerMode block-capture DeclarationAdmissionFailure, got: "
        <> show other)

  -- 3. Valid non-deferred sibling `do` candidate inside SpeculateContainerMode referencing cyclic sibling A
  --    admits cleanly after settlement and executes.
  (scopeOk, siblingBlockOk) <- rewriteHostFixture
    [ "let rule `tag %B` := \"tagged\""
    , "let rule A := tag \"seed\""
    , "let B := A | \"seed\""
    , "let C := (do"
    , "    rule local_a := A"
    , "yield local_a)"
    ]
    "C"
  rewrittenOk <- either (fail . show) pure siblingBlockOk
  blockVal <- either (fail . show) pure (executeExpressionInScope scopeOk rewrittenOk)
  block <- maybe (fail "expected expression block from C") pure (interpretedExpressionBlock blockVal)
  resVal <- either (fail . show) pure (executeExpressionBlock scopeOk block)
  assertEqual "valid sibling block capture in cyclic container executes cleanly"
    (Right "\"tagged\"") (canonicalValueText resVal)

testLineSplitAndUngroupedSplicePreserveRejections :: IO ()
testLineSplitAndUngroupedSplicePreserveRejections = do
  let crossLineRule = captureContinuationRule "need" "StrictTarget"
      strictEvaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == natural 99
            then Right (naturalValue 99)
            else stackTestType scope expr)
        (\_ _ target ->
          if target == ref "StrictTarget"
            then Right (naturalValue 1)
            else Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
      -- Non-splice open sequence: cross-line candidate matches across LineSeparator,
      -- rejects on capture `natural 99`, and falls back to SpliceableContainer.
      lineSplitNonSplice = unresolvedSequence
        (UnresolvedApplication [ref "need", natural 99])
        ((LineSeparator, UnresolvedApplication [ref "yield", natural 2]) :| [])
      -- Splice open sequence: already inside an outer AtlasMap.
      lineSplitSplice = AtlasMap
        [ lineSplitNonSplice
        , natural 3
        ]
      -- Splice ungrouped sequence: inner 2-element AtlasMap matches `( %StrictTarget ; %StrictTarget )`,
      -- rejects on `natural 99`, and splices into the outer AtlasMap.
      badSeqRule = declareValue
        (IdentifierExpression
          (testStringTemplate
            [ templateLiteral "("
            , TemplateInterpolation (ref "StrictTarget")
            , templateLiteral " ; "
            , TemplateInterpolation (ref "StrictTarget")
            , templateLiteral ")"
            ]))
        (natural 0)
      ungroupedSplice = AtlasMap
        [ DeclarationExpression badSeqRule
        , AtlasMap [natural 99, natural 2]
        , natural 3
        ]
  baseScope <- maybe (fail "failed to publish cross-line rule") pure
    (publishDependentDeclaration (DeclarationExpression crossLineRule) hostScope)
  case rewriteStandaloneSyntax strictEvaluator baseScope lineSplitNonSplice of
    Left (RejectedSyntaxCandidates _) -> pure ()
    other -> assertFailure
      ("expected non-splice enterLineSplit to preserve rejection, got: " <> show other)
  case rewriteStandaloneSyntax strictEvaluator baseScope lineSplitSplice of
    Left (RejectedSyntaxCandidates _) -> pure ()
    other -> assertFailure
      ("expected spliced enterLineSplit to preserve rejection, got: " <> show other)
  case rewriteStandaloneSyntax strictEvaluator hostScope ungroupedSplice of
    Left (RejectedSyntaxCandidates _) -> pure ()
    other -> assertFailure
      ("expected spliced enterUngroupedSequence to preserve rejection, got: " <> show other)

testVerifyDeferredSlotsRefreshesSelectionAndPartialProgress :: IO ()
testVerifyDeferredSlotsRefreshesSelectionAndPartialProgress = do
  -- 1. Inside a speculative cycle, deferred ExactSelection `make_bind 0` produces named binding
  --    `bound_v` only once `B` publishes; during verifyDeferredSlots its refreshed `slotBindings`
  --    must be threaded left-to-right to subsequent deferred slot `use_bind bound_v`.
  let bindRule = deferredCaptureRule "make_bind" ["NeedB"]
      useRule = deferredCaptureRule "use_bind" ["StrictTarget"]
      needARule = deferredCaptureRule "need_a" ["NeedA"]
      needBRule = deferredCaptureRule "need_b" ["NeedB"]
      declA = letValueRuleWith "A" (deferredCaptureCall "need_b" [natural 0])
      declB = letValueRuleWith "B" (deferredCaptureCall "need_a" [natural 0])
      sourceBindings = AtlasMap
        [ DeclarationExpression bindRule
        , DeclarationExpression useRule
        , DeclarationExpression needARule
        , DeclarationExpression needBRule
        , DeclarationExpression declA
        , deferredCaptureCall "make_bind" [natural 0]
        , deferredCaptureCall "use_bind" [ref "bound_v"]
        , DeclarationExpression declB
        ]
      bindingEvaluator = makeSyntaxEvaluator
        (\scope expr ->
          if expr == ref "bound_v"
            then case publishedLiteralDeclaration "bound_v" scope of
              Just _ -> Right (naturalValue 1)
              Nothing -> Left (UnknownIdentifier "bound_v")
            else Right anyTypeValue)
        (\declaration _ target ->
          let scope = scopedDependentDeclarationFamilyScope declaration
          in case () of
            _ | target == ref "NeedA" ->
                  case publishedLiteralDeclaration "A" scope of
                    Just _ -> Right anyTypeValue
                    Nothing -> Left (UnknownIdentifier "A")
              | target == ref "NeedB" ->
                  case publishedLiteralDeclaration "B" scope of
                    Just _ -> Right anyTypeValue
                    Nothing -> Left (UnknownIdentifier "B")
              | target == ref "StrictTarget" ->
                  Right (naturalValue 1)
              | otherwise -> Right anyTypeValue)
        (\_ scope _ _ _ ->
          case publishedLiteralDeclaration "B" scope of
            Just _ -> Right (simpleIdentifierTypeValue "bound_v" (naturalValue 1))
            Nothing -> Left (UnknownIdentifier "B"))
  rewrittenBindings <- either (fail . show) pure
    (rewriteStandaloneSyntax bindingEvaluator hostScope sourceBindings)
  assertEqual "refreshed slotBindings from verified deferred ExactSelection reach later slot"
    (AtlasMap
      [ DeclarationExpression bindRule
      , DeclarationExpression useRule
      , DeclarationExpression needARule
      , DeclarationExpression needBRule
      , DeclarationExpression (letValueRuleWith "A"
          (declaredSyntaxCallWithCaptures needBRule [natural 0]))
      , declaredSyntaxCallWithCaptures bindRule [natural 0]
      , declaredSyntaxCallWithCaptures useRule [ref "bound_v"]
      , DeclarationExpression (letValueRuleWith "B"
          (declaredSyntaxCallWithCaptures needARule [natural 0]))
      ])
    rewrittenBindings

  -- 2. Partial progress: valid mutual cycle with an invalid block capture alongside an unrelated
  --    suspended slot must verify and propagate the real admission error before partial return.
  (_, partialErr) <- rewriteHostFixture
    [ "let rule `wrap %(_b : Block) with %B` := \"wrapped\""
    , "let A := wrap (x := 1; x := 2) with \"seed\""
    , "let B := A | \"seed\""
    , "let C := missing_decl"
    ]
    "A"
  case partialErr of
    Left (DeclarationAdmissionFailure (OverlappingNames _)) -> pure ()
    other -> assertFailure
      ("expected partial-progress verification to admit and propagate OverlappingNames, got: "
        <> show other)

testCandidateBlockCaptureAdmissionDefersToAcceptAndEnforcesOnWake :: IO ()
testCandidateBlockCaptureAdmissionDefersToAcceptAndEnforcesOnWake = do
  -- 1. Refuted candidate with an unadmitted invalid block capture (single declaration leaf
  --    with invalid modifier order) must NOT fatally abort; competing outer candidate wins.
  (scopeRefuted, refutedRes) <- rewriteHostFixture
    [ "let OkTag := \"ok\""
    , "let FallbackTag := \"fallback\""
    , "rule `choose %(_e : Expr) tag %FallbackTag` := \"second\""
    , "rule inner := (do"
    , "    rule `choose %(_b : Block) tag %OkTag` := \"first\""
    , "yield (choose"
    , "    rule let x := 1"
    , "tag \"fallback\"))"
    ]
    "inner"
  rewrittenRefuted <- either (fail . show) pure refutedRes
  blockValRefuted <- either (fail . show) pure (executeExpressionInScope scopeRefuted rewrittenRefuted)
  blockRefuted <- maybe (fail "expected inner expression block") pure (interpretedExpressionBlock blockValRefuted)
  valRefuted <- either (fail . show) pure (executeExpressionBlock scopeRefuted blockRefuted)
  assertEqual "refuted candidate with invalid block capture yields to valid competing candidate"
    (Right "\"second\"") (canonicalValueText valRefuted)

  -- 2. Held candidate with an unadmitted invalid block capture wakes when forward let publishes
  --    and enforces block-capture admission on accept.
  (_, wakeErr) <- rewriteHostFixture
    [ "rule `held_blk %(_b : Block) wait %Later` := \"done\""
    , "res := (held_blk"
    , "    rule let x := 1"
    , "wait \"go\")"
    , "let Later := \"go\""
    ]
    "res"
  case wakeErr of
    Left (InvalidDependentDeclarationModifiers _ _) -> pure ()
    other -> assertFailure
      ("expected woken candidate to enforce block-capture admission, got: " <> show other)

testExactTrailingCaptureBoundaryAndShortCircuit :: IO ()
testExactTrailingCaptureBoundaryAndShortCircuit = do
  -- 1. Trailing capture only decodes the full remaining suffix ("abc"), never prefixes.
  trailingCalls <- newIORef ([] :: [String])
  trailingMatches <- matchExactSegments
    id
    (\() chunk -> do
      atomicModifyIORef' trailingCalls (\xs -> (xs <> [chunk], ()))
      pure [chunk])
    [Right "pre ", Left ()]
    "pre abc"
  assertEqual "trailing capture matches full suffix" [["abc"]] trailingMatches
  seenTrailing <- readIORef trailingCalls
  assertEqual "trailing capture decodes only the full-length boundary" ["abc"] seenTrailing

  -- 2. Empty capture match short-circuits without evaluating subsequent captures.
  secondCalls <- newIORef (0 :: Int)
  shortMatches <- matchExactSegments
    id
    (\slot _ -> case slot of
      (0 :: Int) -> pure ([] :: [String])
      _ -> do
        atomicModifyIORef' secondCalls (\n -> (n + 1, ()))
        pure ["unexpected"])
    [Left (0 :: Int), Left (1 :: Int)]
    "ab"
  assertEqual "empty first capture yields no matches" [] shortMatches
  seenSecond <- readIORef secondCalls
  assertEqual "second capture is never evaluated when first capture returns []" 0 seenSecond

testInstallBlockPublicationsPreservesAdmittedLayers :: IO ()
testInstallBlockPublicationsPreservesAdmittedLayers = do
  let declA = valueRule "alpha"
      declB = valueRule "beta"
      declC = valueRule "gamma"
      (_, admittedScope) = either (error . show) id $
        admitDeclarationFrame
          (\_ s -> s)
          (const (Right ()))
          (declarationNameEvidenceFor (\_ _ _ -> Right anyTypeValue))
          hostScope
          [(False, sourceDeclarationBinding declA), (False, sourceDeclarationBinding declB)]
      (allocated, reserved) = reserveDeclarationOccurrences [declC] admittedScope
      pubC = case reserved of
        (occ, d) : _ -> DeclarationPublication occ (testBlockEntry d)
        [] -> error "expected reserved occurrence"
      lookupOcc name scope =
        case [ scopedDeclarationOccurrence decl
             | b <- scopeDependentDeclarationBranches scope
             , let decl = scopedDependentDeclarationBranchDeclaration b
             , (scopedDependentDeclarationHead decl >>= testStaticHeadName)
                 == Just (ident name)
             ] of
          occ : _ -> Just occ
          [] -> Nothing
      hasEvidenceFor occ scope =
        any (\b -> let decl = scopedDependentDeclarationBranchDeclaration b
                   in scopedDeclarationOccurrence decl == occ
                      && isJust (scopedDeclarationEvidence decl))
          (scopeDependentDeclarationBranches scope)

  occA <- maybe (assertFailure "expected admitted alpha" >> fail "unreachable") pure (lookupOcc "alpha" admittedScope)
  occB <- maybe (assertFailure "expected admitted beta" >> fail "unreachable") pure (lookupOcc "beta" admittedScope)

  -- 1. Disjoint publication leaves outer AdmittedDeclarations layer intact.
  let withC = installBlockPublications [pubC] allocated
  assertBool "unaffected outer admitted layer preserves both entries with evidence"
    (hasEvidenceFor occA withC && hasEvidenceFor occB withC)

  -- 2. Replacing one occurrence inside an AdmittedDeclarations layer preserves AdmittedDeclarations for kept entries.
  let replacingA = installBlockPublications [DeclarationPublication occA (testBlockEntry declA)] allocated
  assertBool "partially stripped admitted layer preserves remaining admitted entry with evidence"
    (hasEvidenceFor occB replacingA)

testUnifiedRightSlotSplicingPreservesOrder :: IO ()
testUnifiedRightSlotSplicingPreservesOrder = do
  -- Slot 0 is an unresolved two-line phrase where line 0 is a forward template
  -- call ("emit 1") and line 1 is a plain value ("2"). Slot 1 is a forward let
  -- template ("let `emit %1` := 0"). When slot 1 wakes slot 0, slot 0 commits
  -- MatchSequence and splices line 1 right before visited slot 1.
  let emitDecl = syntaxRule [DeclarationLet] "emit"
      source = AtlasMap
        [ unresolvedSequence (UnresolvedApplication [ref "emit", natural 1]) ((LineSeparator, natural 2) :| [])
        , DeclarationExpression emitDecl
        ]
      expected = AtlasMap
        [ declaredSyntaxCall emitDecl (natural 1)
        , natural 2
        , DeclarationExpression emitDecl
        ]
  assertRewritten
    "spliced trailing line stays between woke slot and visited right slot"
    source
    expected

testCommitMatchSequenceRejectionsIsolated :: IO ()
testCommitMatchSequenceRejectionsIsolated = do
  -- Two rules match "pick %T" followed by LineBreak + trailing line:
  -- an inner shadowing rule refutes (expects "fail_only"), and an outer rule
  -- accepts (expects Any) with MatchSequence. The losing rejection must stay
  -- on the accepted slot rather than failing the enclosing NoSelection AtlasMap.
  let badRule = deferredCaptureRule "pick" ["StrictFail"]
      goodRule = syntaxRule [] "pick"
      outerScope = maybe (error "failed to publish outer goodRule") id
        (publishDependentDeclaration (DeclarationExpression goodRule) hostScope)
      source = AtlasMap
        [ DeclarationExpression badRule
        , unresolvedSequence (UnresolvedApplication [ref "pick", natural 1]) ((LineSeparator, natural 2) :| [])
        ]
      evaluator = makeSyntaxEvaluator
        (\_ expr ->
          if expr == ref "StrictFail"
            then Right (either (error . show) id (asciiStringValue "fail_only"))
            else Right anyTypeValue)
        (\_ _ expr ->
          if expr == ref "StrictFail"
            then Right (either (error . show) id (asciiStringValue "fail_only"))
            else Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  case rewriteStandaloneSyntax evaluator outerScope source of
    Right actual -> assertEqual
      "MatchSequence losing rejection does not fail enclosing AtlasMap"
      (AtlasMap
        [ DeclarationExpression badRule
        , declaredSyntaxCall goodRule (natural 1)
        , natural 2
        ])
      actual
    Left failure -> assertFailure
      ("expected enclosing NoSelection AtlasMap to succeed despite losing MatchSequence candidate, got: " <> show failure)

testDemandPhraseSyntaxGatedByPurpose :: IO ()
testDemandPhraseSyntaxGatedByPurpose = do
  -- 1. RewriteQualifiedPhrase: provider qualification is preserved when a later
  --    local let publishes a same-head template.
  let provRule = deferredCaptureRule "qcall" ["StrictTarget"]
      localQcallLet = syntaxRule [DeclarationLet] "qcall"
      laterLet = letValueRule "Later"
      goVal = either (error . show) id (asciiStringValue "go")
  provVal <- either (fail . show) pure (dependentDeclarationFamilyValueForBindings
    (moduleEvaluationIdentity "prov-qualified-phrase")
    [sourceDeclarationBinding provRule])
  let qualScope = extendDependentDeclarations
        [evaluatedDependentDeclaration "Prov" provVal] hostScope
      sourceQual = AtlasMap
        [ AccessExpression (ref "Prov") (UnresolvedApplication [ref "qcall", ref "Later"])
        , DeclarationExpression localQcallLet
        , DeclarationExpression laterLet
        ]
      evaluatorQual = makeSyntaxEvaluator
        (\scope expr ->
          if expr == ref "Prov"
            then Right provVal
            else if expr == ref "Later"
              then case publishedLiteralDeclaration "Later" scope of
                Just _ -> Right goVal
                Nothing -> Left (UnknownIdentifier "Later")
              else Right anyTypeValue)
        (\_ _ expr ->
          if expr == ref "StrictTarget"
            then Right goVal
            else Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  case rewriteStandaloneSyntax evaluatorQual qualScope sourceQual of
    Right (AtlasMap [actualCall, _, _]) ->
      assertEqual "qualified phrase stays bound to explicit provider branch instead of local let"
        (openedSyntaxCall (CallerProvider (ref "Prov")) provRule (ref "Later"))
        actualCall
    other -> assertFailure
      ("expected qualified phrase to stay bound to Prov across local let publication, got: " <> show other)

  -- 2. SelectOperand: a held operand candidate does not crash with RewriteStackExhausted
  --    when a later let publishes a same-head phrase template.
  let opRule = deferredCaptureRule "op_arg" ["NeedOp"]
      laterPhraseLet = syntaxRule [DeclarationLet] "op_arg"
      needLet = letValueRule "NeedOp"
      outerOpScope = maybe (error "failed to publish outer opRule") id
        (publishDependentDeclaration (DeclarationExpression opRule) hostScope)
      sourceOp = AtlasMap
        [ UnresolvedApplication [ref "fn", ref "op_arg", natural 1]
        , DeclarationExpression laterPhraseLet
        , DeclarationExpression needLet
        ]
      evaluatorOp = makeSyntaxEvaluator
        (\scope expr ->
          if expr == ref "NeedOp"
            then case publishedLiteralDeclaration "NeedOp" scope of
              Just _ -> Right anyTypeValue
              Nothing -> Left (UnknownIdentifier "NeedOp")
            else Right anyTypeValue)
        (\declaration _ expr ->
          if expr == ref "NeedOp"
            then case publishedLiteralDeclaration "NeedOp" (scopedDependentDeclarationFamilyScope declaration) of
              Just _ -> Right anyTypeValue
              Nothing -> Left (UnknownIdentifier "NeedOp")
            else Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  case rewriteStandaloneSyntax evaluatorOp outerOpScope sourceOp of
    Right (AtlasMap [FunctionApplication fnRef (DeclarationBranchApplication _ [ExpressionBranchCapture n]), _, _])
      | fnRef == ref "fn" ->
      assertEqual "operand candidate wakes via its own blocker without crashing SelectOperand" (natural 1) n
    other -> assertFailure
      ("expected SelectOperand wake to succeed cleanly, got: " <> show other)

testPlainContainerIsolationAndSpeculatedSequenceAdmission :: IO ()
testPlainContainerIsolationAndSpeculatedSequenceAdmission = do
  -- 1. PlainContainer (EitherType) neither forces branch observation for named bindings
  --    nor leaks sibling bindings between branches.
  let plainExpr = EitherType (ref "leftBranch") (ref "rightBranch")
  case rewriteStandaloneSyntax
      (makeSyntaxEvaluator
        (\_ expr ->
          error ("PlainContainer should not observe child for named bindings: " <> show expr))
        (\_ _ _ -> Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue))
      hostScope
      plainExpr of
    Right actual -> assertEqual "PlainContainer rewrites without observing branch for named bindings" plainExpr actual
    Left failure -> assertFailure ("PlainContainer unexpectedly observed child for named bindings: " <> show failure)

  -- 2. Non-capture nested multi-declaration sequence inside a speculated cyclic slot
  --    defers admission via DeferredSequenceAdmission and enforces admitBlockEffects
  --    outside tryTransaction.
  (_, nestedSpecErr) <- rewriteHostFixture
    [ "let rule `cyc_tag %CycB` := \"ok\""
    , "let CycA := cyc_tag \"seed\""
    , "let CycB := CycA | \"seed\""
    , "let Nested := (dup := 1; dup := 2)"
    ]
    "CycA"
  case nestedSpecErr of
    Left (DeclarationAdmissionFailure (OverlappingNames _)) -> pure ()
    other -> assertFailure
      ("expected nested speculated sequence admission to reject conflicting declarations with OverlappingNames, got: " <> show other)

  -- 3. Non-block capture (Datra.Expr) directly wrapping a declaration-bearing
  --    sequence inside a speculated container tags UnadmittedSequenceDeclarations
  --    so admission runs outside tryTransaction regardless of isBlockCaptureTarget.
  (_, nonBlockCaptureSpecErr) <- rewriteHostFixture
    [ "let rule `cyc_tag %CycB` := \"ok\""
    , "let rule `wrap_expr %(Expr)` := 0"
    , "let CycA := cyc_tag \"seed\""
    , "let CycB := CycA | \"seed\""
    , "let Wrapped := wrap_expr (dup := 1; dup := 2)"
    ]
    "CycA"
  case nonBlockCaptureSpecErr of
    Left (DeclarationAdmissionFailure (OverlappingNames _)) -> pure ()
    other -> assertFailure
      ("expected non-block capture speculated sequence admission to reject conflicting declarations with OverlappingNames, got: " <> show other)

testWholeCaptureExtentNonMatchAndPositiveControl :: IO ()
testWholeCaptureExtentNonMatchAndPositiveControl = do
  natType <- either (fail . show) pure naturalTypeValue
  let natLitHead = IdentifierExpression
        (testStringTemplate [TemplateInterpolation (ScopedExpression (ref "Datra") (ref "NaturalLiteral"))])
      natLitRule = addDeclarationModifier DeclarationDef $ declareValue
        natLitHead
        (FunctionApplication
          (FunctionTypeExpression (ScopedExpression (ref "Datra") (ref "NaturalLiteral")) (ref "Nat"))
          (ScopedExpression (ref "Datra") (ref "parse_natural_body")))
      scopeWithNatLit = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Nat" natType
        , sourceDeclarationBinding natLitRule
        ]
        hostScope

  -- 1. Positive control: bare numeral identifier matches WholeCaptureExtent NaturalLiteral
  --    and evaluates to 42.
  rewrittenNum <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator scopeWithNatLit (ref "42"))
  case rewrittenNum of
    DeclarationBranchApplication _ [ExpressionBranchCapture captured] -> do
      assertEqual "NaturalLiteral capture normalizes numeral to string literal"
        (asciiString "42") captured
      evaluated <- either (fail . show) pure (evaluateExpressionInScope scopeWithNatLit rewrittenNum)
      assertEqual "rewritten numeral evaluates to 42" (Just 42) (interpretedInteger evaluated)
    other -> assertFailure ("expected NaturalLiteral match on 42, got: " <> show other)

  -- 2. Non-matching string literal and bare identifier skip without rejection
  --    and do not force observeSyntaxExpression on non-numerals.
  let guardNoObserve = makeSyntaxEvaluator
        (\_ expr ->
          error ("unexpected observeSyntaxExpression on non-matching whole capture: " <> show expr))
        (observeSyntaxTarget syntaxEvaluator)
        (invokeSyntaxBranch syntaxEvaluator)
  rewrittenStr <- either (fail . show) pure
    (rewriteStandaloneSyntax guardNoObserve scopeWithNatLit (asciiString "hello"))
  assertEqual "plain string skips NaturalLiteral without observing or rejecting"
    (asciiString "hello") rewrittenStr
  rewrittenIdent <- either (fail . show) pure
    (rewriteStandaloneSyntax guardNoObserve scopeWithNatLit (ref "plain_var"))
  assertEqual "plain identifier skips NaturalLiteral without observing or rejecting"
    (ref "plain_var") rewrittenIdent

  -- 3. Optional names, optional values, specification, and subfederation coexist
  --    cleanly with WholeCaptureExtent NaturalLiteral in scope.
  let optNameExpr = optionalDependentType "a" (ref "Nat")
      optValExpr = OptionalType (ref "Nat")
      specExpr = MapSpecification (ref "42") (ref "Nat")
      revSpecExpr = ReverseMapSpecification (ref "Nat") (ref "42")
  mapM_ (\expr ->
    case rewriteStandaloneSyntax syntaxEvaluator scopeWithNatLit expr of
      Right _ -> pure ()
      Left failure -> assertFailure ("unexpected NaturalLiteral rejection on " <> show expr <> ": " <> show failure))
    [optNameExpr, optValExpr, specExpr, revSpecExpr]

  -- 4. Non-string WholeCaptureExtent rule (`%(Nat)`): matches positive `7` and
  --    skips non-matching `"not_a_nat"` without recording a CandidateRejection.
  let natWholeRule = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression (testStringTemplate [TemplateInterpolation (ref "Nat")]))
        (natural 99)
      scopeWithNatWhole = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Nat" natType
        , sourceDeclarationBinding natWholeRule
        ]
        hostScope
  matchedNat <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator scopeWithNatWhole (natural 7))
  case matchedNat of
    DeclarationBranchApplication _ [ExpressionBranchCapture arg] ->
      assertEqual "non-string whole-capture rule matches positive Nat" (natural 7) arg
    other -> assertFailure ("expected non-string whole-capture match on 7, got: " <> show other)
  skippedStr <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator scopeWithNatWhole (asciiString "not_a_nat"))
  assertEqual "non-string whole-capture rule skips non-matching string without rejection"
    (asciiString "not_a_nat") skippedStr

testComparisonOperandsEvaluatedAndWoken :: IO ()
testComparisonOperandsEvaluatedAndWoken = do
  boolType <- either (fail . show) pure booleanTypeValue
  let trueVal = booleanValue True
      checkRule = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression
          (testStringTemplate [templateLiteral "expect_true ", TemplateInterpolation (ref "TrueOnly")]))
        (natural 1)
      baseScope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Bool" boolType
        , evaluatedDependentDeclaration "TrueOnly" trueVal
        , sourceDeclarationBinding checkRule
        ]
        hostScope

  -- 1. Concrete comparison `0 == 0` evaluates directly to concrete `true`
  --    (matching `TrueOnly`, not merely `Bool`), while `0 == 1` evaluates to
  --    `false` (refuting `TrueOnly` and falling back to ordinary application).
  matched <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator baseScope
      (UnresolvedApplication [ref "expect_true", groupSyntax (Equality (natural 0) (natural 0))]))
  case matched of
    DeclarationBranchApplication _ [ExpressionBranchCapture (Equality lhs rhs)]
      | staticNaturalLiteral lhs == Just 0 && staticNaturalLiteral rhs == Just 0 -> pure ()
    other -> assertFailure ("expected concrete 0 == 0 to satisfy TrueOnly, got: " <> show other)
  refuted <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator baseScope
      (UnresolvedApplication [ref "expect_true", groupSyntax (Equality (natural 0) (natural 1))]))
  case refuted of
    FunctionApplication fnRef (Equality lhs rhs)
      | fnRef == ref "expect_true" && staticNaturalLiteral lhs == Just 0 && staticNaturalLiteral rhs == Just 1 ->
          pure ()
    other -> assertFailure ("expected concrete 0 == 1 to be refuted by TrueOnly and fall back to FunctionApplication, got: " <> show other)

  -- 2. Ill-typed comparison operand (`0 < "nope"`) is no longer masked as `Bool`;
  --    even a `Bool`-accepting rule refutes it.
  let boolRule = addDeclarationModifier DeclarationRule $ declareValue
        (IdentifierExpression
          (testStringTemplate [templateLiteral "expect_bool ", TemplateInterpolation (ref "Bool")]))
        (natural 2)
      boolScope = extendDependentDeclarations [sourceDeclarationBinding boolRule] baseScope
  badCmp <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator boolScope
      (UnresolvedApplication [ref "expect_bool", groupSyntax (LessThan (natural 0) (asciiString "nope"))]))
  case badCmp of
    FunctionApplication fnRef (LessThan lhs _)
      | fnRef == ref "expect_bool" && staticNaturalLiteral lhs == Just 0 ->
          pure ()
    other -> assertFailure ("expected ill-typed 0 < \"nope\" not to match Bool rule, got: " <> show other)

  -- 3. Forward-blocked comparison `missing_let == 0` suspends on UnknownIdentifier
  --    and wakes when a later `let missing_let := 0` is published.
  let blockExpr = AtlasMap
        [ UnresolvedApplication [ref "expect_true", groupSyntax (Equality (ref "missing_let") (natural 0))]
        , DeclarationExpression (letValueRuleWith "missing_let" (natural 0))
        ]
  woken <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator baseScope blockExpr)
  case woken of
    AtlasMap [DeclarationBranchApplication _ [ExpressionBranchCapture (Equality lhs rhs)], _]
      | lhs == ref "missing_let" && staticNaturalLiteral rhs == Just 0 ->
          pure ()
    other -> assertFailure ("expected forward-blocked comparison to wake on later let, got: " <> show other)

testMutualLetWildcardHeadResolutionAndOverlap :: IO ()
testMutualLetWildcardHeadResolutionAndOverlap = do
  let numLitDecl = letValueRuleWith "NumLit" (ScopedExpression (ref "Datra") (ref "NaturalLiteral"))
      numLitWholeRule = addDeclarationModifiers [DeclarationRule, DeclarationLet] $ declareValue
        (IdentifierExpression (testStringTemplate [TemplateInterpolation (ref "NumLit")]))
        (natural 99)
      natDecl = letValueRuleWith "Nat" (EitherType (natural 7) (natural 8))
      natWholeRule = addDeclarationModifiers [DeclarationRule, DeclarationLet] $ declareValue
        (IdentifierExpression (testStringTemplate [TemplateInterpolation (ref "Nat")]))
        (natural 88)
      strAliasDecl = letValueRuleWith "StrAlias" (EitherType (asciiString "StrAlias") (asciiString "Other"))
      strWholeRule = addDeclarationModifiers [DeclarationRule, DeclarationLet] $ declareValue
        (IdentifierExpression (testStringTemplate [TemplateInterpolation (ref "StrAlias")]))
        (natural 77)
      missingRule = addDeclarationModifiers [DeclarationRule, DeclarationLet] $ declareValue
        (IdentifierExpression (testStringTemplate [TemplateInterpolation (ref "Missing")]))
        (natural 55)

  -- 1a. Same-layer mutual `let` with string-codec wildcard rule `rule $"%(NumLit)" := 99`:
  --     resolves `NumLit` without cycling and matches numerals in both unchecked
  --     and admitted frames.
  let uncheckedNumScope = extendDependentDeclarations
        [ sourceDeclarationBinding numLitDecl
        , sourceDeclarationBinding numLitWholeRule
        ]
        hostScope
  admittedNumScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity hostScope [numLitDecl, numLitWholeRule])
  mapM_ (\(label, sc) -> do
    _ <- either (fail . show) pure (evaluateExpressionInScope sc (ref "NumLit"))
    val42 <- either (fail . show) pure (evaluateExpressionInScope sc (ref "42"))
    assertEqual (label <> ": wildcard NumLit rule evaluates 42 to 99")
      (Just 99) (interpretedInteger val42))
    [("unchecked", uncheckedNumScope), ("admitted", admittedNumScope)]

  -- 1b. Same-layer mutual `let` with non-string wildcard rule `rule $"%(Nat)" := 88`:
  --     rewriting `natural 7` resolves `Nat` without self-probing cycle in both
  --     unchecked and admitted frames.
  let uncheckedNatScope = extendDependentDeclarations
        [ sourceDeclarationBinding natDecl
        , sourceDeclarationBinding natWholeRule
        ]
        hostScope
  admittedNatScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity hostScope [natDecl, natWholeRule])
  mapM_ (\(label, sc) -> do
    rewritten7 <- either (fail . show) pure
      (rewriteStandaloneSyntax syntaxEvaluator sc (natural 7))
    case rewritten7 of
      DeclarationBranchApplication _ [ExpressionBranchCapture arg]
        | staticNaturalLiteral arg == Just 7 -> pure ()
      other -> assertFailure (label <> ": expected wildcard Nat rule to match 7, got: " <> show other))
    [("unchecked", uncheckedNatScope), ("admitted", admittedNatScope)]

  -- 2. Positive overlap control: `let StrAlias := "StrAlias" | "Other"; let rule $"%(StrAlias)" := 77`
  --    reports OverlappingNames on `StrAlias` while resolving disjoint `"Other"` to 77
  --    in both unchecked and admitted frames.
  let uncheckedOverlapScope = extendDependentDeclarations
        [ sourceDeclarationBinding strAliasDecl
        , sourceDeclarationBinding strWholeRule
        ]
        hostScope
  admittedOverlapScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity hostScope [strAliasDecl, strWholeRule])
  mapM_ (\(label, sc) -> do
    case evaluateExpressionInScope sc (ref "StrAlias") of
      Left (OverlappingNames (NameOverlap (Just "StrAlias") _)) -> pure ()
      other -> assertFailure
        (label <> ": expected OverlappingNames for StrAlias, got: " <> either show (const "<value>") other)
    otherVal <- either (fail . show) pure (evaluateExpressionInScope sc (ref "Other"))
    assertEqual (label <> ": disjoint member Other resolves to 77")
      (Just 77) (interpretedInteger otherVal))
    [("unchecked", uncheckedOverlapScope), ("admitted", admittedOverlapScope)]

  -- 3. Ill-founded / missing head target terminates cleanly with UnknownIdentifier;
  --    and a forward-blocked rule wakes cleanly when its target `let` is published
  --    later in the same sequence.
  admittedMissingScope <- either (fail . show) pure
    (evaluateDeclarationScope rootEvaluationIdentity hostScope [missingRule])
  case evaluateExpressionInScope admittedMissingScope (ref "anything") of
    Left (UnknownIdentifier "Missing") -> pure ()
    other -> assertFailure
      ("expected UnknownIdentifier Missing on unresolved wildcard head, got: " <> either show (const "<value>") other)
  let taggedMissingRule = addDeclarationModifiers [DeclarationRule, DeclarationLet] $ declareValue
        (IdentifierExpression
          (testStringTemplate [templateLiteral "tag ", TemplateInterpolation (ref "Missing")]))
        (natural 55)
      wakeBlock = AtlasMap
        [ DeclarationExpression taggedMissingRule
        , UnresolvedApplication [ref "tag", natural 7]
        , DeclarationExpression (letValueRuleWith "Missing" (EitherType (natural 7) (natural 8)))
        ]
  woken <- either (fail . show) pure
    (rewriteStandaloneSyntax syntaxEvaluator hostScope wakeBlock)
  case woken of
    AtlasMap [_, DeclarationBranchApplication _ [ExpressionBranchCapture arg], _]
      | staticNaturalLiteral arg == Just 7 -> pure ()
    other -> assertFailure
      ("expected rule blocked on Missing to wake on later let Missing, got: " <> show other)

-- ---------------------------------------------------------------------------
-- Shared rewrite stack test fixtures
-- ---------------------------------------------------------------------------

assertRewritten :: String -> Expression -> Expression -> IO ()
assertRewritten description source expected =
  case rewriteWithLexicalObserver stackTestType hostScope source of
    Left failure -> assertFailure
      (description <> " failed: " <> show failure)
    Right actual -> assertEqual description expected actual

rewriteWithLexicalObserver
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteWithLexicalObserver evaluate = rewriteStandaloneSyntax $ makeSyntaxEvaluator
  evaluate
  (\declaration _ -> evaluate (scopedDependentDeclarationFamilyScope declaration))
  (\_ scope _ expressionValue _ -> evaluate scope expressionValue)

stackTestType
  :: Scope
  -> Expression
  -> Either InterpretingError InterpretedValue
stackTestType _ (StringTemplate body)
  | Just literal <- staticStringTemplate body = Right (Strings.maybeStringValue literal)
stackTestType scope (DeclarationExpression decl)
  | IdentifierExpression nameBody <- dependentDeclarationHead decl
  , DeclaredType target <- dependentDeclarationBody decl = do
      nameVal <- stackTestType scope nameBody
      targetVal <- stackTestType scope target
      case Strings.stringLanguageOf nameVal of
        Just lang -> Right (maybe targetVal (`identifierTypeValue` targetVal) (Strings.nonEmptyStringLang lang))
        Nothing -> Right targetVal
stackTestType _ _ = Right anyTypeValue

publishDependentDeclaration :: Expression -> Scope -> Maybe Scope
publishDependentDeclaration expressionValue scope = do
  declaration <- dependentDeclaration expressionValue
  let (allocated, reserved) = reserveDeclarationOccurrences [declaration] scope
  pure (installBlockPublications (map (\(occ, d) -> DeclarationPublication occ (testBlockEntry d)) reserved) allocated)

syntaxRule
  :: [DeclarationModifier]
  -> String
  -> DependentDeclaration Expression
syntaxRule modifiers name = addDeclarationModifiers modifiers $ declareValue
  (IdentifierExpression
    (testStringTemplate
      [ templateLiteral (name <> " ")
      , TemplateInterpolation (natural 1)
      ]))
  (natural 0)

captureContinuationRule
  :: String
  -> String
  -> DependentDeclaration Expression
captureContinuationRule name target =
  captureContinuationRuleWithYieldTarget name target "Expr"

captureContinuationRuleWithYieldTarget
  :: String
  -> String
  -> String
  -> DependentDeclaration Expression
captureContinuationRuleWithYieldTarget name target yieldTarget = declareValue
  (IdentifierExpression
    (testStringTemplate
      [ templateLiteral (name <> " ")
      , TemplateInterpolation (dependentArgumentType "_b" (ref target))
      , templateLiteral " yield "
      , TemplateInterpolation (ref yieldTarget)
      ]))
  (natural 0)

captureContinuationCall
  :: DependentDeclaration Expression
  -> Expression
  -> Expression
  -> Expression
captureContinuationCall declaration captured yielded =
  case dependentDeclarationBranches declaration of
    branch : _ ->
      let literalHead = case dependentDeclarationBranchTemplate branch of
            TemplateLiteral name :| _ -> Strings.nonEmptyStringToText name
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
  -> DependentDeclaration Expression
deferredCaptureRule name targets = declareValue
  (IdentifierExpression
    (testStringTemplate (templateLiteral (name <> " ") : slots targets)))
  (natural 0)
  where
    slots [] = []
    slots [target] = [TemplateInterpolation (ref target)]
    slots (target : remaining) =
      TemplateInterpolation (ref target)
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

valueRule :: String -> DependentDeclaration Expression
valueRule name = valueRuleWith name (natural 0)

valueRuleWith :: String -> Expression -> DependentDeclaration Expression
valueRuleWith name = declareValue (literalIdentifierExpression (ident name))

letValueRule :: String -> DependentDeclaration Expression
letValueRule name = letValueRuleWith name (natural 0)

letValueRuleWith :: String -> Expression -> DependentDeclaration Expression
letValueRuleWith name = addDeclarationModifier DeclarationLet . valueRuleWith name

evaluatedSyntaxRule
  :: DependentDeclaration Expression
  -> DependentDeclarationBinding
evaluatedSyntaxRule declaration =
  evaluatedDeclarationBinding (dependentDeclarationHead declaration) anyTypeValue

rawSyntaxCall :: String -> Expression -> Expression
rawSyntaxCall name argument = UnresolvedApplication [ref name, argument]

ordinaryCall :: String -> Expression -> Expression
ordinaryCall name argument = FunctionApplication (ref name) argument

declaredSyntaxCall
  :: DependentDeclaration Expression
  -> Expression
  -> Expression
declaredSyntaxCall declaration argument =
  declaredSyntaxCallWithCaptures declaration [argument]

openedSyntaxCall
  :: DeclarationBranchProvider Expression
  -> DependentDeclaration Expression
  -> Expression
  -> Expression
openedSyntaxCall provider declaration argument = DeclarationBranchApplication
  (DeclarationBranchReference (dependentDeclarationHead declaration) zeroSlot (Just provider))
  [ExpressionBranchCapture argument]

declaredSyntaxCallWithCaptures
  :: DependentDeclaration Expression
  -> [Expression]
  -> Expression
declaredSyntaxCallWithCaptures declaration =
  DeclarationBranchApplication
    (DeclarationBranchReference (dependentDeclarationHead declaration) zeroSlot Nothing)
    . map ExpressionBranchCapture

testPr2bDeclarationWakingAndOptionalValues :: IO ()
testPr2bDeclarationWakingAndOptionalValues = do
  -- 1. Rewrite-time two-slot declaration waking: head reads it.tag from RHS.
  (scopeTag, resTag) <- rewriteHostFixture
    [ "rule `mk %(_t : Str)` := (tag := _t)"
    , "let Str := \"foo\" | \"bar\""
    , "entry := ($\"%(it.tag)\" := mk \"foo\")"
    ]
    "entry"
  rewrittenTag <- either (fail . show) pure resTag
  valTag <- either (fail . show) pure (executeExpressionInScope scopeTag rewrittenTag)
  headVal <- either (fail . show) pure (accessValues valTag (naturalValue 0))
  assertEqual "two-slot declaration head wakes and resolves it.tag to $foo"
    (Right "$foo") (canonicalValueText headVal)

  -- 2. LeafHeldScopeOpen waking: forward `let m` in `m.a`.
  (scopeFwdOpen, resFwdOpen) <- rewriteHostFixture
    [ "rule use_a := m.a"
    , "let m := (a := \"opened\")"
    ]
    "use_a"
  rewrittenFwdOpen <- either (fail . show) pure resFwdOpen
  valFwdOpen <- either (fail . show) pure (executeExpressionInScope scopeFwdOpen rewrittenFwdOpen)
  assertEqual "forward let m wakes LeafHeldScopeOpen on m.a"
    (Right "\"opened\"") (canonicalValueText valFwdOpen)

  -- 3. Outer `it` shadowed by pending ContextualIt inside declaration head/body.
  (scopeShadow, resShadow) <- rewriteHostFixture
    [ "rule it := \"outer_leak\""
    , "let Tag := \"a\" | \"b\""
    , "rule pair := ($\"k_%(it)\" := \"a\")"
    ]
    "pair"
  rewrittenShadow <- either (fail . show) pure resShadow
  valShadow <- either (fail . show) pure (executeExpressionInScope scopeShadow rewrittenShadow)
  shadowHead <- either (fail . show) pure (accessValues valShadow (naturalValue 0))
  assertEqual "pending ContextualIt shadows outer literal binding named it"
    (Right "$k_a") (canonicalValueText shadowHead)

  -- 4. Optional value () matches Nothing directly in template capture alongside (Never?) and present value.
  (scopeOpt, resOpt) <- rewriteHostFixture
    [ "rule optPresent := wrap_opt \"one\" end"
    , "rule optEmpty := wrap_opt () end"
    , "rule optNever := wrap_opt (Never?) end"
    , "let rule `wrap_opt %(_x : Tag?) end` := \"ok\""
    , "let Tag := \"one\" | \"two\""
    ]
    "this"
  rewrittenOpt <- either (fail . show) pure resOpt
  valOpt <- either (fail . show) pure (executeExpressionInScope scopeOpt rewrittenOpt)
  assertEqual "present bare value lifts into Tag?"
    (Right "\"ok\"") (namedAccessValue valOpt "optPresent" >>= canonicalValueText)
  assertEqual "() selects Nothing directly in Tag?"
    (Right "\"ok\"") (namedAccessValue valOpt "optEmpty" >>= canonicalValueText)
  assertEqual "(Never?) collapses to Nothing in Tag?"
    (Right "\"ok\"") (namedAccessValue valOpt "optNever" >>= canonicalValueText)

testPr3dOpenInhabitantsAndConstraints :: IO ()
testPr3dOpenInhabitantsAndConstraints = do
  let req :: Show e => String -> Either e a -> IO a
      req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
      binderOf name = pure (makeBinderName (testNameLang name))
      expectRefined label scope cond pol = do
        res <- req label (imposeValueConditionInScope cond pol scope)
        case res of
          RefinedScope s' -> pure s'
          UnsatisfiableBranch -> assertFailure (label <> ": unexpectedly unsatisfiable") >> fail "unreachable"
      expectUnsat label scope cond pol = do
        res <- req label (imposeValueConditionInScope cond pol scope)
        case res of
          UnsatisfiableBranch -> pure ()
          RefinedScope _ -> assertFailure (label <> ": expected UnsatisfiableBranch")

  natT <- req "Nat" naturalTypeValue
  intT <- req "Int" integerTypeValue
  let strT = Strings.stringLangValue Strings.langStr
  from11Up <- req "from 11 up" (valuedNaturalRangeUpwardsValue 11)
  from1Up <- req "from 1 up" (valuedNaturalRangeUpwardsValue 1)
  from5Up <- req "from 5 up" (valuedNaturalRangeUpwardsValue 5)
  from0To10 <- req "from 0 to 10" (valuedNaturalRangeValue 0 10)
  from0To9 <- req "from 0 to 9" (valuedNaturalRangeValue 0 9)
  from0To5 <- req "from 0 to 5" (valuedNaturalRangeValue 0 5)

  bx <- binderOf "x"
  by <- binderOf "y"
  bz <- binderOf "z"
  ba <- binderOf "a"
  bu <- binderOf "u"

  -- 1. Federation `let T := Nat` vs open inhabitant `x : Nat` vs `a : Any`.
  (scopeX, occX) <- req "bind x : Nat" (bindOpenInhabitant bx natT hostScope)
  (scopeXY, _) <- req "bind y : Nat" (bindOpenInhabitant by natT scopeX)
  (scopeXYZ, _) <- req "bind z : Nat" (bindOpenInhabitant bz natT scopeXY)
  (scopeA, occA) <- req "bind a : Any" (bindOpenInhabitant ba anyTypeValue hostScope)
  xVal <- req "eval x" (evaluateExpressionInScope scopeXYZ (ref "x"))
  yVal <- req "eval y" (evaluateExpressionInScope scopeXYZ (ref "y"))
  zVal <- req "eval z" (evaluateExpressionInScope scopeXYZ (ref "z"))
  aVal <- req "eval a" (evaluateExpressionInScope scopeA (ref "a"))

  zeroOfT <- req "0 of Nat" (subfederationValues (naturalValue 0) natT)
  assertEqual "0 of T (federation Nat) is concrete true" (Right True) (booleanCondition zeroOfT)
  tEqNat <- req "Nat = Nat" (equalValues natT natT)
  assertEqual "T = Nat is concrete true" (Right True) (booleanCondition tEqNat)

  zeroOfX <- req "0 of x" (subfederationValues (naturalValue 0) xVal)
  case interpretedInhabitant zeroOfX of
    Just (_, SymbolicEqual (SymbolicConstant _) (SymbolicOccurrence occ)) ->
      assertEqual "0 of x (Nat-bounded) lowers to SymbolicEqual on x's occurrence" occX occ
    other -> assertFailure ("expected SymbolicEqual for 0 of x, got: " <> show (fmap (fmap (const ()) . snd) other))
  xEqNat <- req "x = Nat" (equalValues xVal natT)
  assertEqual "x = Nat is concrete false" (Right False) (booleanCondition xEqNat)

  zeroOfA <- req "0 of a" (subfederationValues (naturalValue 0) aVal)
  case interpretedInhabitant zeroOfA of
    Just (_, SymbolicSubfederation (SymbolicConstant _) _) -> pure ()
    other -> assertFailure ("expected SymbolicSubfederation for 0 of (a : Any), got: " <> show (fmap (fmap (const ()) . snd) other))

  natOfX <- req "Nat of x" (subfederationValues natT xVal)
  assertEqual "Nat of (x : Nat) is concrete false" (Right False) (booleanCondition natOfX)
  natOfA <- req "Nat of a" (subfederationValues natT aVal)
  case interpretedInhabitant natOfA of
    Just (_, SymbolicSubfederation (SymbolicConstant _) _) -> pure ()
    other -> assertFailure ("expected open SymbolicSubfederation for Nat of (a : Any), got: " <> show (fmap (fmap (const ()) . snd) other))
  natEqA <- req "Nat = a" (equalValues natT aVal)
  case interpretedInhabitant natEqA of
    Just (_, SymbolicEqual (SymbolicConstant _) (SymbolicOccurrence occ)) ->
      assertEqual "Nat = (a : Any) stays open SymbolicEqual on a's occurrence" occA occ
    other -> assertFailure ("expected open SymbolicEqual for Nat = (a : Any), got: " <> show (fmap (fmap (const ()) . snd) other))

  -- 2. Path-sensitive refinement under `x > 10` and `not (x > 10)`.
  xGt10 <- req "x > 10" (greaterThanValues xVal (naturalValue 10))
  scopeXGt10 <- expectRefined "impose x > 10" scopeXYZ xGt10 AssumeTrue
  assertEqual "x > 10 => x of from 11 up" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeXGt10 xVal from11Up)
  assertEqual "x > 10 => x of from 5 up" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeXGt10 xVal from5Up)
  assertEqual "x > 10 => not (x of from 0 to 10)" (Right DecisionRefuted)
    (decideSubfederationInScope scopeXGt10 xVal from0To10)
  assertEqual "x > 10 => not (x of from 0 to 5)" (Right DecisionRefuted)
    (decideSubfederationInScope scopeXGt10 xVal from0To5)
  assertEqual "x > 10 => Just x of Just (from 11 up)" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeXGt10 (justValue xVal) (justValue from11Up))

  scopeXLe10 <- expectRefined "impose not (x > 10)" scopeXYZ xGt10 AssumeFalse
  assertEqual "x <= 10 => x of from 0 to 10" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeXLe10 xVal from0To10)
  assertEqual "x <= 10 => not (x of from 11 up)" (Right DecisionRefuted)
    (decideSubfederationInScope scopeXLe10 xVal from11Up)

  -- 3. Collapse via `x >= 10` and `x <= 10`, plus `x != 0` strict-bound tightening.
  xGe10 <- req "x >= 10" (greaterOrEqualValues xVal (naturalValue 10))
  scopeXEq10 <- expectRefined "impose x >= 10 under x <= 10" scopeXLe10 xGe10 AssumeTrue
  refinedX10 <- req "refine x at 10" (refineValueInScope scopeXEq10 xVal)
  assertEqual "x >= 10 and x <= 10 collapses x to concrete 10" (Just 10) (interpretedInteger refinedX10)

  xEq0 <- req "x = 0" (equalValues xVal (naturalValue 0))
  xNeq0 <- req "x != 0" (booleanNotValue xEq0)
  scopeXNeq0 <- expectRefined "impose x != 0" scopeXYZ xNeq0 AssumeTrue
  assertEqual "x : Nat and x != 0 => x of from 1 up" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeXNeq0 xVal from1Up)

  -- 4. OrderGraph transitivity & strict-cycle contradiction (`x < y < z` vs `z <= x`).
  xLtY <- req "x < y" (lessThanValues xVal yVal)
  yLtZ <- req "y < z" (lessThanValues yVal zVal)
  zLeX <- req "z <= x" (lessOrEqualValues zVal xVal)
  scopeChain1 <- expectRefined "impose x < y" scopeXYZ xLtY AssumeTrue
  scopeChain2 <- expectRefined "impose y < z" scopeChain1 yLtZ AssumeTrue
  xLtZ <- req "x < z" (lessThanValues xVal zVal)
  refinedXLtZ <- req "refine x < z" (refineValueInScope scopeChain2 xLtZ)
  assertEqual "x < y and y < z proves x < z" (Right True) (booleanCondition refinedXLtZ)
  expectUnsat "x < y and y < z contradicts z <= x" scopeChain2 zLeX AssumeTrue

  -- 5. Aliased condition under shadowing: `let c := x > 10; let x := 0`.
  let shadowedScope = extendDependentDeclarations
        [evaluatedDeclarationBinding (literalIdentifierExpression (ident "x")) (naturalValue 0)]
        scopeXYZ
  scopeShadowRefined <- expectRefined "impose outer x > 10 under inner x := 0" shadowedScope xGt10 AssumeTrue
  innerXVal <- req "eval inner x" (evaluateExpressionInScope scopeShadowRefined (ref "x"))
  assertEqual "inner shadowed x stays concrete 0" (Just 0) (interpretedInteger innerXVal)
  assertEqual "outer x occurrence still refined to from 11 up" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeShadowRefined xVal from11Up)

  -- 6. 2-SAT backbone: `(x > 10 or y < 10) and (x > 10 or y >= 10)` forces `x > 10`.
  yLt10 <- req "y < 10" (lessThanValues yVal (naturalValue 10))
  yGe10 <- req "y >= 10" (greaterOrEqualValues yVal (naturalValue 10))
  clause1 <- req "x > 10 or y < 10" (booleanOrValues xGt10 yLt10)
  clause2 <- req "x > 10 or y >= 10" (booleanOrValues xGt10 yGe10)
  scopeBackbone1 <- expectRefined "impose clause1" scopeXYZ clause1 AssumeTrue
  scopeBackbone2 <- expectRefined "impose clause2" scopeBackbone1 clause2 AssumeTrue
  assertEqual "2-SAT backbone forces x of from 11 up" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeBackbone2 xVal from11Up)

  -- 7. Cross-variable `(x > 10) or (y < 10)`: unit propagation, contradiction, and joint pair subfederation.
  scopePropY <- expectRefined "impose x <= 10 under (x > 10 or y < 10)" scopeBackbone1 xGt10 AssumeFalse
  assertEqual "unit propagation forces y of from 0 to 9" (Right (DecisionProved ()))
    (decideSubfederationInScope scopePropY yVal from0To9)
  expectUnsat "(x > 10 or y < 10) and x <= 10 and y >= 10 is unsatisfiable" scopePropY yGe10 AssumeTrue

  let jointLeft = makeFlatAtlasMap [from11Up, natT]
      jointRight = makeFlatAtlasMap [from0To10, from0To9]
  jointUnion <- req "joint union" (eitherValue jointLeft jointRight)
  assertEqual "residual splitting proves (x; y) of ((from 11 up; Nat) | (from 0 to 10; from 0 to 9))"
    (Right (DecisionProved ()))
    (decideSubfederationInScope scopeBackbone1 (makeFlatAtlasMap [xVal, yVal]) jointUnion)

  -- 8. k >= 3 clause promotion & unit firing: `(x > 10 or y > 10 or z > 10)`.
  yGt10 <- req "y > 10" (greaterThanValues yVal (naturalValue 10))
  zGt10 <- req "z > 10" (greaterThanValues zVal (naturalValue 10))
  xyOr <- req "x > 10 or y > 10" (booleanOrValues xGt10 yGt10)
  xyzOr <- req "x > 10 or y > 10 or z > 10" (booleanOrValues xyOr zGt10)
  scope3_1 <- expectRefined "impose 3-clause" scopeXYZ xyzOr AssumeTrue
  scope3_2 <- expectRefined "falsify x > 10 (promote to 2-SAT)" scope3_1 xGt10 AssumeFalse
  scope3_3 <- expectRefined "falsify y > 10 (unit fire z > 10)" scope3_2 yGt10 AssumeFalse
  assertEqual "k >= 3 worklist promotes and forces z of from 11 up" (Right (DecisionProved ()))
    (decideSubfederationInScope scope3_3 zVal from11Up)

  -- 9. Heterogeneous short-circuiting: `(a of Int) and (a > 10)` for `a : Any`,
  --    and `(u of Str) or (u > 10)` for `u : Int | Str`.
  intOrStr <- req "Int | Str" (eitherValue intT strT)
  (scopeU, occU) <- req "bind u : Int | Str" (bindOpenInhabitant bu intOrStr hostScope)
  let mkNamedVal scope' name val = extendDependentDeclarations
        [ evaluatedDeclarationBinding (literalIdentifierExpression (ident name)) val ]
        scope'
  aOfIntVal <- req "a of Int" (subfederationValues aVal intT)
  let scopeAWithCond = mkNamedVal (mkNamedVal scopeA "is_target" aOfIntVal) "ten" (naturalValue 10)
  andRes <- req "short-circuit (a of Int) and (a > 10)"
    (runEval rootEvaluationIdentity scopeAWithCond
      (evaluateShortCircuitAnd (ref "is_target") (GreaterThan (ref "a") (ref "ten"))))
  case classifyBooleanValue andRes of
    Right (OpenBoolean (SymbolicAnd (SymbolicSubfederation (SymbolicOccurrence o1) _) (SymbolicLessThan _ (SymbolicOccurrence o2)))) -> do
      assertEqual "guarded and preserves a's occurrence on LHS" occA o1
      assertEqual "guarded and preserves a's occurrence on RHS" occA o2
    other -> assertFailure ("expected open guarded SymbolicAnd, got: " <> show (fmap (const "ok") other))

  uVal <- req "eval u" (evaluateExpressionInScope scopeU (ref "u"))
  uOfStrVal <- req "u of Str" (subfederationValues uVal strT)
  let scopeUWithCond = mkNamedVal (mkNamedVal scopeU "is_target" uOfStrVal) "ten" (naturalValue 10)
  orRes <- req "short-circuit (u of Str) or (u > 10)"
    (runEval rootEvaluationIdentity scopeUWithCond
      (evaluateShortCircuitOr (ref "is_target") (GreaterThan (ref "u") (ref "ten"))))
  case classifyBooleanValue orRes of
    Right (OpenBoolean (SymbolicOr (SymbolicSubfederation (SymbolicOccurrence o1) _) (SymbolicLessThan _ (SymbolicOccurrence o2)))) -> do
      assertEqual "guarded or preserves u's occurrence on LHS" occU o1
      assertEqual "guarded or preserves u's occurrence on RHS" occU o2
    other -> assertFailure ("expected open guarded SymbolicOr, got: " <> show (fmap (const "ok") other))

  -- 10. Conditional evaluation: dead-branch pruning vs open branch cover.
  xGt5 <- req "x > 5" (greaterThanValues xVal (naturalValue 5))
  let scopePrune = mkNamedVal (mkNamedVal scopeXGt10 "fortyTwo" (naturalValue 42)) "zero" (naturalValue 0)
  prunedIf <- req "dead-branch pruned if"
    (runEval rootEvaluationIdentity scopePrune
      (evaluateConditionalInScope xGt5 (ref "fortyTwo") (Just (LessThan (ref "zero") (asciiString "nope")))))
  assertEqual "dead else branch is never evaluated under x > 10" (Just 42) (interpretedInteger prunedIf)

  let scopeOpenIf = mkNamedVal scopeXYZ "zero" (naturalValue 0)
  openIf <- req "open if"
    (runEval rootEvaluationIdentity scopeOpenIf
      (evaluateConditionalInScope xGt10 (ref "x") (Just (ref "zero"))))
  case interpretedInhabitant openIf of
    Just (coverBound, SymbolicIf _ _ _) ->
      assertEqual "open if cover is a subfederation of Nat" (DecisionProved ())
        (decideValueSubfederation coverBound natT)
    other -> assertFailure ("expected open SymbolicIf inhabitant, got: " <> show (fmap (fmap (const ()) . snd) other))
  refinedIfFalse <- req "refine openIf under x <= 10" (refineValueInScope scopeXLe10 openIf)
  assertEqual "open if reduces to concrete 0 under x <= 10" (Just 0) (interpretedInteger refinedIfFalse)
  assertEqual "open if satisfies from 11 up under x > 10" (Right (DecisionProved ()))
    (decideSubfederationInScope scopeXGt10 openIf from11Up)

testPr3aUnifiedAccessTwoViews :: IO ()
testPr3aUnifiedAccessTwoViews = do
  let req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
      rewriteSrc scope src = do
        raw <- req ("parse " <> src) (parseDatraRawLocatedWithSourceName "pr3a" src)
        req ("rewrite " <> src) (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
      evalSrc scope src = do
        rewritten <- rewriteSrc scope src
        req ("eval " <> src) (evaluateExpressionInScope scope rewritten)

  -- 1. Receiver-view boundary: provider vs coalized provider vs coalized row map.
  host <- req "datraDeclaration" datraDeclaration
  let entryRule = declareValue
        (LiteralTemplate (LiteralTemplateSequence
          (LiteralTemplateLiteral "pcall" :| [LiteralTemplateCapture (ref "one")])))
        (FunctionApplication
          (FunctionTypeExpression (ref "one") (ScopedExpression (ref "Datra") (ref "Any")))
          (hostDoExpression [] (ref "it")))
      entryVal = evaluatedDependentDeclaration "k" (naturalValue 42)
  provider <- req "build provider"
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "pr3a-prov")
      [host, evaluatedDependentDeclaration "one" (naturalValue 1), sourceDeclarationBinding entryRule, entryVal])
  case accessReceiverView provider of
    ProviderReceiverView _ -> pure ()
    MapReceiverView -> assertFailure "provider family value must classify as ProviderReceiverView"
  case accessReceiverView (coalizeValue provider) of
    MapReceiverView -> pure ()
    ProviderReceiverView _ -> assertFailure "coalizeValue on a provider must classify as MapReceiverView"
  case interpretedDependentDeclarationFamily provider of
    Nothing -> assertFailure "expected provider to carry DependentDeclarationFamily"
    Just family -> do
      coalizedRows <- req "coalizeDependentDeclarationFamily" (coalizeDependentDeclarationFamily family)
      case coalizedRows of
        Nothing -> assertFailure "expected coalized row map"
        Just rowsVal -> case accessReceiverView rowsVal of
          MapReceiverView -> pure ()
          ProviderReceiverView _ ->
            assertFailure "coalizeDependentDeclarationFamily must classify as MapReceiverView"

  -- 2. Provider view vs Map view without stdlib.
  emptyProv <- req "empty provider"
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "pr3a-empty") [])
  let ambientRule = syntaxRule [] "ambient_call"
      baseScope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "Prov" provider
        , evaluatedDependentDeclaration "EmptyProv" emptyProv
        , evaluatedDependentDeclaration "CoalizedProv" (coalizeValue provider)
        , evaluatedSyntaxRule ambientRule
        , evaluatedDependentDeclaration "zero" (naturalValue 0)
        , evaluatedDependentDeclaration "one" (naturalValue 1)
        , evaluatedDependentDeclaration "two" (naturalValue 2)
        , evaluatedDependentDeclaration "three" (naturalValue 3)
        , evaluatedDependentDeclaration "nine" (naturalValue 9)
        , evaluatedDependentDeclaration "ten" (naturalValue 10)
        , evaluatedDependentDeclaration "twenty" (naturalValue 20)
        , evaluatedDependentDeclaration "thirty" (naturalValue 30)
        ]
        hostScope

  -- Positive control: Prov@(pcall one) selects Prov's rule with CallerProvider.
  provRewritten <- rewriteSrc baseScope "Prov@(pcall one)"
  assertEqual "Provider view selects Prov's qualified branch"
    (openedSyntaxCall (CallerProvider (ref "Prov")) entryRule (ref "one"))
    provRewritten
  -- Negative control: type-rejected provider phrase stays RejectedSyntaxCandidates,
  -- never falling back to MapAccess.
  rawRejectedProv <- req "parse Prov@(pcall zero)"
    (parseDatraRawLocatedWithSourceName "pr3a-rej" "Prov@(pcall zero)")
  case rewriteStandaloneSyntax syntaxEvaluator baseScope (locatedValue rawRejectedProv) of
    Left (RejectedSyntaxCandidates _) -> pure ()
    other -> assertFailure
      ("rejected provider phrase must stay RejectedSyntaxCandidates, got: " <> show other)
  -- Canonical Pretty/CanonicalParsing round trip for provider-qualified call.
  decodedProv <- req "decode provider canonical"
    (parseDatraAstLocatedWithSourceName "pr3a-prov.ast" (renderExpression provRewritten))
  assertEqual "provider canonical round trip" (renderExpression provRewritten) (renderExpression (locatedValue decodedProv))

  -- Rejected provider phrase NEVER falls back to MapAccess or ambient rules.
  rawEmptyCall <- req "parse EmptyProv@(ambient_call zero)"
    (parseDatraRawLocatedWithSourceName "pr3a-empty" "EmptyProv@(ambient_call zero)")
  case rewriteStandaloneSyntax syntaxEvaluator baseScope (locatedValue rawEmptyCall) of
    Left (ScopedSourceOpenFailed (IdentifierReference name)
        (FunctionEvaluationFailed NoApplicableFunctionAlternative))
      | name == ident "EmptyProv" -> pure ()
    other -> assertFailure
      ("empty provider must reject without falling back to MapAccess or ambient rules, got: " <> show other)

  -- Coalized provider takes Map view (never opens Prov's lexical syntax rules).
  coalizedRewritten <- rewriteSrc baseScope "CoalizedProv@(pcall zero)"
  assertEqual "coalized provider routes to MapAccess instead of Provider view"
    (MapAccess (ref "CoalizedProv") (FunctionApplication (ref "pcall") (ref "zero")))
    coalizedRewritten

  -- 3. Map view parity with bracket controls, chaining, projection, ranges,
  --    grouped nested selectors, and invalid insertion.
  let nestedMap = makeFlatAtlasMap
        [ coalizeValue (makeFlatAtlasMap [naturalValue 10, naturalValue 20])
        , naturalValue 30
        ]
  recItem <- req "record item"
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "pr3a-rec")
      [evaluatedDependentDeclaration "c" (naturalValue 77)])
  idxHolder <- req "index holder"
    (dependentDeclarationFamilyValueForBindings (moduleEvaluationIdentity "pr3a-idx")
      [evaluatedDependentDeclaration "c" (naturalValue 1)])
  let mapScope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "m" nestedMap
        , evaluatedDependentDeclaration "arr" (makeFlatAtlasMap [naturalValue 10, naturalValue 20, naturalValue 30, naturalValue 40])
        , evaluatedDependentDeclaration "idxs" (makeFlatAtlasMap [naturalValue 1, naturalValue 0])
        , evaluatedDependentDeclaration "recs" (makeFlatAtlasMap [recItem, naturalValue 99])
        , evaluatedDependentDeclaration "b" idxHolder
        ]
        baseScope

  -- Explicit @ access lowers directly to MapAccess
  atRewritten <- rewriteSrc mapScope "arr@one"
  assertEqual "@ lowers directly to MapAccess" (MapAccess (ref "arr") (ref "one")) atRewritten
  decodedMap <- req "decode MapAccess canonical"
    (parseDatraAstLocatedWithSourceName "pr3a-map.ast" (renderExpression atRewritten))
  assertEqual "MapAccess canonical round trip uses <@>"
    "(<@> (ref $arr) (ref $one))"
    (renderExpression (locatedValue decodedMap))

  -- a@b@c vs a@(b@c)
  vChain <- evalSrc mapScope "m@zero@one"
  assertEqual "m@zero@one selects from the first result" (Just 20) (interpretedInteger vChain)
  vNestedSel <- evalSrc mapScope "arr@(idxs@zero)"
  assertEqual "arr@(idxs@zero) computes selector first" (Just 20) (interpretedInteger vNestedSel)

  -- a@b.c vs a@(b.c)
  vProjAfter <- evalSrc mapScope "recs@zero.c"
  assertEqual "recs@zero.c projects from the selection" (Just 77) (interpretedInteger vProjAfter)
  vProjInside <- evalSrc mapScope "arr@(b.c)"
  assertEqual "arr@(b.c) projects inside the selector" (Just 20) (interpretedInteger vProjInside)

  -- a@(0; 1..) vs a@(0, 1..) vs grouped nested selector a@((0; 1); 2)
  vSeqSel <- evalSrc mapScope "arr@(zero; one..)"
  vSeqHead <- req "seq@0" (accessValues vSeqSel (naturalValue 0))
  vSeqTail <- req "seq@1" (accessValues vSeqSel (naturalValue 1))
  vSeqTail0 <- req "seq@1@0" (accessValues vSeqTail (naturalValue 0))
  assertEqual "arr@(zero; one..)@0" (Just 10) (interpretedInteger vSeqHead)
  assertEqual "arr@(zero; one..)@1@0 retains tail as one member" (Just 20) (interpretedInteger vSeqTail0)

  vCatSel <- evalSrc mapScope "arr@(zero..one, two..)"
  vCat0 <- req "cat@0" (accessValues vCatSel (naturalValue 0))
  vCat1 <- req "cat@1" (accessValues vCatSel (naturalValue 1))
  vCat2 <- req "cat@2" (accessValues vCatSel (naturalValue 2))
  assertEqual "arr@(zero..one, two..)@0 concatenates selections" (Just 10) (interpretedInteger vCat0)
  assertEqual "arr@(zero..one, two..)@1 concatenates selections" (Just 30) (interpretedInteger vCat1)
  assertEqual "arr@(zero..one, two..)@2 concatenates selections" (Just 40) (interpretedInteger vCat2)

  groupedRewritten <- rewriteSrc mapScope "arr@((zero; one); two)"
  assertEqual "grouped nested selector preserves inner AtlasMap boundary"
    (MapAccess (ref "arr") (AtlasMap [AtlasMap [ref "zero", ref "one"], ref "two"]))
    groupedRewritten

  -- Invalid insertion fails cleanly at evaluation, not rewrite time.
  oobRewritten <- rewriteSrc mapScope "arr@nine"
  case evaluateExpressionInScope mapScope oobRewritten of
    Left (AccessRejected _) -> pure ()
    other -> assertFailure ("expected AccessRejected on out-of-bounds @, got: " <> show (fmap (const "value") other))

  -- 4. Open parameter and lazy recursive Fun sources rewrite without forcing.
  natT <- req "Nat" naturalTypeValue
  let xsBinder = maybe (error "xs") (makeBinderName . Strings.nonEmptyLangLiteral) (Strings.nonEmptyFromText "xs")
  (openParamScope, _) <- req "bind xs : Nat" (bindOpenInhabitant xsBinder natT baseScope)
  let panicEval = makeSyntaxEvaluator
        (\_ expr -> Left (UnknownIdentifier ("forced:" <> show expr)))
        (\_ _ _ -> Right anyTypeValue)
        (\_ _ _ _ _ -> Right anyTypeValue)
  rawOpenParam <- req "parse xs@zero" (parseDatraRawLocatedWithSourceName "pr3a-open" "xs@zero")
  openParamRewritten <- req "rewrite xs@zero without forcing"
    (rewriteStandaloneSyntax panicEval openParamScope (locatedValue rawOpenParam))
  assertEqual "open parameter rewrites to MapAccess without forcing"
    (MapAccess (ref "xs") (ref "zero"))
    openParamRewritten

  let streamDecl = declareValue (literalIdentifierExpression (ident "s"))
        (Fun (AtlasMap [ref "ten", ref "this"]))
  streamScope <- req "stream scope" (evaluateDeclarationScope (moduleEvaluationIdentity "pr3a-stream") baseScope [streamDecl])
  rawStreamAlias <- req "parse s@zero" (parseDatraRawLocatedWithSourceName "pr3a-stream" "s@zero")
  streamAliasRewritten <- req "rewrite s@zero without forcing"
    (rewriteStandaloneSyntax panicEval streamScope (locatedValue rawStreamAlias))
  assertEqual "lazy recursive alias rewrites to MapAccess without forcing"
    (MapAccess (ref "s") (ref "zero"))
    streamAliasRewritten
  streamVal <- req "eval s@zero" (evaluateExpressionInScope streamScope streamAliasRewritten)
  assertEqual "lazy recursive stream evaluates s@zero via lazyRecursivePrefix"
    (Just 10) (interpretedInteger streamVal)

  -- 5. Unresolved HeldAccessOpen settles to MapAccess (runtime UnknownIdentifier),
  --    while HeldIsolatedSourceOpen (missing.c) still fails at rewrite time.
  missingAtRewritten <- rewriteSrc baseScope "undeclared@zero"
  assertEqual "unresolved @ receiver settles to MapAccess"
    (MapAccess (ref "undeclared") (ref "zero"))
    missingAtRewritten
  case evaluateExpressionInScope baseScope missingAtRewritten of
    Left (UnknownIdentifier "undeclared") -> pure ()
    other -> assertFailure ("expected UnknownIdentifier at evaluation for undeclared@zero, got: " <> show (fmap (const "value") other))

  rawMissingDot <- req "parse undeclared.c" (parseDatraRawLocatedWithSourceName "pr3a-dot" "undeclared.c")
  case rewriteStandaloneSyntax syntaxEvaluator baseScope (locatedValue rawMissingDot) of
    Left (ScopedSourceOpenFailed (IdentifierReference name) (UnknownIdentifier "undeclared"))
      | name == ident "undeclared" -> pure ()
    other -> assertFailure ("expected ScopedSourceOpenFailed for undeclared.c, got: " <> show other)

testPr3bLazyThisIndexingAndPresentation :: IO ()
testPr3bLazyThisIndexingAndPresentation = do
  let req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
      declVal name expr = declareValue (literalIdentifierExpression (ident name)) expr
      evalDo scope decls yieldExpr = do
        host <- req "datraDeclaration" datraDeclaration
        let s = extendDependentDeclarations [host] scope
            doExpr = hostDoExpression decls yieldExpr
        blockVal <- req "eval do" (evaluateExpressionInScope s doExpr)
        block <- maybe (assertFailure "expected expression block" >> fail "unreachable") pure
          (interpretedExpressionBlock blockVal)
        req "exec do" (executeExpressionBlock s block)

  -- 1. Computed lazy this@(y - x)@1 and this@(y - x)@0 without forcing z or unrelated siblings.
  let scopeNums = extendDependentDeclarations
        [ evaluatedDependentDeclaration "zero" (naturalValue 0)
        , evaluatedDependentDeclaration "one" (naturalValue 1)
        , evaluatedDependentDeclaration "two" (naturalValue 2)
        , evaluatedDependentDeclaration "three" (naturalValue 3)
        , evaluatedDependentDeclaration "seven" (naturalValue 7)
        , evaluatedDependentDeclaration "eight" (naturalValue 8)
        ]
        hostScope
      lazyDeclsVal =
        [ declVal "x" (ref "two")
        , declVal "y" (ref "three")
        , declVal "z" (MapAccess (MapAccess (ref "this") (Subtraction (ref "y") (ref "x"))) (ref "one"))
        ]
      lazyDeclsName =
        [ declVal "x" (ref "two")
        , declVal "y" (ref "three")
        , declVal "z" (MapAccess (MapAccess (ref "this") (Subtraction (ref "y") (ref "x"))) (ref "zero"))
        ]
  v3 <- evalDo scopeNums lazyDeclsVal (ref "z")
  assertEqual "this@(y - x)@1 evaluates lazily to 3" (Just 3) (interpretedInteger v3)
  vName <- evalDo scopeNums lazyDeclsName (ref "z")
  vNameDirect <- evalDo scopeNums
    [ declVal "x" (ref "two")
    , declVal "y" (ref "three")
    ]
    (MapAccess (MapAccess (ref "this") (Subtraction (ref "y") (ref "x"))) (ref "zero"))
  assertEqual "direct this@(y - x)@0 presents as $y" (Right "$y") (canonicalValueText vNameDirect)
  assertBool "lazy z := this@(y - x)@0 proves equal to $y without forcing z"
    (valuesProveEqual vName vNameDirect)

  -- Unrelated failing sibling is never demanded when indexing slot 0.
  vSkipBad <- evalDo scopeNums
    [ declVal "ok" (ref "seven")
    , declVal "broken" (ref "never_defined")
    ]
    (MapAccess (MapAccess (ref "this") (ref "zero")) (ref "one"))
  assertEqual "this@0@1 leaves failing sibling unevaluated" (Just 7) (interpretedInteger vSkipBad)

  -- 2. Uniform 2-slot entries on def declarations (slot 2 retired per Option A).
  let defDecl = addDeclarationModifier DeclarationDef (declVal "x" (ref "seven"))
  defSlot0 <- evalDo scopeNums [defDecl] (MapAccess (MapAccess (ref "this") (ref "zero")) (ref "zero"))
  assertEqual "def entry slot 0 is $x" (Right "$x") (canonicalValueText defSlot0)
  defSlot1 <- evalDo scopeNums [defDecl] (MapAccess (MapAccess (ref "this") (ref "zero")) (ref "one"))
  assertEqual "def entry slot 1 is 7" (Just 7) (interpretedInteger defSlot1)
  host <- req "datraDeclaration" datraDeclaration
  let defScope = extendDependentDeclarations [host] scopeNums
  defBlockVal <- req "eval def slot 2 block"
    (evaluateExpressionInScope defScope
      (hostDoExpression [defDecl] (MapAccess (MapAccess (ref "this") (ref "zero")) (ref "two"))))
  defBlock <- maybe (assertFailure "expected block" >> fail "unreachable") pure
    (interpretedExpressionBlock defBlockVal)
  case executeExpressionBlock defScope defBlock of
    Left (AccessRejected _) -> pure ()
    other -> assertFailure ("expected AccessRejected on this@0@2, got: " <> show (fmap (const "value") other))

  -- 3. Canonical presentation of empty/single/multi-entry this and DependentDeclarationValueForm.
  thisEmpty <- evalDo scopeNums [] (ref "this")
  assertEqual "do yield this renders ()" (Right "()") (canonicalValueText thisEmpty)
  thisSingle <- evalDo scopeNums [declVal "x" (ref "seven")] (ref "this")
  assertEqual "do x := 7; yield this renders x : 7" (Right "x : 7") (canonicalValueText thisSingle)
  thisMulti <- evalDo scopeNums [declVal "x" (ref "seven"), declVal "y" (ref "eight")] (ref "this")
  assertEqual "do x := 7; y := 8; yield this renders (x : 7 ; y : 8)"
    (Right "(x : 7 ; y : 8)")
    (canonicalValueText thisMulti)

  let mkNonEmpty txt = maybe (error txt) id (Strings.nonEmptyFromText txt)
      reqEntry = identifierTypeValue (Strings.nonEmptyLangLiteral (mkNonEmpty "x")) (naturalValue 7)
      spacedEntry = identifierTypeValue (Strings.nonEmptyLangLiteral (mkNonEmpty "a b")) (naturalValue 7)
  optSlot <- req "opt slot"
    (makeNamedSlotBinding (makeBinderName (Strings.nonEmptyLangLiteral (mkNonEmpty "x"))) OptionalSlotName)
  let optEntry = namedSlotTypeValue optSlot (naturalValue 7)
  assertEqual "standalone x : 7 presents as x : 7" (Right "x : 7") (canonicalValueText reqEntry)
  assertEqual "standalone x? : 7 presents as x? : 7" (Right "x? : 7") (canonicalValueText optEntry)
  assertEqual "standalone non-identifier name presents with $\"...\""
    (Right "$\"a b\" : 7")
    (canonicalValueText spacedEntry)

testPr3cCoalizedMapSemantics :: IO ()
testPr3cCoalizedMapSemantics = do
  let req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
      rewriteSrc scope src = do
        raw <- req ("parse " <> src) (parseDatraRawLocatedWithSourceName "pr3c" src)
        req ("rewrite " <> src) (rewriteStandaloneSyntax syntaxEvaluator scope (locatedValue raw))
      evalSrc scope src = do
        rewritten <- rewriteSrc scope src
        req ("eval " <> src) (evaluateExpressionInScope scope rewritten)

  let scope = extendDependentDeclarations
        [ evaluatedDependentDeclaration "zero" (naturalValue 0)
        , evaluatedDependentDeclaration "one" (naturalValue 1)
        , evaluatedDependentDeclaration "ten" (naturalValue 10)
        , evaluatedDependentDeclaration "twenty" (naturalValue 20)
        , evaluatedDependentDeclaration "thirty" (naturalValue 30)
        , evaluatedDependentDeclaration "pair" (makeFlatAtlasMap [naturalValue 10, naturalValue 20])
        , evaluatedDependentDeclaration "leftArr" (makeFlatAtlasMap [naturalValue 10, naturalValue 20])
        , evaluatedDependentDeclaration "rightArr" (makeFlatAtlasMap [naturalValue 30, naturalValue 40])
        ]
        hostScope

  -- 1. [] coalizes (), [x] coalizes x once (including maps), [a; b] coalizes sequence,
  --    [a, b] coalizes concatenation, and [[a; b]] is idempotent.
  vEmpty <- evalSrc scope "[]"
  assertBool "[] coalizes the empty atlas" (valuesProveEqual vEmpty (coalizeValue (makeFlatAtlasMap [])))
  vSingle <- evalSrc scope "[pair]"
  assertBool "[pair] coalizes an existing map once"
    (valuesProveEqual vSingle (coalizeValue (makeFlatAtlasMap [naturalValue 10, naturalValue 20])))
  vSeq <- evalSrc scope "[ten; twenty]"
  assertBool "[ten; twenty] coalizes sequence as a whole"
    (valuesProveEqual vSeq vSingle)
  vIdem <- evalSrc scope "[[ten; twenty]]"
  assertBool "coalized map brackets are idempotent" (valuesProveEqual vIdem vSeq)
  vCat <- evalSrc scope "[leftArr, rightArr]"
  vCat2 <- req "[leftArr, rightArr]@2" (accessValues vCat (naturalValue 2))
  assertEqual "[leftArr, rightArr] coalizes concatenation as a whole"
    (Just 30) (interpretedInteger vCat2)

  -- 2. ([10; 20]; 30)@0@1 == 20 and ([10; 20]; 30)@1 == 30.
  vNested01 <- evalSrc scope "([ten; twenty]; thirty)@zero@one"
  assertEqual "([ten; twenty]; thirty)@zero@one == 20" (Just 20) (interpretedInteger vNested01)
  vNested1 <- evalSrc scope "([ten; twenty]; thirty)@one"
  assertEqual "([ten; twenty]; thirty)@one == 30" (Just 30) (interpretedInteger vNested1)

  -- 3. Delimiter preservation through syntax matching: `[a]` matches a
  --    bracketed template while `(a)` and `{a}` do not.
  (scopeMatch, resMatch) <- rewriteHostFixture
    [ "let rule ten := \"ten_val\""
    , "let rule $\"box [%(_x : Any)]\" := _x"
    , "rule matched := box [ten]"
    ]
    "matched"
  rewrittenMatch <- req "rewrite box [ten]" resMatch
  valMatch <- req "eval box [ten]" (executeExpressionInScope scopeMatch rewrittenMatch)
  assertEqual "syntax matching preserves [...] delimiters" (Right "\"ten_val\"") (canonicalValueText valMatch)
  (scopeParen, resParen) <- rewriteHostFixture
    [ "let rule ten := \"ten_val\""
    , "let rule $\"box [%(_x : Any)]\" := _x"
    , "rule unmatched := box (ten)"
    ]
    "unmatched"
  rewrittenParen <- req "rewrite box (ten)" resParen
  case executeExpressionInScope scopeParen rewrittenParen of
    Left (UnknownIdentifier _) -> pure ()
    other -> assertFailure
      ("expected UnknownIdentifier because box (ten) must not match box [...], got: " <> show (fmap (const "value") other))
  (scopeBrace, resBrace) <- rewriteHostFixture
    [ "let rule ten := \"ten_val\""
    , "let rule $\"box [%(_x : Any)]\" := _x"
    , "rule unmatched := box {ten}"
    ]
    "unmatched"
  rewrittenBrace <- req "rewrite box {ten}" resBrace
  case executeExpressionInScope scopeBrace rewrittenBrace of
    Left (UnknownIdentifier _) -> pure ()
    other -> assertFailure
      ("expected UnknownIdentifier because box {ten} must not match box [...], got: " <> show (fmap (const "value") other))

  -- Negative control: retired unary >< fails cleanly at evaluation instead of coalizing.
  retiredRewritten <- rewriteSrc scope ">< (ten; twenty)"
  case evaluateExpressionInScope scope retiredRewritten of
    Left OperationHasNoEffect -> pure ()
    other -> assertFailure
      ("expected OperationHasNoEffect for retired unary ><, got: " <> show (fmap (const "value") other))

testPr3dCoalizedCaptureGroups :: IO ()
testPr3dCoalizedCaptureGroups = do
  let req label = either (\err -> assertFailure (label <> ": " <> show err)) pure
      containsBranchAppNamed name = go
        where
          go (DeclarationBranchApplication ref' caps) =
            headHasLiteral name (declarationReferenceHead ref')
              || any (any go) caps
          go expr = any go (expressionChildren expr)
          headHasLiteral target (IdentifierExpression inner) = headHasLiteral target inner
          headHasLiteral target (LiteralTemplate part) = partHasLiteral target part
          headHasLiteral _ _ = False
          partHasLiteral target (LiteralTemplateLiteral s) = s == target
          partHasLiteral target (LiteralTemplateSequence ps) = any (partHasLiteral target) ps
          partHasLiteral target (LiteralTemplateCoalizedGroup ms) = any (partHasLiteral target) ms
          partHasLiteral target (LiteralTemplateEither l r) = partHasLiteral target l || partHasLiteral target r
          partHasLiteral target (LiteralTemplateOptional p) = partHasLiteral target p
          partHasLiteral _ _ = False
      containsGroupedCapture = go
        where
          go (DeclarationBranchApplication _ caps) = any hasGroup caps
          go expr = any go (expressionChildren expr)
          hasGroup (GroupedBranchCaptures _) = True
          hasGroup (ExpressionBranchCapture e) = go e
          hasGroup (BlockBranchCapture e) = go e

  -- 1. Local syntax publication isolation: grouped [...] isolates arm1's local
  --    syntax rule from arm2 and from outer continuations, whereas an otherwise
  --    identical sequential rule propagates arm1's rule to arm2 — identically
  --    for both parenthesized and unparenthesized multiline block forms.
  mapM_ (\(label, arm1Syntax) -> do
    (_, groupedPubRes) <- rewriteHostFixture
      [ "let rule `fork [(arm1 %(_b1 : Block)); (arm2 %(_e2 : Expr))]` := \"matched\""
      , "rule out := (fork " <> arm1Syntax <> " arm2 (emit_tag \"from_arm1\"))"
      ]
      "out"
    groupedPubExpr <- req ("rewrite grouped fork (" <> label <> ")") groupedPubRes
    assertBool ("grouped fork preserves GroupedBranchCaptures (" <> label <> ")")
      (containsGroupedCapture groupedPubExpr)
    assertBool ("grouped [...] isolates arm1 local syntax rule from arm2 (" <> label <> ")")
      (not (containsBranchAppNamed "emit_tag" groupedPubExpr))

    (_, seqPubRes) <- rewriteHostFixture
      [ "let rule `seq_fork (arm1 %(_b1 : Block)) (arm2 %(_e2 : Expr))` := \"matched\""
      , "rule out := (seq_fork " <> arm1Syntax <> " arm2 (emit_tag \"from_arm1\"))"
      ]
      "out"
    seqPubExpr <- req ("rewrite sequential seq_fork control (" <> label <> ")") seqPubRes
    assertBool ("sequential control propagates arm1 local syntax rule to arm2 (" <> label <> ")")
      (containsBranchAppNamed "emit_tag" seqPubExpr)

    (_, groupedAfterRes) <- rewriteHostFixture
      [ "let rule `fork_after [(arm1 %(_b1 : Block))] %(_after : Expr)` := \"matched\""
      , "rule out := (fork_after " <> arm1Syntax <> " (emit_tag \"after\"))"
      ]
      "out"
    groupedAfterExpr <- req ("rewrite grouped fork_after (" <> label <> ")") groupedAfterRes
    assertBool ("grouped fork_after preserves GroupedBranchCaptures (" <> label <> ")")
      (containsGroupedCapture groupedAfterExpr)
    assertBool ("grouped [...] isolates arm1 local syntax rule from outer post-group capture (" <> label <> ")")
      (not (containsBranchAppNamed "emit_tag" groupedAfterExpr)))
    [ ("parenthesized", "arm1 (let rule `emit_tag %(_v : Any)` := _v)")
    , ("multiline", "arm1\n  let rule `emit_tag %(_v : Any)` := _v\n ")
    ]

  -- 2. Named binding isolation (typed captures prove Stage-3 binding visibility):
  --    pre-group bindings reach BOTH arms, while an arm-local named binding
  --    stays isolated from sibling arms (unlike the sequential control).
  (_, preSharedRes) <- rewriteHostFixture
    [ "let rule `with_pre %(_pre : Any) [(a %(_x := \"ok\")); (b %(_y := \"ok\"))]` := \"matched_both\""
    , "rule out := with_pre (shared := \"ok\") a shared b shared"
    ]
    "out"
  preSharedExpr <- req "pre-group named binding reaches both grouped arms" preSharedRes
  assertBool "with_pre matched with pre-group binding visible in both arms"
    (containsBranchAppNamed "with_pre" preSharedExpr)

  (_, groupedNamedRes) <- rewriteHostFixture
    [ "let rule `pair_grp [(a %(_x : Any)); (b %(_y := \"ok\"))]` := \"leaked\""
    , "rule out := pair_grp a (arm1_only := \"ok\") b arm1_only"
    ]
    "out"
  groupedNamedExpr <- req "rewrite grouped pair_grp" groupedNamedRes
  assertBool "grouped [...] must not propagate arm1 named binding to arm2"
    (not (containsBranchAppNamed "pair_grp" groupedNamedExpr))

  (_, seqNamedRes) <- rewriteHostFixture
    [ "let rule `pair_seq (a %(_x : Any)) (b %(_y := \"ok\"))` := \"propagated\""
    , "rule out := pair_seq a (arm1_only := \"ok\") b arm1_only"
    ]
    "out"
  seqNamedExpr <- req "rewrite sequential pair_seq control" seqNamedRes
  assertBool "sequential control propagates arm1 named binding to arm2"
    (containsBranchAppNamed "pair_seq" seqNamedExpr)

  -- 3. Omitted optional member contributes zero captures and zero effects, and
  --    evaluates cleanly through both branches.
  (scopeOmit, omitRes) <- rewriteHostFixture
    [ "let rule `branch %(_c : Any) [(then %(_t : Expr)); (else %(_e : Expr))?]` := _t"
    , "rule out := branch \"cond\" then \"only_then\""
    ]
    "out"
  omitExpr <- req "rewrite branch without else" omitRes
  assertBool "omitted optional arm retains GroupedBranchCaptures" (containsGroupedCapture omitExpr)
  omitVal <- req "eval branch without else" (executeExpressionInScope scopeOmit omitExpr)
  assertEqual "omitted optional arm returns then capture" (Right "\"only_then\"") (canonicalValueText omitVal)

  (scopeBoth, bothArmsRes) <- rewriteHostFixture
    [ "let rule `branch %(_c : Any) [(then %(_t : Expr)); (else %(_e : Expr))?]` := _e"
    , "rule out := branch \"cond\" then \"t_val\" else \"e_val\""
    ]
    "out"
  bothArmsExpr <- req "rewrite branch with else" bothArmsRes
  bothArmsVal <- req "eval branch with else" (executeExpressionInScope scopeBoth bothArmsExpr)
  assertEqual "present optional arm returns else capture" (Right "\"e_val\"") (canonicalValueText bothArmsVal)

  -- 4. Nested coalized capture groups preserve exact entry scopes at every depth.
  (_, nestedPosRes) <- rewriteHostFixture
    [ "let rule `nest %(_a : Any) [(arm1 %(_b : Any) [(sub1 %(_c : Any)); (sub2 %(_d : Any))] %(_e := (\"A\"; \"B\"))); (arm2 %(_f := \"A\"))] %(_g := \"A\")` := \"ok\""
    , "rule out := nest (vA := \"A\") arm1 (vB := \"B\") sub1 (vC := \"C\") sub2 (vD := \"D\") (vA; vB) arm2 vA vA"
    ]
    "out"
  nestedPosExpr <- req "rewrite nested positive control" nestedPosRes
  assertBool "nested group sees vA+vB in _e, vA in _f, and vA in _g"
    (containsBranchAppNamed "nest" nestedPosExpr)

  -- Negative controls for nested group isolation:
  -- _e must not see vC from inner sub1; _f must not see vB from arm1; _g must not see vB from arm1.
  (_, nestedNegE) <- rewriteHostFixture
    [ "let rule `nest %(_a : Any) [(arm1 %(_b : Any) [(sub1 %(_c : Any)); (sub2 %(_d : Any))] %(_e := \"C\")); (arm2 %(_f : Any))] %(_g : Any)` := \"leaked\""
    , "rule out := nest (vA := \"A\") arm1 (vB := \"B\") sub1 (vC := \"C\") sub2 (vD := \"D\") vC arm2 vA vA"
    ]
    "out"
  nestedNegEExpr <- req "rewrite nested negative _e" nestedNegE
  assertBool "nested _e must not see inner sub1 binding vC"
    (not (containsBranchAppNamed "nest" nestedNegEExpr))

  (_, nestedNegF) <- rewriteHostFixture
    [ "let rule `nest %(_a : Any) [(arm1 %(_b : Any) [(sub1 %(_c : Any)); (sub2 %(_d : Any))] %(_e : Any)); (arm2 %(_f := \"B\"))] %(_g : Any)` := \"leaked\""
    , "rule out := nest (vA := \"A\") arm1 (vB := \"B\") sub1 (vC := \"C\") sub2 (vD := \"D\") vB arm2 vB vA"
    ]
    "out"
  nestedNegFExpr <- req "rewrite nested negative _f" nestedNegF
  assertBool "nested arm2 must not see arm1 binding vB"
    (not (containsBranchAppNamed "nest" nestedNegFExpr))

  (_, nestedNegG) <- rewriteHostFixture
    [ "let rule `nest %(_a : Any) [(arm1 %(_b : Any) [(sub1 %(_c : Any)); (sub2 %(_d : Any))] %(_e : Any)); (arm2 %(_f : Any))] %(_g := \"B\")` := \"leaked\""
    , "rule out := nest (vA := \"A\") arm1 (vB := \"B\") sub1 (vC := \"C\") sub2 (vD := \"D\") vB arm2 vA vB"
    ]
    "out"
  nestedNegGExpr <- req "rewrite nested negative _g" nestedNegG
  assertBool "nested post-group _g must not see arm1 binding vB"
    (not (containsBranchAppNamed "nest" nestedNegGExpr))

  -- 5. Rejected candidate inside a grouped rule rolls back cleanly and falls
  --    back to the next candidate without leaking arm1's bindings.
  (scopeRej, rejectedFallbackRes) <- rewriteHostFixture
    [ "let rule `pick [(a %(_x : Any)); (b %(_y := \"exact_only\"))]` := \"wrong_branch\""
    , "let rule `pick [(a %(_x : Any)); (b %(_y : Any))]` := _y"
    , "rule out := pick a (leaked := \"nope\") b \"fallback_ok\""
    ]
    "out"
  rejectedFallbackExpr <- req "rewrite rejected grouped candidate fallback" rejectedFallbackRes
  rejectedFallbackVal <- req "eval rejected grouped candidate fallback"
    (executeExpressionInScope scopeRej rejectedFallbackExpr)
  assertEqual "fallback grouped candidate returns arm2"
    (Right "\"fallback_ok\"") (canonicalValueText rejectedFallbackVal)

  -- 6. Forward wake is visible to BOTH grouped arms (rebasing both csContinuation
  --    and csGroupEntries), while an arm1-local declaration never wakes arm2.
  (scopeWake, forwardWakeRes) <- rewriteHostFixture
    [ "let rule `pair [(first_arm %(_a : Any)); (second_arm %(_b : Any))]` := (_a; _b)"
    , "rule out := pair first_arm (later_op \"one\") second_arm (later_op \"two\")"
    , "let rule `later_op %(_x : Any)` := _x"
    ]
    "out"
  forwardWakeExpr <- req "rewrite forward wake across grouped arms" forwardWakeRes
  forwardWakeVal <- req "eval forward wake across grouped arms"
    (executeExpressionInScope scopeWake forwardWakeExpr)
  fw0 <- req "forwardWake@0" (accessValues forwardWakeVal (naturalValue 0))
  fw1 <- req "forwardWake@1" (accessValues forwardWakeVal (naturalValue 1))
  assertEqual "first_arm sees forward let rule" (Right "\"one\"") (canonicalValueText fw0)
  assertEqual "second_arm sees forward let rule" (Right "\"two\"") (canonicalValueText fw1)

  -- 7. do ... yield ... forwarding and independent per-arm block admission:
  --    two sibling Block arms may each declare `x` without colliding, while a
  --    collision within one arm is rejected at admission.
  (scopeFwd, forwardDoRes) <- rewriteHostFixture
    [ "let rule `fwd_arm [(left %(_b : Block) %(_e : Expr)); (right %(_r : Expr))]` := ((() -> Any) (do _b yield _e)) ()"
    , "let rule base_val := \"forwarded_ok\""
    , "rule out := fwd_arm left (rule y := base_val) y right \"unused\""
    ]
    "out"
  forwardDoExpr <- req "rewrite grouped do ... yield ... forwarding" forwardDoRes
  forwardDoVal <- req "eval grouped do ... yield ... forwarding"
    (executeExpressionInScope scopeFwd forwardDoExpr)
  assertEqual "forwarded grouped arm evaluates to expected value"
    (Right "\"forwarded_ok\"") (canonicalValueText forwardDoVal)

  mapM_ (\(label, okBody, badBody) -> do
    (scopePerArm, perArmBlockRes) <- rewriteHostFixture
      [ "let rule `two_blocks [(left %(_b1 : Block)); (right %(_b2 : Block))]` := \"admitted_ok\""
      , "rule out := (" <> okBody <> ")"
      ]
      "out"
    perArmBlockExpr <- req ("rewrite independent sibling Block arms (" <> label <> ")") perArmBlockRes
    perArmBlockVal <- req ("eval independent sibling Block arms (" <> label <> ")")
      (executeExpressionInScope scopePerArm perArmBlockExpr)
    assertEqual ("independent sibling block arms succeed (" <> label <> ")")
      (Right "\"admitted_ok\"") (canonicalValueText perArmBlockVal)

    (_, collidingArmRes) <- rewriteHostFixture
      [ "let rule `two_blocks [(left %(_b1 : Block)); (right %(_b2 : Block))]` := \"bad\""
      , "rule out := (" <> badBody <> ")"
      ]
      "out"
    case collidingArmRes of
      Left (DeclarationAdmissionFailure _) -> pure ()
      other -> assertFailure
        ("intra-arm duplicate declaration must fail admission (" <> label <> "), got: " <> show (fmap (const "expr") other)))
    [ ( "parenthesized"
      , "two_blocks left (x := \"a\") right (x := \"b\")"
      , "two_blocks left (x := \"a\"; x := \"b\") right (y := \"c\")"
      )
    , ( "multiline"
      , "two_blocks left\n  x := \"a\"\n  right\n  x := \"b\""
      , "two_blocks left\n  x := \"a\"\n  x := \"b\"\n  right\n  y := \"c\""
      )
    ]

  -- 8. Parentheses transparency + identifier application precedence:
  --    ordinary single-identifier calls stay inside horizontal phrases rather
  --    than stealing lower-precedence infix operators (`f x | y`, `f x,`).
  (scopePrec, precBareRes) <- rewriteHostFixture
    [ "let rule wrap := (Any -> Any) (do yield it)"
    , "rule out := wrap \"a\" | \"b\""
    ]
    "out"
  precBareExpr <- req "rewrite wrap \"a\" | \"b\"" precBareRes
  (scopePrecParen, precParenRes) <- rewriteHostFixture
    [ "let rule wrap := (Any -> Any) (do yield it)"
    , "rule out := (wrap \"a\" | \"b\")"
    ]
    "out"
  precParenExpr <- req "rewrite (wrap \"a\" | \"b\")" precParenRes
  assertEqual "parentheses do not change rewriting of wrap \"a\" | \"b\""
    precBareExpr precParenExpr
  precBareVal <- req "eval wrap \"a\" | \"b\"" (executeExpressionInScope scopePrec precBareExpr)
  precParenVal <- req "eval (wrap \"a\" | \"b\")" (executeExpressionInScope scopePrecParen precParenExpr)
  assertBool "wrap \"a\" | \"b\" equals (wrap \"a\") | \"b\" identically with or without parens"
    (valuesProveEqual precBareVal precParenVal)

-- | Regression test for 'rebaseCandidateState': when a function signature
-- @(x : Tag -> ForwardType)@ is blocked on a forward @let ForwardType@ while
-- an inner multi-capture rule evaluates capture 0 (@x@, recording a blocked
-- observation in @csCompleted@) and suspends inside capture 1 on @ForwardType@,
-- waking @ForwardType@ must refresh capture 0 in @csCompleted@ after
-- @ApplyArgFrame@ rebases @x@ into scope so branch 0 settles instead of
-- falling through to a competing branch 1 or rejecting.
testCaptureFrameRebaseRefreshesCompletedCaptures :: IO ()
testCaptureFrameRebaseRefreshesCompletedCaptures = do
  let req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
      preamble =
        [ "Tag := \"ok\" | \"no\""
        , "rule `pick %Tag [(first %(Expr)); (second %(Expr))?]` := (((Tag; [Expr; Expr]) | (Tag; [Expr])) -> Any) (do yield \"branch0\")"
        , "rule `only_two %Tag first %(Expr) second %(Expr)` := ((Tag; Expr; Expr) -> Any) (do yield \"matched\")"
        , "rule `hold_fwd %ForwardType` := (ForwardType -> Any) (do yield \"held\")"
        ]
  -- 1a. CaptureFrame rebase: capture 1 (`hold_fwd "x"`) suspends on ForwardType
  --     inside CaptureFrame while capture 0 (`_t`) sits blocked in csCompleted.
  --     Waking ForwardType rebases ApplyArgFrame and CaptureFrame so branch 0 wins.
  (scTwo, rwTwoRes) <- rewriteHostFixture
    ( preamble
        <> [ "f := (_t : Tag -> ForwardType) (do yield pick _t first (hold_fwd \"x\") second \"b\")"
           , "let ForwardType := Any"
           ]
    )
    "f \"ok\""
  rwTwo <- req "rewrite two-branch CaptureFrame rebase" rwTwoRes
  assertBool ("two-branch CaptureFrame rebase selected branch 0; got: " <> show rwTwo)
    (not (containsIdentifier "second" rwTwo))
  valTwo <- req "eval two-branch CaptureFrame rebase" (executeExpressionInScope scTwo rwTwo)
  assertEqual "two-branch CaptureFrame rebase evaluates cleanly" "\"branch0\""
    =<< req "render two-branch CaptureFrame rebase" (canonicalValueText valTwo)

  -- 1b. Settlement-time rebased HoldingPreparedCandidate: capture 1 finishes
  --     immediately so branch 0 suspends at HoldingPreparedCandidate on `_t`
  --     under an ApplyArgFrame blocked on ForwardType; settling after
  --     ForwardType publishes must advance branch 0 via the rebased scope.
  (scSettle, rwSettleRes) <- rewriteHostFixture
    ( preamble
        <> [ "f := (_t : Tag -> ForwardType) (do yield pick _t first \"a\" second \"b\")"
           , "let ForwardType := Any"
           ]
    )
    "f \"ok\""
  rwSettle <- req "rewrite two-branch settlement rebase" rwSettleRes
  assertBool ("two-branch settlement rebase selected branch 0; got: " <> show rwSettle)
    (not (containsIdentifier "second" rwSettle))
  valSettle <- req "eval two-branch settlement rebase" (executeExpressionInScope scSettle rwSettle)
  assertEqual "two-branch settlement rebase evaluates cleanly" "\"branch0\""
    =<< req "render two-branch settlement rebase" (canonicalValueText valSettle)

  -- 2. Single-branch rule (no competing fallback): must settle cleanly after
  --    ForwardType wakes rather than rejecting with stale blocker on _t.
  (scOne, rwOneRes) <- rewriteHostFixture
    ( preamble
        <> [ "g := (_t : Tag -> ForwardType) (do yield only_two _t first (hold_fwd \"x\") second \"b\")"
           , "let ForwardType := Any"
           ]
    )
    "g \"ok\""
  rwOne <- req "rewrite single-branch rebase" rwOneRes
  assertBool "single-branch rule matched without leaving 'second' unresolved"
    (not (containsIdentifier "second" rwOne))
  valOne <- req "eval single-branch rebase" (executeExpressionInScope scOne rwOne)
  assertEqual "single-branch rebase evaluates cleanly" "\"matched\""
    =<< req "render single-branch rebase" (canonicalValueText valOne)

  -- 3. Negative control: when capture 0 genuinely remains unbound (never
  --    provided by ApplyArgFrame), only_two must NOT falsely accept.
  (_, rwNegRes) <- rewriteHostFixture
    ( preamble
        <> [ "h := (_t : Tag -> ForwardType) (do yield only_two missing_tag first (hold_fwd \"x\") second \"b\")"
           , "let ForwardType := Any"
           ]
    )
    "h \"ok\""
  case rwNegRes of
    Left _ -> pure ()
    Right rwNeg -> assertBool "negative control must not match only_two with missing_tag"
      (containsIdentifier "only_two" rwNeg)
  where
    containsIdentifier target = go
      where
        go expr = case expr of
          IdentifierReference s -> s == ident target
          _ -> any go (expressionChildren expr)

pr3eConditionalAndRefinementTests :: TestTree
pr3eConditionalAndRefinementTests =
  testGroup "PR 3E mixed value & lazy syntax rule invocation (if) with branch refinement"
    [ testCase "concrete branching, missing else, laziness, and non-Boolean rejection" $ do
        assertEqual "if true skips failing else arm" "7"
          =<< evalIf [] "if true then 7 else (1 + \"bad\")"
        assertEqual "if false skips failing then arm" "9"
          =<< evalIf [] "if false then (1 + \"bad\") else 9"
        assertEqual "if false without else yields unit" "()"
          =<< evalIf [] "if false then (1 + \"bad\")"
        assertEqual "if true without else evaluates then" "7"
          =<< evalIf [] "if true then 7"
        assertEqual "nested if stays lazy on every unselected arm" "4"
          =<< evalIf [] "if true then (if false then (1 + \"bad\") else 4) else (1 + \"bad\")"
        (scFailArm, rwFailArmRes) <- rewriteHostFixture ifPreamble "if true then (1 ~> from 5 up) else 9"
        rwFailArm <- req "rewrite selected failing arm" rwFailArmRes
        case executeExpressionInScope scFailArm rwFailArm of
          Left (AtlasMapFederationOperationRefuted _) -> pure ()
          other -> assertFailure ("expected specification failure on selected arm, got: " <> show (fmap (const "val") other))
        (scNonBool, nonBoolRes) <- rewriteHostFixture ifPreamble "if 1 then 2 else 3"
        case nonBoolRes of
          Left _ -> pure ()
          Right rw -> case executeExpressionInScope scNonBool rw of
            Left _ -> pure ()
            Right val -> assertFailure ("expected non-Boolean if condition to be rejected, got: " <> show (canonicalValueText val))
        case runEval rootEvaluationIdentity hostScope
            (evaluateConditionalCall
              (makeFlatAtlasMap
                [ naturalValue 1
                , coalizeValue (makeFlatAtlasMap
                    [ makeSyntaxExpressionValue hostScope (natural 2)
                    , makeSyntaxExpressionValue hostScope (natural 3)
                    ])
                ])) of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          other -> assertFailure ("expected NoApplicableFunctionAlternative from if_body on non-Boolean, got: " <> show (fmap (const "val") other))
    , testCase "condition-local inline bindings, faithful equality, isolation, and single evaluation" $ do
        assertEqual "comparison operand inline binding visible in else" "2"
          =<< evalIf [] "if 1 >= (next := 2) then 1 else next"
        assertEqual "payload access with inline binding visible in then" "2"
          =<< evalIf [] "if (next := 2)@1 = 2 then next else 0"
        assertEqual "named value equality stays distinct from bare payload" "0"
          =<< evalIf [] "if (next := 2) = 2 then next else 0"
        assertEqual "tagged wrapper equality stays distinct from bare payload" "\"neq\""
          =<< evalIf [] "if (Just := 1) = 1 then \"eq\" else \"neq\""
        (scLeak, rwLeakRes) <- rewriteHostFixture
          (ifPreamble <> ["x := if 1 >= (next := 2) then 1 else next"])
          "next"
        case rwLeakRes of
          Left _ -> pure ()
          Right rwLeak -> case executeExpressionInScope scLeak rwLeak of
            Left (UnknownIdentifier "next") -> pure ()
            other -> assertFailure ("expected next to stay local to if, got: " <> show (fmap (const "val") other))
        condCount <- newIORef (0 :: Int)
        let bumpBody = makePrimitiveFunctionBody ConditionalBody Nothing (\_ ->
              unsafePerformIO $ do
                atomicModifyIORef' condCount (\n -> (n + 1, ()))
                pure (Right (booleanValue True)))
            bumpRaw = evaluatedDependentDeclaration "bump_raw" bumpBody
            boolTyExpr = EitherType (Equality (natural 0) (natural 1)) (Equality (natural 0) (natural 0))
            bumpFnExpr = FunctionApplication (FunctionTypeExpression (AtlasMap []) boolTyExpr) (ref "bump_raw")
        (scCount, rwCountRes) <- rewriteHostFixture
          (ifPreamble <> ["check_once := (_f : (() -> Bool) -> Any) (do yield if _f () then 10 else 20)"])
          "check_once"
        rwCount <- req "rewrite counted condition fixture" rwCountRes
        checkOnceVal <- req "eval check_once" (executeExpressionInScope scCount rwCount)
        let scopeWithBump = extendDependentDeclarations
              [ evaluatedDependentDeclaration "check_once_fn" checkOnceVal
              , bumpRaw
              ] scCount
        writeIORef condCount 0
        valCount <- req "eval counted condition fixture"
          (evaluateExpressionInScope scopeWithBump (FunctionApplication (ref "check_once_fn") bumpFnExpr) >>= canonicalValueText)
        finalCount <- readIORef condCount
        assertEqual "counted if evaluates to then arm" "10" valCount
        assertEqual "condition is evaluated exactly once during execution" 1 finalCount
    , testCase "branch type refinement on x > 10" $ do
        let checkDecl =
              [ "let check := (x? : Nat -> Any) (do yield if x > 10 then (x ~> from 11 up) else (x ~> from 0 to 10))" ]
        expected15 <- evalIfVal [] "15 ~> from 11 up"
        assertBool "if x > 10 refines then arm to from 11 up"
          . valuesProveEqual expected15 =<< evalIfVal checkDecl "check 15"
        expected5 <- evalIfVal [] "5 ~> from 0 to 10"
        assertBool "if x > 10 refines else arm to from 0 to 10 (interior)"
          . valuesProveEqual expected5 =<< evalIfVal checkDecl "check 5"
        expected10 <- evalIfVal [] "10 ~> from 0 to 10"
        assertBool "if x > 10 refines else arm to from 0 to 10 (boundary x = 10)"
          . valuesProveEqual expected10 =<< evalIfVal checkDecl "check 10"
    , testCase "dead-branch pruning under nested if" $
        assertEqual "dead-branch pruning under nested if skips impossible failing arm" "42"
          =<< evalIf
            [ "let prune := (_x : Nat -> Any) (do yield if _x > 10 then (if _x > 5 then 42 else (0 < \"nope\")) else 0)" ]
            "prune 15"
    , testCase "nested boolean if condition refines outer branches" $ do
        let nestedDecl =
              [ "let nested := (_x : Nat -> Any) (do yield if (if _x > 10 then true else false) then (_x ~> from 11 up) else (_x ~> from 0 to 10))" ]
        expected12 <- evalIfVal [] "12 ~> from 11 up"
        assertBool "nested boolean if condition refines outer branches"
          . valuesProveEqual expected12 =<< evalIfVal nestedDecl "nested 12"
        expected3 <- evalIfVal [] "3 ~> from 0 to 10"
        assertBool "nested boolean if condition refines outer else branch"
          . valuesProveEqual expected3 =<< evalIfVal nestedDecl "nested 3"
    , testCase "cross-variable nested boolean if refines (x > 10) or (y < 10)" $ do
        let crossDecl =
              [ "let cross := (_x : Nat; _y : Nat -> Any) (do yield if (if _x > 10 then true else (_y < 10)) then (if _x <= 10 then (_y ~> from 0 to 9) else (_x ~> from 11 up)) else ((_x ~> from 0 to 10); (_y ~> from 10 up)))" ]
        expected15 <- evalIfVal [] "15 ~> from 11 up"
        assertBool "cross (15; 20) takes x > 10 branch"
          . valuesProveEqual expected15 =<< evalIfVal crossDecl "cross (15; 20)"
        expected4 <- evalIfVal [] "4 ~> from 0 to 9"
        assertBool "cross (5; 4) refines y to from 0 to 9 via (x > 10) or (y < 10) and x <= 10"
          . valuesProveEqual expected4 =<< evalIfVal crossDecl "cross (5; 4)"
        assertEqual "cross (3; 12) takes else branch with x : from 0 to 10 and y : from 10 up" "3"
          =<< evalIf crossDecl "(cross (3; 12))@0 + 0"
        assertEqual "cross (3; 12) second component is 12" "12"
          =<< evalIf crossDecl "(cross (3; 12))@1 + 0"
    , testCase "over-tightening control and optional value/name arms" $ do
        (scOverTight, rwOverTightRes) <- rewriteHostFixture
          (ifPreamble <> ["let tight := (_x : Nat -> Any) (do yield if _x > 10 then (_x ~> from 12 up) else (_x ~> from 0 to 10))"])
          "tight 11"
        case rwOverTightRes of
          Left _ -> pure ()
          Right rwOverTight -> case executeExpressionInScope scOverTight rwOverTight of
            Left (AtlasMapFederationOperationRefuted _) -> pure ()
            other -> assertFailure ("expected over-tight x ~> from 12 up at x=11 to fail, got: " <> show (fmap (const "val") other))
        (scOptT, rwOptTRes) <- rewriteHostFixture
          (ifPreamble <> ["let opt := (_b : Bool -> Nat?) (do yield if _b then 5 else ())"])
          "opt true"
        rwOptT <- req "rewrite opt true" rwOptTRes
        optTVal <- req "eval opt true" (executeExpressionInScope scOptT rwOptT)
        assertBool "if true produces Just 5" (valuesProveEqual optTVal (justValue (naturalValue 5)))
        (scOptF, rwOptFRes) <- rewriteHostFixture
          (ifPreamble <> ["let opt := (_b : Bool -> Nat?) (do yield if _b then 5 else ())"])
          "opt false"
        rwOptF <- req "rewrite opt false" rwOptFRes
        optFVal <- req "eval opt false" (executeExpressionInScope scOptF rwOptF)
        assertBool "if false produces Nothing" (valuesProveEqual optFVal nothingValue)
        assertEqual "if preserves optional-name declaration arm" "a? : 5"
          =<< evalIf [] "if true then (a? := 5) else (a? := 0)"
    , testCase "recursive factorial settles in Stage 3 and executes in Stage 4" $
        assertEqual "recursive factorial via if evaluates to 120" "120"
          =<< evalIf
            [ "let fact := (_n : Nat -> Nat) (do yield if _n = 0 then 1 else _n * fact (_n - 1))" ]
            "fact 5"
    , testCase "renamed rules, qualified calls, and forwarding rules" $ do
        assertEqual "renamed rule with unnamed slots (2 arms)" "10"
          =<< evalIf
            [ "rule `when %Bool [(yes %(Expr)); (no %(Expr))?]` := (((Bool; [Expr; Expr]) | (Bool; [Expr])) -> Any) if_body" ]
            "when true yes 10 no (1 + \"bad\")"
        assertEqual "renamed rule with unnamed slots (1 arm false -> ())" "()"
          =<< evalIf
            [ "rule `when %Bool [(yes %(Expr)); (no %(Expr))?]` := (((Bool; [Expr; Expr]) | (Bool; [Expr])) -> Any) if_body" ]
            "when false yes (1 + \"bad\")"
        assertEqual "renamed rule with named private slots" "22"
          =<< evalIf
            [ "rule `choose %(_c : Bool) [(first %(_t : Expr)); (second %(_e : Expr))?]` := (((Bool; [Expr; Expr]) | (Bool; [Expr])) -> Any) if_body" ]
            "choose false first (1 + \"bad\") second 22"
        assertEqual "qualified provider@(if ...) stays lazy and resolves in caller scope" "99"
          =<< evalIf
            [ "rule caller_v := 99"
            , "prov := ((() -> Any) (do rule `if %Bool [(then %(Expr)); (else %(Expr))?]` := (((Bool; [Expr; Expr]) | (Bool; [Expr])) -> Any) if_body; yield this)) ()"
            ]
            "prov@(if true then caller_v else (1 + \"bad\"))"
        assertEqual "forwarding rule preserves condition-local inline bindings" "2"
          =<< evalIf
            [ "rule `my_if %(_c : Bool) [(then %(_t : Expr)); (else %(_e : Expr))?]` := if _c then _t else _e" ]
            "my_if (1 >= (next := 2)) then 1 else next"
        let mixedScopeDecls =
              [ "definer_mod := ((() -> Any) (do rule fallback := \"definer_val\"; rule `with_default %(_c : Bool) then %(_t : Expr)` := if _c then _t else fallback; yield this)) ()"
              , "rule fallback := \"caller_shadow\""
              , "rule caller_x := \"caller_val\""
              ]
        assertEqual "mixed-scope forwarding evaluates then in caller scope"
          "\"caller_val\""
          =<< evalIf mixedScopeDecls "definer_mod@(with_default true then caller_x)"
        assertEqual "mixed-scope forwarding evaluates else in definer scope"
          "\"definer_val\""
          =<< evalIf mixedScopeDecls "definer_mod@(with_default false then caller_x)"
    ]
  where
    req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
    ifPreamble =
      [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
      , "false := (0 = 1)"
      , "true := (0 = 0)"
      , "Bool := false | true"
      , "_Direction := $up | $down"
      , "let `from %Int (to %IntLimit | %_Direction)` := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> ValuedRange) from_body"
      , "let Nat := from 0 up"
      , "let NatLimit := from 0 to Infinity"
      , "let Int := [Nat; $Complement?]"
      , "let IntLimit := [NatLimit; $Complement?]"
      , "rule `if %Bool [(then %(Expr)); (else %(Expr))?]` := (((Bool; [Expr; Expr]) | (Bool; [Expr])) -> Any) if_body"
      ]
    evalIfVal extraDecls exprSrc = do
      (sc, rwRes) <- rewriteHostFixture (ifPreamble <> extraDecls) exprSrc
      rw <- req ("rewrite " <> exprSrc) rwRes
      req ("eval " <> exprSrc) (executeExpressionInScope sc rw)
    evalIf extraDecls exprSrc = do
      val <- evalIfVal extraDecls exprSrc
      req ("render " <> exprSrc) (canonicalValueText val)

pr3fFunAndCoalizedCollectionTests :: TestTree
pr3fFunAndCoalizedCollectionTests =
  testGroup "PR 3F fun_body and coalized stdlib collections"
    [ testCase "fun_body scalar, inline factorial, renamed rule, and productive prefix access" $ do
        assertEqual "fun 5 evaluates to 5" "5"
          =<< evalFunText [] "fun 5"
        natVal <- evalFunVal [] "Nat"
        specFiveNat <- evalFunVal [] "5 ~> Nat"
        funSpecForward <- evalFunVal [] "(fun 5) ~> Nat"
        funSpecReverse <- evalFunVal [] "Nat <~ (fun 5)"
        assertBool "fun 5 specifies into Nat identically to 5 ~> Nat"
          (valuesProveEqual funSpecForward specFiveNat)
        assertBool "fun 5 reverse specifies from Nat identically to 5 ~> Nat"
          (valuesProveEqual funSpecReverse specFiveNat)
        assertEqual "(fun 5) ~> Nat is a subfederation of Nat" (DecisionProved ())
          (decideValueSubfederation funSpecForward natVal)
        assertEqual "fun 5 works as an optional named argument" "6"
          =<< evalFunText
            [ "apply := ({value? : Nat} -> Nat) (do yield value + 1)" ]
            "apply (fun 5)"
        assertEqual "inline fun factorial uses _this 1 inside nested do block" "720"
          =<< evalFunText
            [ "inlineFact := fun (({n? : Int} -> Int) (do yield if n = 0 then 1 else n * (_this 1) (n - 1)))" ]
            "inlineFact 6"
        assertEqual "nested do inside fun keeps _this 0 as the do block" "()"
          =<< evalFunText
            [ "f := fun (({n? : Int} -> Any) (do yield this))" ]
            "f 0"
        assertEqual "productive recursive string concatenation unfolds finitely (from 0 to 5)" "\"hi:hi:\""
          =<< evalFunText
            [ "name := fun (\"hi:\", this)" ]
            "name@(from 0 to 5)"
        assertEqual "productive recursive string concatenation unfolds finitely (0..5)" "\"hi:hi\""
          =<< evalFunText
            [ "name := fun (\"hi:\", this)" ]
            "name@(0..5)"
        assertEqual "productive let recursive string concatenation unfolds without forcing in Stage 3" "\"hi:hi:\""
          =<< evalFunText
            [ "let name := (\"hi:\", name)" ]
            "name@(from 0 to 5)"
        expectedOnes <- evalFunVal [] "(1; 1; 1; 1)"
        assertBool "productive recursive numeric concatenation unfolds finitely"
          . valuesProveEqual expectedOnes
          =<< evalFunVal [ "vals := fun (1, this)" ] "vals@(from 0 to 3)"
        expectedAlt <- evalFunVal [] "(1; 2; 1; 2; 1; 2)"
        assertBool "productive recursive semicolon sequence unfolds finitely"
          . valuesProveEqual expectedAlt
          =<< evalFunVal [ "vals := fun (1; 2; this)" ] "vals@(from 0 to 5)"
        assertBool "renamed fun_body rule preserves productive prefix access"
          . valuesProveEqual expectedOnes
          =<< evalFunVal
            [ "rule `fix %(Expr)` := ((&_e :: Expr) -> (fun_type _e)) fun_body"
            , "vals := fix (1, this)"
            ]
            "vals@(from 0 to 3)"
        assertEqual "indirect dependent signature attaches fun_body cleanly" "720"
          =<< evalFunText
            [ "sig := ((&_e :: Expr) -> (fun_type _e))"
            , "rule `fix %(Expr)` := sig fun_body"
            , "inlineFact := fix (({n? : Int} -> Int) (do yield if n = 0 then 1 else n * (_this 1) (n - 1)))"
            ]
            "inlineFact 6"
        anyVal <- evalFunVal [] "Any"
        assertBool "fun_type on abstract Expr returns Any"
          . valuesProveEqual anyVal =<< evalFunVal [] "fun_type Expr"
        intToIntSig <- evalFunVal [] "({n? : Int} -> Int)"
        factVal <- evalFunVal [] "fun (({n? : Int} -> Int) (do yield if n = 0 then 1 else n * (_this 1) (n - 1)))"
        assertEqual "fun with attached signature preserves function contract" (DecisionProved ())
          (decideValueSubfederation factVal intToIntSig)
        funInnerSpec <- evalFunVal [] "fun (5 ~> Nat)"
        assertBool "fun with explicit specification validates target contract"
          (valuesProveEqual funInnerSpec specFiveNat)
        assertEqual "fun (5 ~> Nat) is a subfederation of Nat" (DecisionProved ())
          (decideValueSubfederation funInnerSpec natVal)
        fnA <- evalFunVal [] "(&T? -> Any) (do yield [fun (() | (T; this))])"
        fnB <- evalFunVal [] "(&T? -> Any) (do yield [fun (() | (T; this))])"
        assertBool "closure over fun_body treats fun's this as local and proves structural equality"
          (valuesProveEqual fnA fnB)
    , testCase "coalized List, InhabitedList, Stream, and Collection access, membership, and subfederation" $ do
        intVal <- evalFunVal [] "Int"
        listIntVal <- evalFunVal [] "List Int"
        streamIntVal <- evalFunVal [] "Stream Int"
        listNatVal <- evalFunVal [] "List Nat"
        streamNatVal <- evalFunVal [] "Stream Nat"
        inhabitedListIntVal <- evalFunVal [] "InhabitedList Int"
        collectionIntVal <- evalFunVal [] "Collection Int"
        assertBool "(List Int)@0 reaches element type Int through CoalizationForm"
          . valuesProveEqual intVal =<< evalFunVal [] "(List Int)@0"
        assertBool "(Stream Int)@0 reaches element type Int through CoalizationForm"
          . valuesProveEqual intVal =<< evalFunVal [] "(Stream Int)@0"
        assertBool "(List Int)@(range 0 up) preserves outer coalized List Int"
          . valuesProveEqual listIntVal =<< evalFunVal [] "(List Int)@(range 0 up)"
        assertBool "(Stream Int)@(range 0 up) preserves outer coalized Stream Int"
          . valuesProveEqual streamIntVal =<< evalFunVal [] "(Stream Int)@(range 0 up)"
        assertEqual "List Nat of List Int" (DecisionProved ())
          (decideValueSubfederation listNatVal listIntVal)
        assertEqual "Stream Nat of Stream Int" (DecisionProved ())
          (decideValueSubfederation streamNatVal streamIntVal)
        assertEqual "List Int of Collection Int" (DecisionProved ())
          (decideValueSubfederation listIntVal collectionIntVal)
        assertEqual "Stream Int of Collection Int" (DecisionProved ())
          (decideValueSubfederation streamIntVal collectionIntVal)
        assertEqual "() of List Int" (DecisionProved ())
          . (`decideValueSubfederation` listIntVal) =<< evalFunVal [] "()"
        assertEqual "(1; 2) of List Int" (DecisionProved ())
          . (`decideValueSubfederation` listIntVal) =<< evalFunVal [] "(1; 2)"
        assertEqual "[1; 2] of List Int" (DecisionProved ())
          . (`decideValueSubfederation` listIntVal) =<< evalFunVal [] "[1; 2]"
        assertEqual "(\"bad\") of List Int is refuted" DecisionRefuted
          . (`decideValueSubfederation` listIntVal) =<< evalFunVal [] "\"bad\""
        assertEqual "(1; (2; 3)) of InhabitedList Int" (DecisionProved ())
          . (`decideValueSubfederation` inhabitedListIntVal) =<< evalFunVal [] "(1; (2; 3))"
        assertEqual "() of InhabitedList Int is refuted" DecisionRefuted
          . (`decideValueSubfederation` inhabitedListIntVal) =<< evalFunVal [] "()"
        assertEqual "fun (1; this) of Stream Int" (DecisionProved ())
          . (`decideValueSubfederation` streamIntVal) =<< evalFunVal [] "fun (1; this)"
        assertEqual "(1; 2) of Stream Int is refuted" DecisionRefuted
          . (`decideValueSubfederation` streamIntVal) =<< evalFunVal [] "(1; 2)"
        assertEqual "finite prefix access on specified Stream terminates lazily" "1"
          =<< evalFunText
            [ "s := ((fun (1; this)) ~> Stream Int)" ]
            "s@0"
        (scBadStream, rwBadStreamRes) <- rewriteHostFixture funCollectionPreamble
          "((fun (\"bad\"; this)) ~> Stream Int)@0"
        rwBadStream <- req "rewrite bad stream" rwBadStreamRes
        case executeExpressionInScope scBadStream rwBadStream of
          Left _ -> pure ()
          Right val -> assertFailure ("expected invalid stream element to fail on demand, got: " <> show (canonicalValueText val))
    , testCase "Str = List Char, InhabitedStr = InhabitedList Char, and List Str" $ do
        strVal <- evalFunVal [] "Str"
        listCharVal <- evalFunVal [] "List Char"
        inhabitedStrVal <- evalFunVal [] "InhabitedStr"
        inhabitedListCharVal <- evalFunVal [] "InhabitedList Char"
        listStrVal <- evalFunVal [] "List Str"
        assertBool "Str equals List Char" (valuesProveEqual strVal listCharVal)
        assertBool "InhabitedStr equals InhabitedList Char"
          (valuesProveEqual inhabitedStrVal inhabitedListCharVal)
        assertEqual "\"hello\" of Str" (DecisionProved ())
          . (`decideValueSubfederation` strVal) =<< evalFunVal [] "\"hello\""
        assertEqual "\"\" of Str" (DecisionProved ())
          . (`decideValueSubfederation` strVal) =<< evalFunVal [] "\"\""
        assertEqual "\"a\" of InhabitedStr" (DecisionProved ())
          . (`decideValueSubfederation` inhabitedStrVal) =<< evalFunVal [] "\"a\""
        assertEqual "\"abc\" of InhabitedStr" (DecisionProved ())
          . (`decideValueSubfederation` inhabitedStrVal) =<< evalFunVal [] "\"abc\""
        assertEqual "\"\" of InhabitedStr is refuted" DecisionRefuted
          . (`decideValueSubfederation` inhabitedStrVal) =<< evalFunVal [] "\"\""
        assertEqual "(\"ab\"; \"cd\") of List Str" (DecisionProved ())
          . (`decideValueSubfederation` listStrVal) =<< evalFunVal [] "(\"ab\"; \"cd\")"
        assertEqual "(\"ab\"; 1) of List Str is refuted" DecisionRefuted
          . (`decideValueSubfederation` listStrVal) =<< evalFunVal [] "(\"ab\"; 1)"
        assertEqual "List Str preserves first string element" "\"ab\""
          =<< evalFunText ["xs := ((\"ab\"; \"cd\") ~> List Str)"] "xs@0"
        assertEqual "List Str preserves second string element" "\"cd\""
          =<< evalFunText ["xs := ((\"ab\"; \"cd\") ~> List Str)"] "xs@1"
        assertEqual "coalized [\"ab\"; \"cd\"] ~> List Str preserves both strings" "\"cd\""
          =<< evalFunText ["xs := ([\"ab\"; \"cd\"] ~> List Str)"] "xs@1"
    ]
  where
    req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
    funCollectionPreamble =
      [ "def $\"%(NaturalLiteral)\" := (NaturalLiteral -> Nat) parse_natural_body"
      , "false := (0 = 1)"
      , "true := (0 = 0)"
      , "Bool := false | true"
      , "_Direction := $up | $down"
      , "let `from %Int (to %IntLimit | %_Direction)` := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> ValuedRange) from_body"
      , "let `range %Int (to %IntLimit | %_Direction)` := ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> Range) range_body"
      , "let Nat := from 0 up"
      , "let NatLimit := from 0 to Infinity"
      , "let Int := [Nat; $Complement?]"
      , "let IntLimit := [NatLimit; $Complement?]"
      , "rule `fun %(Expr)` := ((&_e :: Expr) -> (fun_type _e)) fun_body"
      , "rule `if %Bool [(then %(Expr)); (else %(Expr))?]` := (((Bool; [Expr; Expr]) | (Bool; [Expr])) -> Any) if_body"
      , "let List := (&T? -> Any) (do yield [fun (() | (T; this))])"
      , "InhabitedList := (&T? -> Any) (do yield [T; List T])"
      , "let Str := List Char"
      , "let InhabitedStr := InhabitedList Char"
      , "Stream := (&T? -> Any) (do yield [fun (T; this)])"
      , "Collection := (&T? -> Any) (do yield ((List T) | (Stream T)))"
      ]
    evalFunVal extraDecls exprSrc = do
      (sc, rwRes) <- rewriteHostFixture (funCollectionPreamble <> extraDecls) exprSrc
      rw <- req ("rewrite " <> exprSrc) rwRes
      req ("eval " <> exprSrc) (executeExpressionInScope sc rw)
    evalFunText extraDecls exprSrc = do
      val <- evalFunVal extraDecls exprSrc
      req ("render " <> exprSrc) (canonicalValueText val)

pr3gStdlibHooksTests :: TestTree
pr3gStdlibHooksTests =
  testGroup "PR 3G stdlib hooks (with, len, of, not/and/or) and real std.datra"
    [ testCase "with_body strict imports, ambiguity, shadowing, and isolation" $ do
        assertEqual "single coalized import" "42"
          =<< evalStdText
            [ "M1 := (do rule a := 42; yield this)" ]
            "with [M1] (do yield a)"
        assertEqual "multiple coalized imports" "15"
          =<< evalStdText
            [ "M1 := (do a := 10; yield this)"
            , "M2 := (do b := 5; yield this)"
            ]
            "with [M1; M2] (do yield a + b)"
        assertEqual "empty import list preserves ambient bindings" "7"
          =<< evalStdText
            [ "rule ambient := 7" ]
            "with [] (do yield ambient)"
        assertEqual "block operand executes lazily inside with" "9"
          =<< evalStdText []
            "with [(do rule a := 9; yield this)] (do yield a)"
        -- Isolation: imported binding must not leak outside with.
        stdScope <- loadStandardLibraryScope
        case runProgramIn stdScope (unlines
          [ "M1 := (do secret := 1; yield this)"
          , "ok := with [M1] (do yield secret)"
          , "yield secret"
          ]) of
          Left _ -> pure ()
          Right val -> assertFailure ("with import leaked outside body: " <> show (canonicalValueText val))
        -- Ambiguous strict import across two modules.
        case runProgramIn stdScope (unlines
          [ "M1 := (do shared := 1; yield this)"
          , "M2 := (do shared := 2; yield this)"
          , "yield with [M1; M2] (do yield shared)"
          ]) of
          Left (SourceEvaluationFailure (AmbiguousStrictImport {})) -> pure ()
          other -> assertFailure ("expected AmbiguousStrictImport, got: " <> show (fmap canonicalValueText other))
        -- Shadowing: def x : Nat rejects non-Nat import (BadMod) and accepts Nat import (OkMod).
        assertEqual "with OkMod satisfies enclosing def x : Nat" "4"
          =<< evalStdText
            [ "OkMod := (do rule x := 4; yield this)"
            , "def x : Nat := 1"
            ]
            "with [OkMod] (do yield x)"
        case runProgramIn stdScope (unlines
          [ "BadMod := (do x := -4; yield this)"
          , "def x : Nat := 1"
          , "yield with [BadMod] (do yield x)"
          ]) of
          Left (SourceEvaluationFailure (InconsistentShadowing {})) -> pure ()
          other -> assertFailure ("expected InconsistentShadowing, got: " <> show (fmap canonicalValueText other))
    , testCase "len_body and of_body laziness, indeterminate length, and SymbolicSubfederation provenance" $ do
        assertEqual "finite lengths" "(0 ; 1 ; 3 ; 2 ; 3 ; 3)"
          =<< evalStdText [] "(len (); len 5; len (1; 2; 3); len ((1; 2); (3; 4)); len \"abc\"; len [1; 2; 3])"
        assertEqual "infinite valued range length" "Infinity"
          =<< evalStdText [] "len (from 0 up)"
        assertEqual "infinite range length" "Infinity"
          =<< evalStdText [] "len (range 0 up)"
        assertEqual "len is lazy in dead branch" "0"
          =<< evalStdText [] "if true then 0 else (len Any)"
        stdScope <- loadStandardLibraryScope
        case runProgramIn stdScope "yield if false then 0 else (len Any)" of
          Left (SourceEvaluationFailure (MapLengthFailed IndeterminateMapLength)) -> pure ()
          other -> assertFailure ("expected IndeterminateMapLength on selected arm, got: " <> show (fmap canonicalValueText other))
        assertEqual "concrete of checks" "(true ; false ; true ; false ; true ; true)"
          =<< evalStdText [] "(5 of Nat; (-1) of Nat; Nat of Int; Int of Nat; from 2 to 5 of ValuedRange; range 2 up of Range)"
        assertEqual "of is lazy in dead branch" "true"
          =<< evalStdText [] "if true then true else ((1 + \"bad\") of Int)"
        -- Open `of` preserves SymbolicSubfederation provenance and refines inside `if`.
        openOfVal <- evalStdVal
          [ "check := (_x : Any -> Bool) (do yield _x of Int)" ]
          "check"
        assertBool "open of function compiles cleanly" (valuesProveEqual openOfVal openOfVal)
        assertEqual "open of refines inside if" "(true ; false)"
          =<< evalStdText
            [ "f := (_x : Any -> Bool) (do yield if _x of Int then (_x of Int) else false)" ]
            "(f 5; f \"no\")"
        assertEqual "proven subfederation on open Nat -> Int" "true"
          =<< evalStdText
            [ "g := (_x : Nat -> Bool) (do yield _x of Int)" ]
            "g 5"
    , testCase "not_body, and_body, or_body short-circuiting, heterogeneous refinement, and precedence" $ do
        assertEqual "boolean truth tables and not" "(false ; true ; true ; false ; true ; false ; true)"
          =<< evalStdText [] "(not true; not false; not (5 of Str); true and false; true and true; false or false; false or true)"
        assertEqual "concrete short-circuiting skips failing RHS" "(false ; true)"
          =<< evalStdText [] "(false and (1 + \"bad\"); true or (1 + \"bad\"))"
        stdScope <- loadStandardLibraryScope
        case runProgramIn stdScope "yield true and (1 + \"bad\")" of
          Left _ -> pure ()
          Right val -> assertFailure ("expected true and (1 + \"bad\") to fail, got: " <> show (canonicalValueText val))
        case runProgramIn stdScope "yield false or (1 + \"bad\")" of
          Left _ -> pure ()
          Right val -> assertFailure ("expected false or (1 + \"bad\") to fail, got: " <> show (canonicalValueText val))
        -- Guarded heterogeneous refinement: (x of Int) and (x > 10), (x of Str) or (x > 10).
        assertEqual "guarded heterogeneous (x of Int) and (x > 10)" "(true ; false ; false)"
          =<< evalStdText
            [ "bigInt := (_x : Any -> Bool) (do yield (_x of Int) and (_x > 10))" ]
            "(bigInt 20; bigInt 5; bigInt \"hi\")"
        assertEqual "guarded heterogeneous (x of Str) or (x > 10)" "(true ; true ; false)"
          =<< evalStdText
            [ "strOrBig := ((_x : (Int | Str)) -> Bool) (do yield (_x of Str) or (_x > 10))" ]
            "(strOrBig \"hi\"; strOrBig 20; strOrBig 5)"
        -- Cross-variable (x > 10) or (y < 10) inside if.
        assertEqual "cross-variable (x > 10) or (y < 10) refines else arm" "11"
          =<< evalStdText
            [ "f := ({_x : Int; _y : Int} -> Nat) (do yield if (_x > 10) or (_y < 10) then 0 else (_y - _x) + 1)" ]
            "f (0; 10)"
        -- Precedence: or < and < of < not.
        assertEqual "precedence or < and < of < not" "(true ; true ; true ; true)"
          =<< evalStdText []
            "(true or false and false; not false and true; false or true and (5 of Nat); not (5 of Str) and (from 0 to 5 of ValuedRange))"
        -- Inline binding propagation through or.
        assertEqual "inline binding propagates through or into if then arm" "9"
          =<< evalStdText [] "if false or 9 >= (next := 9) then next else 0"
        -- Dead arm rejects non-Bool `1 and false` lazily; selected arm fails.
        assertEqual "if true skips failing (1 and false) else arm" "7"
          =<< evalStdText [] "if true then 7 else (1 and false)"
        case runProgramIn stdScope "yield if false then 7 else (1 and false)" of
          Left _ -> pure ()
          Right val -> assertFailure ("expected selected (1 and false) arm to fail, got: " <> show (canonicalValueText val))
    , testCase "real libs/std.datra end-to-end smoke across every stdlib hook" $ do
        assertEqual "Std qualified and unqualified hooks agree" "(11 ; from 2 to 5 ; range 2 down ; 5 ; 3 ; true)"
          =<< evalStdText []
            "(Std.(if false then (1 + \"bad\") else 11); Std.(from (1 + 1) to 5); Std.(range 2 down); fun 5; len (\"a\"; \"b\"; \"c\"); Just 5 of Maybe Nat)"
        assertEqual "Std coalized Str and InhabitedStr" "(true ; false ; \"cd\")"
          =<< evalStdText
            [ "xs := ([\"ab\"; \"cd\"] ~> List Str)" ]
            "(\"abc\" of InhabitedStr; \"\" of InhabitedStr; xs@1)"
    ]
  where
    req label = either (\err -> assertFailure (label <> ": " <> show err) >> fail "unreachable") pure
    evalStdVal extraDecls exprSrc = do
      stdScope <- loadStandardLibraryScope
      val <- req ("eval " <> exprSrc) $
        if null extraDecls
          then runExpressionIn stdScope exprSrc
          else runProgramIn stdScope (unlines (extraDecls <> ["yield " <> exprSrc]))
      pure val
    evalStdText extraDecls exprSrc = do
      stdScope <- loadStandardLibraryScope
      scope <- req "load stdScope" stdScope
      val <- evalStdVal extraDecls exprSrc
      pure (renderInterpretedValueInScope scope val)
