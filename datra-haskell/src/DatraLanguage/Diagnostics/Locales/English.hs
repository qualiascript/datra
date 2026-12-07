-- | English presentation text for typed Datra diagnostics.
--
-- This display-stage module translates strongly typed domain errors into
-- prose. Domain modules do not depend on it.
module DatraLanguage.Diagnostics.Locales.English
  ( localizeAccessError
  , localizeParseFailure
  , localizeModuleInputFailure
  , localizeCommandLineOptionFailure
  , localizeSyntaxRewriteFailure
  , localizeCandidateRejectionReport
  , localizeInterpretingError
  , localizeSuperEllipsisRangeError
  , localizeSuperEllipsisRangeConcatError
  , englishOrdinal
  ) where

import DatraLanguage.Diagnostics
  ( LocalizedMessage (..)
  , renderDatraErrorWith
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..)
  , CandidateRejectionReport (..)
  , CommandLineOptionFailure (..)
  , ModuleInputFailure (..)
  , LiteralTemplateParseFailure (..)
  , ParseFailure (..)
  , SyntaxRewriteFailure (..)
  )
import DatraLanguage.AST
  ( DeclarationModifier (..)
  , simpleIdentifierStringText
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import Evaluation.Value (ValuePresentation (..))
import Evaluation.Error
  ( InterpretedValueKind (..)
  , InterpretingError (..)
  , FunctionFailure (..)
  , ModuleEvaluationFailure (..)
  , NameOverlap (..)
  , DeclarationInjectivityFailure (..)
  , NamedAccessFailure (..)
  , MapLengthFailure (..)
  , OverloadFailure (..)
  , AtlasMapFederationOperation (..)
  , AtlasMapFederationRefutation (..)
  , AtlasMapFederationUncertainty (..)
  )
import DatraLanguage.Diagnostics.Locales.Rendering
  ( renderOrdinal
  , renderRangeBounds
  , renderRangeDescription
  )
import DatraOrdinal (Ordinal)
import MapOperators.AccessOperator
  ( AccessError
      ( AccessInsertionRankExceedsMap
      , AccessPositionOutOfBounds
      )
  )
import SuperEllipsisRange
  ( SuperEllipsisRangeConcatError (SuperEllipsisRangesOverlap)
  , SuperEllipsisRangeDescription
  , SuperEllipsisRangeError
      ( SuperEllipsisRangeInvalidDescendingBounds
      , SuperEllipsisRangeStartOutsideRank
      , SuperEllipsisRangeTargetOutsideRank
      )
  )

localizeParseFailure :: ParseFailure -> LocalizedMessage
localizeParseFailure failure = case failure of
  DatraSourceParseFailure message ->
    LocalizedMessage "source could not be parsed" [message]
  DatraLiteralTemplateParseFailure reason ->
    case reason of
      MixedTemplateLiteral ->
        LocalizedMessage "literal template contains a mixed literal"
          ["separate identifier and symbolic components with one space"]
      InvalidLiteralTemplateSpacing ->
        LocalizedMessage "literal template spacing is invalid"
          ["use exactly one ASCII space between components and no newlines"]
      NullableLiteralTemplate ->
        LocalizedMessage "literal template can match an empty identifier"
          ["make at least one component required in every alternative"]
  SyntaxEnvironmentParseFailure cause ->
    let nested = localizeInterpretingError cause
    in LocalizedMessage "syntax environment could not be constructed"
      (localizedSummary nested : localizedDetails nested)
  SyntaxRewriteParseFailure reason ->
    localizeSyntaxRewriteFailure reason
  StandardLibraryParseFailure path cause ->
    let LocalizedMessage summary details = localizeParseFailure cause
    in LocalizedMessage "standard library failed to parse" (("path: " <> path) : summary : details)

localizeModuleInputFailure :: ModuleInputFailure -> LocalizedMessage
localizeModuleInputFailure failure =
  case failure of
    ModulePathResolutionFailed requested location reason ->
      LocalizedMessage "module path could not be resolved"
        [ "module: " <> requested
        , "location: " <> location
        , "reason: " <> reason
        ]
    ModuleReadFailed requested path reason ->
      LocalizedMessage "module could not be read"
        [ "module: " <> requested
        , "path: " <> path
        , "reason: " <> reason
        ]
    ModuleParseFailed path parseFailure ->
      LocalizedMessage "module could not be parsed"
        (["module: " <> path] <> embeddedParseFailure parseFailure)
    ModulePreparationFailed path preparationFailure ->
      let LocalizedMessage summary details =
            localizeInterpretingError preparationFailure
      in LocalizedMessage "module could not be prepared"
          (["module: " <> path, "cause: " <> summary] <> details)

embeddedParseFailure :: ParseFailure -> [String]
embeddedParseFailure failure = summary : details
  where
    LocalizedMessage summary details = localizeParseFailure failure

localizeCommandLineOptionFailure
  :: CommandLineOptionFailure
  -> LocalizedMessage
localizeCommandLineOptionFailure failure =
  case failure of
    UnsupportedDiagnosticLocale value ->
      LocalizedMessage "diagnostic locale is not supported"
        [ "given locale: " <> value
        , "expected english, en, romana, romanian, or ro"
        ]

localizeSyntaxRewriteFailure :: SyntaxRewriteFailure -> LocalizedMessage
localizeSyntaxRewriteFailure failure = case failure of
  AmbiguousBareSkipApplication ->
    LocalizedMessage "bare skip application is ambiguous" []
  RewriteStackExhausted ->
    LocalizedMessage "syntax rewrite stack exhausted before completion" []
  DeclarationAdmissionFailure reason -> localizeInterpretingError reason
  InvalidDependentDeclarationModifiers written correct ->
    LocalizedMessage "declaration modifiers are invalid"
      [ "written modifiers: " <> unwords (map renderModifier written)
      , "correct modifiers: " <> unwords (map renderModifier correct)
      ]
    where
      renderModifier (Right (DeclarationPresentation name)) =
        simpleIdentifierStringText name
      renderModifier (Right (ASTPresentation expressionValue)) =
        renderSourceExpression expressionValue
      renderModifier (Left DeclarationLet) = "block-wide modifier"
      renderModifier (Left DeclarationDef) = "protected modifier"
      renderModifier (Left DeclarationRule) = "transparent modifier"
  ScopedSourceOpenFailed expressionValue sourceFailure ->
    let nested = localizeInterpretingError sourceFailure
    in LocalizedMessage "scoped source could not be opened"
      ( [ "source: " <> renderSourceExpression expressionValue
        , "reason: " <> localizedSummary nested
        ] <> localizedDetails nested
      )
  RejectedSyntaxCandidates attempts ->
    LocalizedMessage "syntax candidates were rejected by typing"
      (map (renderDatraErrorWith localizeCandidateRejectionReport) attempts)

localizeCandidateRejectionReport
  :: CandidateRejectionReport
  -> LocalizedMessage
localizeCandidateRejectionReport report = LocalizedMessage
  "syntax candidate does not satisfy its typing requirements"
  ( [ "template branch: " <> show (rejectedCandidateBranch report)
    , "capture index: " <> show (rejectedCandidateCapture report)
    , "capture: " <> renderSourceExpression (rejectedCandidateSource report)
    , "reason: " <> candidateRejectionReasonText
        (rejectedCandidateReason report)
    ]
    <> maybe [] (evidence "expected: ")
      (rejectedCandidateExpected report)
    <> maybe [] (evidence "actual: ")
      (rejectedCandidateActual report)
    <> concat [evidence ("inferred input " <> show index <> ": ") value
      | (index, value) <- rejectedCandidateInputs report]
    <> concatMap (failureDetails "cause: ") (rejectedCandidateCauses report)
  )
  where
    evidence prefix = either (failureDetails prefix) (pure . (prefix <>))
    failureDetails prefix failure = case localizeInterpretingError failure of
      LocalizedMessage summary details -> (prefix <> summary) : details

candidateRejectionReasonText :: CandidateRejectionReason -> String
candidateRejectionReasonText reason = case reason of
  TypedHoleMismatch -> "captured result is outside the required hole type"
  GenericBoundMismatch -> "inferred generic input violates its bound"
  RequiredChildExhausted -> "required child expression has no applicable result"

localizeAccessError :: AccessError -> LocalizedMessage
localizeAccessError reason =
  case reason of
    AccessInsertionRankExceedsMap insertionRank mapOrderType ->
      LocalizedMessage
        "the access insertion has a larger rank than the map"
        [ "insertion rank limit: " <> englishOrdinal insertionRank
        , "map final-page order type: " <> englishOrdinal mapOrderType
        ]
    AccessPositionOutOfBounds position mapOrderType ->
      LocalizedMessage
        "the access insertion selects a position outside the map"
        [ "selected position: " <> englishOrdinal position
        , "map final-page order type: " <> englishOrdinal mapOrderType
        ]

localizeInterpretingError :: InterpretingError -> LocalizedMessage
localizeInterpretingError reason =
  case reason of
    NamedAccessFailed failure -> localizeNamedAccessFailure failure
    MapLengthFailed failure -> localizeMapLengthFailure failure
    FunctionEvaluationFailed failure -> localizeFunctionFailure failure
    ModuleEvaluationFailed failure -> localizeModuleFailure failure
    ExpectedPrimitiveType ->
      LocalizedMessage "value does not belong to the required primitive type" []
    ExpectedExpressionBlock actual ->
      LocalizedMessage "execution requires an expression block"
        ["actual value kind: " <> valueKind actual]
    TemporaryCanonicalPresentationUnavailable actual ->
      LocalizedMessage
        "canonical presentation is temporarily unavailable during migration"
        ["actual value kind: " <> valueKind actual]
    OverloadError failure ->
      LocalizedMessage "overloading failed" [overloadFailure failure]
    OperationHasNoEffect ->
      LocalizedMessage "operation has no effect" []
    OverlappingBindings name ->
      LocalizedMessage "bindings overlap in the same scope" ["binding: " <> name]
    OverlappingNames overlap ->
      LocalizedMessage "names overlap"
        ( let providers =
                case nameOverlapProviders overlap of
                  Just (earlier, later) ->
                    [ "first name provider: " <> renderSourceExpression earlier
                    , "second name provider: " <> renderSourceExpression later
                    ]
                  Nothing -> []
          in case nameOverlapWitness overlap of
            Just name -> ("shared name: " <> name) : providers
            Nothing -> "could not establish that the names are disjoint" : providers
        )
    NonInjectiveDeclaration failure ->
      case failure of
        DeclarationValueCollision names shared providers ->
          LocalizedMessage "declaration is not injective"
            ( maybe [] (\(first, second) ->
                  [ "first name: " <> first
                  , "second name: " <> second
                  ]) names
              <> maybe [] (\valueText -> ["shared value: " <> valueText]) shared
              <> maybe [] (\(earlier, later) ->
                    [ "first provider: " <> renderSourceExpression earlier
                    , "second provider: " <> renderSourceExpression later
                    ]) providers
            )
        DeclarationInjectivityUndecidable providers ->
          LocalizedMessage "declaration injectivity could not be decided"
            ( "could not establish that distinct names produce distinct values"
              : maybe [] (\(earlier, later) ->
                    [ "first provider: " <> renderSourceExpression earlier
                    , "second provider: " <> renderSourceExpression later
                    ]) providers
            )
    AmbiguousStrictImport name ->
      LocalizedMessage
        "strictly imported declarations are ambiguous"
        ["binding: " <> name]
    InconsistentShadowing name ->
      LocalizedMessage
        "identifier shadowing is inconsistent with its existing binding"
        ["identifier: " <> name]
    UnknownIdentifier name ->
      LocalizedMessage "identifier is not available in this scope" ["identifier: " <> name]
    PrivateParameterCannotBeOptional name ->
      LocalizedMessage
        "private function parameter cannot be optional"
        ["identifier: " <> name]
    GenericIntroductionOutsideFunctionType binder ->
      LocalizedMessage
        "generic introduction requires an enclosing function type"
        ["generic operator: " <> binder]
    ForwardGenericBoundReference owner referenced ->
      LocalizedMessage
        "generic bound refers to a binder that is not yet available"
        [ "generic identifier: " <> owner
        , "unavailable identifier: " <> referenced
        ]
    ExpectedNaturalExponent actual ->
      LocalizedMessage
        "exponent must be a natural value"
        ["actual value kind: " <> valueKind actual]
    NumericalOperationImpossible left right ->
      LocalizedMessage
        "numerical operation is impossible for these operands"
        [ "left operand: " <> left
        , "right operand: " <> right
        ]
    ExpectedInsertionOperand actual ->
      LocalizedMessage
        "right operand of map access must define a super-ellipsis insertion"
        ["actual value kind: " <> valueKind actual]
    ExpectedTotalAtlasMap actual ->
      LocalizedMessage
        "left operand of specification must be a total Atlas map"
        ["actual value kind: " <> valueKind actual]
    RangeConstructionRejected rejection ->
      localizeSuperEllipsisRangeError rejection
    RangeConcatenationRejected rejection ->
      localizeSuperEllipsisRangeConcatError rejection
    RedundantConcatenation ->
      LocalizedMessage
        "concatenation does not change the meaning of this expression"
        ["use ; between operands or remove the trailing comma"]
    RedundantAssignment ->
      LocalizedMessage
        "inferred assignment is redundant for a total value"
        ["use : instead of :="]
    AccessRejected rejection -> localizeAccessError rejection
    GivenValueOutsideTypeAnnotation expected given ->
      LocalizedMessage
        "the given value is outside the type annotation"
        [ "expected: " <> expected
        , "given: " <> given
        ]
    IdentifierStringMismatch expected given ->
      LocalizedMessage
        "the identifier string does not match"
        [ "expected: " <> expected
        , "given: " <> given
        ]
    IntermediateTypeAnnotationOutsideTarget expected given ->
      LocalizedMessage
        "the intermediate type annotation does not fit in the target type annotation"
        [ "expected: " <> expected
        , "given: " <> given
        ]
    AtlasMapFederationOperationRefuted refutation ->
      case refutation of
        AtlasMapFederationConcatenationCollision value ->
          LocalizedMessage
            "concatenation does not produce an Atlas-map federation"
            [ "the value " <> show value
                <> " occurs on both sides and has two configurations"
            ]
        AtlasMapFederationAccessHasEmptyCounterexample ->
          LocalizedMessage
            "access fails for a member of the left Atlas-map federation"
            ["the empty map is a counterexample for the nonempty selection"]
        AtlasMapFederationSpecificationHasNoMatchingMember ->
          LocalizedMessage
            "specification has no matching Atlas map in the target federation"
            [ "the source total Atlas map is a counterexample: no target "
                <> "member admits the required identity-pagination morphism"
            ]
        AtlasMapFederationSubfederationHasMissingMember ->
          LocalizedMessage
            "the intermediate federation is not an Atlas subfederation of the target"
            [ "an Atlas map in the intermediate federation is absent from "
                <> "the final federation"
            ]
    AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure operation) ->
      LocalizedMessage
        "the compiler cannot decide this Atlas-map federation operation"
        ["operation: " <> federationOperation operation]
    EitherAlternativesNotDistinct ->
      LocalizedMessage
        "Either alternatives are not distinguishable Atlas maps"
        ["the alternatives cannot be distinct members of one Atlas federation"]
    AmbiguousStringTemplate ->
      LocalizedMessage
        "ambiguous string template"
        ["the template does not map each source configuration to a unique string"]
    LookupRequiresString kind ->
      LocalizedMessage
        "lookup operator expects a string expression"
        ["operand kind: " <> show kind]
    LookupCaptureHasNoGenericMapView index capture ->
      let LocalizedMessage summary details =
            either localizeInterpretingError (\description -> LocalizedMessage description []) capture
      in LocalizedMessage "lookup capture has no generic map view"
        (("capture index: " <> show index) : ("capture: " <> summary) : details)
    InvalidAsciiStringCharacter character ->
      LocalizedMessage
        "string contains a character outside the ASCII map"
        ["character: " <> show character]

localizeFunctionFailure :: FunctionFailure -> LocalizedMessage
localizeFunctionFailure failure =
  case failure of
    MissingNativeArgument name ->
      LocalizedMessage "native function did not receive a required argument"
        ["argument: " <> name]
    AmbiguousFunctionSumApplication ->
      LocalizedMessage "function sum application is ambiguous" []
    AmbiguousFunctionArgumentBindings ->
      LocalizedMessage "function argument bindings are ambiguous"
        ["supply identifiers to select the intended slots"]
    NoApplicableFunctionAlternative ->
      LocalizedMessage "no function alternative accepts the arguments"
        ["syntax-only alternatives require their AST pattern"]
    FunctionSignatureVarianceViolation ->
      LocalizedMessage "function signature violates variance"
        ["input must be contravariant and output must be covariant"]
    FunctionSpecificationUndecidable source target ->
      LocalizedMessage "function specification cannot be decided"
        ["source: " <> source, "target: " <> target]
    ExpectedFunctionValue ->
      LocalizedMessage "expected a function value" []
    EmptyFunctionSum ->
      LocalizedMessage "function sum has no alternatives" []
    NoMatchingFunctionSpecificationAlternative ->
      LocalizedMessage "function specification has no matching alternative" []
    AmbiguousFunctionSpecification ->
      LocalizedMessage "function specification is ambiguous" []
    FunctionArgumentPageUnavailable position ->
      LocalizedMessage "function argument page is unavailable"
        ["position: " <> show position]
    ExpectedFunctionType ->
      LocalizedMessage "expected a function type" []

localizeNamedAccessFailure :: NamedAccessFailure -> LocalizedMessage
localizeNamedAccessFailure failure =
  case failure of
    NamedFieldNotFound name ->
      LocalizedMessage "named field does not exist" ["field: " <> name]
    NamedFieldMapNotInspectable ->
      LocalizedMessage "field map cannot be inspected" []
    NamedAccessRequiresFiniteMap ->
      LocalizedMessage "named access requires a finite map" []

localizeMapLengthFailure :: MapLengthFailure -> LocalizedMessage
localizeMapLengthFailure failure =
  case failure of
    IndeterminateMapLength ->
      LocalizedMessage "object does not have a determinate final-page length" []
    MapLengthExceedsNaturalLimit orderType ->
      LocalizedMessage
        "object's final-page length is not representable by NatLimit"
        ["final-page order type: " <> renderOrdinal orderType]

localizeModuleFailure :: ModuleEvaluationFailure -> LocalizedMessage
localizeModuleFailure failure =
  case failure of
    ModuleRequiresIdentifierBinderFederation ->
      LocalizedMessage "module must yield an identifier-binder federation"
        ["use yield Name : value or a federation of identifier binders"]

overloadFailure :: OverloadFailure -> String
overloadFailure failure =
  case failure of
    OverloadNoMatch ->
      "the right operand does not match the left operand without its defaults"
    OverloadNamedPrivateSlot ->
      "a private parameter accepts only positional input"
    OverloadAmbiguousWithoutWrittenOrder ->
      "ambiguous overload; no order-preserving match exists"
    OverloadAmbiguousWrittenOrder ->
      "ambiguous overload; multiple order-preserving matches exist"
    OverloadMissingRequiredSlot ->
      "overload leaves a required slot without a value"
    OverloadSkippedRequiredSlot ->
      "a required argument without a default value cannot be skipped"
    OverloadChangedDefault ->
      "safe overload cannot change an existing default value"

federationOperation :: AtlasMapFederationOperation -> String
federationOperation AtlasMapFederationConcatenation = "concatenation"
federationOperation AtlasMapFederationAccess = "access"
federationOperation AtlasMapFederationSpecification = "specification"
federationOperation AtlasMapFederationSubfederation = "subfederation"

valueKind :: InterpretedValueKind -> String
valueKind FunctionValueKind = "function"
valueKind ExpressionBlockValueKind = "expression block"
valueKind DeclarationExpressionValueKind = "declaration expression"
valueKind NaturalValueKind = "natural"
valueKind IntegerValueKind = "integer"
valueKind BooleanValueKind = "Boolean"
valueKind EitherValueKind = "Either federation"
valueKind ExplicitOrdinalValueKind = "explicit ordinal"
valueKind FormulationValueKind = "super-ellipsis formulation"
valueKind RangeValueKind = "range"
valueKind RangeConcatenationValueKind = "range concatenation"
valueKind AsciiStringValueKind = "ASCII string"
valueKind IdentifierExpressionValueKind = "identifier expression"
valueKind DependentArgumentTypeValueKind = "dependent argument type"
valueKind MapValueKind = "map"
valueKind SpecificationValueKind = "specification morphism"

localizeSuperEllipsisRangeError
  :: SuperEllipsisRangeError
  -> LocalizedMessage
localizeSuperEllipsisRangeError reason =
  case reason of
    SuperEllipsisRangeStartOutsideRank start rankLimit ->
      LocalizedMessage
        ( "range start " <> englishOrdinal start
            <> " is not below the rank limit " <> englishOrdinal rankLimit
        )
        []
    SuperEllipsisRangeTargetOutsideRank target rankLimit ->
      LocalizedMessage
        ( "range target " <> englishOrdinal target
            <> " is above the rank limit " <> englishOrdinal rankLimit
        )
        []
    SuperEllipsisRangeInvalidDescendingBounds start target ->
      LocalizedMessage
        ( "descending range from " <> englishOrdinal start
            <> " to " <> englishOrdinal target
            <> " crosses an ordinal limit"
        )
        []

localizeSuperEllipsisRangeConcatError
  :: SuperEllipsisRangeConcatError
  -> LocalizedMessage
localizeSuperEllipsisRangeConcatError
    (SuperEllipsisRangesOverlap first second lower upper) =
  LocalizedMessage
    "cannot use overlapping ranges to access a map"
    [ "first range: " <> englishRangeDescription first
    , "second range: " <> englishRangeDescription second
    , "overlap: " <> renderRangeBounds lower upper
        <> " (upper bound excluded)"
    ]

englishRangeDescription :: SuperEllipsisRangeDescription -> String
englishRangeDescription = renderRangeDescription

englishOrdinal :: Ordinal -> String
englishOrdinal = renderOrdinal
