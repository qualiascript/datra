-- | Romanian presentation text for typed Datra diagnostics.
module DatraLanguage.Diagnostics.Locales.Romanian
  ( localizeAccessError
  , localizeParseFailure
  , localizeModuleInputFailure
  , localizeCommandLineOptionFailure
  , localizeSyntaxRewriteFailure
  , localizeCandidateRejectionReport
  , localizeInterpretingError
  , localizeSuperEllipsisRangeError
  , localizeSuperEllipsisRangeConcatError
  , romanianOrdinal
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
  , SuperEllipsisRangeError
      ( SuperEllipsisRangeInvalidDescendingBounds
      , SuperEllipsisRangeStartOutsideRank
      , SuperEllipsisRangeTargetOutsideRank
      )
  )

localizeParseFailure :: ParseFailure -> LocalizedMessage
localizeParseFailure failure = case failure of
  DatraSourceParseFailure message ->
    LocalizedMessage "sursa nu a putut fi analizată" [message]
  DatraLiteralTemplateParseFailure reason ->
    case reason of
      MixedTemplateLiteral ->
        LocalizedMessage "șablonul literal conține un literal mixt"
          ["separați componentele identificatoare și simbolice cu un spațiu"]
      InvalidLiteralTemplateSpacing ->
        LocalizedMessage "spațierea șablonului literal nu este validă"
          ["folosiți exact un spațiu ASCII între componente și fără linii noi"]
      NullableLiteralTemplate ->
        LocalizedMessage "șablonul literal poate corespunde unui identificator gol"
          ["faceți cel puțin o componentă obligatorie în fiecare alternativă"]
  SyntaxEnvironmentParseFailure cause ->
    let nested = localizeInterpretingError cause
    in LocalizedMessage "mediul sintactic nu a putut fi construit"
      (localizedSummary nested : localizedDetails nested)
  SyntaxRewriteParseFailure reason ->
    localizeSyntaxRewriteFailure reason
  StandardLibraryParseFailure path cause ->
    let LocalizedMessage summary details = localizeParseFailure cause
    in LocalizedMessage "biblioteca standard nu a putut fi analizată" (("cale: " <> path) : summary : details)

localizeModuleInputFailure :: ModuleInputFailure -> LocalizedMessage
localizeModuleInputFailure failure =
  case failure of
    ModulePathResolutionFailed requested location reason ->
      LocalizedMessage "calea modulului nu a putut fi rezolvată"
        [ "modul: " <> requested
        , "locație: " <> location
        , "motiv: " <> reason
        ]
    ModuleReadFailed requested path reason ->
      LocalizedMessage "modulul nu a putut fi citit"
        [ "modul: " <> requested
        , "cale: " <> path
        , "motiv: " <> reason
        ]
    ModuleParseFailed path parseFailure ->
      LocalizedMessage "modulul nu a putut fi analizat"
        (["modul: " <> path] <> embeddedParseFailure parseFailure)
    ModulePreparationFailed path preparationFailure ->
      let LocalizedMessage summary details =
            localizeInterpretingError preparationFailure
      in LocalizedMessage "modulul nu a putut fi pregătit"
          (["modul: " <> path, "cauză: " <> summary] <> details)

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
      LocalizedMessage "limba diagnosticului nu este acceptată"
        [ "limbă furnizată: " <> value
        , "se așteaptă english, en, romana, romanian sau ro"
        ]

localizeSyntaxRewriteFailure :: SyntaxRewriteFailure -> LocalizedMessage
localizeSyntaxRewriteFailure failure = case failure of
  AmbiguousBareSkipApplication ->
    LocalizedMessage "aplicarea simplă de omitere este ambiguă" []
  RewriteStackExhausted ->
    LocalizedMessage "stiva de rescriere sintactică s-a epuizat înainte de finalizare" []
  DeclarationAdmissionFailure reason -> localizeInterpretingError reason
  InvalidDependentDeclarationModifiers written correct ->
    LocalizedMessage "modificatorii declarației sunt nevalizi"
      [ "modificatori scriși: " <> unwords (map renderModifier written)
      , "modificatori corecți: " <> unwords (map renderModifier correct)
      ]
    where
      renderModifier (Right (DeclarationPresentation name)) =
        simpleIdentifierStringText name
      renderModifier (Right (ASTPresentation expressionValue)) =
        renderSourceExpression expressionValue
      renderModifier (Left DeclarationLet) = "modificator de bloc"
      renderModifier (Left DeclarationDef) = "modificator protejat"
      renderModifier (Left DeclarationRule) = "modificator transparent"
  ScopedSourceOpenFailed expressionValue sourceFailure ->
    let nested = localizeInterpretingError sourceFailure
    in LocalizedMessage "sursa domeniului nu a putut fi deschisă"
      ( [ "sursă: " <> renderSourceExpression expressionValue
        , "motiv: " <> localizedSummary nested
        ] <> localizedDetails nested
      )
  RejectedSyntaxCandidates attempts ->
    LocalizedMessage "candidații sintactici au fost respinși de tipizare"
      (map (renderDatraErrorWith localizeCandidateRejectionReport) attempts)

localizeCandidateRejectionReport
  :: CandidateRejectionReport
  -> LocalizedMessage
localizeCandidateRejectionReport report = LocalizedMessage
  "candidatul sintactic nu îndeplinește cerințele de tipizare"
  ( [ "ramură de șablon: " <> show (rejectedCandidateBranch report)
    , "indexul capturii: " <> show (rejectedCandidateCapture report)
    , "captură: " <> renderSourceExpression (rejectedCandidateSource report)
    , "motiv: " <> candidateRejectionReasonText
        (rejectedCandidateReason report)
    ]
    <> maybe [] (evidence "așteptat: ")
      (rejectedCandidateExpected report)
    <> maybe [] (evidence "efectiv: ")
      (rejectedCandidateActual report)
    <> concat [evidence ("intrare dedusă " <> show index <> ": ") value
      | (index, value) <- rejectedCandidateInputs report]
    <> concatMap (failureDetails "cauză: ") (rejectedCandidateCauses report)
  )
  where
    evidence prefix = either (failureDetails prefix) (pure . (prefix <>))
    failureDetails prefix failure = case localizeInterpretingError failure of
      LocalizedMessage summary details -> (prefix <> summary) : details

candidateRejectionReasonText :: CandidateRejectionReason -> String
candidateRejectionReasonText reason = case reason of
  TypedHoleMismatch -> "rezultatul capturat este în afara tipului cerut"
  GenericBoundMismatch -> "intrarea generică dedusă încalcă limita"
  RequiredChildExhausted -> "expresia copil necesară nu are rezultat aplicabil"

localizeAccessError :: AccessError -> LocalizedMessage
localizeAccessError reason =
  case reason of
    AccessInsertionRankExceedsMap insertionRank mapOrderType ->
      LocalizedMessage
        "inserția de acces are un rang mai mare decât harta"
        [ "limita rangului inserției: " <> romanianOrdinal insertionRank
        , "tipul de ordine al ultimei pagini din hartă: "
            <> romanianOrdinal mapOrderType
        ]
    AccessPositionOutOfBounds position mapOrderType ->
      LocalizedMessage
        "inserția de acces selectează o poziție din afara hărții"
        [ "poziția selectată: " <> romanianOrdinal position
        , "tipul de ordine al ultimei pagini din hartă: "
            <> romanianOrdinal mapOrderType
        ]

localizeInterpretingError :: InterpretingError -> LocalizedMessage
localizeInterpretingError reason =
  case reason of
    NamedAccessFailed failure -> localizeNamedAccessFailure failure
    MapLengthFailed failure -> localizeMapLengthFailure failure
    FunctionEvaluationFailed failure -> localizeFunctionFailure failure
    ModuleEvaluationFailed failure -> localizeModuleFailure failure
    ExpectedPrimitiveType ->
      LocalizedMessage "valoarea nu aparține tipului primitiv necesar" []
    ExpectedExpressionBlock actual ->
      LocalizedMessage "execuția necesită un bloc de expresii"
        ["tipul efectiv al valorii: " <> valueKind actual]
    TemporaryCanonicalPresentationUnavailable actual ->
      LocalizedMessage
        "prezentarea canonică este indisponibilă temporar în timpul migrării"
        ["tipul efectiv al valorii: " <> valueKind actual]
    OverloadError failure ->
      LocalizedMessage "supraîncărcarea a eșuat" [overloadFailure failure]
    OperationHasNoEffect ->
      LocalizedMessage "operația nu are efect" []
    OverlappingBindings name ->
      LocalizedMessage "legările se suprapun în același domeniu"
        ["legare: " <> name]
    OverlappingNames overlap ->
      LocalizedMessage "numele se suprapun"
        ( let providers =
                case nameOverlapProviders overlap of
                  Just (earlier, later) ->
                    [ "prima sursă de nume: " <> renderSourceExpression earlier
                    , "a doua sursă de nume: " <> renderSourceExpression later
                    ]
                  Nothing -> []
          in case nameOverlapWitness overlap of
            Just name -> ("nume comun: " <> name) : providers
            Nothing -> "nu s-a putut demonstra că numele sunt disjuncte" : providers
        )
    NonInjectiveDeclaration failure ->
      case failure of
        DeclarationValueCollision names shared providers ->
          LocalizedMessage "declarația nu este injectivă"
            ( maybe [] (\(first, second) ->
                  [ "primul nume: " <> first
                  , "al doilea nume: " <> second
                  ]) names
              <> maybe [] (\valueText -> ["valoare comună: " <> valueText]) shared
              <> maybe [] (\(earlier, later) ->
                    [ "prima sursă: " <> renderSourceExpression earlier
                    , "a doua sursă: " <> renderSourceExpression later
                    ]) providers
            )
        DeclarationInjectivityUndecidable providers ->
          LocalizedMessage "injectivitatea declarației nu a putut fi decisă"
            ( "nu s-a putut demonstra că nume distincte produc valori distincte"
              : maybe [] (\(earlier, later) ->
                    [ "prima sursă: " <> renderSourceExpression earlier
                    , "a doua sursă: " <> renderSourceExpression later
                    ]) providers
            )
    AmbiguousStrictImport name ->
      LocalizedMessage
        "declarațiile importate strict sunt ambigue"
        ["legare: " <> name]
    InconsistentShadowing name ->
      LocalizedMessage
        "ascunderea identificatorului nu este consecventă cu legarea existentă"
        ["identificator: " <> name]
    UnknownIdentifier name ->
      LocalizedMessage "identificatorul nu este disponibil în acest domeniu" ["identificator: " <> name]
    PrivateParameterCannotBeOptional name ->
      LocalizedMessage
        "parametrul privat al funcției nu poate fi opțional"
        ["identificator: " <> name]
    GenericIntroductionOutsideFunctionType binder ->
      LocalizedMessage
        "introducerea generică necesită un tip de funcție exterior"
        ["operator generic: " <> binder]
    ForwardGenericBoundReference owner referenced ->
      LocalizedMessage
        "limita generică se referă la o legătură care nu este încă disponibilă"
        [ "identificator generic: " <> owner
        , "identificator indisponibil: " <> referenced
        ]
    ExpectedNaturalExponent actual ->
      LocalizedMessage
        "exponentul trebuie să fie o valoare naturală"
        ["tipul efectiv al valorii: " <> valueKind actual]
    NumericalOperationImpossible left right ->
      LocalizedMessage
        "operația numerică este imposibilă pentru acești operanzi"
        [ "operand stâng: " <> left
        , "operand drept: " <> right
        ]
    ExpectedInsertionOperand actual ->
      LocalizedMessage
        ( "operandul drept al accesării hărții trebuie să definească "
            <> "o inserție cu super-elipsă"
        )
        ["tipul efectiv al valorii: " <> valueKind actual]
    ExpectedTotalAtlasMap actual ->
      LocalizedMessage
        "operandul stâng al specificării trebuie să fie o hartă Atlas totală"
        ["tipul efectiv al valorii: " <> valueKind actual]
    RangeConstructionRejected rejection ->
      localizeSuperEllipsisRangeError rejection
    RangeConcatenationRejected rejection ->
      localizeSuperEllipsisRangeConcatError rejection
    RedundantConcatenation ->
      LocalizedMessage
        "concatenarea nu schimbă sensul acestei expresii"
        ["folosiți ; între operanzi sau eliminați virgula finală"]
    RedundantAssignment ->
      LocalizedMessage
        "atribuirea inferată este redundantă pentru o valoare totală"
        ["folosiți : în loc de :="]
    AccessRejected rejection -> localizeAccessError rejection
    GivenValueOutsideTypeAnnotation expected given ->
      LocalizedMessage
        "valoarea dată este în afara adnotării de tip"
        [ "așteptat: " <> expected
        , "dat: " <> given
        ]
    IdentifierStringMismatch expected given ->
      LocalizedMessage
        "șirul identificatorului nu corespunde"
        [ "așteptat: " <> expected
        , "dat: " <> given
        ]
    IntermediateTypeAnnotationOutsideTarget expected given ->
      LocalizedMessage
        "adnotarea de tip intermediară nu se încadrează în adnotarea de tip țintă"
        [ "așteptat: " <> expected
        , "dat: " <> given
        ]
    AtlasMapFederationOperationRefuted refutation ->
      case refutation of
        AtlasMapFederationConcatenationCollision value ->
          LocalizedMessage
            "concatenarea nu produce o federație de hărți Atlas"
            [ "valoarea " <> show value
                <> " apare pe ambele părți în două configurații"
            ]
        AtlasMapFederationAccessHasEmptyCounterexample ->
          LocalizedMessage
            "accesarea eșuează pentru un membru al federației"
            ["harta vidă este contraexemplu pentru selecția nevidă"]
        AtlasMapFederationSpecificationHasNoMatchingMember ->
          LocalizedMessage
            "specificarea nu are o hartă Atlas corespunzătoare în federație"
            [ "harta Atlas totală sursă este un contraexemplu: niciun membru "
                <> "nu admite morfismul cu paginație identitate"
            ]
        AtlasMapFederationSubfederationHasMissingMember ->
          LocalizedMessage
            "federația intermediară nu este o subfederație Atlas a țintei"
            [ "o hartă Atlas din federația intermediară lipsește din "
                <> "federația finală"
            ]
    AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure operation) ->
      LocalizedMessage
        "compilatorul nu poate decide această operație pe federații"
        ["operația: " <> federationOperation operation]
    EitherAlternativesNotDistinct ->
      LocalizedMessage
        "alternativele Either nu sunt hărți Atlas diferențiabile"
        ["alternativele nu pot fi membri distincți ai aceleiași federații Atlas"]
    AmbiguousStringTemplate ->
      LocalizedMessage
        "șablon de șir ambiguu"
        ["șablonul nu mapează fiecare configurație sursă la un șir unic"]
    LookupRequiresString kind ->
      LocalizedMessage
        "operatorul de căutare necesită o expresie șir"
        ["tipul operandului: " <> show kind]
    LookupCaptureHasNoGenericMapView index capture ->
      let LocalizedMessage summary details =
            either localizeInterpretingError (\description -> LocalizedMessage description []) capture
      in LocalizedMessage "captura de căutare nu are o vedere de hartă generică"
        (("indexul capturii: " <> show index) : ("captura: " <> summary) : details)
    InvalidAsciiStringCharacter character ->
      LocalizedMessage
        "șirul conține un caracter din afara hărții ASCII"
        ["caracter: " <> show character]

localizeFunctionFailure :: FunctionFailure -> LocalizedMessage
localizeFunctionFailure failure =
  case failure of
    MissingNativeArgument name ->
      LocalizedMessage "funcția nativă nu a primit un argument obligatoriu"
        ["argument: " <> name]
    AmbiguousFunctionSumApplication ->
      LocalizedMessage "aplicarea sumei de funcții este ambiguă" []
    AmbiguousFunctionArgumentBindings ->
      LocalizedMessage "legăturile argumentelor funcției sunt ambigue"
        ["furnizați identificatori pentru a selecta pozițiile dorite"]
    NoApplicableFunctionAlternative ->
      LocalizedMessage "nicio alternativă de funcție nu acceptă argumentele"
        ["alternativele exclusiv sintactice necesită șablonul lor AST"]
    FunctionSignatureVarianceViolation ->
      LocalizedMessage "semnătura funcției încalcă varianța"
        ["intrarea trebuie să fie contravariantă, iar ieșirea covariantă"]
    FunctionSpecificationUndecidable source target ->
      LocalizedMessage "specificația funcției nu poate fi decisă"
        ["sursă: " <> source, "țintă: " <> target]
    ExpectedFunctionValue ->
      LocalizedMessage "era așteptată o valoare funcție" []
    EmptyFunctionSum ->
      LocalizedMessage "suma de funcții nu are alternative" []
    NoMatchingFunctionSpecificationAlternative ->
      LocalizedMessage "specificația funcției nu are o alternativă corespunzătoare" []
    AmbiguousFunctionSpecification ->
      LocalizedMessage "specificația funcției este ambiguă" []
    FunctionArgumentPageUnavailable position ->
      LocalizedMessage "pagina argumentului funcției nu este disponibilă"
        ["poziție: " <> show position]
    ExpectedFunctionType ->
      LocalizedMessage "era așteptat un tip funcție" []

localizeNamedAccessFailure :: NamedAccessFailure -> LocalizedMessage
localizeNamedAccessFailure failure =
  case failure of
    NamedFieldNotFound name ->
      LocalizedMessage "câmpul denumit nu există" ["câmp: " <> name]
    NamedFieldMapNotInspectable ->
      LocalizedMessage "harta de câmpuri nu poate fi inspectată" []
    NamedAccessRequiresFiniteMap ->
      LocalizedMessage "accesul prin nume necesită o hartă finită" []

localizeMapLengthFailure :: MapLengthFailure -> LocalizedMessage
localizeMapLengthFailure failure =
  case failure of
    IndeterminateMapLength ->
      LocalizedMessage
        "obiectul nu are o lungime determinată a paginii finale" []
    MapLengthExceedsNaturalLimit orderType ->
      LocalizedMessage
        "lungimea paginii finale a obiectului nu poate fi reprezentată de NatLimit"
        ["tipul de ordine al paginii finale: " <> renderOrdinal orderType]


localizeModuleFailure :: ModuleEvaluationFailure -> LocalizedMessage
localizeModuleFailure failure =
  case failure of
    ModuleRequiresIdentifierBinderFederation ->
      LocalizedMessage
        "modulul trebuie să producă o federație de identificatori"
        ["folosiți yield Nume : valoare sau o federație de identificatori"]

overloadFailure :: OverloadFailure -> String
overloadFailure failure =
  case failure of
    OverloadNoMatch ->
      "operandul drept nu corespunde operandului stâng fără valorile implicite"
    OverloadNamedPrivateSlot ->
      "un parametru privat acceptă numai intrare pozițională"
    OverloadAmbiguousWithoutWrittenOrder ->
      "supraîncărcare ambiguă; nu există o potrivire care păstrează ordinea"
    OverloadAmbiguousWrittenOrder ->
      "supraîncărcare ambiguă; există mai multe potriviri care păstrează ordinea"
    OverloadMissingRequiredSlot ->
      "supraîncărcarea lasă necompletată o poziție obligatorie"
    OverloadSkippedRequiredSlot ->
      "un argument obligatoriu fără valoare implicită nu poate fi omis"
    OverloadChangedDefault ->
      "supraîncărcarea sigură nu poate schimba o valoare implicită existentă"

federationOperation :: AtlasMapFederationOperation -> String
federationOperation AtlasMapFederationConcatenation = "concatenare"
federationOperation AtlasMapFederationAccess = "accesare"
federationOperation AtlasMapFederationSpecification = "specificare"
federationOperation AtlasMapFederationSubfederation = "subfederație"

valueKind :: InterpretedValueKind -> String
valueKind FunctionValueKind = "function"
valueKind ExpressionBlockValueKind = "bloc de expresii"
valueKind DeclarationExpressionValueKind = "expresie de declarație"
valueKind NaturalValueKind = "număr natural"
valueKind IntegerValueKind = "număr întreg"
valueKind BooleanValueKind = "boolean"
valueKind EitherValueKind = "federație Either"
valueKind ExplicitOrdinalValueKind = "ordinal explicit"
valueKind FormulationValueKind = "formulare cu super-elipsă"
valueKind RangeValueKind = "interval"
valueKind RangeConcatenationValueKind = "concatenare de intervale"
valueKind AsciiStringValueKind = "șir ASCII"
valueKind IdentifierExpressionValueKind = "expresie identificator"
valueKind DependentArgumentTypeValueKind = "tip argument dependent"
valueKind MapValueKind = "hartă"
valueKind SpecificationValueKind = "morfism de specificare"

localizeSuperEllipsisRangeError
  :: SuperEllipsisRangeError
  -> LocalizedMessage
localizeSuperEllipsisRangeError reason =
  case reason of
    SuperEllipsisRangeStartOutsideRank start rankLimit ->
      LocalizedMessage
        ( "începutul intervalului " <> romanianOrdinal start
            <> " nu este sub limita de rang " <> romanianOrdinal rankLimit
        )
        []
    SuperEllipsisRangeTargetOutsideRank target rankLimit ->
      LocalizedMessage
        ( "ținta intervalului " <> romanianOrdinal target
            <> " este peste limita de rang " <> romanianOrdinal rankLimit
        )
        []
    SuperEllipsisRangeInvalidDescendingBounds start target ->
      LocalizedMessage
        ( "intervalul descrescător de la " <> romanianOrdinal start
            <> " la " <> romanianOrdinal target
            <> " traversează o limită ordinală"
        )
        []

localizeSuperEllipsisRangeConcatError
  :: SuperEllipsisRangeConcatError
  -> LocalizedMessage
localizeSuperEllipsisRangeConcatError
    (SuperEllipsisRangesOverlap first second lower upper) =
  LocalizedMessage
    "intervalele suprapuse nu pot fi folosite pentru a accesa o hartă"
    [ "primul interval: " <> renderRangeDescription first
    , "al doilea interval: " <> renderRangeDescription second
    , "suprapunere: " <> renderRangeBounds lower upper
        <> " (limita superioară este exclusă)"
    ]

romanianOrdinal :: Ordinal -> String
romanianOrdinal = renderOrdinal
