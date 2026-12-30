module Datra.Interpreter.FunctionTests (functionTests) where

import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import DatraLanguage.AST qualified as AST
import Datra.TestSyntax
  ( asciiString
  , declarationValue
  , dependentArgumentType
  , ident
  , natural
  , optionalDependentType
  )
import DatraLanguage.Diagnostics (locatedValue)
import DatraLanguage.Pretty (renderExpression)
import Datra.TestSupport
import DatraTypes
  ( AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , DependentDeclarationFamily
  , EvaluatedFunction (functionDomain, functionCodomain)
  , FunctionFailure (..)
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , NamedMember (..)
  , booleanValue
  , charTypeValue
  , coalizeValue
  , demandNamedMember
  , dependentDeclarationFamilyNamespace
  , indexedDeclarationFamily
  , interpretedDependentDeclarationFamily
  , interpretedExplicitOrdinal
  , interpretedFunction
  , interpretedMap
  , interpretedMapValueAtChecked
  , interpretedSemantics
  , listTypeValue
  , makeCheckedLazyMapValue
  , makeFlatAtlasMap
  , naturalTypeValue
  , naturalValue
  , neverValue
  , selectNamedNamespaceMember
  , subfederationValues
  , valuedNaturalRangeValue
  , withDependentDeclarationFamily
  )
import DatraTypes.Strings qualified as Strings
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import Evaluation.Expression (executeExpressionInScope)
import Numeric.Natural (Natural)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure)
import Test.Tasty.HUnit qualified as HUnit

functionTests :: StandardLibraryScope -> TestTree
functionTests stdScope =
  testGroup "functions"
    [ argumentSchemaMatrixTests stdScope
    , nestedGenericConstructionTests
    , genericDomainOwnershipTests
    , pr1aGenericAndOverloadTests
    , testGroup "application"
        [ programCase "it observes the complete given map"
            (unlines
              [ "sum := (Nat; Nat -> Nat do yield it[0] + it[1])"
              , "yield sum (1; 2) = 3"
              ])
            "true"
        , programCase "sequenced Int annotations remain individual slots"
            (unlines
              [ "sum := ((Int; Int) -> Int do yield it[0] + it[1])"
              , "yield sum ((2 ~> Int); (5 ~> Int)) = 7"
              ])
            "true"
        , programFailureCase
            "function domains use ordinary concatenation validation"
            "yield (1, 2 -> Any)"
            (SourceEvaluationFailure RedundantConcatenation)
        , programCase "it observes defaults after skipped-argument overloading"
            (unlines
              [ "my_pow := ({base? : Nat := 2; exponent? : Nat} -> Nat do yield it.base ^ it.exponent)"
              , "yield my_pow (*; 3) = 8"
              ])
            "true"
        , programCase "explicit unordered parameters"
            "f := ({a?:Int;b?:Int} -> Int do yield a+b)\nyield f (b:5;6)"
            "11"
        , programCase "standalone function body remains callable"
            "f := (do yield 3)\nyield f ()"
            "3"
        , genericOverlapCase "generic identifiers cannot repeat in one domain"
            (unlines
              [ "f := ({a? : &T; b? : ^T?} -> T do yield a)"
              , "yield f"
              ])
            "T"
        , programFailureCase "generic bounds cannot refer to later binders"
            (unlines
              [ "f := ({a? : &T :: U; b? : &U} -> Any do yield a)"
              , "yield f"
              ])
            (SourceEvaluationFailure
              (ForwardGenericBoundReference "T" "U"))
        , programFailureCase "generic bounds cannot refer to themselves"
            (unlines
              [ "f := ({a? : &T :: T} -> Any do yield a)"
              , "yield f"
              ])
            (SourceEvaluationFailure
              (ForwardGenericBoundReference "T" "T"))
        , programCase "generic bounds may refer to earlier binders"
            (unlines
              [ "f := ({a? : &T; b? : &U :: T} -> Any do yield a)"
              , "yield ()"
              ])
            "()"
        , programCase "a generic introduction is owned by an inferred function"
            (unlines
              [ "identity := ({value? : &T? :: Any} do yield value)"
              , "yield identity (Nat; 5)"
              ])
            "5"
        , programFailureCase
            "a generic introduction outside a function type is rejected"
            "yield (&T?) 3"
            (SourceEvaluationFailure
              (GenericIntroductionOutsideFunctionType "&"))
        , programCase "generic function types compile their prepared prefix"
            ( "yield ((x : T; y : ^T) -> Any) of "
                <> "((T : Any; x : Any; y : Any) -> Any)"
            )
            "true"
        , genericOverlapCase "generic names cannot overlap domain names"
            (unlines
              [ "f := ({T? : Any; marker? : &T} -> Any do yield marker)"
              , "yield f"
              ])
            "T"
        , genericOverlapCase "optional generic names overlap required codomain names"
            (unlines
              [ "f := ({marker? : &T?} -> (T : Any) do yield marker)"
              , "yield f"
              ])
            "T"
        , genericOverlapCase "generic collisions inspect specification targets"
            (unlines
              [ "f := ({marker? : &T; ((value : Nat := 1) ~> (T : Nat))} -> Any do yield marker)"
              , "yield f"
              ])
            "T"
        , genericOverlapCase
            "generic collisions inspect reverse specification targets"
            (unlines
              [ "f := ({marker? : &T; ((T : Nat) <~ (value : Nat := 1))} -> Any do yield marker)"
              , "yield f"
              ])
            "T"
        , programCase
            "subfederation operands do not introduce function-scope names"
            (unlines
              [ "f := ({marker? : &T; ((T : Nat) of (value : Nat))} -> Any do yield marker)"
              , "yield ()"
              ])
            "()"
        , genericOverlapCase "generic names test every dependent-name fibre"
            (unlines
              [ "f := ({marker? : &n5; $\"n%(it)\"? : Nat} -> Any do yield marker)"
              , "yield f"
              ])
            "n5"
        , programCase
            "nested function names are outside an outer generic collision scope"
            (unlines
              [ "f := ({marker? : &T; inner? : ({T? : Any} -> Any)} -> Any do yield marker)"
              , "yield ()"
              ])
            "()"
        , programCase "required public product accepts a named witness"
            (unlines
              [ "identity := ({marker? : &T; value? : T} -> T do yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programFailureCase "required public product rejects a positional witness"
            (unlines
              [ "identity := ({marker? : &T; value? : T} -> T do yield value)"
              , "yield identity (Nat; 3; 5)"
              ])
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "optional-name public product accepts a positional witness"
            (unlines
              [ "identity := ({marker? : &T?; value? : T} -> T do yield value)"
              , "yield identity (Nat; 3; 5)"
              ])
            "5"
        , programCase "optional-name public product accepts a named witness"
            (unlines
              [ "identity := ({marker? : &T?; value? : T} -> T do yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programCase "private product is inferred from consistent arguments"
            (unlines
              [ "genericPrivate := ({marker? : &_T; value? : _T} -> _T do yield value)"
              , "yield genericPrivate {marker : 3; value : 5}"
              ])
            "5"
        , programCase "private product is inserted into the body prefix"
            (unlines
              [ "genericPrefix := ({marker? : &_T; value? : _T} -> Any do yield it[0])"
              , "yield genericPrefix {marker : 3; value : 5}"
              ])
            "_T : 3 | 5"
        , programCase "unrelated arguments do not widen private inference"
            (unlines
              [ "genericEvidence := ({marker? : &_T; unrelated? : Any} -> Any do yield it[0])"
              , "yield genericEvidence {marker : 3; unrelated : 5}"
              ])
            "_T : 3"
        , programCase "private product remains positional in an ordered map"
            (unlines
              [ "orderedGeneric := ((marker : &_T; value : _T) -> _T do yield value)"
              , "yield orderedGeneric (Nat; marker : 3; value : 5)"
              ])
            "5"
        , programCase "required public sum accepts a named witness"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Any do yield 5)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programFailureCase "required public sum rejects a positional witness"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> T do yield value)"
              , "yield identity (Nat; 3; 5)"
              ])
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "optional-name public sum accepts a positional witness"
            (unlines
              [ "identity := ({marker? : ^T?; value? : T} -> Any do yield 5)"
              , "yield identity (Nat; 3; 5)"
              ])
            "5"
        , programCase "optional-name public sum accepts a named witness"
            (unlines
              [ "identity := ({marker? : ^T?; value? : T} -> Any do yield 5)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programCase "private sum is inferred from consistent arguments"
            (unlines
              [ "genericPrivate := ({marker? : ^_T; value? : _T} -> Any do yield 5)"
              , "yield genericPrivate {marker : 3; value : 5}"
              ])
            "5"
        , programCase "private sum is protected in the body prefix"
            (unlines
              [ "genericPrefix := ({marker? : ^_T; value? : _T} -> Never do yield it[0])"
              , "yield genericPrefix {marker : 3; value : 5}"
              ])
            "Never"
        , programCase "private sum matching remains positional in an ordered map"
            (unlines
              [ "orderedGeneric := ((marker : ^_T; value : _T) -> Any do yield 5)"
              , "yield orderedGeneric (Nat; marker : 3; value : 5)"
              ])
            "5"
        , programFailureCase
            "private sum remains unavailable to the codomain"
            (unlines
              [ "orderedGeneric := ((marker : ^_T; value : _T) -> _T do yield value)"
              , "yield orderedGeneric (Nat; marker : 3; value : 5)"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "_T"))
        , programCase "mixed generic matching respects telescope order"
            (unlines
              [ "mixed := ((a : ^S; b : &T; c : ^U; value : U) -> Any do yield 5)"
              , "yield mixed (Nat; Nat; Nat; a : 1; b : 3; c : 5; value : 5)"
              ])
            "5"
        , programCase "body-protected generic evidence becomes Never at return"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never do yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "a closure cannot retain an expired generic activation"
            (unlines
              [ "capture := ({marker? : ^T; value? : T} -> Never do"
              , "  yield (Any -> Any do yield value)"
              , ")"
              , "yield capture {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "scope-protected generic composes with specification"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never do yield value)"
              , "yield (identity ~> ({marker? : ^T; value? : T} -> Never)) {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "scope-protected generic composes with reverse specification"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never do yield value)"
              , "yield (({marker? : ^T; value? : T} -> Never) <~ identity) {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "scope-protected generic composes with of"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never do yield value)"
              , "yield identity of ({marker? : ^T; value? : T} -> Never)"
              ])
            "true"
        , programCase "string rendering eliminates generic protection"
            (unlines
              [ "render := ({marker? : ^T; value? : T} -> Str do yield \"%(value)\")"
              , "yield render {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "equality eliminates generic protection to Bool"
            (unlines
              [ "compare := ({marker? : ^T; value? : T} -> Bool do yield value = value)"
              , "yield compare {T : Nat; marker : 3; value : 5}"
              ])
            "true"
        , programCase "arithmetic eliminates generic protection to Nat"
            (unlines
              [ "increment := ({marker? : ^T :: Nat; value? : T} -> Nat do yield value + 1)"
              , "yield increment {T : Nat; marker : 3; value : 5}"
              ])
            "6"
        , programCase "a protected callable eliminates through its Str codomain"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> Str do"
              , "  render := (T -> Str do yield \"%(it)\")"
              , "yield render value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "a closed ordered-map codomain eliminates recursively"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> (Str; Bool) do"
              , "  pair := (T -> (Str; Bool) do yield (\"%(it)\"; it = it))"
              , "yield pair value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "(\"5\"; true)"
        , programCase "a closed argumentative-map codomain eliminates recursively"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> {text? : Str; valid? : Bool} do"
              , "  pair := (T -> {text? : Str; valid? : Bool} do"
              , "    yield {text : \"%(it)\"; valid : (it = it)})"
              , "yield pair value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "(text : \"5\"; valid : true) | (valid : true; text : \"5\")"
        , programCase "of eliminates generic protection to Bool"
            (unlines
              [ "inspect := ({marker? : ^T; value? : T} -> Bool do yield value of Nat)"
              , "yield inspect {T : Nat; marker : 3; value : 5}"
              ])
            "true"
        , programCase "optional-name sums eliminate through a public result"
            (unlines
              [ "render := ({marker? : ^T?; value? : T} -> Str do yield \"%(value)\")"
              , "yield render (Nat; 3; 5)"
              ])
            "\"5\""
        , programCase "forward-specified eliminators retain their checked codomain"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> Str do"
              , "  render := (T -> Str do yield \"%(it)\")"
              , "yield (render ~> (T -> Str)) value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "reverse-specified eliminators retain their checked codomain"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> Str do"
              , "  render := (T -> Str do yield \"%(it)\")"
              , "yield ((T -> Str) <~ render) value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "Any cannot launder a protected generic result"
            (unlines
              [ "escape := ({marker? : ^T; value? : T} -> Never do"
              , "  identity := (T -> Any do yield it)"
              , "yield identity value)"
              , "yield escape {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "an identity codomain cannot eliminate generic protection"
            (unlines
              [ "escape := ({marker? : ^T; value? : T} -> Never do"
              , "  identity := (T -> T do yield it)"
              , "yield identity value)"
              , "yield escape {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "untyped map construction does not eliminate protection"
            (unlines
              [ "escape := ({marker? : ^T; value? : T} -> Never do"
              , "  yield (\"public\"; value)"
              , ")"
              , "yield escape {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programFailureCase
            "a mixed telescope does not expose its final sum to the codomain"
            (unlines
              [ "mixed := ((a : ^S; b : &T; c : ^U; value : U) -> U do yield value)"
              , "yield mixed (Nat; Nat; Nat; a : 1; b : 3; c : 5; value : 5)"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "U"))
        , programFailureCase "sum generic is unavailable in the codomain"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> T do yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "T"))
        , programCase "independent product remains available in the codomain"
            (unlines
              [ "identity := ({sumMarker? : ^T; productMarker? : &U} -> U do yield productMarker)"
              , "yield identity {T : Str; U : Nat; sumMarker : \"x\"; productMarker : 3}"
              ])
            "3"
        , programFailureCase
            "product depending on a protected sum is unavailable in the codomain"
            (unlines
              [ "identity := ({sumMarker? : ^T; productMarker? : &U :: T} -> U do yield productMarker)"
              , "yield identity {T : Any; U : Nat; sumMarker : 3; productMarker : 3}"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "U"))
        , programCase "variadic Args contributes private generic evidence"
            (unlines
              [ "genericArgs := ({Args (&_T :: Nat),} -> Any do yield it[0])"
              , "yield genericArgs (3; 5)"
              ])
            "_T : 3 | 5"
        , programCase "optional name accepts an unnamed value"
            "f := ({x?:Int} -> Int do yield x)\nyield f 2"
            "2"
        , programCase "optional name accepts a named value"
            "f := ({x?:Int} -> Int do yield x)\nyield f (x:2)"
            "2"
        , programCase "optional value retains a required name"
            "f := ({x:Maybe Int} -> Maybe Int do yield x)\nyield f (x:nothing)"
            "nothing"
        , programCase "higher-order parameter"
            (unlines
              [ "apply := (((Int -> Int), Int) -> Int do yield it[0] it[1])"
              , "increment := ({n?:Int} -> Int do yield n+1)"
              , "yield apply (increment,4)"
              ])
            "5"
        , programCase "Any accepts a canonical function argument value"
            (unlines
              [ "identity := ({value?:Any} -> Any do yield value)"
              , "yield (identity (Nat -> Nat)) of (Nat -> Nat)"
              ])
            "true"
        , programCase "function sum selects the numerical alternative"
            (unlines
              [ "f := (({x?:Nat} -> Int do yield x+1) | ({x?:Str} -> Str do yield x))"
              , "yield f 4"
              ])
            "5"
        , programCase "function sum selects the string alternative"
            (unlines
              [ "f := (({x?:Nat} -> Int do yield x+1) | ({x?:Str} -> Str do yield x))"
              , "yield f \"ok\""
              ])
            "$ok"
        ]
    , testGroup "identifier-preserving input maps"
        [ programCase "optional names survive positional calls"
            (unlines
              [ "f := {abc? : Nat; xyz? : Nat} -> Bool do"
              , "  yield it.abc = abc and it.xyz = xyz"
              , "yield (f(3; 4); f(xyz : 4, abc : 3))"
              ]) "(true; true)"
        , programCase "mixed slots preserve their written positions"
            (unlines
              [ "f := (abc? : Nat; Nat; xyz? : Nat) -> Bool do"
              , "  yield it[0][0] = $abc and it[0][1] = 3 and it[1] = 4 and it[2][0] = $xyz and it[2][1] = 5"
              , "yield f(3; 4; 5)"
              ]) "true"
        , programCase "named access satisfies a declared output type"
            "f := ({abc? : Nat} -> Nat do yield it.abc + 1)\nyield f 6"
            "7"
        , programCase "computed input schemas preserve names without special functions"
            (unlines
              [ "Slots := (() -> Any do yield (abc? : Nat; Nat))"
              , "f := {Slots (),} -> Bool do"
              , "  yield it.abc = 3 and it[1] = 4"
              , "yield f(3; 4)"
              ]) "true"
        , programCase "aliased schemas preserve names"
            (unlines
              [ "Schema := (abc? : Nat; Nat)"
              , "f := Schema -> Bool do"
              , "  yield it.abc = 3 and it[1] = 4"
              , "yield f(3; 4)"
              ]) "true"
        , programCase "projected schemas retain names inside the body"
            (unlines
              [ "Slots := &T? -> Any do"
              , "  slots := (^_i :: Nat) -> Any do yield $\"field%(_i)\"? : T"
              , "yield ((^n? :: Nat) -> Any do yield slots[0..n])"
              , "f := {Slots Nat,} -> Any do yield it"
              , "yield ((f(3; 4))[0][1] = 3; (f(3; 4)).field1 = 4)"
              ]) "(true; true)"
        , programCase "projected input maps retain names after returning"
            (unlines
              [ "f := {Args Int,} -> Any do yield it"
              , "yield ((f(3; 4)).arg0 = 3; (f(arg1 : 4, 3)).arg1 = 4)"
              ]) "(true; true)"
        , programCase "empty and singleton unnamed inputs keep their shape"
            (unlines
              [ "emptyInput := (() -> Any do yield it)"
              , "single := (Nat -> Nat do yield it)"
              , "yield (emptyInput() = (); single 8 = 8)"
              ]) "(true; true)"
        , programCase "mixed parameters can be returned positionally"
            "f := ((abc? : Nat; Nat) -> (Nat; Nat) do yield (abc; it[1]))\nyield f(3; 4)"
            "(3; 4)"
        , programCase "named input access works through local bindings"
            "f := ({abc? : Nat} -> Nat do\n  args := it\nyield args.abc)\nyield f 7"
            "7"
        , programCase "unmatched identifiers match argument slots positionally"
            "yield (my_val : 3) of {value : Int}"
            "true"
        , programCase "private regular names may be omitted but not changed"
            (unlines
              [ "yield (5 of (_x : Int);"
              , "  (_x : 5) of (_x : Int);"
              , "  not ((_y : 5) of (_x : Int)))"
              ])
            "(true; true; true)"
        , programCase "private argumentative-map names may be changed"
            (unlines
              [ "yield (5 of {_x : Int};"
              , "  (_x : 5) of {_x : Int};"
              , "  (_y : 5) of {_x : Int})"
              ])
            "(true; true; true)"
        , programCase "private names compose with specification"
            (unlines
              [ "yield ((5 ~> (_x : Int)) of (_x : Int);"
              , "  ((_x : Int) <~ 5) of (_x : Int);"
              , "  (5 ~> {_x : Int}) of {_x : Int};"
              , "  ({_x : Int} <~ 5) of {_x : Int})"
              ])
            "(true; true; true; true)"
        , programCase "matching identifiers reserve their candidate"
            "yield (my_val : 3) of {value : Int, my_val : Str}"
            "false"
        , programCase "reserved identifiers do not fill other required slots"
            "yield (my_val : 3) of {value : Str; my_val : Int}"
            "false"
        , programCase "identifier maps do not inhabit unnamed recursive lists"
            "yield (arg0 : 1; arg1 : 2; arg2 : 3) of List Int"
            "false"
        ]
    , testGroup "typing"
        [ expressionCase "contravariant input and covariant output"
            "(Int -> Nat) of (Nat -> Int)"
            "true"
        , expressionCase "invalid function variance"
            "(Nat -> Int) of (Int -> Nat)"
            "false"
        , programCase "private domains are compatible with unnamed domains"
            (unlines
              [ "yield ((Int -> Nat) of ((_x : Int) -> Nat);"
              , "  ((_x : Int) -> Nat) of (Int -> Nat);"
              , "  not (((_x : Int) -> Nat) of ((_y : Int) -> Nat)))"
              ])
            "(true; true; true)"
        , programCase "private codomains are compatible with unnamed codomains"
            (unlines
              [ "yield ((Nat -> (_x : Int)) of (Nat -> Int);"
              , "  (Nat -> Int) of (Nat -> (_x : Int));"
              , "  not ((Nat -> (_x : Int)) of (Nat -> (_y : Int))))"
              ])
            "(true; true; true)"
        , programCase "required names accept matching named input"
            "f := ({x:Int} -> Int do yield x+1)\nyield f (x:2)"
            "3"
        , programFailureCase "required names reject positional input"
            "f := ({x:Int} -> Int do yield x+1)\nyield f 2"
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "written order resolves otherwise ambiguous arguments"
            "f := ({x?:Int;y?:Int} -> Int do yield x+y)\nyield f {2;3}"
            "5"
        , programCase "ordered private parameter is positional inside the call"
            ( "f := ((_x:Int) -> Int do yield this.$\"_x\"+1)\n"
                <> "yield f 2"
            )
            "3"
        , programCase "private parameter remains in the positional argument aggregate"
            ( "f := ((_x:Nat) -> Nat do yield it[0][1])\n"
                <> "yield f 2"
            )
            "2"
        , programCase "private parameter is bound directly in the body"
            "f := ((_x:Int) -> Int do yield _x+1)\nyield f 2"
            "3"
        , programFailureCase
            "ordered private parameter rejects its written name"
            ( "f := ((_x:Int) -> Int do yield _x+1)\n"
                <> "yield f (_x:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase
            "ordered private parameter rejects a named written value"
            ( "f := ((_x:Int) -> Int do yield _x+1)\n"
                <> "yield f (_x :2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase
            "singleton argumentative-map private parameter is positional"
            ( "f := ({_x:Int} -> Int do yield _x+1)\n"
                <> "yield f 2"
            )
            "3"
        , programFailureCase
            "singleton argumentative-map private parameter rejects its written name"
            ( "f := ({_x:Int} -> Int do yield ~\"_x\"+1)\n"
                <> "yield f (_x:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "private argumentative-map parameters preserve written order"
            ( "sum := ({_x:Int;_y:Int} -> Int do "
                <> "yield _x+_y)\nyield sum (1;2)"
            )
            "3"
        , programCase "private sequenced parameters bind in the body"
            ( "sum := (_x : Int; _y : Int) -> Int do "
                <> "yield _x + _y\nyield sum (1; 2)"
            )
            "3"
        , programFailureCase "private parameter slots reject named input"
            ( "sum := ({_x:Int;_y:Int} -> Int do "
                <> "yield ~\"_x\"+~\"_y\")\nyield sum (_x:1,_y:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase "private parameter slots reject unrelated names"
            ( "sum := (_x:Int,_y:Int) -> Int do "
                <> "yield _x+_y\nyield sum (left:1,right:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase "ambiguous reorder is reported structurally"
            ( "f := ({a?:Int;b?:Str;c?:Str} -> Int do yield a)\n"
                <> "yield f ($x;$y;5)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed
                AmbiguousFunctionArgumentBindings))
        , programFailureCase "declared result rejects the returned value"
            "f := ({a?:Int} -> Str do yield a+1)\nyield f 5"
            (SourceEvaluationFailure
              (AtlasMapFederationOperationRefuted
                AtlasMapFederationSpecificationHasNoMatchingMember))
        , programFailureCase "required named Maybe parameter rejects an unnamed value"
            "f := ({x:Maybe Int} -> Maybe Int do yield x)\nyield f nothing"
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "function type annotates an identifier"
            "yield (callback : (Nat -> Nat)) of (callback : (Nat -> Nat))"
            "true"
        , programCase "block binding accepts a canonical function annotation"
            "callback := (Nat -> Nat)\nyield callback of (Nat -> Nat)"
            "true"
        , expressionCase "syntax category can annotate an identifier"
            "node : Datra.Expr"
            "node : Datra.Expr"
        , programCase "function parameter annotation is canonical"
            "f := ({callback?:(Nat -> Nat)} -> Nat do yield 0)\nyield f ({n?:Nat} -> Nat do yield n)"
            "0"
        ]
    , testGroup "generic products"
        [ programCase "generic products project indexed values"
            "yield ((&i? :: from 0 to 2) -> Any do yield i)[1]"
            "1"
        , programCase "optional binder accepts positional witnesses"
            ( "identity := ({value? : &T? :: Any} -> T do yield value)\n"
                <> "yield identity (Nat; 5)"
            )
            "5"
        , programCase "optional binder accepts named dependent arguments"
            ( "identity := ({value? : &T? :: Any} -> T do yield value)\n"
                <> "yield identity {T : Nat; value : 5}"
            )
            "5"
        , programCase "required binder accepts only its named identifier form"
            ( "identity := ({value? : &T :: Any} -> T do yield value)\n"
                <> "yield identity {T : Nat; value : 5}"
            )
            "5"
        , programFailureCase "required binder rejects a positional witness"
            ( "identity := ({value? : &T :: Any} -> T do yield value)\n"
                <> "yield identity (Nat; 5)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase "dependent value must inhabit its selected type"
            ( "identity := ({value? : &T? :: Any} -> T do yield value)\n"
                <> "yield identity (Nat; \"bad\")"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "dependent binders scope sequentially"
            ( "identity := ({marker? : &T? :: Any; value? : &U? :: T} -> U do yield value)\n"
                <> "yield identity (Any; Nat; 0; 5)"
            )
            "5"
        , programCase "dependent product composes with of"
            ( "identity := ({value? : &T? :: Any} -> T do yield value)\n"
                <> "yield identity of ({value? : &T? :: Any} -> T)"
            )
            "true"
        , programCase "dependent product composes with specification"
            ( "identity := ({value? : &T? :: Any} -> T do yield value)\n"
                <> "yield (identity ~> ({value? : &T? :: Any} -> T)) (Nat; 5)"
            )
            "5"
        , programFailureCase "ordinary parameters do not bind later annotations"
            ( "bad := ({T? : Any; value? : T} -> Any do yield value)\n"
                <> "yield bad"
            )
            (SourceEvaluationFailure (UnknownIdentifier "T"))
        , programCase "mixed dependent binders scope sequentially"
            ( "identity := ({marker? : &T? :: Any; value? : ^U? :: T} "
                <> "-> Bool do yield value of U)\n"
                <> "yield identity (Any; Nat; 0; 5)"
            )
            "true"
        ]
    , recursionTests stdScope
    ]
  where
    expressionCase = expressionCaseIn stdScope
    programCase = programCaseIn stdScope
    programFailureCase = programFailureCaseIn stdScope
    genericOverlapCase = genericOverlapCaseIn stdScope

genericOverlapCaseIn :: StandardLibraryScope -> String -> String -> String -> TestTree
genericOverlapCaseIn stdScope description source witness = HUnit.testCase description $ do
  case runProgramIn stdScope source of
    Left (SourceEvaluationFailure (OverlappingNames overlap)) ->
      assertEqual "shared name" (Just witness) (nameOverlapWitness overlap)
    Left failure -> assertFailure (show failure)
    Right value -> assertFailure (renderInterpretedValue value)

nestedGenericConstructionTests :: TestTree
nestedGenericConstructionTests =
  testGroup "nested generic construction without stdlib"
    [ HUnit.testCase "a dependent signature has the same bounds alone and on its body" $ do
        let dependentSignature = AST.FunctionTypeExpression
              (AST.ArgumentativeMap
                [ parameter "value" (identifier "Result")
                , parameter "upper" (binder "Upper" (identifier "Nat"))
                , parameter "result" (binder "Result" (identifier "Upper"))
                ])
              (identifier "Result")
            attached = AST.FunctionApplication dependentSignature
              (hostDoExpression [] (identifier "value"))
            refined = AST.MapSpecification attached dependentSignature
            supplied = AST.ArgumentativeMap
              [ assigned "Upper" (natural 2)
              , assigned "Result" (natural 2)
              , assigned "upper" (natural 2)
              , assigned "result" (natural 2)
              , assigned "value" (natural 2)
              ]
            contract expression = do
              value <- evaluate expression
              function <- maybe (fail "expected a function signature") pure
                (interpretedFunction value)
              pure (interpretedSemantics (functionDomain function),
                interpretedSemantics (functionCodomain function))
        expected <- contract dependentSignature
        mapM_ (\callable -> do
          actual <- contract callable
          assertEqual "the callable retains the standalone contract" expected actual
          assertValue "2" (AST.FunctionApplication callable supplied))
          [attached, refined]
    , HUnit.testCase "outer invocation supplies the bound for a projected row" $
        case evaluateWithRanges
          (AST.MapAccess (instantiate reference) (natural 1)) of
          Left failure -> assertFailure (show failure)
          Right value -> assertEqual "the row retains the ordinal witness"
            (Just (finiteOrdinal 2)) (snd <$> interpretedExplicitOrdinal value)
    , HUnit.testCase "ordinary invocation supplies a witness to the same body" $
        assertValue "2"
          (AST.FunctionApplication (instantiate reference) (natural 2))
    , HUnit.testCase "constructing a projection leaves an unused row body unevaluated" $
        case evaluateWithRanges (instantiate missing) of
          Left failure -> assertFailure (show failure)
          Right value -> assertBool "the result is still callable"
            (maybe False (const True) (interpretedFunction value))
    , HUnit.testCase "a failing projected row reports its evaluation failure" $
        case evaluateWithRanges
          (AST.MapAccess (instantiate missing) (natural 1)) of
          Left failure -> assertEqual "the row failure is visible"
            (UnknownIdentifier "missingRow") failure
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "an unavailable ordinal capability leaves collection and named projection usable" $ do
        bound <- range13Value
        declBlock <- either (fail . show) pure $
          executeExpressionInScope hostScope $
            hostDoExpression
              [ AST.addDeclarationModifier AST.DeclarationRule
                  (AST.declareValue
                    (AST.literalIdentifierExpression (ident "second"))
                    (natural 2))
              , AST.addDeclarationModifier AST.DeclarationRule
                  (AST.declareValue
                    (AST.IdentifierExpression (testStringTemplate
                      [ templateLiteral "expr "
                      , AST.TemplateInterpolation (AST.ScopedExpression (identifier "Datra") (identifier "Expr"))
                      ]))
                    (natural 3))
              ]
              (identifier "this")
        family <- maybe (fail "expected declaration family") pure
          (interpretedDependentDeclarationFamily declBlock)
        let rows = withDependentDeclarationFamily family bound
            evaluateWithRows expression = either (fail . show) pure $
              evaluateClosedWithDeclarations [hostBinding, evaluatedDependentDeclaration "rows" rows] expression
            callable = instantiateWith (identifier "rows") reference
        value <- evaluateWithRows callable
        projected <- maybe (fail "expected the retained named projection") pure
          (interpretedDependentDeclarationFamily value)
        named <- either (fail . show) pure (lookupFamilyMember projected "second")
        assertEqual "a concrete name selects its mapped row" (Just "2")
          (renderInterpretedValue . namedMemberValue <$> named)
        row <- evaluateWithRows (AST.MapAccess callable (natural 0))
        assertEqual "the checked map shell uses the collection" "2" (renderInterpretedValue row)
    , HUnit.testCase "equivalent function refinement keeps named and ordinal rows" $ do
        bound <- range13Value
        let rows = withDependentDeclarationFamily
              (finiteNamedFamily [("first", naturalValue 1), ("second", naturalValue 2), ("third", naturalValue 3)])
              bound
            evaluateWithRows expression = either (fail . show) pure $
              evaluateClosedWithDeclarations [hostBinding, evaluatedDependentDeclaration "rows" rows] expression
            original = instantiateWith (identifier "rows") reference
            refined = AST.MapSpecification original
              (innerSignature AST.GenericProduct (identifier "rows"))
        mapM_ (\callable -> do
          outcome <- evaluateWithRows (AST.FunctionApplication callable (natural 2))
          assertEqual "ordinary application" "2" (renderInterpretedValue outcome)
          ordinal <- evaluateWithRows (AST.MapAccess callable (natural 1))
          assertEqual "ordinal projection" "2" (renderInterpretedValue ordinal)
          value <- evaluateWithRows callable
          view <- maybe (fail "the callable has no named projection") pure (interpretedDependentDeclarationFamily value)
          named <- either (fail . show) pure (lookupFamilyMember view "third")
          assertEqual "named projection" (Just "3")
            (renderInterpretedValue . namedMemberValue <$> named))
          [original, refined]
    , HUnit.testCase "equivalent function refinement keeps existential packages" $ do
        let bound = identifier "range_1_3"
            original = instantiateGeneric AST.GenericSum bound (natural 20)
            refined = AST.MapSpecification original (innerSignature AST.GenericSum bound)
            package = AST.AtlasMap [natural 2, natural 20]
        expected <- interpretedSemantics <$> evaluate package
        mapM_ (\callable -> do
          result <- evaluate (AST.MapSpecification package callable)
          assertEqual "the dependent sum accepts its witness and fibre"
            expected (interpretedSemantics result))
          [original, refined]
    , HUnit.testCase "narrowed function refinement cannot use the old projection" $ do
        let refined = AST.MapSpecification (instantiate reference)
              (innerSignature AST.GenericProduct (identifier "range_2_3"))
        assertValue "2" (AST.FunctionApplication refined (natural 2))
        assertBool "the refined signature rejects a formerly valid input"
          (case evaluateWithRanges (AST.FunctionApplication refined (natural 1)) of
            Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
            _ -> False)
        assertBool "ordinal access cannot recover the excluded witness"
          (case evaluateWithRanges (AST.MapAccess refined (natural 0)) of
            Left (AccessRejected _) -> True
            _ -> False)
    , HUnit.testCase "narrowing a sum preserves existential protection" $ do
        let original = instantiateGeneric AST.GenericSum (identifier "range_1_3") reference
            refined = AST.MapSpecification original
              (innerSignature AST.GenericSum (identifier "range_2_3"))
        _ <- evaluate refined
        assertBool "a valid call still cannot return the protected witness through Any"
          (case evaluateWithRanges (AST.FunctionApplication refined (natural 2)) of
            Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
            _ -> False)
        assertBool "the old ordinal callback is unavailable for the narrowed sum"
          (case evaluateWithRanges (AST.MapAccess refined (natural 0)) of
            Left (AccessRejected _) -> True
            _ -> False)
    , HUnit.testCase "named projection distinguishes empty and failing rows" $ do
        bound <- range13Value
        let source = withDependentDeclarationFamily
              (finiteNamedFamily [("skip", naturalValue 1), ("keep", naturalValue 2), ("fail", naturalValue 3)])
              bound
            filtered = testConditional
              (AST.Equality reference (natural 1))
              (AST.AtlasMap [])
              (testConditional
                (AST.Equality reference (natural 2))
                (natural 20) missing)
        case evaluateClosedWithDeclarations
          [hostBinding, evaluatedDependentDeclaration "rows" source]
          (instantiateWith (identifier "rows") filtered) of
          Left failure -> assertFailure (show failure)
          Right value -> case interpretedDependentDeclarationFamily value of
            Nothing -> assertFailure "the generic projection lost its names"
            Just projected -> do
              case lookupFamilyMember projected "skip" of
                Right Nothing -> pure ()
                _ -> assertFailure "a filtered member should be absent"
              case lookupFamilyMember projected "keep" of
                Right (Just member) -> assertEqual "selected member" "20"
                  (renderInterpretedValue (namedMemberValue member))
                _ -> assertFailure "the retained member should be available"
              case lookupFamilyMember projected "fail" of
                Left failure -> assertEqual "checked row failure"
                  (UnknownIdentifier "missingRow") failure
                _ -> assertFailure "a failing member should report its cause"
    , HUnit.testCase "unnamed generic rows preserve checked witness failures" $ do
        let rowFailure = UnknownIdentifier "unavailable_witness"
            witnessAt position = case naturalAtOrdinal position of
              Just 0 -> Right (Just (naturalValue 1))
              Just 1 -> Left rowFailure
              _ -> Right Nothing
            source = makeCheckedLazyMapValue (finiteOrdinal 3) witnessAt
            filtered = testConditional (AST.Equality reference (natural 1))
              (AST.AtlasMap []) reference
            callable = AST.FunctionApplication
              (innerSignature AST.GenericProduct (identifier "entries"))
              (hostDoExpression [] filtered)
        projected <- either (fail . show) pure (evaluateClosedWithDeclarations
          [hostBinding, evaluatedDependentDeclaration "entries" source] callable)
        let row = interpretedMapValueAtChecked (interpretedMap projected) . finiteOrdinal
        case (row 0, row 1, row 2) of
          (Right Nothing, Left failure, Right Nothing) ->
            assertEqual "the second source ordinal retains its error" rowFailure failure
          _ -> assertFailure "ordinal projection did not distinguish filtered, failing, and absent rows"
    , HUnit.testCase "a named generic row can retain a callable" $ do
        bound <- either (fail . show) pure (valuedNaturalRangeValue 1 1)
        let source = withDependentDeclarationFamily
              (finiteNamedFamily [("callback", naturalValue 1)]) bound
            nestedCallable = AST.FunctionApplication
              (AST.FunctionTypeExpression testAnyExpr testAnyExpr)
              (hostDoExpression [] reference)
            callable = instantiateWith (identifier "rows") nestedCallable
        projected <- either (fail . show) pure (evaluateClosedWithDeclarations
          [hostBinding, evaluatedDependentDeclaration "rows" source] callable)
        view <- maybe (fail "expected a named map view") pure (interpretedDependentDeclarationFamily projected)
        callback <- either (fail . show) pure (lookupFamilyMember view "callback")
          >>= maybe (fail "the callable was dropped") (pure . namedMemberValue)
        result <- either (fail . show) pure (evaluateClosedWithDeclarations
          [evaluatedDependentDeclaration "callback" callback]
          (AST.FunctionApplication (identifier "callback") (natural 0)))
        assertEqual "the projected callable retains the selected witness"
          (interpretedSemantics (naturalValue 1)) (interpretedSemantics result)
    , HUnit.testCase "generic map filtering preserves optional-name specification" $ do
        let target = optionalDependentType "visible" (identifier "Nat")
            plain = declarationValue "visible" (natural 2)
            filterBody = testConditional
              (AST.Equality reference (natural 1))
              (AST.AtlasMap []) (declarationValue "visible" reference)
            callable = instantiateWith (identifier "rows") filterBody
            selected = AST.MapAccess callable (natural 1)
        bound <- either (fail . show) pure (valuedNaturalRangeValue 1 2)
        let source = withDependentDeclarationFamily
              (finiteNamedFamily [("_hidden", naturalValue 1), ("visible", naturalValue 2)]) bound
            evaluateWithRows = either (fail . show) pure . evaluateClosedWithDeclarations
              [ hostBinding
              , evaluatedDependentDeclaration "Nat" (either (error . show) id naturalTypeValue)
              , evaluatedDependentDeclaration "rows" source
              ]
        filtered <- evaluateWithRows callable
        view <- maybe (fail "expected the filtered named projection") pure (interpretedDependentDeclarationFamily filtered)
        hidden <- either (fail . show) pure (lookupFamilyMember view "_hidden")
        assertBool "the filtered row is absent" (maybe True (const False) hidden)
        visibleMember <- either (fail . show) pure (lookupFamilyMember view "visible")
          >>= maybe (fail "expected the retained visible row") pure
        ordinal <- evaluateWithRows selected
        assertEqual "named and ordinal selection retain the same ordinary value"
          (interpretedSemantics ordinal)
          (interpretedSemantics (namedMemberValue visibleMember))
        expected <- evaluate (AST.MapSpecification plain target)
        specified <- traverse evaluateWithRows
          [ AST.MapSpecification selected target
          ]
        mapM_ (assertEqual "specification preserves the optional name"
          (interpretedSemantics expected) . interpretedSemantics) specified
        optionalTarget <- evaluate target
        included <- either (fail . show) pure (subfederationValues ordinal optionalTarget)
        assertEqual "the retained value inhabits the optional-name family"
          (interpretedSemantics (booleanValue True)) (interpretedSemantics included)
    ]
  where
    identifier = AST.IdentifierReference . ident
    parameter = dependentArgumentType
    assigned = declarationValue
    binder name bound = AST.GenericIntroductionExpression AST.GenericArgument
      { AST.genericArgumentPolarity = AST.GenericProduct
      , AST.genericArgumentName = AST.literalIdentifierExpression (ident name)
      , AST.genericArgumentBound = Just bound
      }
    reference = identifier "entry"
    missing = identifier "missingRow"
    range13Value = either (fail . show) pure (valuedNaturalRangeValue 1 3)
    rangeBindings =
      [ hostBinding
      , evaluatedDependentDeclaration "Nat"
          (either (error . show) id naturalTypeValue)
      , evaluatedDependentDeclaration "range_1_3"
          (either (error . show) id (valuedNaturalRangeValue 1 3))
      , evaluatedDependentDeclaration "range_2_3"
          (either (error . show) id (valuedNaturalRangeValue 2 3))
      ]
    evaluateWithRanges = evaluateClosedWithDeclarations rangeBindings
    instantiate = instantiateWith (identifier "range_1_3")
    instantiateWith = instantiateGeneric AST.GenericProduct
    instantiateGeneric polarity input body = AST.FunctionApplication outer input
      where
        outer = AST.FunctionApplication
          (AST.FunctionTypeExpression domain testAnyExpr)
          (hostDoExpression [] inner)
        domain = AST.ArgumentativeMap
          [ optionalDependentType "entries" testAnyExpr
          ]
        inner = AST.FunctionApplication (innerSignature polarity (identifier "entries"))
          (hostDoExpression [] body)
    innerSignature polarity bound = AST.FunctionTypeExpression
      (AST.GenericIntroductionExpression AST.GenericArgument
          { AST.genericArgumentPolarity = polarity
          , AST.genericArgumentName =
              AST.OptionalType (AST.literalIdentifierExpression (ident "entry"))
          , AST.genericArgumentBound = Just bound
          }) testAnyExpr
    evaluate = either (fail . show) pure . evaluateWithRanges
    assertValue expected expression =
      case evaluateWithRanges expression of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "selected result" expected (renderInterpretedValue value)

finiteNamedFamily :: [(String, InterpretedValue)] -> DependentDeclarationFamily
finiteNamedFamily entries =
  indexedDeclarationFamily
    [ (name, testNameLang name)
    | (name, _) <- entries
    ]
    (\idx -> Right (lookup idx (zip [0 :: Natural ..] (map snd entries))))

lookupFamilyMember
  :: DependentDeclarationFamily
  -> String
  -> Either InterpretingError (Maybe NamedMember)
lookupFamilyMember family name = case Strings.nonEmptyFromText name of
  Nothing -> Right Nothing
  Just candidate -> do
    matched <- selectNamedNamespaceMember (dependentDeclarationFamilyNamespace family) candidate
    traverse demandNamedMember matched

genericDomainOwnershipTests :: TestTree
genericDomainOwnershipTests =
  testGroup "generic domain ownership without stdlib"
    [ HUnit.testCase "either name supplies the same generic witness" $ do
        assertWitness "7" (apply (named "first" 7))
        assertWitness "8" (apply (named "second" 8))
    , HUnit.testCase "two aliases cannot supply one generic slot twice" $
        case evaluateClosedWithDeclarations [hostBinding]
          (apply (AST.ArgumentativeMap [named "first" 7, named "second" 8])) of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "an overlap at a secondary name uses the shared diagnostic" $
        case evaluateClosedExpression
          (AST.FunctionTypeExpression
            (AST.ArgumentativeMap [introduction AST.GenericProduct, named "second" 8])
            testAnyExpr) of
          Left (OverlappingNames overlap) -> do
            assertEqual "the common name" (Just "second") (nameOverlapWitness overlap)
            assertBool "retain both structural providers"
              (maybe False (const True) (nameOverlapProviders overlap))
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "a standalone map cannot own an introduction" $ do
        assertUnowned "&" (AST.AtlasMap [introduction AST.GenericProduct, testAnyExpr])
        assertUnowned "^" (AST.ArgumentativeMap [introduction AST.GenericSum])
    , HUnit.testCase "an existential alias permits a public observation" $
        case evaluateClosedWithDeclarations [hostBinding]
          (AST.FunctionApplication
            (bind AST.GenericSum (AST.Equality witness witness)) (named "second" 8)) of
          Left failure -> assertFailure (show failure)
          Right value -> assertEqual "the bound witness"
            (interpretedSemantics (booleanValue True))
            (interpretedSemantics value)
    , HUnit.testCase "constructing a sum without a range envelope leaves its body untouched" $
        case evaluateClosedWithDeclarations
          [ hostBinding
          , evaluatedDependentDeclaration "unusedRows"
              (makeCheckedLazyMapValue (finiteOrdinal 1)
                (\_ -> error "forced an uncalled sum body"))
          ]
          (bind AST.GenericSum
            (AST.MapAccess
              (AST.IdentifierReference (ident "unusedRows"))
              (natural 0))) of
          Left failure -> assertFailure (show failure)
          Right value -> assertBool "the result remains callable"
            (maybe False (const True) (interpretedFunction value))
    , HUnit.testCase "an existential alias cannot escape through Any" $
        case evaluateClosedWithDeclarations [hostBinding]
          (AST.FunctionApplication (bind AST.GenericSum witness) (named "second" 8)) of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "open names route and resolve the same witness" $ do
        let names = prefixed "type "
            signature = AST.FunctionTypeExpression
              (introductionWith AST.GenericProduct names (reference "Nat"))
              (reference "type contract")
            function = AST.FunctionApplication signature
              (hostDoExpression [] (reference "type body"))
        decoded <- either (fail . show) (pure . locatedValue)
          (parseDatraAstLocatedWithSourceName "generic-name-family.ast" (renderExpression function))
        mapM_ (\callable -> mapM_ (\supplied -> do
            value <- evaluateOpen (AST.FunctionApplication callable (named supplied 7))
              >>= either (fail . show) pure
            assertEqual "all accepted names share the slot" "7" (renderInterpretedValue value))
          ["type first", "type second"]) [function, decoded]
    , HUnit.testCase "an inner open generic shadows the outer witness" $ do
        let signature = AST.FunctionTypeExpression
              (introductionWith AST.GenericProduct (prefixed "type ") (reference "Nat"))
              testAnyExpr
            function body = AST.FunctionApplication signature (hostDoExpression [] body)
            inner = function (reference "type value")
            outer = function (AST.FunctionApplication inner (named "type inner" 9))
        result <- evaluateOpen (AST.FunctionApplication outer (named "type outer" 7))
          >>= either (fail . show) pure
        assertEqual "the inner witness owns the shared spelling" "9" (renderInterpretedValue result)
    , HUnit.testCase "an open generic detects a forward reference through another spelling" $ do
        let unavailable = "type before witness"
            signature = AST.FunctionTypeExpression
              (introductionWith AST.GenericProduct (prefixed "type ") (reference unavailable))
              testAnyExpr
        result <- evaluateOpen signature
        case result of
          Left (ForwardGenericBoundReference _ name) -> assertEqual "the unavailable alias" unavailable name
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "an open product inherits protection from an earlier open sum" $ do
        let signature = AST.FunctionTypeExpression
              (AST.ArgumentativeMap
                [ introductionWith AST.GenericSum (prefixed "secret ") (reference "Nat")
                , introductionWith AST.GenericProduct (prefixed "derived ") (reference "secret bound")
                ]) testAnyExpr
            witnessValue = reference "derived body"
            applyBody body = AST.FunctionApplication
              (AST.FunctionApplication signature (hostDoExpression [] body))
              (AST.AtlasMap [named "secret input" 7, named "derived input" 7])
        closed <- evaluateOpen (applyBody (AST.Equality witnessValue witnessValue))
          >>= either (fail . show) pure
        assertEqual "a public observation may escape"
          (interpretedSemantics (booleanValue True))
          (interpretedSemantics closed)
        escaped <- evaluateOpen (applyBody witnessValue)
        case escaped of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "PR 2A: inner helper preserves outer existential provenance without clobbering" $ do
        let outerSig = AST.FunctionTypeExpression
              (AST.AtlasMap
                [ introductionWith AST.GenericSum (AST.literalIdentifierExpression (ident "A")) (reference "Nat")
                , dependentArgumentType "a" (reference "A")
                ])
              testAnyExpr
            helperSig = AST.FunctionTypeExpression (optionalDependentType "x" testAnyExpr) testAnyExpr
            helperFn = AST.FunctionApplication helperSig
              (hostDoExpression [] (AST.AtlasMap [reference "x", natural 1]))
            helperDecl = AST.declareValue (AST.literalIdentifierExpression (ident "g")) helperFn
            callHelper = AST.FunctionApplication (reference "g") (reference "a")
            -- Public observations on (g a) inside outer succeed because g preserves
            -- A's occurrence instead of clobbering it with g's activation.
            observedOuter = AST.FunctionApplication
              (AST.FunctionApplication outerSig
                (hostDoExpression [helperDecl]
                  (AST.AtlasMap
                    [ AST.Equality (AST.MapAccess callHelper (natural 0)) (reference "a")
                    , AST.Equality (AST.MapAccess callHelper (natural 1)) (natural 1)
                    ])))
              (AST.AtlasMap [named "A" 7, named "a" 7])
            -- Returning (g a) directly out of outer still rejects because A escapes outer.
            escapingOuter = AST.FunctionApplication
              (AST.FunctionApplication outerSig
                (hostDoExpression [helperDecl] callHelper))
              (AST.AtlasMap [named "A" 7, named "a" 7])
        observed <- evaluateOpen observedOuter >>= either (fail . show) pure
        assertEqual "inner helper return stays accessible inside outer existential scope"
          (interpretedSemantics (makeFlatAtlasMap [booleanValue True, booleanValue True]))
          (interpretedSemantics observed)
        escaped <- evaluateOpen escapingOuter
        case escaped of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "mixed generic projection preserves dependent witness protection" $ do
        bounds <- either (fail . show) pure (valuedNaturalRangeValue 1 3)
        let source = withDependentDeclarationFamily
              (finiteNamedFamily [("first", naturalValue 1), ("second", naturalValue 2), ("third", naturalValue 3)])
              bounds
            evaluate label bindings expression =
              either (fail . ((label <> ": ") <>) . show) pure (evaluateClosedWithDeclarations
                ([ hostBinding
                 , evaluatedDependentDeclaration "witnesses" source
                 , evaluatedDependentDeclaration "Never" neverValue
                 ] <> bindings) expression)
            signature output = AST.FunctionTypeExpression
              (AST.ArgumentativeMap
                [ introductionWith AST.GenericSum (asciiString "secret") (reference "witnesses")
                , introductionWith AST.GenericProduct (asciiString "derived") (reference "secret")
                ]) output
            derived = reference "derived"
            callable output body = AST.FunctionApplication (signature output) (hostDoExpression [] body)
            ordinary function = AST.FunctionApplication function (AST.AtlasMap
              [named "secret" 2, named "derived" 2])
            access base index = AST.MapAccess base (natural index)
            comparePaths label expected function = do
              let check path = assertEqual (label <> " " <> path)
                    (interpretedSemantics expected) . interpretedSemantics
              direct <- evaluate (label <> " ordinary") [] (ordinary function)
              check "ordinary" direct
              ordinal <- evaluate (label <> " ordinal") [] (access (access function 1) 0)
              check "ordinal" ordinal
              value <- evaluate (label <> " callable") [] function
              view <- maybe (fail "expected the named projection") pure (interpretedDependentDeclarationFamily value)
              selected <- either (fail . show) pure (lookupFamilyMember view "second")
                >>= maybe (fail "expected the second witness") pure
              namedRow <- evaluate (label <> " named")
                [evaluatedDependentDeclaration "row" (namedMemberValue selected)]
                (access (reference "row") 0)
              check "named" namedRow
        comparePaths "closed observation" (booleanValue True)
          (callable testAnyExpr (AST.Equality derived (natural 2)))
        comparePaths "protected witness" neverValue (callable (reference "Never") derived)
        comparePaths "protected closure" neverValue
          (callable (reference "Never")
            (AST.FunctionApplication (AST.FunctionTypeExpression testAnyExpr testAnyExpr)
              (hostDoExpression [] derived)))
        comparePaths "protected dependent argument" neverValue
          (callable (reference "Never")
            (declarationValue "value" derived))
    , HUnit.testCase "incompatible open prefixes prove generic disjointness" $ do
        value <- evaluateOpen (twoOpenNames (prefixed "first ") (prefixed "second "))
          >>= either (fail . show) pure
        assertBool "the disjoint signature is usable" (maybe False (const True) (interpretedFunction value))
    , HUnit.testCase "compatible open families can prove a shared representative" $
        expectOpenOverlap (Just "type nested ")
          (twoOpenNames (prefixed "type ") (prefixed "type nested "))
    , HUnit.testCase "open images prove a shared witness across prefix and suffix families" $
        expectOpenOverlap (Just "type tail") (twoOpenNames (prefixed "type ")
          (AST.MapConcatenation (reference "spellings") (asciiString " tail")))
    , HUnit.testCase "a concrete member proves overlap with an open binder" $
        expectOpenOverlap (Just "type concrete")
          (twoOpenNames (prefixed "type ") (asciiString "type concrete"))
    ]
  where
    introduction polarity = introductionWith polarity
      (AST.EitherType (asciiString "first") (asciiString "second"))
      testAnyExpr
    introductionWith polarity names bound = AST.GenericIntroductionExpression AST.GenericArgument
      { AST.genericArgumentPolarity = polarity
      , AST.genericArgumentName = AST.IdentifierExpression names
      , AST.genericArgumentBound = Just bound
      }
    reference = AST.IdentifierReference . ident
    witness = reference "second"
    prefixed prefix = AST.MapConcatenation (asciiString prefix) (reference "spellings")
    twoOpenNames left right = AST.FunctionTypeExpression
      (AST.ArgumentativeMap (map (\names -> introductionWith AST.GenericProduct names testAnyExpr)
        [left, right])) testAnyExpr
    evaluateOpen expression = do
      natType <- either (fail . show) pure naturalTypeValue
      let spellings = coalizeValue (listTypeValue charTypeValue)
      pure (evaluateClosedWithDeclarations
        [ hostBinding
        , evaluatedDependentDeclaration "Nat" natType
        , evaluatedDependentDeclaration "spellings" spellings
        ] expression)
    expectOpenOverlap expected signature = do
      result <- evaluateOpen signature
      case result of
        Left (OverlappingNames overlap) ->
          assertEqual "the federation comparison retains its witness" expected (nameOverlapWitness overlap)
        Left failure -> assertFailure (show failure)
        Right value -> assertFailure (renderInterpretedValue value)
    apply = AST.FunctionApplication (bind AST.GenericProduct witness)
    bind polarity result = AST.FunctionApplication
      (AST.FunctionTypeExpression (AST.ArgumentativeMap
        [introduction polarity]) testAnyExpr)
      (hostDoExpression [] result)
    named name value = declarationValue name (natural value)
    assertWitness expected expressionValue = case evaluateClosedWithDeclarations [hostBinding] expressionValue of
      Left failure -> assertFailure (show failure)
      Right value -> assertEqual "the bound witness" expected (renderInterpretedValue value)
    assertUnowned operator expressionValue = case evaluateClosedExpression expressionValue of
      Left failure -> assertEqual "the existing diagnostic"
        (GenericIntroductionOutsideFunctionType operator) failure
      Right value -> assertFailure (renderInterpretedValue value)

pr1aGenericAndOverloadTests :: TestTree
pr1aGenericAndOverloadTests =
  testGroup "PR 1A generic scoping, unified slots, error preservation, and lazy views"
    [ HUnit.testCase "unnamed generic-dependent parameter validates against instantiated generic" $ do
        -- ((&T :: Any); T) -> Any
        let fn = AST.FunctionApplication
              (AST.FunctionTypeExpression
                (AST.AtlasMap [intro AST.GenericProduct "T" testAnyExpr, ref "T"])
                testAnyExpr)
              (hostDoExpression [] (natural 1))
        ok <- evalBase (AST.FunctionApplication fn (AST.AtlasMap [ref "Nat", natural 3]))
        assertEqual "positive control accepts matching unnamed slot" "1" (renderInterpretedValue ok)
        err <- evalBaseRaw (AST.FunctionApplication fn (AST.AtlasMap [ref "Nat", asciiString "bad"]))
        assertEqual "negative control rejects mismatched unnamed slot"
          (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          (fmap renderInterpretedValue err)

    , HUnit.testCase "inline multi-branch existential GenericIntroductionExpression enforces ^T protection without synthetic AST rewriting" $ do
        -- (x : ^($"T" | $"U") :: Any) -> Any
        let multiIntro = AST.GenericIntroductionExpression AST.GenericArgument
              { AST.genericArgumentPolarity = AST.GenericSum
              , AST.genericArgumentName =
                  AST.IdentifierExpression (AST.EitherType (asciiString "T") (asciiString "U"))
              , AST.genericArgumentBound = Just testAnyExpr
              }
            mkFn output body = AST.FunctionApplication
              (AST.FunctionTypeExpression
                (AST.DeclarationExpression (AST.declareType (AST.IdentifierExpression (asciiString "x")) multiIntro))
                output)
              (hostDoExpression [] body)
            arg = AST.AtlasMap [ref "Nat", declarationValue "x" (natural 3)]
            badPositional = AST.AtlasMap [ref "Nat", natural 3]
        closedObs <- evalBase (AST.FunctionApplication (mkFn testAnyExpr (AST.Equality (ref "x") (natural 3))) arg)
        assertEqual "positive control permits closed observation of inline multi-branch ^T parameter"
          (interpretedSemantics (booleanValue True)) (interpretedSemantics closedObs)
        posRejected <- evalBaseRaw (AST.FunctionApplication (mkFn testAnyExpr (AST.Equality (ref "x") (natural 3))) badPositional)
        assertEqual "required public name rejects positional argument"
          (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          (fmap renderInterpretedValue posRejected)
        escaped <- evalBase (AST.FunctionApplication (mkFn (ref "Never") (ref "x")) arg)
        assertEqual "escaping inline multi-branch ^T parameter is blocked as Never"
          (interpretedSemantics neverValue) (interpretedSemantics escaped)

    , HUnit.testCase "MapConcatenation domain parameters receive telescope validation and ^T protection" $ do
        -- ((^T :: Any), (y : T)) -> Any
        let mkFn output body = AST.FunctionApplication
              (AST.FunctionTypeExpression
                (AST.MapConcatenation
                  (intro AST.GenericSum "T" testAnyExpr)
                  (dependentArgumentType "y" (ref "T")))
                output)
              (hostDoExpression [] body)
            goodArg = AST.AtlasMap [ref "Nat", declarationValue "y" (natural 3)]
            badArg = AST.AtlasMap [ref "Nat", declarationValue "y" (asciiString "bad")]
        closedObs <- evalBase (AST.FunctionApplication (mkFn testAnyExpr (AST.Equality (ref "y") (natural 3))) goodArg)
        assertEqual "positive control accepts matching MapConcatenation slot"
          (interpretedSemantics (booleanValue True)) (interpretedSemantics closedObs)
        badRes <- evalBaseRaw (AST.FunctionApplication (mkFn testAnyExpr (ref "y")) badArg)
        assertEqual "mismatched MapConcatenation slot fails validation"
          (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          (fmap renderInterpretedValue badRes)
        escaped <- evalBase (AST.FunctionApplication (mkFn (ref "Never") (ref "y")) goodArg)
        assertEqual "MapConcatenation slot inherits ^T protection"
          (interpretedSemantics neverValue) (interpretedSemantics escaped)

    , HUnit.testCase "EitherType unnamed domain slot validates against instantiated generic" $ do
        -- ((&T :: Any); (T | (tag : Str))) -> Any
        -- Required public name @tag : Str@ is disjoint from @Any@, so the
        -- static signature @Any | (tag : Str)@ is well-formed while each call
        -- validates the unnamed slot against the instantiated @T | (tag : Str)@.
        let fn = AST.FunctionApplication
              (AST.FunctionTypeExpression
                (AST.AtlasMap
                  [ intro AST.GenericProduct "T" testAnyExpr
                  , AST.EitherType (ref "T") (dependentArgumentType "tag" (ref "Str"))
                  ])
                testAnyExpr)
              (hostDoExpression [] (natural 1))
        okNum <- evalBase (AST.FunctionApplication fn (AST.AtlasMap [ref "SmallNat", natural 4]))
        assertEqual "positive control accepts left EitherType branch" "1" (renderInterpretedValue okNum)
        okStr <- evalBase (AST.FunctionApplication fn (AST.AtlasMap [ref "SmallNat", declarationValue "tag" (asciiString "ok")]))
        assertEqual "positive control accepts right EitherType branch" "1" (renderInterpretedValue okStr)
        bad <- evalBaseRaw (AST.FunctionApplication fn (AST.AtlasMap [ref "SmallNat", natural 7]))
        assertEqual "EitherType slot rejects value outside instantiated (0..5) | (tag : Str)"
          (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
          (fmap renderInterpretedValue bad)

    , HUnit.testCase "nested multi-branch generic shadows later outer generic in bound validation" $ do
        -- (&T :: (&($"U" | $"V") -> U); &U :: Any) -> Any should succeed,
        -- while (&T :: U; &U :: Any) -> Any must fail ForwardGenericBoundReference.
        let nestedMultiU = AST.GenericIntroductionExpression AST.GenericArgument
              { AST.genericArgumentPolarity = AST.GenericProduct
              , AST.genericArgumentName =
                  AST.IdentifierExpression (AST.EitherType (asciiString "U") (asciiString "V"))
              , AST.genericArgumentBound = Just testAnyExpr
              }
            shadowedSig = AST.FunctionTypeExpression
              (AST.AtlasMap
                [ intro AST.GenericProduct "T" (AST.FunctionTypeExpression nestedMultiU (ref "U"))
                , intro AST.GenericProduct "U" testAnyExpr
                ])
              testAnyExpr
            forwardSig = AST.FunctionTypeExpression
              (AST.AtlasMap
                [ intro AST.GenericProduct "T" (ref "U")
                , intro AST.GenericProduct "U" testAnyExpr
                ])
              testAnyExpr
        okVal <- evalBase shadowedSig
        assertBool "shadowed nested multi-branch generic signature is accepted"
          (maybe False (const True) (interpretedFunction okVal))
        badRes <- evalBaseRaw forwardSig
        assertEqual "unshadowed forward generic bound reference still fails"
          (Left (ForwardGenericBoundReference "T" "U"))
          (fmap renderInterpretedValue badRes)

    , HUnit.testCase "hard lexical failure in overloaded branch aborts instead of falling through" $ do
        -- Existential branch whose body fails with UnknownIdentifier "missing_boom"
        -- combined with a matching Str branch.
        let brokenExistential = AST.FunctionApplication
              (AST.FunctionTypeExpression
                (AST.AtlasMap [intro AST.GenericSum "T" testAnyExpr])
                testAnyExpr)
              (hostDoExpression [] (ref "missing_boom"))
            branchBroken = AST.FunctionApplication
              (AST.FunctionTypeExpression brokenExistential testAnyExpr)
              (hostDoExpression [] (natural 1))
            branchNat = AST.FunctionApplication
              (AST.FunctionTypeExpression (ref "Nat") testAnyExpr)
              (hostDoExpression [] (natural 1))
            branchStr = AST.FunctionApplication
              (AST.FunctionTypeExpression (ref "Str") testAnyExpr)
              (hostDoExpression [] (natural 2))
            -- Positive control: plain Nat mismatch falls through to Str branch cleanly.
            okCall = AST.FunctionApplication (AST.EitherType branchNat branchStr) (asciiString "hi")
            -- Hard failure: evaluating brokenExistential's package triggers UnknownIdentifier.
            hardCall = AST.FunctionApplication
              (AST.EitherType branchBroken branchStr)
              (AST.AtlasMap [ref "Nat", natural 3])
        okVal <- evalBase okCall
        assertEqual "positive control selects matching branch on ordinary mismatch"
          "2" (renderInterpretedValue okVal)
        hardRes <- evalBaseRaw hardCall
        assertEqual "hard failure aborts overload selection instead of collapsing to NoApplicableFunctionAlternative"
          (Left (UnknownIdentifier "missing_boom"))
          (fmap renderInterpretedValue hardRes)

    , HUnit.testCase "creating a generic existential function does not eagerly force its body" $ do
        -- ((^n :: Nat) -> Any) (do yield missing_boom .. n)
        -- Exercises both genericFamilyEnvelope (reservationTarget) and
        -- genericFunctionCoalizedMapView without forcing the body at creation.
        let lazyFn = AST.FunctionApplication
              (AST.FunctionTypeExpression
                (AST.AtlasMap [intro AST.GenericSum "n" (ref "Nat")])
                testAnyExpr)
              (hostDoExpression [] (AST.SuperEllipsisRange (ref "missing_boom") (ref "n")))
        created <- evalBase lazyFn
        assertBool "function construction succeeds lazily without forcing body"
          (maybe False (const True) (interpretedFunction created))
        demanded <- evalBaseRaw (AST.FunctionApplication lazyFn (natural 2))
        assertEqual "positive control: calling the function forces the body and reports UnknownIdentifier"
          (Left (UnknownIdentifier "missing_boom"))
          (fmap renderInterpretedValue demanded)
    ]
  where
    intro polarity name bound = AST.GenericIntroductionExpression AST.GenericArgument
      { AST.genericArgumentPolarity = polarity
      , AST.genericArgumentName = AST.IdentifierExpression (asciiString name)
      , AST.genericArgumentBound = Just bound
      }
    evalBaseRaw expr = do
      natType <- either (fail . show) pure naturalTypeValue
      smallNatType <- either (fail . show) pure (valuedNaturalRangeValue 0 5)
      let strType = coalizeValue (listTypeValue charTypeValue)
      pure (evaluateClosedWithDeclarations
        [ hostBinding
        , evaluatedDependentDeclaration "Nat" natType
        , evaluatedDependentDeclaration "SmallNat" smallNatType
        , evaluatedDependentDeclaration "Str" strType
        , evaluatedDependentDeclaration "Never" neverValue
        ] expr)
    evalBase expr = evalBaseRaw expr >>= either (fail . show) pure

data ArgumentSchemaCase = ArgumentSchemaCase
  { argumentCaseName :: String
  , argumentCaseDomain :: String
  , argumentCaseBody :: String
  , argumentCaseInput :: String
  , argumentCaseExpected :: String
  }

-- This is the regression matrix for the shared overload/function argument
-- schema.  Each row exercises a distinct routing rule rather than a separate
-- call-only implementation.
argumentSchemaMatrixTests :: StandardLibraryScope -> TestTree
argumentSchemaMatrixTests stdScope =
  testGroup "shared argument-schema matrix"
    [ programCaseIn stdScope (argumentCaseName testCase)
        ( "f := (" <> argumentCaseDomain testCase
            <> " -> Int do yield " <> argumentCaseBody testCase <> ")\n"
            <> "yield f " <> argumentCaseInput testCase
        )
        (argumentCaseExpected testCase)
    | testCase <-
        [ ArgumentSchemaCase
            "written order wins for equal positional annotations"
            "{x? : Int; y? : Int}" "x * 10 + y" "(2; 3)" "23"
        , ArgumentSchemaCase
            "the sole valid reorder is accepted"
            "{x? : Int; y? : Str}" "x" "($value; 2)" "2"
        , ArgumentSchemaCase
            "names select an otherwise ambiguous reorder"
            "{x : Int; y : Int}" "x * 10 + y" "(y : 3, x : 2)" "23"
        , ArgumentSchemaCase
            "concatenated ordered and argumentative-map segments compose"
            "x : Int, {y? : Int; z? : Int}"
            "x * 100 + y * 10 + z" "(x : 2, z : 4, 3)" "234"
        , ArgumentSchemaCase
            "a total annotation fills an omitted slot"
            "{x? : 5}" "x" "()" "5"
        , ArgumentSchemaCase
            "a skip preserves a private positional default"
            "{base? : Nat := 2; exponent? : Nat}"
            "base ^ exponent" "(*; 3)" "8"
        ]
    ]

recursionTests :: StandardLibraryScope -> TestTree
recursionTests stdScope =
  testGroup "recursion"
    ( [ programCaseIn stdScope ("factorial " <> show input)
          (factorialDeclaration <> "yield factorial " <> show input)
          expected
      | (input, expected) <-
          ([(0, "1"), (1, "1"), (5, "120"), (8, "40320")] :: [(Integer, String)])
      ]
      <> [ programCaseIn stdScope "named recursive argument"
            (factorialDeclaration <> "yield factorial (n : 6)")
            "720"
         , programCaseIn stdScope "recursive function specification"
            (factorialDeclaration
              <> "f := (factorial ~> ({n? : Nat} -> Int))\nyield f 5")
            "120"
         , programCaseIn stdScope "recursive function subfederation"
            (factorialDeclaration
              <> "yield factorial of ({n? : Nat} -> Int)")
            "true"
         , programFailureCaseIn stdScope "recursive argument type mismatch"
            (factorialDeclaration <> "yield factorial true")
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
         , programFailureCaseIn stdScope "recursive result type mismatch"
            (unlines
              [ "let factorial := ({n? : Int} -> Str do"
              , "  yield if n = 0 then 1 else factorial (n - 1))"
              , "yield factorial 0"
              ])
            (SourceEvaluationFailure
              (AtlasMapFederationOperationRefuted
                AtlasMapFederationSpecificationHasNoMatchingMember))
         , programFailureCaseIn stdScope "ordinary declarations cannot see later names"
            "a := b\nb := a\nyield a"
            (SourceEvaluationFailure
              (UnknownIdentifier "b"))
         , programFailureCaseIn stdScope "recursion requires let"
            (dropLet factorialDeclaration <> "yield factorial 3")
            (SourceEvaluationFailure
              (UnknownIdentifier "factorial"))
         ]
    )

factorialDeclaration :: String
factorialDeclaration = unlines
  [ "let factorial := ({n? : Int} -> Int do"
  , "  yield if n = 0 then 1 else n * factorial (n - 1))"
  ]

dropLet :: String -> String
dropLet source = case words source of
  "let" : _ -> drop 4 source
  _ -> source
