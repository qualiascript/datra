module Datra.Interpreter.FunctionTests (functionTests) where

import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import Data.List (find)
import DatraLanguage.AST qualified as AST
import DatraLanguage.Diagnostics (locatedValue)
import DatraLanguage.Pretty (renderExpression)
import Datra.TestSupport
import DatraTypes
  ( AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , EvaluatedFunction (functionDomain, functionCodomain)
  , FunctionFailure (..)
  , InterpretingError (..)
  , InterpretedValueKind (MapValueKind)
  , NamedMapOrdinalAvailability (..)
  , NamedMapOrdinalProjection (..)
  , NamedMapProjection (..)
  , NamedMapView (..)
  , NameOverlap (..)
  , NamedMember (..)
  , booleanValue
  , charTypeValue
  , coalizeValue
  , interpretedExplicitOrdinal
  , interpretedFunction
  , interpretedMap
  , interpretedMapFinalOrderType
  , interpretedMapValueAtChecked
  , interpretedSemanticResult
  , listTypeValue
  , makeCheckedLazyMapValue
  , namedMapMemberByName
  , namedMapView
  , namedMapViewForValue
  , namedMapOrdinalOrderType
  , naturalValue
  , neverValue
  , subfederationValues
  , valuedNaturalRangeValue
  , withNamedMapView
  )
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import Evaluation.Scope (evaluatedDependentDeclaration)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertEqual, assertFailure)
import Test.Tasty.HUnit qualified as HUnit

functionTests :: TestTree
functionTests =
  testGroup "functions"
    [ argumentSchemaMatrixTests
    , nestedGenericConstructionTests
    , genericDomainOwnershipTests
    , testGroup "application"
        [ programCase "it observes the complete given map"
            (unlines
              [ "sum := (Nat; Nat -> Nat begin yield it[0] + it[1])"
              , "yield sum (1; 2) = 3"
              ])
            "true"
        , programCase "sequenced Int annotations remain individual slots"
            (unlines
              [ "sum := ((Int; Int) -> Int begin yield it[0] + it[1])"
              , "yield sum ((2 ~> Int); (5 ~> Int)) = 7"
              ])
            "true"
        , programFailureCase
            "function domains use ordinary concatenation validation"
            "yield (1, 2 -> Any)"
            (SourceEvaluationFailure RedundantConcatenation)
        , programCase "it observes defaults after skipped-argument overloading"
            (unlines
              [ "my_pow := ({base? : Nat := 2; exponent? : Nat} -> Nat begin yield it.base ^ it.exponent)"
              , "yield my_pow (*; 3) = 8"
              ])
            "true"
        , programCase "explicit unordered parameters"
            "f := ({a?:Int;b?:Int} -> Int begin yield a+b)\nyield f (b:5;6)"
            "11"
        , programCase "standalone function body remains callable"
            "f := (begin yield 3)\nyield f ()"
            "3"
        , genericOverlapCase "generic identifiers cannot repeat in one domain"
            (unlines
              [ "f := ({a? : &T; b? : ^T?} -> T begin yield a)"
              , "yield f"
              ])
            "T"
        , programFailureCase "generic bounds cannot refer to later binders"
            (unlines
              [ "f := ({a? : &T :: U; b? : &U} -> Any begin yield a)"
              , "yield f"
              ])
            (SourceEvaluationFailure
              (ForwardGenericBoundReference "T" "U"))
        , programFailureCase "generic bounds cannot refer to themselves"
            (unlines
              [ "f := ({a? : &T :: T} -> Any begin yield a)"
              , "yield f"
              ])
            (SourceEvaluationFailure
              (ForwardGenericBoundReference "T" "T"))
        , programCase "generic bounds may refer to earlier binders"
            (unlines
              [ "f := ({a? : &T; b? : &U :: T} -> Any begin yield a)"
              , "yield ()"
              ])
            "()"
        , programCase "a generic introduction is owned by an inferred function"
            (unlines
              [ "identity := ({value? : &T? :: Any} begin yield value)"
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
              [ "f := ({T? : Any; marker? : &T} -> Any begin yield marker)"
              , "yield f"
              ])
            "T"
        , genericOverlapCase "optional generic names overlap required codomain names"
            (unlines
              [ "f := ({marker? : &T?} -> (T : Any) begin yield marker)"
              , "yield f"
              ])
            "T"
        , genericOverlapCase "generic collisions inspect specification targets"
            (unlines
              [ "f := ({marker? : &T; ((value : Nat := 1) ~> (T : Nat))} -> Any begin yield marker)"
              , "yield f"
              ])
            "T"
        , genericOverlapCase
            "generic collisions inspect reverse specification targets"
            (unlines
              [ "f := ({marker? : &T; ((T : Nat) <~ (value : Nat := 1))} -> Any begin yield marker)"
              , "yield f"
              ])
            "T"
        , programCase
            "subfederation operands do not introduce function-scope names"
            (unlines
              [ "f := ({marker? : &T; ((T : Nat) of (value : Nat))} -> Any begin yield marker)"
              , "yield ()"
              ])
            "()"
        , genericOverlapCase "generic names test every dependent-name fibre"
            (unlines
              [ "f := ({marker? : &n5; $\"n%(it)\"? : Nat} -> Any begin yield marker)"
              , "yield f"
              ])
            "n5"
        , programCase
            "nested function names are outside an outer generic collision scope"
            (unlines
              [ "f := ({marker? : &T; inner? : ({T? : Any} -> Any)} -> Any begin yield marker)"
              , "yield ()"
              ])
            "()"
        , programCase "required public product accepts a named witness"
            (unlines
              [ "identity := ({marker? : &T; value? : T} -> T begin yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programFailureCase "required public product rejects a positional witness"
            (unlines
              [ "identity := ({marker? : &T; value? : T} -> T begin yield value)"
              , "yield identity (Nat; 3; 5)"
              ])
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "optional-name public product accepts a positional witness"
            (unlines
              [ "identity := ({marker? : &T?; value? : T} -> T begin yield value)"
              , "yield identity (Nat; 3; 5)"
              ])
            "5"
        , programCase "optional-name public product accepts a named witness"
            (unlines
              [ "identity := ({marker? : &T?; value? : T} -> T begin yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programCase "private product is inferred from consistent arguments"
            (unlines
              [ "genericPrivate := ({marker? : &_T; value? : _T} -> _T begin yield value)"
              , "yield genericPrivate {marker : 3; value : 5}"
              ])
            "5"
        , programCase "private product is inserted into the body prefix"
            (unlines
              [ "genericPrefix := ({marker? : &_T; value? : _T} -> Any begin yield it[0])"
              , "yield genericPrefix {marker : 3; value : 5}"
              ])
            "_T : 3 | 5"
        , programCase "unrelated arguments do not widen private inference"
            (unlines
              [ "genericEvidence := ({marker? : &_T; unrelated? : Any} -> Any begin yield it[0])"
              , "yield genericEvidence {marker : 3; unrelated : 5}"
              ])
            "_T : 3"
        , programCase "private product remains positional in an ordered map"
            (unlines
              [ "orderedGeneric := ((marker : &_T; value : _T) -> _T begin yield value)"
              , "yield orderedGeneric (Nat; marker : 3; value : 5)"
              ])
            "5"
        , programCase "required public sum accepts a named witness"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Any begin yield 5)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programFailureCase "required public sum rejects a positional witness"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> T begin yield value)"
              , "yield identity (Nat; 3; 5)"
              ])
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "optional-name public sum accepts a positional witness"
            (unlines
              [ "identity := ({marker? : ^T?; value? : T} -> Any begin yield 5)"
              , "yield identity (Nat; 3; 5)"
              ])
            "5"
        , programCase "optional-name public sum accepts a named witness"
            (unlines
              [ "identity := ({marker? : ^T?; value? : T} -> Any begin yield 5)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "5"
        , programCase "private sum is inferred from consistent arguments"
            (unlines
              [ "genericPrivate := ({marker? : ^_T; value? : _T} -> Any begin yield 5)"
              , "yield genericPrivate {marker : 3; value : 5}"
              ])
            "5"
        , programCase "private sum is protected in the body prefix"
            (unlines
              [ "genericPrefix := ({marker? : ^_T; value? : _T} -> Never begin yield it[0])"
              , "yield genericPrefix {marker : 3; value : 5}"
              ])
            "Never"
        , programCase "private sum matching remains positional in an ordered map"
            (unlines
              [ "orderedGeneric := ((marker : ^_T; value : _T) -> Any begin yield 5)"
              , "yield orderedGeneric (Nat; marker : 3; value : 5)"
              ])
            "5"
        , programFailureCase
            "private sum remains unavailable to the codomain"
            (unlines
              [ "orderedGeneric := ((marker : ^_T; value : _T) -> _T begin yield value)"
              , "yield orderedGeneric (Nat; marker : 3; value : 5)"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "_T"))
        , programCase "mixed generic matching respects telescope order"
            (unlines
              [ "mixed := ((a : ^S; b : &T; c : ^U; value : U) -> Any begin yield 5)"
              , "yield mixed (Nat; Nat; Nat; a : 1; b : 3; c : 5; value : 5)"
              ])
            "5"
        , programCase "body-protected generic evidence becomes Never at return"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never begin yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "a closure cannot retain an expired generic activation"
            (unlines
              [ "capture := ({marker? : ^T; value? : T} -> Never begin"
              , "  yield (Any -> Any begin yield value)"
              , ")"
              , "yield capture {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "scope-protected generic composes with specification"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never begin yield value)"
              , "yield (identity ~> ({marker? : ^T; value? : T} -> Never)) {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "scope-protected generic composes with reverse specification"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never begin yield value)"
              , "yield (({marker? : ^T; value? : T} -> Never) <~ identity) {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "scope-protected generic composes with of"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> Never begin yield value)"
              , "yield identity of ({marker? : ^T; value? : T} -> Never)"
              ])
            "true"
        , programCase "string rendering eliminates generic protection"
            (unlines
              [ "render := ({marker? : ^T; value? : T} -> Str begin yield \"%(value)\")"
              , "yield render {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "equality eliminates generic protection to Bool"
            (unlines
              [ "compare := ({marker? : ^T; value? : T} -> Bool begin yield value = value)"
              , "yield compare {T : Nat; marker : 3; value : 5}"
              ])
            "true"
        , programCase "arithmetic eliminates generic protection to Nat"
            (unlines
              [ "increment := ({marker? : ^T :: Nat; value? : T} -> Nat begin yield value + 1)"
              , "yield increment {T : Nat; marker : 3; value : 5}"
              ])
            "6"
        , programCase "a protected callable eliminates through its Str codomain"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> Str begin"
              , "  render := (T -> Str begin yield \"%(it)\")"
              , "yield render value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "a closed ordered-map codomain eliminates recursively"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> (Str; Bool) begin"
              , "  pair := (T -> (Str; Bool) begin yield (\"%(it)\"; it = it))"
              , "yield pair value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "(\"5\"; true)"
        , programCase "a closed argumentative-map codomain eliminates recursively"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> {text? : Str; valid? : Bool} begin"
              , "  pair := (T -> {text? : Str; valid? : Bool} begin"
              , "    yield {text : \"%(it)\"; valid : (it = it)})"
              , "yield pair value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "(text : \"5\"; valid : true) | (valid : true; text : \"5\")"
        , programCase "of eliminates generic protection to Bool"
            (unlines
              [ "inspect := ({marker? : ^T; value? : T} -> Bool begin yield value of Nat)"
              , "yield inspect {T : Nat; marker : 3; value : 5}"
              ])
            "true"
        , programCase "optional-name sums eliminate through a public result"
            (unlines
              [ "render := ({marker? : ^T?; value? : T} -> Str begin yield \"%(value)\")"
              , "yield render (Nat; 3; 5)"
              ])
            "\"5\""
        , programCase "forward-specified eliminators retain their checked codomain"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> Str begin"
              , "  render := (T -> Str begin yield \"%(it)\")"
              , "yield (render ~> (T -> Str)) value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "reverse-specified eliminators retain their checked codomain"
            (unlines
              [ "eliminate := ({marker? : ^T; value? : T} -> Str begin"
              , "  render := (T -> Str begin yield \"%(it)\")"
              , "yield ((T -> Str) <~ render) value)"
              , "yield eliminate {T : Nat; marker : 3; value : 5}"
              ])
            "\"5\""
        , programCase "Any cannot launder a protected generic result"
            (unlines
              [ "escape := ({marker? : ^T; value? : T} -> Never begin"
              , "  identity := (T -> Any begin yield it)"
              , "yield identity value)"
              , "yield escape {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "an identity codomain cannot eliminate generic protection"
            (unlines
              [ "escape := ({marker? : ^T; value? : T} -> Never begin"
              , "  identity := (T -> T begin yield it)"
              , "yield identity value)"
              , "yield escape {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programCase "untyped map construction does not eliminate protection"
            (unlines
              [ "escape := ({marker? : ^T; value? : T} -> Never begin"
              , "  yield (\"public\"; value)"
              , ")"
              , "yield escape {T : Nat; marker : 3; value : 5}"
              ])
            "Never"
        , programFailureCase
            "a mixed telescope does not expose its final sum to the codomain"
            (unlines
              [ "mixed := ((a : ^S; b : &T; c : ^U; value : U) -> U begin yield value)"
              , "yield mixed (Nat; Nat; Nat; a : 1; b : 3; c : 5; value : 5)"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "U"))
        , programFailureCase "sum generic is unavailable in the codomain"
            (unlines
              [ "identity := ({marker? : ^T; value? : T} -> T begin yield value)"
              , "yield identity {T : Nat; marker : 3; value : 5}"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "T"))
        , programCase "independent product remains available in the codomain"
            (unlines
              [ "identity := ({sumMarker? : ^T; productMarker? : &U} -> U begin yield productMarker)"
              , "yield identity {T : Str; U : Nat; sumMarker : \"x\"; productMarker : 3}"
              ])
            "3"
        , programFailureCase
            "product depending on a protected sum is unavailable in the codomain"
            (unlines
              [ "identity := ({sumMarker? : ^T; productMarker? : &U :: T} -> U begin yield productMarker)"
              , "yield identity {T : Any; U : Nat; sumMarker : 3; productMarker : 3}"
              ])
            (SourceEvaluationFailure (UnknownIdentifier "U"))
        , programCase "variadic Args contributes private generic evidence"
            (unlines
              [ "genericArgs := ({Args (&_T :: Nat),} -> Any begin yield it[0])"
              , "yield genericArgs (3; 5)"
              ])
            "_T : 3 | 5"
        , programCase "optional name accepts an unnamed value"
            "f := ({x?:Int} -> Int begin yield x)\nyield f 2"
            "2"
        , programCase "optional name accepts a named value"
            "f := ({x?:Int} -> Int begin yield x)\nyield f (x:2)"
            "2"
        , programCase "optional value retains a required name"
            "f := ({x:Maybe Int} -> Maybe Int begin yield x)\nyield f (x:nothing)"
            "nothing"
        , programCase "higher-order parameter"
            (unlines
              [ "apply := (((Int -> Int), Int) -> Int begin yield it[0] it[1])"
              , "increment := ({n?:Int} -> Int begin yield n+1)"
              , "yield apply (increment,4)"
              ])
            "5"
        , programCase "Any accepts a canonical function argument value"
            (unlines
              [ "identity := ({value?:Any} -> Any begin yield value)"
              , "yield (identity (Nat -> Nat)) of (Nat -> Nat)"
              ])
            "true"
        , programCase "function sum selects the numerical alternative"
            (unlines
              [ "f := (({x?:Nat} -> Int begin yield x+1) | ({x?:Str} -> Str begin yield x))"
              , "yield f 4"
              ])
            "5"
        , programCase "function sum selects the string alternative"
            (unlines
              [ "f := (({x?:Nat} -> Int begin yield x+1) | ({x?:Str} -> Str begin yield x))"
              , "yield f \"ok\""
              ])
            "$ok"
        ]
    , testGroup "identifier-preserving input maps"
        [ programCase "optional names survive positional calls"
            (unlines
              [ "f := {abc? : Nat; xyz? : Nat} -> Bool begin"
              , "  yield it.abc = abc and it.xyz = xyz"
              , "yield (f(3; 4); f(xyz : 4, abc : 3))"
              ]) "(true; true)"
        , programCase "mixed slots preserve their written positions"
            (unlines
              [ "f := (abc? : Nat; Nat; xyz? : Nat) -> Bool begin"
              , "  yield it[0][0] = $abc and it[0][1] = 3 and it[1] = 4 and it[2][0] = $xyz and it[2][1] = 5"
              , "yield f(3; 4; 5)"
              ]) "true"
        , programCase "named access satisfies a declared output type"
            "f := ({abc? : Nat} -> Nat begin yield it.abc + 1)\nyield f 6"
            "7"
        , programCase "computed input schemas preserve names without special functions"
            (unlines
              [ "Slots := (() -> Any begin yield (abc? : Nat; Nat))"
              , "f := {Slots (),} -> Bool begin"
              , "  yield it.abc = 3 and it[1] = 4"
              , "yield f(3; 4)"
              ]) "true"
        , programCase "aliased schemas preserve names"
            (unlines
              [ "Schema := (abc? : Nat; Nat)"
              , "f := Schema -> Bool begin"
              , "  yield it.abc = 3 and it[1] = 4"
              , "yield f(3; 4)"
              ]) "true"
        , programCase "projected schemas retain names inside the body"
            (unlines
              [ "Slots := &T? -> Any begin"
              , "  slots := (^_i :: Nat) -> Any begin yield $\"field%(_i)\"? : T"
              , "yield ((^n? :: Nat) -> Any begin yield slots[0..n])"
              , "f := {Slots Nat,} -> Any begin yield it"
              , "yield ((f(3; 4))[0][1] = 3; (f(3; 4)).field1 = 4)"
              ]) "(true; true)"
        , programCase "projected input maps retain names after returning"
            (unlines
              [ "f := {Args Int,} -> Any begin yield it"
              , "yield ((f(3; 4)).arg0 = 3; (f(arg1 : 4, 3)).arg1 = 4)"
              ]) "(true; true)"
        , programCase "empty and singleton unnamed inputs keep their shape"
            (unlines
              [ "emptyInput := (() -> Any begin yield it)"
              , "single := (Nat -> Nat begin yield it)"
              , "yield (emptyInput() = (); single 8 = 8)"
              ]) "(true; true)"
        , programCase "mixed parameters can be returned positionally"
            "f := ((abc? : Nat; Nat) -> (Nat; Nat) begin yield (abc; it[1]))\nyield f(3; 4)"
            "(3; 4)"
        , programCase "named input access works through local bindings"
            "f := ({abc? : Nat} -> Nat begin\n  args := it\nyield args.abc)\nyield f 7"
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
            "f := ({x:Int} -> Int begin yield x+1)\nyield f (x:2)"
            "3"
        , programFailureCase "required names reject positional input"
            "f := ({x:Int} -> Int begin yield x+1)\nyield f 2"
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "written order resolves otherwise ambiguous arguments"
            "f := ({x?:Int;y?:Int} -> Int begin yield x+y)\nyield f {2;3}"
            "5"
        , programCase "ordered private parameter is positional inside the call"
            ( "f := ((_x:Int) -> Int begin yield this.$\"_x\"+1)\n"
                <> "yield f 2"
            )
            "3"
        , programCase "private parameter remains in the positional argument aggregate"
            ( "f := ((_x:Nat) -> Nat begin yield it[0][1])\n"
                <> "yield f 2"
            )
            "2"
        , programCase "private parameter is bound directly in the body"
            "f := ((_x:Int) -> Int begin yield _x+1)\nyield f 2"
            "3"
        , programFailureCase
            "ordered private parameter rejects its written name"
            ( "f := ((_x:Int) -> Int begin yield _x+1)\n"
                <> "yield f (_x:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase
            "ordered private parameter rejects a named written value"
            ( "f := ((_x:Int) -> Int begin yield _x+1)\n"
                <> "yield f (_x :2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase
            "singleton argumentative-map private parameter is positional"
            ( "f := ({_x:Int} -> Int begin yield _x+1)\n"
                <> "yield f 2"
            )
            "3"
        , programFailureCase
            "singleton argumentative-map private parameter rejects its written name"
            ( "f := ({_x:Int} -> Int begin yield ~\"_x\"+1)\n"
                <> "yield f (_x:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "private argumentative-map parameters preserve written order"
            ( "sum := ({_x:Int;_y:Int} -> Int begin "
                <> "yield _x+_y)\nyield sum (1;2)"
            )
            "3"
        , programCase "private sequenced parameters bind in the body"
            ( "sum := (_x : Int; _y : Int) -> Int begin "
                <> "yield _x + _y\nyield sum (1; 2)"
            )
            "3"
        , programFailureCase "private parameter slots reject named input"
            ( "sum := ({_x:Int;_y:Int} -> Int begin "
                <> "yield ~\"_x\"+~\"_y\")\nyield sum (_x:1,_y:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase "private parameter slots reject unrelated names"
            ( "sum := (_x:Int,_y:Int) -> Int begin "
                <> "yield _x+_y\nyield sum (left:1,right:2)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase "ambiguous reorder is reported structurally"
            ( "f := ({a?:Int;b?:Str;c?:Str} -> Int begin yield a)\n"
                <> "yield f ($x;$y;5)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed
                AmbiguousFunctionArgumentBindings))
        , programFailureCase "declared result rejects the returned value"
            "f := ({a?:Int} -> Str begin yield a+1)\nyield f 5"
            (SourceEvaluationFailure
              (AtlasMapFederationOperationRefuted
                AtlasMapFederationSpecificationHasNoMatchingMember))
        , programFailureCase "required named Maybe parameter rejects an unnamed value"
            "f := ({x:Maybe Int} -> Maybe Int begin yield x)\nyield f nothing"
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
            "f := ({callback?:(Nat -> Nat)} -> Nat begin yield 0)\nyield f ({n?:Nat} -> Nat begin yield n)"
            "0"
        ]
    , testGroup "generic products"
        [ programCase "generic products project indexed values"
            "yield ((&i? :: from 0 to 2) -> Any begin yield i)[1]"
            "1"
        , programCase "optional binder accepts positional witnesses"
            ( "identity := ({value? : &T? :: Any} -> T begin yield value)\n"
                <> "yield identity (Nat; 5)"
            )
            "5"
        , programCase "optional binder accepts named dependent arguments"
            ( "identity := ({value? : &T? :: Any} -> T begin yield value)\n"
                <> "yield identity {T : Nat; value : 5}"
            )
            "5"
        , programCase "required binder accepts only its named identifier form"
            ( "identity := ({value? : &T :: Any} -> T begin yield value)\n"
                <> "yield identity {T : Nat; value : 5}"
            )
            "5"
        , programFailureCase "required binder rejects a positional witness"
            ( "identity := ({value? : &T :: Any} -> T begin yield value)\n"
                <> "yield identity (Nat; 5)"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programFailureCase "dependent value must inhabit its selected type"
            ( "identity := ({value? : &T? :: Any} -> T begin yield value)\n"
                <> "yield identity (Nat; \"bad\")"
            )
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        , programCase "dependent binders scope sequentially"
            ( "identity := ({marker? : &T? :: Any; value? : &U? :: T} -> U begin yield value)\n"
                <> "yield identity (Any; Nat; 0; 5)"
            )
            "5"
        , programCase "dependent product composes with of"
            ( "identity := ({value? : &T? :: Any} -> T begin yield value)\n"
                <> "yield identity of ({value? : &T? :: Any} -> T)"
            )
            "true"
        , programCase "dependent product composes with specification"
            ( "identity := ({value? : &T? :: Any} -> T begin yield value)\n"
                <> "yield (identity ~> ({value? : &T? :: Any} -> T)) (Nat; 5)"
            )
            "5"
        , programFailureCase "ordinary parameters do not bind later annotations"
            ( "bad := ({T? : Any; value? : T} -> Any begin yield value)\n"
                <> "yield bad"
            )
            (SourceEvaluationFailure (UnknownIdentifier "T"))
        , programCase "mixed dependent binders scope sequentially"
            ( "identity := ({marker? : &T? :: Any; value? : ^U? :: T} "
                <> "-> Bool begin yield value of U)\n"
                <> "yield identity (Any; Nat; 0; 5)"
            )
            "true"
        ]
    , recursionTests
    ]

genericOverlapCase :: String -> String -> String -> TestTree
genericOverlapCase description source witness = HUnit.testCase description $ do
  result <- runProgram source
  case result of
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
                , parameter "upper" (binder "Upper" AST.NaturalType)
                , parameter "result" (binder "Result" (identifier "Upper"))
                ])
              (identifier "Result")
            attached = AST.FunctionApplication dependentSignature
              (hostBeginExpression [] (identifier "value"))
            refined = AST.MapSpecification attached dependentSignature
            supplied = AST.ArgumentativeMap
              [ parameter "Upper" (AST.EllipsisNatural 2)
              , parameter "Result" (AST.EllipsisNatural 2)
              , parameter "upper" (AST.EllipsisNatural 2)
              , parameter "result" (AST.EllipsisNatural 2)
              , parameter "value" (AST.EllipsisNatural 2)
              ]
            contract expression = do
              value <- evaluate expression
              function <- maybe (fail "expected a function signature") pure
                (interpretedFunction value)
              pure (interpretedSemanticResult (functionDomain function),
                interpretedSemanticResult (functionCodomain function))
        expected <- contract dependentSignature
        mapM_ (\callable -> do
          actual <- contract callable
          assertEqual "the callable retains the standalone contract" expected actual
          assertValue "2" (AST.FunctionApplication callable supplied))
          [attached, refined]
    , HUnit.testCase "outer invocation supplies the bound for a projected row" $
        case evaluateWithRanges
          (AST.MapAccess (instantiate reference) (AST.EllipsisNatural 1)) of
          Left failure -> assertFailure (show failure)
          Right value -> assertEqual "the row retains the ordinal witness"
            (Just (finiteOrdinal 2)) (snd <$> interpretedExplicitOrdinal value)
    , HUnit.testCase "ordinary invocation supplies a witness to the same body" $
        assertValue "2"
          (AST.FunctionApplication (instantiate reference) (AST.EllipsisNatural 2))
    , HUnit.testCase "constructing a projection leaves an unused row body unevaluated" $
        case evaluateWithRanges (instantiate missing) of
          Left failure -> assertFailure (show failure)
          Right value -> assertBool "the result is still callable"
            (maybe False (const True) (interpretedFunction value))
    , HUnit.testCase "a failing projected row reports its evaluation failure" $
        case evaluateWithRanges
          (AST.MapAccess (instantiate missing) (AST.EllipsisNatural 1)) of
          Left failure -> assertEqual "the row failure is visible"
            (UnknownIdentifier "missingRow") failure
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "an unavailable ordinal capability leaves collection and named projection usable" $ do
        bound <- range13Value
        let unavailable = TemporaryCanonicalPresentationUnavailable MapValueKind
            member = NamedMember "second" (naturalValue 2)
            collection = NamedMapOrdinalProjection (finiteOrdinal 1) (\position ->
              Right (if position == finiteOrdinal 0 then Just member else Nothing))
            view = NamedMapView (NamedMapProjection
              (Right collection)
              (Right (NamedMapOrdinalUnavailable unavailable))
              (\name -> Right (if name == "second" then Just (Right member) else Nothing)))
            rows = withNamedMapView view bound
            evaluateWithRows expression = either (fail . show) pure $
              evaluateClosedWithDeclarations [hostBinding, evaluatedDependentDeclaration "rows" rows] expression
            callable = instantiateWith (identifier "rows") reference
        value <- evaluateWithRows callable
        projected <- maybe (fail "expected the retained named projection") pure
          (namedMapViewForValue value)
        assertEqual "an explicit ordinal demand still reports the existing diagnostic"
          (Left unavailable) (namedMapOrdinalOrderType projected)
        named <- either (fail . show) pure (namedMapMemberByName projected "second")
        assertEqual "a concrete name selects its mapped row" (Just "2")
          (renderInterpretedValue . namedMemberValue <$> named)
        row <- evaluateWithRows (AST.MapAccess callable (AST.EllipsisNatural 0))
        assertEqual "the checked map shell uses the collection" "2" (renderInterpretedValue row)
    , HUnit.testCase "equivalent function refinement keeps named and ordinal rows" $ do
        bound <- range13Value
        let members = zipWith NamedMember ["first", "second", "third"]
              (map naturalValue [1, 2, 3])
            memberAt position = Right
              (naturalAtOrdinal position >>= (\index -> lookup index (zip [0 ..] members)))
            memberNamed name = Right (find ((== name) . namedMemberName) members)
            rows = withNamedMapView (namedMapView (finiteOrdinal 3) memberAt memberNamed) bound
            evaluateWithRows expression = either (fail . show) pure $
              evaluateClosedWithDeclarations [hostBinding, evaluatedDependentDeclaration "rows" rows] expression
            original = instantiateWith (identifier "rows") reference
            refined = AST.MapSpecification original
              (innerSignature AST.GenericProduct (identifier "rows"))
        mapM_ (\callable -> do
          outcome <- evaluateWithRows (AST.FunctionApplication callable (AST.EllipsisNatural 2))
          assertEqual "ordinary application" "2" (renderInterpretedValue outcome)
          ordinal <- evaluateWithRows (AST.MapAccess callable (AST.EllipsisNatural 1))
          assertEqual "ordinal projection" "2" (renderInterpretedValue ordinal)
          value <- evaluateWithRows callable
          view <- maybe (fail "the callable has no named projection") pure (namedMapViewForValue value)
          named <- either (fail . show) pure (namedMapMemberByName view "third")
          assertEqual "named projection" (Just "3")
            (renderInterpretedValue . namedMemberValue <$> named))
          [original, refined]
    , HUnit.testCase "equivalent function refinement keeps existential packages" $ do
        let bound = identifier "range_1_3"
            original = instantiateGeneric AST.GenericSum bound (AST.EllipsisNatural 20)
            refined = AST.MapSpecification original (innerSignature AST.GenericSum bound)
            package = AST.AtlasMap [AST.EllipsisNatural 2, AST.EllipsisNatural 20]
        expected <- interpretedSemanticResult <$> evaluate package
        mapM_ (\callable -> do
          result <- evaluate (AST.MapSpecification package callable)
          assertEqual "the dependent sum accepts its witness and fibre"
            expected (interpretedSemanticResult result))
          [original, refined]
    , HUnit.testCase "narrowed function refinement cannot use the old projection" $ do
        let refined = AST.MapSpecification (instantiate reference)
              (innerSignature AST.GenericProduct (identifier "range_2_3"))
        assertValue "2" (AST.FunctionApplication refined (AST.EllipsisNatural 2))
        assertBool "the refined signature rejects a formerly valid input"
          (case evaluateWithRanges (AST.FunctionApplication refined (AST.EllipsisNatural 1)) of
            Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
            _ -> False)
        row <- evaluate (AST.MapAccess refined (AST.EllipsisNatural 0))
        assertEqual "ordinal access cannot recover the excluded witness"
          (finiteOrdinal 0) (interpretedMapFinalOrderType (interpretedMap row))
    , HUnit.testCase "narrowing a sum preserves existential protection" $ do
        let original = instantiateGeneric AST.GenericSum (identifier "range_1_3") reference
            refined = AST.MapSpecification original
              (innerSignature AST.GenericSum (identifier "range_2_3"))
        _ <- evaluate refined
        assertBool "a valid call still cannot return the protected witness through Any"
          (case evaluateWithRanges (AST.FunctionApplication refined (AST.EllipsisNatural 2)) of
            Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> True
            _ -> False)
        row <- evaluate (AST.MapAccess refined (AST.EllipsisNatural 0))
        assertEqual "the old ordinal callback is unavailable for the narrowed sum"
          (finiteOrdinal 0) (interpretedMapFinalOrderType (interpretedMap row))
    , HUnit.testCase "named projection distinguishes empty and failing rows" $ do
        bound <- range13Value
        let members =
              [ NamedMember "skip" (naturalValue 1)
              , NamedMember "keep" (naturalValue 2)
              , NamedMember "fail" (naturalValue 3)
              ]
            memberAt pos = Right
              (naturalAtOrdinal pos >>= (\index -> lookup index (zip [0 ..] members)))
            named key = Right (find ((== key) . namedMemberName) members)
            source = withNamedMapView (namedMapView (finiteOrdinal 3) memberAt named) bound
            filtered = AST.Conditional
              (AST.Equality reference (AST.EllipsisNatural 1))
              (AST.AtlasMap [])
              (AST.Conditional
                (AST.Equality reference (AST.EllipsisNatural 2))
                (AST.EllipsisNatural 20) missing)
        case evaluateClosedWithDeclarations
          [hostBinding, evaluatedDependentDeclaration "rows" source]
          (instantiateWith (identifier "rows") filtered) of
          Left failure -> assertFailure (show failure)
          Right value -> case namedMapViewForValue value of
            Nothing -> assertFailure "the generic projection lost its names"
            Just projected -> do
              case namedMapMemberByName projected "skip" of
                Right Nothing -> pure ()
                _ -> assertFailure "a filtered member should be absent"
              case namedMapMemberByName projected "keep" of
                Right (Just member) -> assertEqual "selected member" "20"
                  (renderInterpretedValue (namedMemberValue member))
                _ -> assertFailure "the retained member should be available"
              case namedMapMemberByName projected "fail" of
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
            filtered = AST.Conditional (AST.Equality reference (AST.EllipsisNatural 1))
              (AST.AtlasMap []) reference
            callable = AST.FunctionApplication
              (innerSignature AST.GenericProduct (identifier "entries"))
              (hostBeginExpression [] filtered)
        projected <- either (fail . show) pure (evaluateClosedWithDeclarations
          [hostBinding, evaluatedDependentDeclaration "entries" source] callable)
        let row = interpretedMapValueAtChecked (interpretedMap projected) . finiteOrdinal
        case (row 0, row 1, row 2) of
          (Right Nothing, Left failure, Right Nothing) ->
            assertEqual "the second source ordinal retains its error" rowFailure failure
          _ -> assertFailure "ordinal projection did not distinguish filtered, failing, and absent rows"
    , HUnit.testCase "a named generic row can retain a callable" $ do
        bound <- either (fail . show) pure (valuedNaturalRangeValue 1 1)
        let member = NamedMember "callback" (naturalValue 1)
            at position = Right (if position == finiteOrdinal 0 then Just member else Nothing)
            named key = Right (if key == "callback" then Just member else Nothing)
            source = withNamedMapView (namedMapView (finiteOrdinal 1) at named) bound
            nestedCallable = AST.FunctionApplication
              (AST.FunctionTypeExpression AST.AnyType AST.AnyType)
              (hostBeginExpression [] reference)
            callable = instantiateWith (identifier "rows") nestedCallable
        projected <- either (fail . show) pure (evaluateClosedWithDeclarations
          [hostBinding, evaluatedDependentDeclaration "rows" source] callable)
        view <- maybe (fail "expected a named map view") pure (namedMapViewForValue projected)
        callback <- either (fail . show) pure (namedMapMemberByName view "callback")
          >>= maybe (fail "the callable was dropped") (pure . namedMemberValue)
        result <- either (fail . show) pure (evaluateClosedWithDeclarations
          [evaluatedDependentDeclaration "callback" callback]
          (AST.FunctionApplication (identifier "callback") (AST.EllipsisNatural 0)))
        assertEqual "the projected callable retains the selected witness"
          (interpretedSemanticResult (naturalValue 1)) (interpretedSemanticResult result)
    , HUnit.testCase "generic map filtering preserves optional-name specification" $ do
        let members =
              [ NamedMember "_hidden" (naturalValue 1)
              , NamedMember "visible" (naturalValue 2)
              ]
            memberAt position = Right
              (naturalAtOrdinal position >>= \index -> lookup index (zip [0 ..] members))
            memberNamed name = Right (find ((== name) . namedMemberName) members)
            visible = AST.literalIdentifierExpression (AST.SimpleIdentifierString "visible")
            target = AST.constructDependentArgument visible True (Just AST.NaturalType) Nothing
            plain = AST.DependentArgument visible (Just (AST.EllipsisNatural 2))
            filterBody = AST.Conditional
              (AST.Equality reference (AST.EllipsisNatural 1))
              (AST.AtlasMap []) (AST.DependentArgument visible (Just reference))
            callable = instantiateWith (identifier "rows") filterBody
            selected = AST.MapAccess callable (AST.EllipsisNatural 1)
        bound <- either (fail . show) pure (valuedNaturalRangeValue 1 2)
        let source = withNamedMapView (namedMapView (finiteOrdinal 2) memberAt memberNamed) bound
            evaluateWithRows = either (fail . show) pure . evaluateClosedWithDeclarations
              [hostBinding, evaluatedDependentDeclaration "rows" source]
        filtered <- evaluateWithRows callable
        view <- maybe (fail "expected the filtered named projection") pure (namedMapViewForValue filtered)
        hidden <- either (fail . show) pure (namedMapMemberByName view "_hidden")
        assertBool "the filtered row is absent" (maybe True (const False) hidden)
        visibleMember <- either (fail . show) pure (namedMapMemberByName view "visible")
          >>= maybe (fail "expected the retained visible row") pure
        ordinal <- evaluateWithRows selected
        assertEqual "named and ordinal selection retain the same ordinary value"
          (interpretedSemanticResult ordinal)
          (interpretedSemanticResult (namedMemberValue visibleMember))
        expected <- evaluate (AST.MapSpecification plain target)
        specified <- traverse evaluateWithRows
          [ AST.MapSpecification selected target
          , AST.ReverseMapSpecification target selected
          ]
        mapM_ (assertEqual "specification preserves the optional name"
          (interpretedSemanticResult expected) . interpretedSemanticResult) specified
        optionalTarget <- evaluate target
        included <- either (fail . show) pure (subfederationValues ordinal optionalTarget)
        assertEqual "the retained value inhabits the optional-name family"
          (interpretedSemanticResult (booleanValue True)) (interpretedSemanticResult included)
    ]
  where
    identifier = AST.IdentifierReference . AST.SimpleIdentifierString
    parameter name = AST.DependentArgument
      (AST.literalIdentifierExpression (AST.SimpleIdentifierString name)) . Just
    binder name bound = AST.GenericIntroductionExpression AST.GenericArgument
      { AST.genericArgumentPolarity = AST.GenericProduct
      , AST.genericArgumentName = AST.literalIdentifierExpression (AST.SimpleIdentifierString name)
      , AST.genericArgumentOptional = False
      , AST.genericArgumentBound = bound
      }
    reference = identifier "entry"
    missing = identifier "missingRow"
    range13Value = either (fail . show) pure (valuedNaturalRangeValue 1 3)
    rangeBindings =
      [ hostBinding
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
          (AST.FunctionTypeExpression domain AST.AnyType)
          (hostBeginExpression [] inner)
        domain = AST.ArgumentativeMap
          [ AST.constructDependentArgument
              (AST.literalIdentifierExpression (AST.SimpleIdentifierString "entries"))
              True (Just AST.AnyType) Nothing
          ]
        inner = AST.FunctionApplication (innerSignature polarity (identifier "entries"))
          (hostBeginExpression [] body)
    innerSignature polarity bound = AST.FunctionTypeExpression
      (AST.GenericIntroductionExpression AST.GenericArgument
          { AST.genericArgumentPolarity = polarity
          , AST.genericArgumentName =
              AST.literalIdentifierExpression (AST.SimpleIdentifierString "entry")
          , AST.genericArgumentOptional = True
          , AST.genericArgumentBound = bound
          }) AST.AnyType
    evaluate = either (fail . show) pure . evaluateWithRanges
    assertValue expected expression =
      case evaluateWithRanges expression of
        Left failure -> assertFailure (show failure)
        Right value -> assertEqual "selected result" expected (renderInterpretedValue value)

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
            AST.AnyType) of
          Left (OverlappingNames overlap) -> do
            assertEqual "the common name" (Just "second") (nameOverlapWitness overlap)
            assertBool "retain both structural providers"
              (maybe False (const True) (nameOverlapProviders overlap))
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "a standalone map cannot own an introduction" $ do
        assertUnowned "&" (AST.MapSequence [introduction AST.GenericProduct, AST.AnyType])
        assertUnowned "^" (AST.ArgumentativeMap [introduction AST.GenericSum])
    , HUnit.testCase "an existential alias permits a public observation" $
        assertWitness "true" (AST.FunctionApplication
          (bind AST.GenericSum (AST.Equality witness witness)) (named "second" 8))
    , HUnit.testCase "constructing a sum without a range envelope leaves its body untouched" $
        case evaluateClosedWithDeclarations
          [ hostBinding
          , evaluatedDependentDeclaration "unusedRows"
              (makeCheckedLazyMapValue (finiteOrdinal 1)
                (\_ -> error "forced an uncalled sum body"))
          ]
          (bind AST.GenericSum
            (AST.MapAccess
              (AST.IdentifierReference (AST.SimpleIdentifierString "unusedRows"))
              (AST.EllipsisNatural 0))) of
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
              (introductionWith AST.GenericProduct names AST.NaturalType)
              (reference "type contract")
            function = AST.FunctionApplication signature
              (hostBeginExpression [] (reference "type body"))
        decoded <- either (fail . show) (pure . locatedValue)
          (parseDatraAstLocatedWithSourceName "generic-name-family.ast" (renderExpression function))
        mapM_ (\callable -> mapM_ (\supplied -> do
            value <- evaluateOpen (AST.FunctionApplication callable (named supplied 7))
              >>= either (fail . show) pure
            assertEqual "all accepted names share the slot" "7" (renderInterpretedValue value))
          ["type first", "type second"]) [function, decoded]
    , HUnit.testCase "an inner open generic shadows the outer witness" $ do
        let signature = AST.FunctionTypeExpression
              (introductionWith AST.GenericProduct (prefixed "type ") AST.NaturalType)
              AST.AnyType
            function body = AST.FunctionApplication signature (hostBeginExpression [] body)
            inner = function (reference "type value")
            outer = function (AST.FunctionApplication inner (named "type inner" 9))
        result <- evaluateOpen (AST.FunctionApplication outer (named "type outer" 7))
          >>= either (fail . show) pure
        assertEqual "the inner witness owns the shared spelling" "9" (renderInterpretedValue result)
    , HUnit.testCase "an open generic detects a forward reference through another spelling" $ do
        let unavailable = "type before witness"
            signature = AST.FunctionTypeExpression
              (introductionWith AST.GenericProduct (prefixed "type ") (reference unavailable))
              AST.AnyType
        result <- evaluateOpen signature
        case result of
          Left (ForwardGenericBoundReference _ name) -> assertEqual "the unavailable alias" unavailable name
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "an open product inherits protection from an earlier open sum" $ do
        let signature = AST.FunctionTypeExpression
              (AST.ArgumentativeMap
                [ introductionWith AST.GenericSum (prefixed "secret ") AST.NaturalType
                , introductionWith AST.GenericProduct (prefixed "derived ") (reference "secret bound")
                ]) AST.AnyType
            witnessValue = reference "derived body"
            applyBody body = AST.FunctionApplication
              (AST.FunctionApplication signature (hostBeginExpression [] body))
              (AST.AtlasMap [named "secret input" 7, named "derived input" 7])
        closed <- evaluateOpen (applyBody (AST.Equality witnessValue witnessValue))
          >>= either (fail . show) pure
        assertEqual "a public observation may escape" "true" (renderInterpretedValue closed)
        escaped <- evaluateOpen (applyBody witnessValue)
        case escaped of
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative) -> pure ()
          Left failure -> assertFailure (show failure)
          Right value -> assertFailure (renderInterpretedValue value)
    , HUnit.testCase "mixed generic projection preserves dependent witness protection" $ do
        bounds <- either (fail . show) pure (valuedNaturalRangeValue 1 3)
        let members = zipWith NamedMember ["first", "second", "third"] (map naturalValue [1, 2, 3])
            order = finiteOrdinal 3
            memberAt position = naturalAtOrdinal position >>= \index -> lookup index (zip [0 ..] members)
            memberNamed name = find ((== name) . namedMemberName) members
            source = withNamedMapView (namedMapView order (Right . memberAt) (Right . memberNamed)) bounds
            evaluate label bindings expression =
              either (fail . ((label <> ": ") <>) . show) pure (evaluateClosedWithDeclarations
                ([ hostBinding
                 , evaluatedDependentDeclaration "witnesses" source
                 , evaluatedDependentDeclaration "Never" neverValue
                 ] <> bindings) expression)
            signature output = AST.FunctionTypeExpression
              (AST.ArgumentativeMap
                [ introductionWith AST.GenericSum (AST.AsciiStringLiteral "secret") (reference "witnesses")
                , introductionWith AST.GenericProduct (AST.AsciiStringLiteral "derived") (reference "secret")
                ]) output
            derived = reference "derived"
            callable output body = AST.FunctionApplication (signature output) (hostBeginExpression [] body)
            ordinary function = AST.FunctionApplication function (AST.AtlasMap
              [named "secret" 2, named "derived" 2])
            access base index = AST.MapAccess base (AST.EllipsisNatural index)
            comparePaths label expected function = do
              let check path = assertEqual (label <> " " <> path)
                    (interpretedSemanticResult expected) . interpretedSemanticResult
              direct <- evaluate (label <> " ordinary") [] (ordinary function)
              check "ordinary" direct
              ordinal <- evaluate (label <> " ordinal") [] (access (access function 1) 0)
              check "ordinal" ordinal
              value <- evaluate (label <> " callable") [] function
              view <- maybe (fail "expected the named projection") pure (namedMapViewForValue value)
              selected <- either (fail . show) pure (namedMapMemberByName view "second")
                >>= maybe (fail "expected the second witness") pure
              namedRow <- evaluate (label <> " named")
                [evaluatedDependentDeclaration "row" (namedMemberValue selected)]
                (access (reference "row") 0)
              check "named" namedRow
        comparePaths "closed observation" (booleanValue True)
          (callable AST.AnyType (AST.Equality derived (AST.EllipsisNatural 2)))
        comparePaths "protected witness" neverValue (callable (reference "Never") derived)
        comparePaths "protected closure" neverValue
          (callable (reference "Never")
            (AST.FunctionApplication (AST.FunctionTypeExpression AST.AnyType AST.AnyType)
              (hostBeginExpression [] derived)))
        comparePaths "protected dependent argument" neverValue
          (callable (reference "Never") (AST.DependentArgument
            (AST.literalIdentifierExpression (AST.SimpleIdentifierString "value")) (Just derived)))
    , HUnit.testCase "incompatible open prefixes prove generic disjointness" $ do
        value <- evaluateOpen (twoOpenNames (prefixed "first ") (prefixed "second "))
          >>= either (fail . show) pure
        assertBool "the disjoint signature is usable" (maybe False (const True) (interpretedFunction value))
    , HUnit.testCase "compatible open families can prove a shared representative" $
        expectOpenOverlap (Just "type nested ")
          (twoOpenNames (prefixed "type ") (prefixed "type nested "))
    , HUnit.testCase "open images preserve undecided overlap without a common witness" $
        expectOpenOverlap Nothing (twoOpenNames (prefixed "type ")
          (AST.MapConcatenation (reference "spellings") (AST.AsciiStringLiteral " tail")))
    , HUnit.testCase "a concrete member proves overlap with an open binder" $
        expectOpenOverlap (Just "type concrete")
          (twoOpenNames (prefixed "type ") (AST.AsciiStringLiteral "type concrete"))
    ]
  where
    introduction polarity = introductionWith polarity
      (AST.EitherType (AST.AsciiStringLiteral "first") (AST.AsciiStringLiteral "second"))
      AST.AnyType
    introductionWith polarity names bound = AST.GenericIntroductionExpression AST.GenericArgument
      { AST.genericArgumentPolarity = polarity
      , AST.genericArgumentName = AST.IdentifierExpressionBody names
      , AST.genericArgumentOptional = False
      , AST.genericArgumentBound = bound
      }
    reference = AST.IdentifierReference . AST.SimpleIdentifierString
    witness = reference "second"
    prefixed prefix = AST.MapConcatenation (AST.AsciiStringLiteral prefix) (reference "spellings")
    twoOpenNames left right = AST.FunctionTypeExpression
      (AST.ArgumentativeMap (map (\names -> introductionWith AST.GenericProduct names AST.AnyType)
        [left, right])) AST.AnyType
    evaluateOpen expression = do
      character <- either (fail . show) pure charTypeValue
      let spellings = coalizeValue (listTypeValue character)
      pure (evaluateClosedWithDeclarations
        [hostBinding, evaluatedDependentDeclaration "spellings" spellings] expression)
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
        [introduction polarity]) AST.AnyType)
      (hostBeginExpression [] result)
    named name value = AST.DependentArgument
      (AST.literalIdentifierExpression (AST.SimpleIdentifierString name))
      (Just (AST.EllipsisNatural value))
    assertWitness expected expressionValue = case evaluateClosedWithDeclarations [hostBinding] expressionValue of
      Left failure -> assertFailure (show failure)
      Right value -> assertEqual "the bound witness" expected (renderInterpretedValue value)
    assertUnowned operator expressionValue = case evaluateClosedExpression expressionValue of
      Left failure -> assertEqual "the existing diagnostic"
        (GenericIntroductionOutsideFunctionType operator) failure
      Right value -> assertFailure (renderInterpretedValue value)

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
argumentSchemaMatrixTests :: TestTree
argumentSchemaMatrixTests =
  testGroup "shared argument-schema matrix"
    [ programCase (argumentCaseName testCase)
        ( "f := (" <> argumentCaseDomain testCase
            <> " -> Int begin yield " <> argumentCaseBody testCase <> ")\n"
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

recursionTests :: TestTree
recursionTests =
  testGroup "recursion"
    ( [ programCase ("factorial " <> show input)
          (factorialDeclaration <> "yield factorial " <> show input)
          expected
      | (input, expected) <-
          ([(0, "1"), (1, "1"), (5, "120"), (8, "40320")] :: [(Integer, String)])
      ]
      <> [ programCase "named recursive argument"
            (factorialDeclaration <> "yield factorial (n : 6)")
            "720"
         , programCase "recursive function specification"
            (factorialDeclaration
              <> "f := (factorial ~> ({n? : Nat} -> Int))\nyield f 5")
            "120"
         , programCase "recursive function subfederation"
            (factorialDeclaration
              <> "yield factorial of ({n? : Nat} -> Int)")
            "true"
         , programFailureCase "recursive argument type mismatch"
            (factorialDeclaration <> "yield factorial true")
            (SourceEvaluationFailure
              (FunctionEvaluationFailed NoApplicableFunctionAlternative))
         , programFailureCase "recursive result type mismatch"
            (unlines
              [ "let factorial := ({n? : Int} -> Str begin"
              , "  yield if n = 0 then 1 else factorial (n - 1))"
              , "yield factorial 0"
              ])
            (SourceEvaluationFailure
              (AtlasMapFederationOperationRefuted
                AtlasMapFederationSpecificationHasNoMatchingMember))
         , programFailureCase "ordinary declarations cannot see later names"
            "a := b\nb := a\nyield a"
            (SourceEvaluationFailure
              (UnknownIdentifier "b"))
         , programFailureCase "recursion requires let"
            (dropLet factorialDeclaration <> "yield factorial 3")
            (SourceEvaluationFailure
              (UnknownIdentifier "factorial"))
         ]
    )

factorialDeclaration :: String
factorialDeclaration = unlines
  [ "let factorial := ({n? : Int} -> Int begin"
  , "  yield if n = 0 then 1 else n * factorial (n - 1))"
  ]

dropLet :: String -> String
dropLet source = case words source of
  "let" : _ -> drop 4 source
  _ -> source
