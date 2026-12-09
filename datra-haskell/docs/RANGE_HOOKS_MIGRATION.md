# `Datra.from_body` and `Datra.range_body` Design

This document specifies the design of the native `DatraHost` primitive hooks for range types (`Datra.Range`, `Datra.ValuedRange`) and range constructors (`Datra.from_body`, `Datra.range_body`), alongside host primitives (`Datra.Any`, `Datra.Never`, `Datra.Ordinal`, `Datra.Char`, `Datra.Infinity`).

## 1. Standard Library Declarations and Placement

Place `from` and `range` in `libs/std.datra` immediately after `ValuedRange := Datra.ValuedRange`:

```datra
Range := Datra.Range
ValuedRange := Datra.ValuedRange

let `from %Int (to %IntLimit | %_Direction)` :=
    ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> ValuedRange) Datra.from_body
let `range %IntLimit (to %IntLimit | %_Direction)` :=
    ({origin? : IntLimit; ((target? : IntLimit) | (direction? : _Direction))} -> Range) Datra.range_body
```

### Design Invariants

- **Unified range primitives**: Two primitive range families cover all range values, parameterized by `IntegerRangeKind`:
  - `Range` (`RangePrimitive IntegerRangeKind`): all unvalued ranges (natural, integer, bounded, directional, and infinite-endpoint).
  - `ValuedRange` (`RangePrimitive ValuedIntegerRangeKind`): all valued ranges (natural, integer, bounded, directional, and infinite-endpoint).
- **Keep `let` (not `rule`)**: Both declarations are non-`rule` (`let`) declarations so they own canonical presentation (`DeclarationCanonicalWitness`), rendering constructed values as `"from 0 up"`, `"from 0 to 5"`, `"from 0 to Infinity"`, `"range 2 down"`, `"range 0 up"`, etc.
- **Optional parameter names (`origin?`, `target?`, `direction?`)**: Because the domain is an argumentative map and template captures supply positional arguments, all three parameter names are optional and handled uniformly by argumentative-map specification.
- **`_Direction` alternative on `range`**: Including `| %_Direction` in the head and `| (direction? : _Direction)` in the signature supports directional integer-limit ranges (`range 0 up`, `range 2 down`, `range Infinity up`, `range -Infinity down`, `range Infinity down`, `range -Infinity up`).
- **Forward references to `Int` and `IntLimit`**: Placing `from` and `range` above `Nat := from 0 up`, `NatLimit := from 0 to Infinity`, `Int := >< (Nat; $Complement?)`, and `IntLimit := >< (NatLimit; $Complement?)` relies on block-wide `let` visibility and lazy stack resolution without special-casing `std.datra`.

## 2. Injectivity and Branch Disjointness

Admission of non-`rule` declarations proves injectivity through `interpretedFunctionInverse` (`app/Evaluation/Inverse.hs`) and `functionInverseAsBranchProof` (`src/DatraTypes/Evaluation/ValueImage.hs`):

- `applyFunction` (`app/Evaluation/Function.hs`) propagates `interpretedFunctionInverse` from a primitive `FunctionBody` onto the signature-applied function (following the `parseNaturalFunctionBody` and `declarationModifierFunctionBody` pattern in `src/DatraTypes/DatraTypes.hs`).
- Each declaration has two template branches (`... to ...` and `... %_Direction`) sharing one injective `FunctionInverseEvidence`.
- Cross-branch disjointness is proved by `decideDescriptorDisjointness` (`src/DatraTypes/Evaluation/ValueImage.hs`) via preimage descriptor intersection:
  - `from`: `{Int; IntLimit} ∩ {Int; _Direction} = ∅`
  - `range`: `{IntLimit; IntLimit} ∩ {IntLimit; _Direction} = ∅`

## 3. Core Architecture

### 3.1 Unified Parameterization by `IntegerRangeKind`

- **`src/DatraTypes/Evaluation/DatraType.hs`**: defines `IntegerRangeKind = IntegerRangeKind | ValuedIntegerRangeKind` and `RangePrimitive IntegerRangeKind` in `PrimitiveType`.
- **`src/DatraTypes/FunctionSource.hs`**: adds `IntegerRangeFunctionSource IntegerRangeKind` (`functionSourcePresentation = Nothing`, `functionSourceHasEqualityEvidence = True`).
- **`src/DatraTypes/Evaluation/Value.hs`**: adds `IntegerRangeInsertionKey IntegerRangeKind` to `PrimitiveInsertionKey` and defines `rangePrimitiveTypeValue`, `rangeTypeValue`, and `valuedRangeTypeValue`.

### 3.2 Forward Construction and Inverse Recovery (`Evaluation.LimitRange`)

`src/DatraTypes/Evaluation/LimitRange.hs` owns both forward construction (`integerLimitRangeForTarget`) and canonical inverse recovery (`recoverIntegerLimitRange`), parameterized by `IntegerRangeKind`, `RangeDirection` (`RangeUpwards | RangeDownwards`), and `RangeTarget` (`BoundedRangeTarget | DirectionalRangeTarget`):

- **`ValuedIntegerRangeKind` (`Datra.from_body`, codomain `ValuedRange`)**:
  - Requires a finite `origin` (`requireFiniteInteger`; infinities reject with `NoApplicableFunctionAlternative`).
  - `BoundedRangeTarget target`: `integerLimitRangeValue ValuedIntegerRangeKind origin target`.
  - `DirectionalRangeTarget RangeUpwards`: `valuedNaturalRangeUpwardsValue` (`origin >= 0`) or `valuedIntegerRangeUpwardsValue` (`origin < 0`).
  - `DirectionalRangeTarget RangeDownwards`: `valuedIntegerRangeDownwardsValue`.
  - Inverse recovers `[origin, targetOrDirection]` from `CanonicalValuedNaturalRange`, `CanonicalValuedIntegerRange`, and `CanonicalCoalization (CanonicalConcatenation [finite, CanonicalIntegerLimit limit])`; returns `DecisionRefuted` otherwise.

- **`IntegerRangeKind` (`Datra.range_body`, codomain `Range`)**:
  - Accepts any `IntLimit` `origin` (`requireIntegerLimit`).
  - `BoundedRangeTarget target`: `integerLimitRangeValue IntegerRangeKind origin target` (carrying `IntegerLimitRangeSemantics origin target`).
  - `DirectionalRangeTarget RangeUpwards`: finite upwards (`naturalRangeUpwardsValue` / `integerRangeUpwardsValue`), `PositiveInfinity` → `makeIntegerLimit PositiveInfinity`, `NegativeInfinity` → `makeEitherValue (makeIntegerLimit NegativeInfinity) allFiniteIntegerRange`.
  - `DirectionalRangeTarget RangeDownwards`: finite downwards (`integerRangeDownwardsValue`), `NegativeInfinity` → `makeIntegerLimit NegativeInfinity`, `PositiveInfinity` → `makeEitherValue allFiniteIntegerRange (makeIntegerLimit PositiveInfinity)`.
  - Inverse recovers `[origin, targetOrDirection]` from `CanonicalIntegerLimitRange`, directional `CanonicalNaturalRange` / `CanonicalIntegerRange`, directional singleton `CanonicalIntegerLimit`, and the two directional infinite-endpoint `CanonicalEither` forms; returns `DecisionRefuted` otherwise.

### 3.3 Function Body and Host Exposure

- **`src/DatraTypes/DatraTypes.hs`**: exposes `integerRangeFunctionBody :: IntegerRangeKind -> InterpretedValue` and `positiveInfinityValue :: InterpretedValue`.
- **`app/DatraHost.hs`**: exposes `Any`, `Never`, `Ordinal`, `Char`, `Infinity`, `Range`, `ValuedRange`, `from_body` (`integerRangeFunctionBody ValuedIntegerRangeKind`), and `range_body` (`integerRangeFunctionBody IntegerRangeKind`) on `Datra`.

## 4. Verification Checklist

1. **Forward-reference admission**: `libs/std.datra` loads cleanly with `from` and `range` directly after `ValuedRange := Datra.ValuedRange` and before `Nat`, `NatLimit`, `Int`, and `IntLimit`.
2. **Optional names and positional calls**: positional template forms (`from 0 up`, `from 0 to 5`, `range 0 up`, `range 2 down`, `range -Infinity to Infinity`) and explicit named argumentative-map calls (`origin`, `target`, `direction`).
3. **Canonical presentation and round-trip**: `from` and `range` values carry `DeclarationCanonicalWitness`, render canonically (including `"from 0 to Infinity"`), and round-trip through `interpretedFunctionInverse`.
4. **Refutation and edge cases**: `from Infinity up` and `from -Infinity to 0` reject with `NoApplicableFunctionAlternative`, infinite-endpoint directional `range` forms round-trip accurately, out-of-image probes return `DecisionRefuted`, and `Range`/`ValuedRange` disjointness holds.
5. **Standard-library integration**: run `datra-types-test`, `datra-interpreting-test`, and `datra-parsing-test` with `-f-liquid`.
