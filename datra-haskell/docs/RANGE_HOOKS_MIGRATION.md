# `Datra.from_body` and `Datra.range_body` Migration Design

This document specifies the design and implementation plan for migrating the standard-library range constructors `from` and `range` to native `DatraHost` function bodies (`Datra.from_body` and `Datra.range_body`).

## 1. Standard Library Declarations and Placement

Place `from` and `range` in `libs/std.datra` immediately after `IntValRange := IntValRange`:

```datra
let `from %Int (to %IntLimit | %_Direction)` :=
    ({origin? : Int; ((target? : IntLimit) | (direction? : _Direction))} -> IntValRange) Datra.from_body
let `range %IntLimit (to %IntLimit | %_Direction)` :=
    ({origin? : IntLimit; ((target? : IntLimit) | (direction? : _Direction))} -> IntRange) Datra.range_body
```

### Design Invariants

- **Keep `let` (not `rule`)**: Both declarations are non-`rule` (`let`) declarations so they own canonical presentation (`DeclarationCanonicalWitness`), rendering constructed values as `"from 0 up"`, `"from 0 to 5"`, `"range 2 down"`, `"range 0 up"`, etc.
- **Optional parameter names (`origin?`, `target?`, `direction?`)**: Because the domain is an argumentative map and template captures supply positional arguments, all three parameter names are optional and handled uniformly by argumentative-map specification.
- **`_Direction` alternative on `range`**: Including `| %_Direction` in the head and `| (direction? : _Direction)` in the signature supports directional integer-limit ranges (`range 0 up`, `range 2 down`, `range Infinity up`, `range -Infinity down`, `range Infinity down`).
- **Forward references to `Int` and `IntLimit`**: Placing `from` and `range` above `Nat := from 0 up`, `NatLimit := from 0 to Infinity`, `Int := >< (Nat; $Complement?)`, and `IntLimit := >< (NatLimit; $Complement?)` relies on lazy evaluation of declaration head capture targets and function signatures so `Int` and `IntLimit` resolve through block-wide `let` visibility without admission deadlock.

## 2. Injectivity and Branch Disjointness

Admission of non-`rule` declarations proves injectivity through `interpretedFunctionInverse` (`app/Evaluation/Inverse.hs`) and `functionInverseAsBranchProof` (`src/DatraTypes/Evaluation/ValueImage.hs`):

- `applyFunction` (`app/Evaluation/Function.hs`) propagates `interpretedFunctionInverse` from a primitive `FunctionBody` onto the signature-applied function (following the `parseNaturalFunctionBody` pattern in `src/DatraTypes/DatraTypes.hs`).
- Each declaration has two template branches (`... to ...` and `... %_Direction`) sharing one injective `FunctionInverseEvidence`.
- Cross-branch disjointness is proved by `decideDescriptorDisjointness` (`src/DatraTypes/Evaluation/ValueImage.hs`) via preimage descriptor intersection:
  - `from`: `{Int; IntLimit} ∩ {Int; _Direction} = ∅`
  - `range`: `{IntLimit; IntLimit} ∩ {IntLimit; _Direction} = ∅`

## 3. Existing Semantic Infrastructure

The following runtime components already support the values produced by `from_body` and `range_body`:

- **`Evaluation.LimitRange.integerLimitRangeValue`** (`src/DatraTypes/Evaluation/LimitRange.hs`): constructs bounded and infinite-endpoint ranges for both `IntegerRangeKind` and `ValuedIntegerRangeKind`, attaching `IntegerLimitRangeSemantics`.
- **`Evaluation.TypeFamily.Primitive.decidePrimitiveSubfederation`** (`src/DatraTypes/Evaluation/TypeFamily/Primitive.hs`): accepts `CoalizationForm`, `EitherForm` with infinity endpoints, `ConcatenatedMapForm`, and all natural/integer/valued range forms for both `IntRangePrimitive` and `IntValRangePrimitive`.

## 4. Required Implementation Changes

### 4.1 Function Sources and Insertion Keys

1. **`src/DatraTypes/FunctionSource.hs`**:
   - Add `FromRangeFunctionSource` and `RangeFunctionSource` to `FunctionSource`.
   - Set `functionSourcePresentation` to `Nothing` and `functionSourceHasEqualityEvidence` to `True`.
2. **`src/DatraTypes/Evaluation/Value.hs`**:
   - Add `FromRangeInsertionKey` and `RangeInsertionKey` to `PrimitiveInsertionKey`.

### 4.2 Native Function Bodies and Inverses

Define `fromRangeFunctionBody` and `rangeFunctionBody` in `src/DatraTypes/` (for example in `src/DatraTypes/DatraTypes.hs` or a dedicated range-body module) and export them from `DatraTypes`.

#### `fromRangeFunctionBody` (`Datra.from_body`)

- **Codomain**: `integerValuedRangeTypeValue` (`IntValRange`).
- **Input extraction**: Decode the two-element argumentative map `[origin, second]`:
  - Require `origin` to be a finite integer (`requireFiniteInteger`; reject `Infinity` and `-Infinity` with `NoApplicableFunctionAlternative`).
  - Dispatch on `second`:
    - `IntLimit` (`target`): construct via `integerLimitRangeValue ValuedIntegerRangeKind (FiniteInteger origin) target`.
    - `_Direction` (`$up`): `valuedNaturalRangeUpwardsValue` when `origin >= 0`, otherwise `valuedIntegerRangeUpwardsValue`.
    - `_Direction` (`$down`): `valuedIntegerRangeDownwardsValue`.
- **Inverse (`inverseRecoverInput`)**:
  - Recover `[origin, targetOrDirection]` as an argumentative map from:
    - `CanonicalValuedNaturalRange` (bounded or upwards)
    - `CanonicalValuedIntegerRange` (bounded, upwards, or downwards)
    - `CanonicalCoalization` of `CanonicalConcatenation [..., CanonicalIntegerLimit _]` (valued ranges with an infinite endpoint).
  - Return `DecisionRefuted` for all other canonical forms.

#### `rangeFunctionBody` (`Datra.range_body`)

- **Codomain**: `integerRangeTypeValue` (`IntRange`).
- **Input extraction**: Decode the two-element argumentative map `[origin, second]`:
  - Require `origin` to be an `IntLimit` (`requireIntegerLimit`).
  - Dispatch on `second`:
    - `IntLimit` (`target`): construct via `integerLimitRangeValue IntegerRangeKind origin target`.
    - `_Direction` (`$up`):
      - `FiniteInteger n` with `n >= 0`: `naturalRangeUpwardsValue`
      - `FiniteInteger n` with `n < 0`: `integerRangeUpwardsValue`
      - `PositiveInfinity`: `makeIntegerLimit PositiveInfinity`
      - `NegativeInfinity`: `makeEitherValue (makeIntegerLimit NegativeInfinity) (concatenateValues (integerRangeDownwardsValue 0) (integerRangeUpwardsValue 1))`
    - `_Direction` (`$down`):
      - `FiniteInteger n`: `integerRangeDownwardsValue`
      - `NegativeInfinity`: `makeIntegerLimit NegativeInfinity`
      - `PositiveInfinity`: `makeEitherValue (concatenateValues (integerRangeDownwardsValue 0) (integerRangeUpwardsValue 1)) (makeIntegerLimit PositiveInfinity)`
- **Inverse (`inverseRecoverInput`)**:
  - Recover `[origin, targetOrDirection]` as an argumentative map from:
    - `CanonicalIntegerLimitRange`
    - `CanonicalNaturalRange` (bounded or upwards)
    - `CanonicalIntegerRange` (bounded, upwards, or downwards)
    - `CanonicalIntegerLimit` (`PositiveInfinity` / `NegativeInfinity` directional singletons)
    - The two infinite-endpoint `CanonicalEither` forms (`-Infinity` upwards and `+Infinity` downwards).
  - Return `DecisionRefuted` for all other canonical forms.

### 4.3 Host Exposure

- **`app/DatraHost.hs`**:
  - Expose `canonicalMember "from_body" fromRangeFunctionBody` and `canonicalMember "range_body" rangeFunctionBody` on the `Datra` host namespace.

## 5. Verification Checklist

1. **Forward-reference admission**: Verify `libs/std.datra` loads cleanly with `from` and `range` placed directly after `IntValRange := IntValRange` and before `Nat`, `NatLimit`, `Int`, and `IntLimit`.
2. **Optional names and positional calls**: Verify positional template forms (`from 0 up`, `from 0 to 5`, `range 0 up`, `range 2 down`, `range -Infinity to Infinity`) and explicit named argumentative-map calls (`origin`, `target`, `direction`).
3. **Canonical presentation and round-trip**: Verify `from` and `range` values carry `DeclarationCanonicalWitness`, render canonically, and round-trip through `interpretedFunctionInverse`.
4. **Refutation and edge cases**: Verify `from Infinity up` and `from -Infinity to 0` reject with `NoApplicableFunctionAlternative`, infinite-endpoint `range` directional forms round-trip accurately, and out-of-image probes return `DecisionRefuted`.
5. **Standard-library integration**: Run the `standard library and declarative syntax` range/infinity tests in `datra-interpreting-test` and `datra-parsing-test` with `-f-liquid`.
