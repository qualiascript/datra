# Test Suite Triage Report

All 9 build targets compile and link cleanly with `-f-liquid` and zero warnings. Source-level tests in `datra-parsing-test` and `datra-interpreting-test` prepare `std.datra` once at startup via explicit `StandardLibraryScope` (no `System.IO.Unsafe`).

## Current Status Across All 6 Test Suites

| Test Suite | Total | Pass | Fail | Status / Notes |
|---|---:|---:|---:|---|
| `datra-core-test` | 61 | **61** | 0 | All passing |
| `datra-types-test` | 40 | **40** | 0 | All passing |
| `datra-rewrite-stack-test` | 91 | **91** | 0 | All passing |
| `datra-parsing-test` | 19 | **15** | 4 | 4 deferred `NaturalLiteral` AST-shape assertions |
| `datra-cli-test` | 33 | — | — | Run from `datra-haskell/` with built `datra-haskell` on `PATH` and `datra_haskell_datadir` set; deferred `yield` / `ordinals.datra` / `qualified-std` / multi-scope `do yield` items |
| `datra-interpreting-test` | 783 | — | — | `structural closure collection` 32/32 pass; remaining PR 2A `SingletonTypeAnnotation` fixture migrations listed below plus deferred source/stdlib clusters |

---

## Actionable Remaining for PR 2A (Test Migration & Regression Tests Only)

All PR 2A production code (`FederationInhabitation`, 3-part `InterpretedValue`, derived `DatraTypeFamily`, `SingletonTypeAnnotation`, `DependentBindingKind`, unified slot pipeline, `libs/std.datra`, `libs/numbers.datra`) is implemented and compiles with 0 warnings. Remaining PR 2A test work:

1. **Migrate singleton-RHS `:` fixtures to `:=`**:
   - [ValInjectivityTests.hs](file:///home/alex/Desktop/datra/datra-haskell/test/Datra/Interpreter/ValInjectivityTests.hs): 10 fixtures — `tagged assignment` (`L88`), `dependent argument type` (`L94`), `argumentative product` (`L106, L109`), `unused capture over singleton domain` (`L146`), `singleton declaration domain rescues a non-injective function` (`L180`), `coalized function succeeds on singleton declaration domain` (`L194`), `multiplying singleton capture by 0` (`L233`), `multiplying IntLimit capture by 0` (`L244`), `adding Infinity to IntLimit capture` (`L253`), and `optional value and optional name` (`L437`).
   - [DatraInterpretingTests.hs](file:///home/alex/Desktop/datra/datra-haskell/test/DatraInterpretingTests.hs): `maybeType`/`justValue`/`maybeExpansion` (`L341-355`), `propOptionalIntegerRangeBranches` (`L483`), `testDeclarationWitnessOrder` (`L2175-2177, L2217`), `booleans and Either` (`L2617, L2619, L2631`), `optionals and conditionals` (`L2677, L2706, L2737, L2761, L2780, L2812, L2823`), `combined type systems` (`L2863, L2866-2867`), `combinatorial numerical systems` (`L2913, L2916, L2956`), `identifier mismatch diagnostics without libraries` (`L3320, L3329, L3341`), `located rejection` (`L5181-5184, L5204-5207`), and `dependent identifier rule identity survives narrowing` (`L5330`).
   - [FunctionTests.hs](file:///home/alex/Desktop/datra/datra-haskell/test/Datra/Interpreter/FunctionTests.hs): `plain`, `filterBody`, and `named` (`L966, L969, L1273`).
   - [ScopeTests.hs](file:///home/alex/Desktop/datra/datra-haskell/test/Datra/Interpreter/ScopeTests.hs): `namedTwo`, `namedNothing`, and `opened : 5` (`L1136, L1147, L1313`).
   - `test/fixtures/modules/*.datra`: singleton-RHS exports (`Name : do ...`, `Answer : 42`, `AnswerWithBinding : offset + 40`, `a : a`, `visible : 7`, `_hidden : 8`).
2. **Add stdlib-free PR 2A regression tests**:
   - Negative (`SingletonTypeAnnotation` + English & Romanian diagnostics): `a : 1`, `a : "x"`, `a : ()`, `a : from 0 to 0`, `a : (1 ~> Nat)`, `a : (do yield 1)`, `a : ((x : Nat -> Int) (do yield x))`, `a? : 1`, `(a : 1 -> Any)`, `%(x : range_0_0)`, `$"p_%(it)" : 0`.
   - Positive controls: `a : Nat`, `a : (0 | 1)`, `a : ((0 | 1) ~> Nat)`, `a : Never`, `a : range 0 to 0`, `a : Datra.ExpressionBlock`, `a : (Nat -> Int)`, `a : Any`, and `:=` on singletons and non-singletons.
3. **Final PR 2A verification**: rebuild with `cd datra-haskell && cabal build --enable-tests all -f-liquid` (0 warnings) and re-run all 6 suites (`-t 5s` on `datra-interpreting-test` to bound deferred rewrite backtracking cases) to record final counts.

---

## Deferred Failures & Tracked Follow-Ups

Tracked in [REWRITE_EVALUATION_REFACTOR_PLAN.md](file:///home/alex/Desktop/datra/datra-haskell/temp-docs/REWRITE_EVALUATION_REFACTOR_PLAN.md):

| Cluster | Suites & Details |
|---|---|
| **`NaturalLiteral` AST shape** | `datra-parsing-test` (4): `brace separator semantics`, `dependent arguments and argumentative maps`, `syntax regressions`, `natural maps parse in order` |
| **Multi-scope `ExpressionBlock` & omitted optional capture scope** | Unified live lexical-home execution for `ExpressionBlock` (`Block.hs`, `Function.hs`) and call-site scope on `absentBranchCaptureBindings` (`Declaration.hs`) tracked in **Pre-2 PR**; lexical `DeclarationBranchReference` capture for detached/closed blocks in `Evaluation.Closure` tracked in **PR 3B** |
| **`a : Nat := 5` parser precedence** | `dependentArgumentSuffix` -> `identifierValueExpression` greedily parses `Nat := 5` as `a : (Nat := 5)` (tracked in PR 2B `DeclarationExpression` parser unification) |
| **Source / stdlib / module harness & rewrite backtracking** | `datra-cli-test` (`yield` without `do` in module fixtures, `ordinals.datra` `Datra.(ordinal)`, `qualified-std`); `datra-interpreting-test` (`runProgramIn` evaluating `stdScope`-parsed ASTs in `hostScope`, `ordinals.datra` missing `Std`, unparenthesized chained `and` backtracking in `FunctionTests.hs:479`, `this[i]` / `yield this`) |
