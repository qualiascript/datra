# Test Suite Triage Report

All 9 build targets compile and link cleanly with `-f-liquid` and zero warnings. Source-level tests in `datra-parsing-test` and `datra-interpreting-test` prepare `std.datra` once at startup via explicit `StandardLibraryScope` (no `System.IO.Unsafe`).

## Current Status Across All 6 Test Suites

| Test Suite | Total | Pass | Fail | Status / Notes |
|---|---:|---:|---:|---|
| `datra-core-test` | 61 | **61** | 0 | All passing |
| `datra-types-test` | 40 | **40** | 0 | All passing |
| `datra-rewrite-stack-test` | 92 | **92** | 0 | All passing |
| `datra-parsing-test` | 19 | **18** | 1 | Sole failure is `syntax regressions` (`fun 5` awaiting `Datra.fun_body` hookup) |
| `datra-cli-test` | 33 | 18 | 15 | Deferred standalone `yield` without `do` in module fixtures, `ordinals.datra` `Datra.(ordinal)`, and `qualified-std` |
| `datra-interpreting-test` (stdlib-free & properties) | 221 | **221** | 0 | 100% passing across `singleton type annotation rejections and controls` (3/3), `dependent declaration injectivity` (53/53), `structural closure collection` (32/32), stdlib-free `FunctionTests` & `ScopeTests`, stdlib-free `DatraInterpretingTests` AST cases (21/21), and all Hedgehog `properties` (10/10) |

---

## Deferred Failures & Tracked Follow-Ups

Tracked in [REWRITE_EVALUATION_REFACTOR_PLAN.md](file:///home/alex/Desktop/datra/datra-haskell/temp-docs/REWRITE_EVALUATION_REFACTOR_PLAN.md):

| Cluster | Suites & Details |
|---|---|
| **`a : Nat := 5` parser precedence** | `dependentArgumentSuffix` -> `identifierValueExpression` greedily parses `Nat := 5` as `a : (Nat := 5)` (tracked in PR 2B `DeclarationExpression` parser unification) |
| **Unmigrated `DatraHost` rule hooks** | `fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`, `ordinal` (`datra-parsing-test` `syntax regressions` `fun 5`, `datra-cli-test` `ordinals.datra`, source-level `datra-interpreting-test` cases) |
| **Source / stdlib / module harness** | `datra-cli-test` (standalone `yield` without `do` in module fixtures, `qualified-std`); `datra-interpreting-test` (`runProgramIn`/`runExpressionIn` evaluating `stdScope`-rewritten ASTs in `hostScope`, `ordinals.datra` missing `Std`, unparenthesized legacy `-> Nat do yield ...` syntax, `this[i]` / `yield this`) |
