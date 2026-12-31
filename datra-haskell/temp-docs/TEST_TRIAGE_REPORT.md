# Test Suite Triage Report

All 9 build targets compile and link cleanly with `-f-liquid` and zero warnings. Source-level tests in `datra-parsing-test` and `datra-interpreting-test` prepare `std.datra` once at startup via explicit `StandardLibraryScope` (no `System.IO.Unsafe`).

## Current Status Across All 6 Test Suites

| Test Suite | Total | Pass | Fail | Status / Notes |
|---|---:|---:|---:|---|
| `datra-core-test` | 61 | **61** | 0 | All passing |
| `datra-types-test` | 40 | **40** | 0 | All passing |
| `datra-rewrite-stack-test` | 93 | **93** | 0 | All passing (includes PR 2B two-slot declaration waking, `LeafHeldScopeOpen`, and `()`/`(Never?)` optional value regressions) |
| `datra-parsing-test` | 19 | **18** | 1 | Sole failure is `syntax regressions` (`fun 5` awaiting `Datra.fun_body` hookup); includes stratified declaration parsing (`x : Nat := 5`, `d : from 20 to 40 := 28`, `x : 5 + y : 10 = 15`, `x : ...^2 + y : 1 = ...^2 + 1`) |
| `datra-cli-test` | 33 | 18 | 15 | Deferred standalone `yield` without `do` in module fixtures, `ordinals.datra` `Datra.(ordinal)`, and `qualified-std` |
| `datra-interpreting-test` | 802 | **266** | 536 | **195 / 195 passing (100%)** across all stdlib-free, property, PR 1A, and PR 2B regression groups (`PR 1A generic scoping, unified slots, error preservation, and lazy views` 7/7, `PR 2B unified declaration and Maybe regressions` 4/4, `singleton type annotation` 3/3, `dependent declaration injectivity` 53/53, `structural closure collection` 32/32, stdlib-free `FunctionTests` & `ScopeTests`, stdlib-free `DatraInterpretingTests` AST cases, and Hedgehog `properties` 10/10); remaining 536 failures are deferred source/stdlib/unmigrated-hook cases |

---

## Deferred Failures & Tracked Follow-Ups

Tracked in [REWRITE_EVALUATION_REFACTOR_PLAN.md](file:///home/alex/Desktop/datra/datra-haskell/temp-docs/REWRITE_EVALUATION_REFACTOR_PLAN.md):

| Cluster | Suites & Details |
|---|---|
| **Unmigrated `DatraHost` rule hooks** | `fun_body`, `if_body`, `len_body`, `with_body`, `or_body`, `and_body`, `of_body`, `not_body`, `ordinal` (`datra-parsing-test` `syntax regressions` `fun 5`, `datra-cli-test` `ordinals.datra`, source-level `datra-interpreting-test` cases) |
| **Source / stdlib / module harness** | `datra-cli-test` (standalone `yield` without `do` in module fixtures, `qualified-std`); `datra-interpreting-test` (`runProgramIn`/`runExpressionIn` evaluating `stdScope`-rewritten ASTs in `hostScope`, `ordinals.datra` missing `Std`, unparenthesized legacy `-> Nat do yield ...` syntax, `this[i]` / `yield this`) |
