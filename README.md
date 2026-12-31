# Datra

Datra is a language for data transformations. This repository contains the
[Haskell implementation](datra-haskell/README.md) and the
[Lean formalization](datra.lean). The surface language is still evolving.

## Papers

| Reading order | Contents | Source |
| --- | --- | --- |
| 1. [Datra primer](primer.pdf) | An illustrated introduction to maps, grouping and the horizontal sum. | [LaTeX](datra-docs/primer.tex) |
| 2. [DaTra: Data Transformation Semantics as a Symmetric Monoidal Category on Atlas Presheaves](preprint.pdf) | Dominions, folios, atlases and the category of stable confederal data. | [Literate Lean](datra-lean/Semantics.lean) |
| 3. [DaTra: A Base Change Semantics for Structured Data and Dependent Arguments](topology.pdf) | Which arguments can we omit? When does matching respect restriction? How do folio sums realize atlas merges? | [LaTeX](datra-docs/topology.tex) · [Lean](datra-lean/DatraTopology.lean) |
| 4. [DaTra: Structured Maps, Atlas Presheaves and the Topology of Dependent Variadic Arguments](datra.pdf) | From homogeneous `Args T` to sequential and partially ordered dependencies. When is order observable, and when does indexed filling take linear time? | [LaTeX](datra-docs/datra.tex) · [Lean](datra-lean/DatraPaper.lean) · [Proof guide](datra-docs/README.md#proof-guide) |

## Factorial example

```datra
do
  let factorial := ({n? : Int} -> Int) (do
    yield if n = 0 then 1 else n * factorial (n - 1))
  yield factorial 5 = 120
```

## First-class variadic arguments

A value of `Args T` consists of a length `n` and one value of type `T` at
each of the slots `arg0` through `arg(n-1)`. At length zero there are no
slots. In `{Args T,}` a caller can name slots or supply values positionally.
The comma keeps the family as a single member of the argumentative map.

```datra
do
  ArgsIntMap := {Args Int,}
  ListInt := List Int
  display := (ArgsIntMap -> "%ListInt") (do
    toList := (ArgsIntMap -> {ListInt,}) (do yield it)
    yield "%(toList it)")
  yield (display(); display(1); display(1; 2; 3);
         display(arg1 := 10; 4); (arg2 := 10; 4) of ArgsIntMap)
```

The five results in the [semantics](datra.pdf#page=39) are
`"()"`, `"1"`, `"(1; 2; 3)"`, `"(4; 10)"` and `false`.

The fourth call reserves `arg1` for `10`, so `4` fills `arg0`. In the
last call, `arg2` requires at least three slots. After `4` fills `arg0`,
**`arg1` is missing**. Supplying a second positional value fixes the gap.
For instance, `display(arg2 := 10; 4; 7)` gives `"(4; 7; 10)"`.

[The Lean construction](datra-lean/DatraTopology/Args.lean) classifies
variable-length assignments over any parameter object.
[The matching proofs](datra-lean/DatraTopology/ArgsMatching.lean) check
the examples on typed inputs. The current interpreter still has
[open standard-library hooks](datra-haskell/temp-docs/TEST_TRIAGE_REPORT.md#deferred-failures--tracked-follow-ups)
affecting these examples.

See the [Haskell implementation README](datra-haskell/README.md) for Docker
installation and invocation.

## Lean and the preprint

`datra.lean` imports the complete formalization. The mathematical definitions
and their literate preprint sections live in [datra-lean/Semantics.lean](datra-lean/Semantics.lean).
The [datra-lean/Executable](datra-lean/Executable) modules model the Haskell representations
and prove their relationships to those definitions.

Run `lake build` to check the Lean modules. Run
`make preprint-full` to build `preprint_full.pdf`, including the Lean source
relevant to the mathematical exposition. `PREPRINT_SOURCES` in
`datra-docs/Makefile` explicitly selects `datra-lean/Semantics.lean`; the appendix
does not expand local imports or include the complete executable alignment layer.
The preprint rebuilds when its selected sources or extraction tools change.

Run `make topology` to build the [companion paper](topology.pdf) from
[its LaTeX source](datra-docs/topology.tex). Run `lake build DatraTopology`
to check the [proofs](datra-lean/DatraTopology.lean) of assignment descent,
finite folio realization and the binary horizontal sum.

Run `make paper` to rebuild [the unified paper](datra.pdf) and
`lake build DatraPaper` to check its mathematical modules. Run
`make paper-lean` to generate and check a single Lean file importing only
Mathlib. See the [proof guide](datra-docs/README.md#proof-guide) for the
correspondence between sections and modules.

## Implementation footprint

Run `python3 tools/loc-dashboard/serve.py` from this checkout, then open
[the local dashboard](http://127.0.0.1:8765). It follows the current branch and
charts daily implementation LOC, seven-day net growth, and daily churn,
excluding `docs/`, `temp-docs/`, `src/DatraCore/`, and `test/` under `datra-haskell/`.
See the [dashboard instructions](tools/loc-dashboard/README.txt) for options
and squash-PR history reconstruction.

## License

Licensed under the [Datra Source-Available License](LICENSE) (based on
[MITNC-1.0](https://github.com/the-shop/mitnc)), which grants MIT-style
permissions except to the excluded organizations listed in [LICENSE](LICENSE).
Datra is authored by [qualiascript](https://github.com/qualiascript) and Base
Change Labs; distributions and derivative works must preserve the license terms
and attribution in [LICENSE](LICENSE) and [NOTICE](NOTICE).
