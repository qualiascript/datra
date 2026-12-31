# Datra documentation

This folder builds the four papers listed in the [repository index](../README.md#papers).

## Primer

From this folder, build the primer PDF with:

```sh
make primer
```

This writes `../primer.pdf`.

## Preprint

```sh
make preprint
```

This writes `../preprint.pdf`.

## Companion paper

Run `make topology` to build [the companion PDF](../topology.pdf) from
[topology.tex](topology.tex). The paper characterizes when dependent argument
assignments glue uniquely, explains how matched `{}` calls forget presentation
order by sheafification, constructs finite folio sums as atlas merges and
recovers the horizontal sum from two singleton blocks. Sections 14–18 give
the extension criterion for common cuts, the written-order rule, a two-slot
test for positional routing and the sheafification criterion for stable calls.

The [DatraTopology module](../datra-lean/DatraTopology.lean) combines the
mathematical development with the [executable totality comparison](../datra-lean/DatraTopology/Executable.lean)
and ordinal arithmetic. Check it from the repository root with `lake build DatraTopology`.

## Structured Maps, Atlas Presheaves and the Topology of Dependent Calls

Run `make paper` here or at the repository root to build [the paper](../datra.pdf)
from [datra.tex](datra.tex) and its [sections and diagrams](paper/).
The examples draw on [Reading Datra’s atlases](../datra-haskell/docs/atlas-guide.md).
The notation uses parentheses for atlas maps, square brackets for coalization
and braces for argumentative maps.

### Proof guide

Run `lake build DatraPaper` from the repository root to check the
[mathematical development](../datra-lean/DatraPaper.lean) independently of
the executable modules. For a single source file, `make paper-lean` follows
the local imports in dependency order, writes `datra-docs/DatraPaper.lean`
and checks it with Lean. The generated file imports only Mathlib, pinned here
to v4.24.0. Edit the modules below and regenerate the file when needed.

The table lists the definitions and proofs relevant to each part of the paper.

| Sections | Mathematical content | Lean sources |
| --- | --- | --- |
| 1–5 | Atlas morphisms, the Charter and the domanial adjunction | [Semantics](../datra-lean/Semantics.lean) |
| 6–10 | Geometric inclusion, confederations and Day convolution | [Basic](../datra-lean/DatraTopology/Basic.lean) · [Semantics](../datra-lean/Semantics.lean) |
| 11–13 | Point probes, the fiber over a routing and the natural isomorphism with assignments | [Probes](../datra-lean/DatraTopology/Probes.lean) |
| 14–18 | Omission sieves, descent of fixed routings, dependent arguments and totality | [Omission](../datra-lean/DatraTopology/Omission.lean) · [Arguments](../datra-lean/DatraTopology/Arguments.lean) · [Dependent](../datra-lean/DatraTopology/Dependent.lean) · [Probes](../datra-lean/DatraTopology/Probes.lean) |
| 19–24 | Stages, finite merges, horizontal sum, the grid and common cuts | [FolioSum](../datra-lean/DatraTopology/FolioSum.lean) · [Realization](../datra-lean/DatraTopology/Realization.lean) · [MergeDiagram](../datra-lean/DatraTopology/MergeDiagram.lean) · [Examples](../datra-lean/DatraTopology/Examples.lean) · [Cuts](../datra-lean/DatraTopology/Cuts.lean) |
| 25–29 | Forgetting order, written priority and stable matching | [Argumentative](../datra-lean/DatraTopology/Argumentative.lean) · [WrittenOrder](../datra-lean/DatraTopology/WrittenOrder.lean) · [Matching](../datra-lean/DatraTopology/Matching.lean) |
| 30 | Equality in the associated sheaf and the chain criterion for forgetting order | [TestObjects](../datra-lean/DatraTopology/TestObjects.lean) · [DependentOrder](../datra-lean/DatraTopology/DependentOrder.lean) |
| 31 | Two orders of the same assignment with a free, forced or impossible last position | [Election](../datra-lean/DatraTopology/Election.lean) |

The common step in §§28 and 30 is `testObjects_W_iff`. A map into a sheaf
exhibits sheafification exactly when it is bijective on the tests.
In §30, `sameImage_iff` compares two presentations of a particular call.
The theorem `forgetOrder_isSheafification_iff` gives the criterion for all
calls and allows any well-founded prerequisite order. The paper gives
the finite proof. The examples `free_observable` and `certified_equal`
compare the images of the presentations under the sheafification map.
