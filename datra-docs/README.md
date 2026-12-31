# Datra documentation

This folder contains the sources and build instructions for the [main paper](../datra.pdf), primer, preprint and companion paper.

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

This writes [the preprint](../preprint.pdf). Run `make preprint-full`
at the repository root to build `preprint_full.pdf` with its Lean
appendix. The source list in [the Makefile](Makefile) selects
[`Semantics.lean`](../datra-lean/Semantics.lean). The appendix
omits local imports and the executable alignment modules.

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

## Structured Maps, Atlas Presheaves and the Topology of Dependent Variadic Arguments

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
| 19–24 | Prime support, stages, finite merges, horizontal sum, the grid and common cuts | [FolioSum](../datra-lean/DatraTopology/FolioSum.lean) · [PrimeSupport](../datra-lean/DatraTopology/PrimeSupport.lean) · [Realization](../datra-lean/DatraTopology/Realization.lean) · [MergeDiagram](../datra-lean/DatraTopology/MergeDiagram.lean) · [Examples](../datra-lean/DatraTopology/Examples.lean) · [Cuts](../datra-lean/DatraTopology/Cuts.lean) |
| 25–29 | Forgetting order, written priority and stable matching | [Argumentative](../datra-lean/DatraTopology/Argumentative.lean) · [WrittenOrder](../datra-lean/DatraTopology/WrittenOrder.lean) · [Matching](../datra-lean/DatraTopology/Matching.lean) |
| 30 | Equality in the associated sheaf and the chain criterion for forgetting order | [TestObjects](../datra-lean/DatraTopology/TestObjects.lean) · [DependentOrder](../datra-lean/DatraTopology/DependentOrder.lean) |
| 31 | Two orders of the same assignment with a free, forced or impossible last position | [Election](../datra-lean/DatraTopology/Election.lean) |
| 32–33 | Fixed-arity descent, the slot pullback and the classification of variable-length assignments | [Args](../datra-lean/DatraTopology/Args.lean) |
| 34 | The grid of positions and diagonal erasure | [Args](../datra-lean/DatraTopology/Args.lean) |
| 35–36 | Exact page selection, routing, stability under change of base and the quotient of successful calls | [ArgsMatching](../datra-lean/DatraTopology/ArgsMatching.lean) |
| 37 | The natural list isomorphism, unique fold and integer examples | [Args](../datra-lean/DatraTopology/Args.lean) · [ArgsMatching](../datra-lean/DatraTopology/ArgsMatching.lean) |
| 38–39 | Types over legal prefixes, sections of pullbacks and classification of dependent variadic arguments | [Telescope](../datra-lean/DatraTopology/Telescope.lean) |
| 40 | Forced projections and the criterion for descent after every change of prefix | [Telescope](../datra-lean/DatraTopology/Telescope.lean) |
| 41 | Draws without replacement, choosing the available set and recovery of the homogeneous object | [Telescope](../datra-lean/DatraTopology/Telescope.lean) |
| 42–43 | Finite lower sets, ordered presentations, assignment classification and base change | [PosetArgs](../datra-lean/DatraTopology/PosetArgs.lean) |
| 44 | Recovery of every sequential telescope on the natural number chain | [ChainArgs](../datra-lean/DatraTopology/ChainArgs.lean) |
| 45 | Symmetry zones, antichains, intermediate shapes and the product of choices | [SymmetryZones](../datra-lean/DatraTopology/SymmetryZones.lean) |
| 46–47 | Common topology, observable comparisons and the adjacent exchange criterion | [PosetArgs](../datra-lean/DatraTopology/PosetArgs.lean) · [SymmetryZones](../datra-lean/DatraTopology/SymmetryZones.lean) |
| 48–49 | Maximal symmetry zone, unique placement, indexed override and operation counts | [ZoneFilling](../datra-lean/DatraTopology/ZoneFilling.lean) |
| 50 | Exact linearity criteria, including rejection, and minimum size of generating lists | [FillingCost](../datra-lean/DatraTopology/FillingCost.lean) |
| 51 | Pairwise query lower bound and the complete two-block comparison | [FillingLowerBound](../datra-lean/DatraTopology/FillingLowerBound.lean) · [FillingCost](../datra-lean/DatraTopology/FillingCost.lean) |
| 52 | Written scans, row coverage and arbitrary slot permutations | [ZonePriority](../datra-lean/DatraTopology/ZonePriority.lean) |
| 53 | Forced destinations and the unique matching criterion | [Competing](../datra-lean/DatraTopology/Competing.lean) |
| 54 | Worklist updates, cost bounds, written priority and independent blocks | [Competing](../datra-lean/DatraTopology/Competing.lean) · [ZonePriority](../datra-lean/DatraTopology/ZonePriority.lean) |
| 55 | Quadratic compatibility-query lower bound on a unique instance | [CompetitionQueries](../datra-lean/DatraTopology/CompetitionQueries.lean) |
| 56 | Simultaneous changes, sink components and the four-atom example | [Exchange](../datra-lean/DatraTopology/Exchange.lean) |
| 57 | Binary choices, slot guards and implication graph | [BinaryFilling](../datra-lean/DatraTopology/BinaryFilling.lean) · [Implications](../datra-lean/DatraTopology/Implications.lean) |
| 57 | Depth first search, transpose pass and component numbering | [DepthFirst](../datra-lean/DatraTopology/DepthFirst.lean) · [Components](../datra-lean/DatraTopology/Components.lean) · [Kosaraju](../datra-lean/DatraTopology/Kosaraju.lean) |
| 57 | Buckets, forcing graph and component tests | [GraphTables](../datra-lean/DatraTopology/GraphTables.lean) · [ExchangeGraph](../datra-lean/DatraTopology/ExchangeGraph.lean) |
| 57 | Executable classifier and combined work bound | [BinaryDecision](../datra-lean/DatraTopology/BinaryDecision.lean) · [BinaryWork](../datra-lean/DatraTopology/BinaryWork.lean) |
| 57 | Dense addresses, sized arrays and binary address trees | [Addressed](../datra-lean/DatraTopology/Addressed.lean) · [AddressTree](../datra-lean/DatraTopology/AddressTree.lean) |
| 57 | Search and exchange with concrete tables | [AddressedDFS](../datra-lean/DatraTopology/AddressedDFS.lean) · [AddressedExchange](../datra-lean/DatraTopology/AddressedExchange.lean) |
| 57 | Refinement to legal plans and the address cost bound | [AddressedDecision](../datra-lean/DatraTopology/AddressedDecision.lean) · [AddressedCost](../datra-lean/DatraTopology/AddressedCost.lean) |
| 58 | Constant chains and literal vacancies | [ThirdCandidate](../datra-lean/DatraTopology/ThirdCandidate.lean) |
| 59 | From 3-SAT to a second legal filling, including the supplied plan and size bounds | [ThreeSAT](../datra-lean/DatraTopology/ThreeSAT.lean) · [ThreeSATCorrect](../datra-lean/DatraTopology/ThreeSATCorrect.lean) · [ThreeSATReduction](../datra-lean/DatraTopology/ThreeSATReduction.lean) |

The common step in §§28 and 30 is `testObjects_W_iff`. A map into a sheaf
exhibits sheafification exactly when it is bijective on the tests.
In §30, `sameImage_iff` compares two presentations of a particular call.
The theorem `forgetOrder_isSheafification_iff` gives the criterion for all
calls and allows any well-founded prerequisite order. The paper gives
the finite proof. The examples `free_observable` and `certified_equal`
compare the images of the presentations under the sheafification map.

In §20, `supportRank_injective` and `supportRank_surjective` establish
the prime-support enumeration. The theorem `canonical_same_sieve`
relates its finite observations to the diagonal sum. In §34,
`gridSlots` identifies the universal family with the grid and
`diagonal_erasure` computes one fiber using the diagonal decoder.

For Part VI start with `page_descent` and `fullPage`. The theorems
`slots_pullback`, `classify`, `baseChange` and `changeType` identify
the maps into `Args.obj T` naturally in the context and payload type.
`page_iff`, `match_iff` and `result_spec` characterize matching after
type checking and name recognition, with one occurrence per slot.
`match_map` and `quotient` descend this calculation to DaTra morphisms.
`listIso` and `initial` give the list object and its recursion principle.
`examples`, `missing_arg1` and `complete_prefix` check the README cases
without assuming the correctness of the parser or evaluator.

For Part VII, `Telescope.step` decomposes a stage into its fibers and
`sectionEquiv` identifies extensions with sections of a pullback.
`classify` and `baseChange` describe generalized elements of `total`.
`forced_iff` tests the fibers of a projection. `stable_descent_iff`
compares covering sieves with invertibility of every truncation down
to the visible prefix. `distinctNext` and `poolNext` compute the remaining
choices. `homogeneousIso`, `homogeneousNext` and `slotCoordinates` recover
the object, payload and slot family of Part VI.

Part VIII uses `PosetArgs.Family.total` for assignments and `ordered` for
presentations. The section in `present_forget` gives a preferred presentation
after fixing a linear extension. `classify` and `baseChange` track the locus
of each position. In §44, `initial_bijective` and `chainIso` recover Part VII
by storing a coherent prefix at each position of the chain.
`zone_iff_antichain` and `zone_iff_subsets` characterize
the blocks that can be supplied in any order. `zoneEquiv` computes the fiber
of restriction across a zone. `descent_iff` and `forget_W_iff` use a single
topology across all atlases. `sameImage_iff` and `swap_iff` determine which
comparisons remain visible. The example in §47 illustrates these tests.

In Part IX (§§48–51), `Routing.run` returns a cost and an optional output. Its
index gives at most one compatible slot per source atom. `probe_frontier_iff`
reduces the available position test to checks on generating edges.
`accepts_iff` and `filling_iff` prove uniqueness and the exact override for
an enumeration of all source atoms without repetitions. `examples` checks
gaps, collisions, missing targets, both edge directions and empty input.

`run_tight` counts work in the stated random access model. `linear_iff`
uses actual probes, including on rejection. `fits_target` supplies the size
bound for `accepted_linear_iff`. Charge preprocessing and any excess access,
payload or compatibility costs to `Case.extra`. `generator_budget_iff`
minimizes explicit generating pairs on the same atoms. `rectangle_iff`
explains how block structure can change the cost. `PairQueries.quadratic`
and `no_linear_bound` concern deterministic pair queries. The cost model
counts operations of the mathematical algorithm.

For §§52–55, `walk_spec` compares the costed scan with the scan in
`WrittenOrder`. With fixed tests on distinguishable occurrences,
`permuted_iff` identifies all possible routes with compatible injections.
`covered` handles the every-row guard for permuted inputs. `search_iff`
connects the preferred binding to the deduplicated `Search.pick` rule.
`single_zone_iff` identifies uniqueness of the compatible injection with
uniqueness of the source order and embedding for a single source zone.

`forced_exists` and `forced_iff` justify deleting a forced pair.
`Peel` is a transition relation for worklist executions. `refresh`
identifies the entries to update. `terminates`, `peel_iff` and
`success_iff` establish termination and correctness. `fallback_bound`
counts list visits and removals. `priority_iff`, `written_cost` and
`priority_bound` combine the branches, and `isolated_iff` factors
uniqueness over disjoint blocks. `Queries.written_miss`, `unique_iff`
and `quadratic_fallback` treat compatibility accessed by pairwise
queries. These are bounds on the specified procedures. The interpreter
still enumerates alternatives.

In Part X (§§56–57), `plan_unique_iff` reduces uniqueness of a plan to uniqueness
of the placement for any generating graph. `change_iff`, `sink_iff` and
`arbitrary_iff` describe exchanges relative to a legal placement.
`forced_at_iff` characterizes when a specific atom must stay put.
`four_cycle` shows why separate support tests miss joint obstructions.
`probes_exact` and `probes_length` bound the tests generating the arrows.

`guard_iff`, `clauses_iff` and `seed_iff` relate the binary clauses to
existence. `binary_plan` tests uniqueness on destinations for any satisfying
choice of bits. `Imp.constraints_spec` and `Imp.seed_spec` connect
the actual implication lists to the placement constraints. `Move.unique_iff`
checks the four ways to rule out a component using the tables of §57.

`DFS.Walk.pivot` proves the first remaining exit property. `DFS.Sweep.ordered`
gives the topological order, and `DFS.Walk.exec` and `DFS.Sweep.exec`
relate both traces to the executable searches. `DFS.executes`, `DFS.correct`
and `DFS.linear` give termination, correct ranks and the bound `11V + 5E`
for the decomposition including both adjacency lists. Repeated edges count
towards `E`. `DFS.rank_bound` bounds the indices used in the mark table.

`Binary.binary_filling` combines the specification of `Binary.classify`
on actual `Routing.Legal` plans with existence of a cost trace and a bound
on every trace. It requires enumerations without duplicates of the atoms
and slots, a list of generating edges and fixed candidate lists of length
at most two. The bound `1 + 210m + 6n + 90e` counts list visits and
indexed operations, charging direct table access and update at unit cost.
The concrete refinements in `Datra.Topology.Exchange.Addressed` count
table operations separately from list visits.

- `plan_spec` proves the array decision correct for legal plans, with an
  arbitrary prerequisite order generated by the listed edges. `literalLayout`
  gives each literal a distinct cell by arithmetic on its tags and atom.
  `stored_here` permits reuse of one scratch table across all slots.
- `components_spec` verifies the ranks and bounds the two-pass counter by
  `16V + 8E` for a dense layout, including initialization of five tables.
  `counted_eq` preserves the answer at any access price. `array_count`
  gives at most `17 + 277m + 5n + 132e` table credits for resident rows.
  These include one header per table, the search counters and conservative
  full-scan allowances outside the searches.
- `Tree.blank_cost`, `Tree.lookup_cost`, `Tree.replace_cost` and `stream_cost`
  count one node per level including the leaf, even across repeated writes.
  `bits_needed` bounds the width of every injective fixed-length binary
  address code. `backends_agree` allows arbitrary input row order.
- `verified_tree` combines the legal-plan specification and the bound
  `(18 + 278m + 5n + 132e + r) * (1 + h(S))` for a complete, consistent
  stream of `r` rows. Here `S = max(6m, n, m+1)` and `h(S)` is the least
  `w` with `S ≤ 2^w`. For fixed width, `tree_bound` gives a linear
  allowance on inputs that fit. This counts tree navigation. Arithmetic,
  allocation, reference counting and compiler behavior lie outside the
  model. In particular, array semantics alone give no bound on copying
  a shared array during update.

After `lake build DatraPaper`, run `lake env lean --run scripts/check_binary_filling.lean`
to check both representations and the reference decision on all 512
three-vertex graphs and 676 two-atom inputs. The script also checks an
empty call, a missing candidate and interleaved reads and writes to a
five-cell table. The partition into pairs for larger lists is in
Corollary 57.2.

For §58, `Third.chain_iff` and `Third.vacancy` check the chain and
literal arguments for existence. The reduction to a *second* filling in
§59 uses a separate construction with two final atoms.

In `Datra.Topology.Exchange.ThreeSAT`, `compile` takes an indexed formula
to three tables giving the candidate slots, prerequisite edges and a known
placement. For fixed variable and clause counts only the edges depend on
the formula. `compile_correct` proves the supplied placement is valid and
that another exists exactly when the formula is satisfiable.
`low_unique` forces the supplied placement in one order of the final atoms.
`read_high` recovers a satisfying assignment in the other order.
`lift_valid` constructs a competitor from any assignment and its witnesses.
`reduction` proves the equivalence for `Routing.Legal` plans.

`row_size`, `row_distinct`, `slot_degree` and `height` bound the lists,
slot contention and prerequisite paths. `wire_iff` and `wire_inj` check
the edge enumeration. `atom_count`, `width_eq` and `wire_count` give the
exact dimensions. `linear_size` counts output cells and `linear_tabulation`
bounds row and edge dispatches, formula field reads and cell writes in the
indexed model. These are mathematical operation counts.
