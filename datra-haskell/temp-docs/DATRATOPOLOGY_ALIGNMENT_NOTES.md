# DatraTopology alignment notes

These are possible directions for a separate project. They are outside
the [DatraCore alignment goal](LEAN_LIQUIDHASKELL_ALIGNMENT_PLAN.md).
The references are [Parts III–V of the main paper](../../datra.pdf#page=12)
and the [DatraTopology entry point](../../datra-lean/DatraTopology.lean).

1. **Diagonal sums.** Start with the existing
   [NaturalEncoding](../src/DatraCore/Atlases/Core/NaturalEncoding.hs) and
   [Executable.Ordinal](../../datra-lean/Executable/Ordinal.lean) pairing.
   Both add the first coordinate to the triangular number. The separate
   [NaturalPairing](../src/DatraTypes/NaturalPairing.hs) helper adds the second
   coordinate. Check the asymmetric cases `(0,1) ↦ 1` and `(1,0) ↦ 2`
   against the [existing fixture](../test/fixtures/alignment/natural-encoding.json).
   Tie the actual production traversal to
   [`diagonalCells` and `readDiagonal`](../../datra-lean/DatraTopology/FolioSum.lean).
   Check ordered tags and payloads, including gaps, empty blocks and equal
   values at distinct positions. Use the [ragged rows](../../datra-lean/DatraTopology/Examples.lean)
   as a cross-language fixture with expected blocks `A / BD / CEF / G`.
   Pairing round trips alone leave ordering, filtering and grouping unchecked.
2. **Folio sums.** Specify how a runtime occurrence maps to its source tag,
   rank, block and within-block order. Prove that bounded reads preserve
   those occurrences and that cumulative reads include their prerequisites.
   Check that changing the layout preserves the finite-view sieve under the
   local finiteness hypothesis. Compare the runtime grouping and tag order to
   [finite merge realization](../../datra-lean/DatraTopology/Realization.lean)
   and check the maps between stages against the
   [merge diagram](../../datra-lean/DatraTopology/MergeDiagram.lean).
   Distinguish equality of stored presentations from isomorphism of their
   tagged components. Two different cut sequences can give the same tree.
3. **Dependent arguments.** Connect [matching and completion](../src/DatraTypes/Evaluation/Overload.hs)
   to a prerequisite-closed context after matching. Interpret each
   [singleton certificate](../../datra-lean/Executable/Atlas/TotalMap.lean) over the
   accepted fiber for the actual earlier values. Check missing prerequisites,
   contradictory overlaps, a uniquely forced identifier and a payload whose
   fiber changes size. Connect the runtime implementation to
   [dependent descent](../../datra-lean/DatraTopology/Dependent.lean) only for
   the rules and restrictions it implements. A chosen default supplies no
   uniqueness proof.
   For homogeneous variadic inputs, [`Args.classify`](../../datra-lean/DatraTopology/Args.lean)
   separates a length map from one value per position in its dependent
   family of slots. `Args.baseChange` preserves that length under Atlas
   restriction. Restriction to a subset of slots is a different operation
   inside the fixed length. In the singleton-valued example, length zero
   and length one remain distinguishable. Use this distinction when
   testing the original matched slot identities before erasing them to
   a list. [Arity and slot classification](../../datra-docs/paper/args.tex)
4. **Argumentative maps.** Fix the chosen alternatives and record the matched
   slot identities before comparing [ordered presentations](../src/DatraTypes/Evaluation/Arguments.hs)
   with [forgetting order](../../datra-lean/DatraTopology/Argumentative.lean).
   The [matcher tests](../test/DatraTypesTests.hs) exercise a deletion that
   changes the selected slot, a named reservation, equal completed values,
   written priority and fallback ambiguity. Connect the evaluator's slot tests,
   row search, replacement equality and completion to
   [WrittenOrder](../../datra-lean/DatraTopology/WrittenOrder.lean). Its
   two-slot criterion assumes a fixed flat scan. Test grouped inputs, failures
   and changing reservations separately. Use original occurrence identities
   when restricting. Check the [stable graph and singleton test](../../datra-lean/DatraTopology/Matching.lean)
   for the chosen representation before claiming sheafification.

Apply the same declaration, LiquidHaskell, public-client and fixture checks as
the core plan when a production boundary exists. Record the relevant theorem from
the main paper and assumptions for each interpretation. Keep the preprint source
selection unchanged.
