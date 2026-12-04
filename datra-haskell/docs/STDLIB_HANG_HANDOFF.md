# Standard-library hang handoff

## Handoff point

As of 2026-12-03, the semantic-boundary refactor builds and its independent
gates pass, but loading `libs/std.datra` does not terminate. This document is a
diagnostic handoff, not a continuation of the completed refactor plan. Do not
restore `DATRA_HOOK_MODULE.md` or treat an eventual next stdlib error as part
of that completed goal.

The bounded reproduction is:

```sh
env datra_haskell_datadir="$PWD" \
  timeout 12s \
  dist-newstyle/build/x86_64-linux/ghc-9.14.1/datra-haskell-0.1.0.0/x/datra-haskell/build/datra-haskell/datra-haskell \
  eval --source '0' -o -
```

It consumes one CPU continuously until timeout (12 seconds user CPU in 12
seconds wall time), remains small at about 18 MiB RSS, performs no filesystem
input after startup, and prints no diagnostic. This is a pure evaluation or
rewrite loop rather than blocked library I/O. A normal `cabal run` reproduction
was also stopped after more than 35 seconds without output.

Running `ast --no-std -i libs/std.datra` is not an equivalent isolation test:
the CLI path lacks the private `datra` host declaration which
`prepareStandardLibrary` installs, so it immediately rejects `datra` instead.

## Highest-probability loop

The first place to instrument is `lookupTemplateResult` in
`app/Evaluation/Expression.hs`.

Its `seek` loop walks an `OrdinalIndexedProductFamily` until it has emitted the
requested number of distinct keys. The result map advertises the finite order
`length keys`, but `seek` has no exhaustion proof or bound when the product
family is infinite. It recurses forever if a key accepted by
`matchEvaluatedTemplate` is not reproduced by `canonicalTemplateText`, if
canonical projection collapses infinitely many witnesses to duplicates, or if
fewer distinct accepted witnesses exist than the advertised key count.

This is a stronger suspect than I/O because:

- the process is CPU-bound;
- standard-library rewriting and module preparation perform name/template
  lookups before the root expression is evaluated;
- the filter and enumerator currently use different directions of the
  canonical-text relation; and
- the loop has an explicit unbounded `rank + 1` branch with no finite-family
  termination condition.

The smallest next diagnostic is temporary counters around `seek`, including
the requested row, rank, emitted count, candidate key, and whether the family
order is finite. If `seek` is not entered, bracket the three phases in
`prepareStandardLibrary`: raw parsing, `rewriteResourceSyntaxLocated`, and
`prepareModule`. Remove the instrumentation after locating the phase.

## Remaining stale paths

These are audit findings, not fixes performed in this handoff.

### Canonical text is still used as semantic recovery

`canonicalCaptureCandidates` moved the old evaluator-local recovery into
`DatraTypes`, but did not eliminate it. For non-string targets, `evalValues`
still calls `toStringValue`, renders the target's canonical presentation,
wraps that text as a template value, and specifies the captured string against
it. The prepared result is then projected back to canonical text for equality.

Consequently the comments claiming that no presentation-backed recovery
exists are too strong. The next design should expose a typed inverse canonical
capability, with explicit proved/refuted/unavailable outcomes, rather than
rendering a target and round-tripping through string specification.

`canonicalDeclarationDescriptorText` also constructs a declaration lookup
name by rendering capture schemas. That is still a render-derived semantic
key. `canonicalTemplateText` is appropriate only at the final textual-name
boundary; it must not establish capture identity or injectivity.

### Dependent-name capability permits invalid combinations

`EvaluatedDependentArgumentType` independently stores a dependency, an
optional name federation, and an optional name-family evaluator. Those
`Maybe` fields admit combinations which constructors consider impossible.
`identifierNameFederationFor` handles one such combination by returning the
unrelated `OperationHasNoEffect` error.

Replace the three-field protocol with a closed sum describing constant,
host-computed, and evaluated-federation names. The semantic identity and the
runtime evaluator should be created together. The current
`DependentArgumentIdentity` compares only one canonical witness while erasing
the host function, so distinct dependent naming functions can compare equal
when they share that witness.

### Scheduler state still has duplicated carriers

Typed dependency keys are in place, but finalized-capture maps are copied
through `PreparedExpansion`, `ExpandedCandidate`, `OrdinaryTraversal`, and
`RewriteNode`. Audit whether each is a genuine ownership transfer; otherwise
one attempt-owned capture store should replace them.

`CandidateBlocker` also retains an `Expression` and re-runs
`observeSemantic` after wake-up. The expression is no longer the dependency
map key, which fixed equality collisions, but the stored expression is still
a rematerialized observation request. A typed suspended observation would make
the consumer and scope requirements explicit.

### Compatibility and weakened invariant surfaces remain

- `interpretedMapCardinality` is explicitly documented as a compatibility
  alias for `interpretedMapPageCardinality` and still has production callers.
  Cut callers over and delete the alias.
- `EvaluatedStringTemplate` is internally `NonEmpty`, but
  `evaluatedStringTemplateSegments` immediately exposes an ordinary list.
  Prefer a `NonEmpty` observation or template folds so downstream code cannot
  forget the invariant again.
- `canonicalCaptureCandidates` maps every non-presentation evaluation failure
  to an empty candidate list. This collapses permanent refutation,
  unsupported evaluation, and other failures into mismatch, recreating the
  untyped-observation problem at the capture boundary.

## Preserved gates

Before the hang check, the following passed:

- all components compiled with `cabal build all --enable-tests`;
- rewrite-stack scope transitions: 22/22;
- scope-protection substrate: 12/12;
- structural-with strict imports: 7/7; and
- DatraTypes: 44/44.

Any eventual fix should retain these gates and add a std-independent test in
which an infinite capture family cannot satisfy the advertised finite set of
lookup keys. The test must terminate with a typed refutation rather than scan
the family indefinitely.
