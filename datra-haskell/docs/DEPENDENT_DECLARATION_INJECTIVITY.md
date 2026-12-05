# Dependent `val` injectivity design

## Current boundary

An ordinary declaration needs a proved name inverse for its complete set of
alternatives. `prepareDeclarationNameImage` uses the string-federation evidence
in `Evaluation.TemplateNames` to recover the selected branch and ordered capture
tuple. `prepareDependentSlotWitnesses` consumes that tuple during invocation.
Pointwise string templates retain the same kind of inverse for their typed
captures. Textual lookup may also require a source position. The declaration
name proof itself requires no ordinal order.

Literal, capture-free `val` declarations can carry a preferred name. Dependent
`val` still reaches `InjectiveValueConstructionNotImplemented` at
`requireImplementedDeclaration` because its implementation image has no proof
yet. A selected syntax call supplies its structural captures directly, so the
pointwise string proof is needed only by operations that produce or select
strings. The missing `val_body` host hook is a separate bootstrap boundary.

## One source for both inverses

The source of a complete declaration is the disjoint union of its alternatives'
valid capture tuples. A source witness identifies the alternative and carries
the tuple in written slot order. If two alternatives accept the same spelling,
the declaration has no unique name inverse. The name admission path reports
both overlap and undecided disjointness through `OverlappingNames`. It compares
accepted strings and treats source syntax, lexical occurrence, and presentation
as separate information.

For this common source `C`, a dependent `val` needs the executable laws

```text
name  : C -> Str
value : C -> V

recoverName(name(c))   = c
recoverValue(value(c)) = c
```

Each successful recovery proves membership in its image and supplies the
original source witness. A witness recovered in either direction must agree on
the alternative and the semantic values of every slot. The same value from
two distinct source witnesses is a collision, even if the names differ or the
witnesses come from different alternatives. Establish equality or distinctness
from semantic evidence independent of canonical text, references, and samples.

## Proof construction and demand

- Use the existing declaration name proof and argument schemas. Scalar codecs,
  product boundaries, and disjoint alternatives must carry executable
  recovery. A delimiter can determine a cut once the component codecs prove
  what that cut recovers. A delimiter and a renderer alone supply no inverse.
- Prepare the implementation image from the same selected declaration and
  capture environment. Reuse evaluated federation insertion machinery for
  identity, a singleton source, composition, products whose components retain
  the source discriminators, and primitive insertions. An alternative sum also
  requires pairwise disjoint images. A finite proof may exhaust the entire
  source and retain an inverse table. An open proof must recover witnesses
  structurally. These are ways of constructing the same evidence.
- Keep membership, source recovery, and ordinal access distinct. An
  implementation image may admit and recover a value without admitting an
  ordinal position. An operation that needs a position asks for the relevant
  carrier separately.
- Keep each proof with its demand. Syntax matching and capture delivery use
  their structural evidence. Ordinary declaration admission and name selection
  use the name image. Admitting a dependent `val` as a canonical provider
  commits to both proofs. A deferred declaration can travel through a retained
  scope before that demand, with no canonical capability attached. Constructing
  `this`, opening a scope, or selecting an unrelated sibling leaves the
  implementation undemanded. A failed proof at a demanded boundary retains its
  typed cause.
- Distinguish proved recovery, a refuted member or concrete collision, and
  undecided evidence. Carry concrete counterexamples in the proof decision.
  Use the existing unsupported result where verified construction is missing.
  Consult before adding a user-facing diagnostic for implementation collisions.

## Ownership and presentation

The selected `ScopedDependentDeclaration` owns the lexical occurrence and
schema and implementation environments. Prepare and retain the two proofs on
its complete declaration family. Carry the selected source witness into the
semantic value and its presentation capability. Named and ordinal projections
may demand that same evidence. Neither projection reconstructs declaration
identity from displayed descriptors.

Once both inverses are proved, canonical presentation is composition

```text
presentCanonical(v) = name(recoverValue(v))
recoverCanonical(s) = value(recoverName(s))
```

Both directions preserve the same type and value witnesses. An import, alias,
or retained export continues to use the original capability. Opening a
different declaration that yields a semantically equal value can select a
different canonical name. Shadowing consistency for `def` compares semantic
results independently of canonical presentation.

Canonical execution carries only the normalized structural provider reference
and the selection evidence that can be represented. Live scopes and executable
callbacks remain runtime capabilities. Presentation is an output projection.
A representation that cannot recover the original provider and witness uses
the existing unavailable-presentation boundary.

## Regression plan

- Use one declaration with multiple alternatives. Recover the same tagged
  witness from its name and from the computed value. Include a collision across
  alternatives and two tuples within one alternative that yield one value.
- Check finite exhaustive and open structural proofs through the same selected
  declaration operation. Use a primitive range with recoverable endpoints and
  distinct refuted and undecided probes.
- Use aliases, qualified imports, and retained exports under caller shadowing.
  Verify name, implementation, and presentation demand occur in the original
  lexical scope. Compare source and canonical-AST execution where the provider
  is representable and exercise typed unavailability where it is not.
- Keep ordinary declaration lookup, pointwise template conversion, and
  structural `begin` capture fixtures independent of dependent `val`. Cover
  unused failing implementations, optional names, specification in both
  directions, and subfederation where applicable. Use stdlib-independent
  fixtures until the `val_body` host hook exists.
