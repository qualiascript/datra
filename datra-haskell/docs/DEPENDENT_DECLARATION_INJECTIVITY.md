# Injective `val` Values

## Status

Injective `val` construction is intentionally not implemented.

The former implementation inferred injectivity from rendered strings. That
code has been removed so the next implementation starts from a clean semantic
boundary rather than preserving a misleading approximation.

Every evaluated dependent declaration carrying `DeclarationVal` now reaches
`requireImplementedDeclaration` and fails with:

```text
InjectiveValueConstructionNotImplemented
```

The parser and AST still retain the `val` modifier. No declaration marker,
rendered name, string alphabet, delimiter, or sample of values is accepted as
injectivity evidence.

## Removed implementation

The cleanup removed:

- `Evaluation/ToString/Injectivity.hs`;
- `StringConversionProperties`, `ProvenInjectiveToString`, and
  `ToStringInverseDecision`;
- `ToStringAtlasMapFederation` and its specification, projection, access,
  `Either`, concatenation, and subfederation branches;
- string-language prefix, alphabet, exact-string, delimiter, and inverse
  checks used as injectivity evidence;
- `RuntimeFunctionInsertion`, its forward-only application path, and the
  range wrappers which used it;
- the unused `CanonicalStringImplementation` tag previously stored on every
  `DatraType` as alleged evidence;
- the synthetic insertion attached to dependent declaration family
  functions;
- the `$val` runtime marker and every presentation branch which treated it as
  canonical identity;
- `PresentedSemantics`, `ValuePresentation`, `PresentationOwner`, canonical
  reference/application wrappers, lexical-owner stripping, and retained
  evaluation-source spellings;
- the stale non-injective string and dependent-declaration diagnostics;
- canonical decoding by rendering a semantic value, parsing the text, and
  rewriting it back into an AST; and
- evaluator-owned lookup of the standard-library name `Str` to validate
  declaration name families.

`toStringValue` now converts only values which are already strings or have a
total concrete value. A pointwise conversion of a non-total federation reaches
the same intentional unimplemented boundary.

The current tests assert this boundary: total concrete values may be converted
to strings, existing strings are identity, and non-total pointwise conversion
fails with `InjectiveValueConstructionNotImplemented`.

## Required semantic invariant

For one prepared declaration branch, let:

- `C` be the federation of valid capture tuples;
- `name : C -> Str` evaluate the declaration name template; and
- `value : C -> V` evaluate its implementation.

A `val` declaration requires executable insertions for both maps:

```text
name^-1(name(c)) = c
value^-1(value(c)) = c
```

Equality is semantic equality. References, module paths, markers, or different
renderings do not make equal results distinct. There is no presentation layer
to remove before `val` has proved one.

Once both insertions are proved, canonical naming is composition:

```text
canonicalName     = name . value^-1
canonicalName^-1  = value . name^-1
```

For a range value, `value^-1` must recover its endpoints. For a constant
dependent family, two distinct captures provide a collision witness and the
family is refuted. Infinite families are never accepted from sampling.

## Canonical presentation capability

`val` is the only operation which may introduce a canonical presentation. The
capability is created only after both insertions above are proved. Before that
point, a value has semantic structure and may have a normalized renderer, but
it has no preferred spelling which can be accepted as truly canonical.

The future representation should distinguish three things explicitly:

1. the semantic target value;
2. the proved `val` image containing its unique source witness; and
3. the canonical presentation capability derived from the name and value
   insertions.

Conceptually, the capability supplies total checked operations:

```text
presentCanonical : value(C) -> Str
presentCanonical(v) = name(value^-1(v))

recoverCanonical : Str -> value(C)
recoverCanonical(s) = value(name^-1(s))
```

The two round trips are part of the evidence. A renderer callback, retained
identifier, module path, source AST, or equality with one sample cannot
construct this capability.

Canonical presentation is owned by the proved `val` declaration/image, not by
all `InterpretedValue`s and not by lexical presentation-owner frames. Selecting
a member of that image may carry its presentation capability with the selected
member. Aliases, imports, opened scopes, and prepared modules preserve that
same evidence because they preserve the declaration; they do not manufacture
new evidence from the alias spelling.

Two different proved `val` declarations may provide different canonical
presentations of semantically equal values. Neither spelling becomes a global
property of the underlying value. The declaration selected by ordinary lookup
determines the available capability. Derived operations retain a canonical
presentation only when their insertion evidence composes structurally; ordinary
function application or evaluation never concatenates presentation trees.

`def` remains orthogonal. Shadowing consistency compares semantic results only,
including for `val` declarations; presentation equality or inequality is not a
shadowing condition. `CanonicalResult` likewise remains normalized semantic
structure for equality and fallback rendering, not a `val` proof.

## Future representation

DatraTypes needs one general evaluated insertion representation shared by all
target types. It must retain:

- the source federation;
- the target federation;
- an executable forward map;
- an executable preimage operation; and
- a decision result distinguishing proved, refuted, and undecidable cases.

The constructor must be restricted to structural proof rules, typed
insertions, or exhaustive finite decisions. A forward function without a
preimage is an ordinary callable function, not an insertion.

The image of an insertion must retain its source witness. Selection of an
image member must select the target member, recover its unique source, and
verify that source belongs to the source federation.

The canonical-presentation capability is a view derived from two such retained
insertions. It should not be encoded as another `ValueSemantics` constructor or
as source provenance on every value.

## Decision rules

The future decision procedure should be structural:

- identity is injective;
- a singleton source is injective after its one result evaluates;
- proved insertions compose;
- products and records retain every varying source discriminator;
- `Either` requires injective branches with disjoint target images;
- map, expansion, coalization, concatenation, and ordinal families preserve
  their federation structure;
- a finite source may be checked exhaustively and must retain either an exact
  inverse table or a collision witness;
- an infinite primitive is accepted only with a structural insertion supplied
  by that primitive; and
- unsupported cases are undecidable.

String alphabets, delimiters, prefixes, and rendered round trips may describe
a target string language. They are not evidence that the source-to-value map
is injective and must not return to evaluation as a proof mechanism.

## Preparing a dependent `val`

The future implementation should:

1. construct the capture federation without erasing witnesses;
2. evaluate and decide `name : C -> Str`;
3. evaluate the implementation while retaining the same witnesses;
4. decide `value : C -> V`;
5. retain both insertions on the prepared declaration and image; and
6. derive the canonical-presentation capability from their composition.

The retained evidence must travel with scoped declarations, declaration
layers, prepared modules, imports, aliases, and projections. Non-`val`
declarations use ordinary lookup without requiring implementation injectivity.

Future standalone tests must verify that proved evidence presents and recovers
every selected member, refuted evidence exposes an actual collision, aliases
preserve but do not rename a capability, semantic shadowing ignores
presentation differences, and an ordinary non-`val` value cannot acquire a
canonical presentation through rendering.

The final decision has exactly three outcomes:

- proved: retain the insertion and admit the `val`;
- refuted: report a collision with two distinct captures and one semantic
  result; and
- undecidable: report the unsupported structural operation.

Until that complete path exists, `InjectiveValueConstructionNotImplemented`
remains the only `val` outcome.
