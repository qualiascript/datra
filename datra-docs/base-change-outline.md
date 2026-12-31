# DaTra: A Base Change Semantics for Structured Data and Dependent Arguments

*Companion draft to [DaTra: Data Transformation Semantics as a Symmetric Monoidal Category on Atlas Presheaves](../preprint.pdf)*

**When do several partial views of a call determine exactly one complete call?**

Take the [primer’s](primer.tex) three regions $A=\{1,4,7\}$, $B=\{2,3,5\}$ and $C=\{6,8,9\}$. Require $A$ and $B$. Give $C$ the default $6$. Two callers supply the following views of the same assignment.

| View | $A$ | $B$ | $C$ |
|---|---|---|---|
| Left | 7 | hidden | 8 |
| Right | hidden | 2 | 8 |
| Glued | 7 | 2 | 8 |

Each required position has a witness. Both views agree on the override of $C$. The assignment is forced. Change the right view’s $8$ to $6$ and the views disagree. Hide $B$ in both and there are three possible completions. Replace $B$ by the singleton $\{2\}$ and uniqueness returns.

These are views of a matched call. A hidden position lies outside a view’s context. An omitted argument inside a context can still receive a default. A raw positional call still has to be matched to the signature.

## Abstract

We characterize the finest Grothendieck topology for which assignments to a fixed signature form a sheaf. A sieve covers precisely when each position it fails to observe has exactly one accepted value. This connects descent to the executable singleton certificates used by Datra. We compare two ways to generate covers from permission to omit arguments. Allowing every omission forces all required positions to be uniquely inferable. Allowing families of views that jointly retain the required positions supports arbitrary argument types and explicit overrides. Applied to the final regions of an Atlas Map with no distinguished defaults, unrestricted omission descent is equivalent to the preprint’s totality predicate.

## 1. The finest topology for matched calls

Fix a set $I$ of positions and an accepted type $R_i$ for each position. Work on the inclusion poset of subsets of $I$. A context $X$ retains the positions in $X$. Its assignments form the presheaf

$$
F_R(X)=\prod_{i\in X}R_i.
$$

Restriction forgets coordinates. A sieve $S$ on $X$ is a downward-closed collection of views $Y\subseteq X$. A matching family assigns a local call to each view, compatibly with further restriction. Equivalently, any two local calls agree on their intersection. Descent asks for exactly one call on $X$ inducing them all.

**Assignment theorem.** Define $J_R$ by

$$
S\in J_R(X)\quad\Longleftrightarrow\quad
\forall i\in X,\quad \{i\}\notin S\ \Longrightarrow\ \exists!\,v:R_i,\ \mathrm{True}.
$$

Then $J_R$ is a Grothendieck topology. For every Grothendieck topology $J$ on these contexts,

$$
F_R\text{ is a sheaf for }J\quad\Longleftrightarrow\quad J\subseteq J_R.
$$

**Proof.** Watch the singleton views whose types lack a unique inhabitant. A sieve covers when it contains every such view of its target. The maximal sieve does. Restrict a cover and each watched singleton in the smaller context was already visible in the larger one. For transitivity, pull the proposed cover back to a watched singleton and test its identity.

To glue, pick a position. If its singleton is visible, read its value there. Every larger view containing the position must agree. Otherwise use its unique accepted value. These choices give an assignment and force every coordinate of any other amalgamation.

Conversely, suppose a covering sieve misses $\{i\}$. Pull the cover back to $\{i\}$. Only the empty view can remain. By upward closure, the inclusion $\varnothing\hookrightarrow\{i\}$ generates a cover. Its one empty assignment must extend uniquely. Thus $R_i$ has exactly one inhabitant. $\square$

This last step is why **base change** matters. A single global comparison can conceal an empty type elsewhere in the signature. Restricting the proposed cover to one slot isolates the obstruction. An empty carrier prevents existence, while two different inhabitants prevent uniqueness.

[Lean proof](../datra-lean/DatraTopology/Arguments.lean) · `assignment_cover_iff`, `assignments_descent`, `singleton_of_empty_cover`, `assignments_isSheaf_iff_le`.

## 2. From permission to omit to a covering family

Allow a general category of contexts. Let $K$ send each context to its positions and each change $f:X\to Y$ to a map $K_X\to K_Y$. Let $D_X$ be its optional positions. Assume retained optional arguments remain optional, so $K(f)^{-1}D_Y\subseteq D_X$. A specialization may introduce more defaults.

For a proposed omission $U\subseteq K_Y$, ask in which contexts all surviving positions of $U$ are optional. The answer is

$$
S_Y(U)=\{f:X\to Y\mid K(f)^{-1}U\subseteq D_X\}.
$$

**Omission lemma.** Optionality persists exactly when every $S_Y(U)$ is a sieve. The forward direction follows by restricting twice. For the converse, the identity of $Y$ permits omission of $D_Y$. Precompose that one arrow with any $f$.

The same membership test on a composite gives

$$
f^*S_Y(U)=S_X(K(f)^{-1}U).
$$

For small contexts, these sieves classify the subpresheaf of permissible omissions inside the presheaf of sets of positions. The truth value is maximal exactly when $U\subseteq D_Y$. A topology adds a separate judgement about which local answers suffice to reconstruct a global one.

[Lean proof](../datra-lean/DatraTopology/Basic.lean) · `persistentDefaults_iff`, `omissionSieve_pullback`, `omissionSieve_top_iff`. The classifier interpretation here is mathematical. Packaging it as a natural transformation remains open.

### 2.1. Make every omission cover

Asking to omit all positions gives the smallest omission sieve. It consists precisely of the arrows from fully optional contexts. A sieve covers in the least topology containing every omission sieve exactly when it contains this one. The singleton-test argument of §1 works with fully optional contexts as the test objects. Pullback takes the smallest sieve to the corresponding smallest sieve, so checking descent on those sieves suffices.

Return to a fixed signature and pure restrictions, with $D_X=X\cap D$. The smallest cover is now generated by $X\cap D\hookrightarrow X$. For any presheaf $F$, the sheaf condition becomes

$$
F(X)\longrightarrow F(X\cap D)\quad\text{is bijective for every }X.
$$

For $F_R$, this holds exactly when **every required position has a unique accepted value**. A required Boolean already fails. Both choices restrict to the same empty assignment. Optional positions remain visible, including their overrides.

[Lean proofs](../datra-lean/DatraTopology/Omission.lean) · `omissionTopology_le_iff`, `omission_isSheaf_iff`, `Signature.isSheaf_iff`, `requiredBool_not_sheaf`. The [assignment specialization](../datra-lean/DatraTopology/Arguments.lean) is `allOmissions_iff`.

### 2.2. Let views cover together

For pure restrictions, the largest view in $S_X(U)$ is $X\setminus(U\setminus D)$. It retains the optional block. Take the union of the sieves for a family of requests $U_a$. There are two useful criteria.

| Topology | When a nonempty family covers |
|---|---|
| Split topology, independent of $R$ | Each required position survives in at least one view. |
| Assignment topology $J_R$ | Each required position hidden in every view has exactly one accepted value. |

The split topology tests on contexts with at most one required position and any number of optional ones. Its smallest cover consists of the optional block together with each possible single required position, closed under restriction. Include the optional block itself, even when there are no required positions. This explains why the empty family fails the split test.

For the running example the two largest views are $AC$ and $BC$. Any presheaf satisfying split descent must give a bijection

$$
F(ABC)\longrightarrow F(AC)\times_{F(C)} F(BC).
$$

The fiber product enforces agreement on the shared override. The assignment theorem proves split descent for every family $R$. It also explains exactly when one of these views can be discarded.

[Lean proofs](../datra-lean/DatraTopology/Omission.lean) · `family_covers_iff`, `split_cover_iff`, `split_isSheaf_iff`. [Assignment proofs](../datra-lean/DatraTopology/Arguments.lean) · `assignments_isSheaf`, `family_assignment_cover_iff`.

## 3. What totality already means in Datra

Fix an Atlas Map $A$. Use its territory as the signature and its final regions as the accepted types. The hypothesis that $A$ is an Atlas Map supplies coverage of the extent. There are two useful constructions on this same family.

- A tagged entry in $\sum_k R_k$ names one datum and its region. Its origin identifies it with an element of the coalition. Coverage gives existence, pagewise disjointness fixes the tag, and injectivity fixes the datum.
- An assignment in $\prod_k R_k$ selects one entry per region. In the intact three-region example there are nine tagged entries and twenty-seven assignments.

**Totality theorem.** With no distinguished defaults, $A$ satisfies `IsTotalAtlasMap` if and only if its presheaf of regional assignments is a sheaf for unrestricted omissions.

**Proof.** Every region is required. Apply §2.1. The resulting condition on each region is exactly inhabitedness and subsingletonhood, the two conjuncts of the existing predicate. $\square$

This theorem starts with an Atlas Map. Descent for regional choices alone cannot detect an uncovered datum at the root of an arbitrary atlas. The proof also identifies where executable evidence enters. A `SingletonDominion` provides a value and a proof that every accepted candidate equals it. The carrier must include the region’s acceptance constraint. A chosen default by itself supplies no such proof.

[Semantic definitions](../datra-lean/Semantics.lean) · `territory`, `IsAtlasMap`, `IsTotalAtlasMap`. [Executable certificates](../datra-lean/Executable/Atlas/TotalMap.lean) · `SingletonDominion`, `TotalAtlasMap.isTotalAtlasMap`. Companion results · [`regionalDecomposition`](../datra-lean/DatraTopology/Basic.lean), [`total_iff_omission_descent` and `executableTotal_descent`](../datra-lean/DatraTopology/Arguments.lean).

## 4. What happens during a call?

A matched call and its defaults are partial sections, represented pointwise by optional values. Write $d\triangleleft a$ for the result of preferring a supplied value to the default. For any reindexing $f$,

$$
f^*(d\triangleleft a)=f^*d\triangleleft f^*a.
$$

At position $j$ both sides inspect the same supplied entry at $f(j)$. When it is absent they consult the same default. A complete call remains complete after restriction. A restricted call can become complete just by hiding a missing position.

Return to $AC$ and $BC$. Suppose the left view explicitly supplies $C=8$ and the right leaves $C$ unspecified. Filling each side independently yields $8$ and $6$, which fail the overlap test. Merging compatible *supplied fragments* before filling could keep $8$. That operation needs a definition of compatibility for missing entries. Treating absence as a literal value in a sheaf of partial sections would instead require the two sides to agree on absence as well.

The current [overload implementation](../datra-haskell/src/DatraTypes/Evaluation/Overload.hs) separates several operations.

| Operation | Current implementation | Scope of the Lean result |
|---|---|---|
| Assign values to slots | `resolveReplacements` and `matchInputs` handle names, skips and positional grouping | The signature theorem assumes a supplied slot index is known. |
| Override | `overloadValues` builds a template from matched replacements | [`PartialSection.reindex_fill`](../datra-lean/DatraTopology/Basic.lean) treats pointwise override after matching. |
| Preserve an existing default | `safeOverloadValues` checks replacements with `preserveDefault` | A proof about admissible replacements would have to include the equality check. |
| Complete a call | `overloadValuesComplete` also admits completion from a total type annotation | The singleton theorem isolates the unique-value case. It gives no algorithm for discovering the certificate. |

These comparisons specify proof obligations for the interpreter. The current proofs establish no end-to-end equivalence with the Haskell evaluator.

## 5. Which structure can an observation forget?

There are three distinct changes of context in play.

**Within a single atlas.** A page arrow preserves the origin of a datum. Coverage is therefore preserved and reflected along it. The charted data at a cell are the inverse image of the covered extent. A transversal between different atlases only promises preservation of coverage.

**Between atlas presentations.** On atlas transversals, a sieve containing every arrow from an Atlas Map covers for the Charter topology. By the Cartography Lemma, it suffices to contain the chart counit. This uses the same construction by test objects as the assignment topology, on a different category.

**Passing to the coalition.** On stable atlas transversals, put $i=\mathrm{DomInc}$ and $r=\mathrm{Coa}$. The preprint proves $i\dashv r$. On presheaves, restriction to one-page inputs $i^*$ is left exact and left adjoint to the fully faithful $r^*$. This gives a geometric inclusion. For $x,y\in F(X)$ and the counit $\varepsilon_X:irX\to X$,

$$
F(\varepsilon_X)(x)=F(\varepsilon_X)(y)
\quad\Longleftrightarrow\quad
a_X(x)=a_X(y)\ \text{for every natural }a:F\to r^*Q.
$$

Every such observation factors through restriction. For the reverse implication, use restriction itself as the observation. An explicitly stored label may survive this operation. The theorem concerns natural observations on stable data transversals. Interpreting program contexts as such observations remains a separate question.

[Companion proofs](../datra-lean/DatraTopology/Basic.lean) · `covered_map_iff`, `charter_cover_iff`, `observationAdjunction`, `onDominions_leftExact`, `viaCoalition_fullyFaithful`, `observation_iff`.

## 6. Next results for dependent arguments

**First target — gluing with prerequisites.** Suppose the accepted payload type is $R(n)$ for an earlier choice $n$. A view containing the payload alone may not even have a well-defined type. Use contexts closed under prerequisites. The smallest view of the payload now includes $n$. Formulate descent relative to a fixed assignment of the prerequisites, and ask when every hidden fiber has a unique inhabitant. This recovers §1 when the prerequisite relation is empty. A proof must also handle the order in which hidden prerequisites are recovered.

**Second target — matching under restriction.** Separate the order of positions from the assignment of supplied inputs. A monotone surjection between chains is characterized by every section being strictly increasing. Indeed an inversion supplies two representatives in the wrong order. This gives a test for one consolidation. It leaves open whether a matching algorithm can choose the same consolidation after restriction. For example, the orders $ABC$ and $BCA$ have no common interior cut. Delete $A$ and both give $BC$. The finest common grouping now has a cut. This example concerns grouping alone.

**Third target — transport along atlas arrows.** Construct an explicit map of positions and compatible maps on their accepted fibers before transporting the signature theorem. A stable transversal can send data from one source region into several target regions. Coverage preservation alone supplies no single target position for that region. For a genuinely dependent family $p:E\to K$ in the atlas presheaf category, compare substitution with the slice adjunction $\Sigma_p\dashv p^*\dashv\Pi_p$. An internal override operation also needs a substitution-stable way to decide whether a supplied value is present.

### Lean integration and verification

The public import [`DatraTopology`](../datra-lean/DatraTopology.lean) is part of the aggregate [`datra`](../datra.lean) target. All new declarations live under `Datra.Topology`.

| Current Lean source | Companion result | Remaining comparison |
|---|---|---|
| [`Semantics`](../datra-lean/Semantics.lean) | [`Basic`](../datra-lean/DatraTopology/Basic.lean) proves the order, coverage, coalition and observation results | Extend the regional equivalence from the root to every cell, naturally in page arrows. |
| [`Executable.DataTransformation`](../datra-lean/Executable/DataTransformation.lean) checks identity, composition and naturality | [`Omission`](../datra-lean/DatraTopology/Omission.lean) identifies covers and the matching families that need unique gluing | Construct the relevant context functor for an executable action and prove descent for it. |
| [`Executable.Atlas.TotalMap`](../datra-lean/Executable/Atlas/TotalMap.lean) interprets executable singleton evidence | [`Arguments`](../datra-lean/DatraTopology/Arguments.lean) derives descent directly from that interpretation | Extend the certificate criterion to prerequisite-dependent carriers. |
| [`Executable.Atlas.CharterAdjunction`](../datra-lean/Executable/Atlas/CharterAdjunction.lean) and [`Executable.Atlas.Coalition`](../datra-lean/Executable/Atlas/Coalition.lean) implement atlas operations | [`Basic`](../datra-lean/DatraTopology/Basic.lean) proves the semantic Charter cover criterion and coalition observation theorem | Relate cached witnesses and executable equality to the resulting observations. |

Run `lake build DatraTopology` for this companion and `lake build` for the aggregate import.
