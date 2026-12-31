# DaTra: A Base Change Semantics for Structured Data and Dependent Arguments

*Companion draft to [DaTra: Data Transformation Semantics as a Symmetric Monoidal Category on Atlas Presheaves](../preprint.pdf)*

**When do several partial views of a call determine exactly one complete call?**

The [dependent assignment theorem](#6-dependent-assignment-descent) answers this for arguments whose types depend on earlier values. [Folio sums](#7-folio-sums-and-finite-observations) apply it to different ways of reading a countable grid. The [comparison with April](#8-which-parts-of-the-april-construction-survive) records which constructions survive and under what hypotheses.

Take the [primer’s](primer.tex) three regions $A=\{1,4,7\}$, $B=\{2,3,5\}$ and $C=\{6,8,9\}$. Require $A$ and $B$. Give $C$ the default $6$. Two callers supply the following views of the same assignment.

| View | $A$ | $B$ | $C$ |
|---|---|---|---|
| Left | 7 | hidden | 8 |
| Right | hidden | 2 | 8 |
| Glued | 7 | 2 | 8 |

Each required position has a witness. Both views agree on the override of $C$. The assignment is forced. Change the right view’s $8$ to $6$ and the views disagree. Hide $B$ in both and there are three possible completions. Replace $B$ by the singleton $\{2\}$ and uniqueness returns.

These are views of a matched call. A hidden position lies outside a view’s context. An omitted argument inside a context can still receive a default. A raw positional call still has to be matched to the signature.

## Abstract

We characterize the finest Grothendieck topology for assignments over a well-founded order of prerequisites. A sieve covers precisely when each hidden position has exactly one accepted value for every legal assignment of its prerequisites. On a countable grid, every prime folio layout generates the same sieve of finite views as diagonal traversal, provided the cumulative views include prerequisites and each position has finitely many predecessors. This connects descent to the executable singleton certificates used by Datra. We compare two ways to generate covers from permission to omit arguments. Allowing every omission forces all required positions to be uniquely inferable. Allowing families of views that jointly retain the required positions supports arbitrary argument types and explicit overrides. Applied to the final regions of an Atlas Map with no distinguished defaults, unrestricted omission descent is equivalent to the preprint’s totality predicate.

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

## 6. Dependent assignment descent

Suppose a call supplies a number $n$ and an identifier $k$. If the signature requires $k=2n$, a view of $n$ determines the identifier. If it accepts $0\leq k\leq n$, the same is true at $n=0$ and false at $n=1$. A cover of the signature must work over **every valid earlier assignment**. A test at one input cannot establish that.

Let $I$ be a well-founded partially ordered set of positions. Write $j<i$ when $i$ may depend on $j$. Contexts are lower sets. In particular, retaining a payload also retains every prerequisite needed to type it. Write

$$
B_i=\{j\mid j<i\},\qquad P_i=B_i\cup\{i\}.
$$

At $i$ fix an ambient type $V_i$ and a rule $R_i(b,v)$ that can inspect all earlier values $b$ on $B_i$. A call on $X$ is a family of values $a_i$ with $R_i(a|_{B_i},a_i)$ at each position. Restricting a call preserves these proofs because the entire prerequisite context stays available. Denote the resulting presheaf by $F$.

**Dependent assignment theorem.** The finest Grothendieck topology for which $F$ is a sheaf has the following covers.

$$
S\in J_R(X)
\quad\Longleftrightarrow\quad
\forall i\in X,\quad P_i\notin S\ \Longrightarrow\
\forall b\in F(B_i),\quad \exists!\,v\in V_i,\ R_i(b,v).
$$

The singleton certificate has moved inside the quantifier over earlier calls. The unique value can vary with $b$. If $B_i$ has no legal assignment, the condition there is vacuous. If a legal $b$ admits no extension, the condition fails. With discrete dependencies the prerequisite context is empty, and the criterion reduces to §1.

**Proof.** Look at one restriction $F(P_i)\to F(B_i)$. Its fiber over $b$ consists of precisely the accepted values at $i$. We can extend $b$ by any such value, then read it back at $i$. Thus the restriction is bijective exactly when each of those fibers has a singleton certificate.

Suppose a cover misses $P_i$. Pull it back to $P_i$. Every view left in it misses $i$, since any lower set containing $i$ contains all of $P_i$. Every such view factors through $B_i$. Hence $B_i\hookrightarrow P_i$ generates a cover. Its sheaf condition is the bijection just described. This proves necessity and supplies the test objects for the topology.

Conversely, reconstruct the call by well-founded induction. If $P_i$ is visible, read its local call. Otherwise first reconstruct all predecessor views. Their restrictions agree by uniqueness on smaller views, so they assemble to a legal $b$ on $B_i$. Extend $b$ uniquely to $P_i$. The same overlap argument assembles all principal views into the unique global call. $\square$

The proof allows branching and infinitely many prerequisites. Well-foundedness supplies the induction. Finiteness enters separately when asking for finite observations.

[Lean proof](../datra-lean/DatraTopology/Dependent.lean) · `Call`, `Fiber`, `inferable_iff_bijective`, `assemble`, `assignments_descent`, `assignments_isSheaf_iff_le`. The [checked examples](../datra-lean/DatraTopology/Examples.lean) include `doubled_forced`, `bounded_at_zero` and `bounded_not_forced`.

## 7. Folio sums and finite observations

How much does the order in which we read a countable family matter? Two layouts can give different groups at every step and still tell us exactly the same things about a complete call.

### 7.1. From occurrences to a consolidation

A **folio sum** in this companion consists of an injective rank $r:I\hookrightarrow\mathbb N$ and strictly increasing cuts $0=c_0<c_1<\cdots$. On an occupied set $X\subseteq I$, its $d$th block is

$$
L_d(X)=\{i\in X\mid c_d\leq r(i)<c_{d+1}\}.
$$

Read each block in rank order. An unoccupied rank contributes nothing. Empty blocks keep their numerical index until we pass to the chain of occupied blocks. The rank identifies an occurrence, so equal payloads at different positions remain distinct.

**Regrouping lemma.** Every occurrence belongs to exactly one finite block. Consequently $\sum_d L_d(X)\cong X$. To find its block, take the first cut strictly above its rank. Strict growth gives uniqueness and injectivity bounds the block size by its width.

The map from occupied ranks to occupied block indices is monotone and surjective. It therefore gives an actual [consolidation](../datra-lean/Semantics.lean) in the preprint’s sense. Any choice of one representative per nonempty block is strictly increasing. This ties the grouping operation to the elementary section criterion in [`Basic`](../datra-lean/DatraTopology/Basic.lean).

The construction separates three choices. The rank orders occurrences. The cuts group them. The prerequisite order determines which reads are well typed. A folio sum alone specifies no data insertions, pagewise disjointness proofs or atlas merge presentation.

### 7.2. Prime and diagonal sums

A **prime folio sum** uses the grid $I=\mathbb N\times\mathbb N$, allowing countably many rows with countably many positions per row. The [April manuscript, §§II.5.5–9](../old/datra_maps.md?plain=1#L410-L451) requires an injective indexing strategy. The definition works with any such injection. The suggested prime-factor encoding needs an extra convention for the empty prime support, since only $1$ has that support.

For the **diagonal sum**, take

$$
T_d=\frac{d(d+1)}2,\qquad c_d=T_d,\qquad r(n,k)=T_{n+k}+n.
$$

The two inequalities $T_{n+k}\leq r(n,k)<T_{n+k+1}$ put each cell in block $n+k$. Within that block the row index increases. This resolves a discrepancy in §II.5.9. Its displayed example uses $n+k$, while the prose gives $n-k$. The example agrees with the existing [executable pairing](../datra-lean/Executable/Ordinal.lean).

| Input row | Column 0 | Column 1 | Column 2 |
|---|---|---|---|
| 0 | A | B | C |
| 1 | D | E | |
| 2 | F | G | |

The first four blocks are $[A]$, $[B,D]$, $[C,E,F]$, $[G]$. The fifth is empty. The [Lean example](../datra-lean/DatraTopology/Examples.lean) computes the first four with the executable decoder and filters missing cells.

### 7.3. Why different layouts give the same descent data

A single diagonal generally omits prerequisites. Take the **cumulative** view after $d$ blocks and close it under prerequisites.

$$
X_d=\mathord{\downarrow}\{i\in X\mid r(i)<c_d\}.
$$

Here $X$ is a lower set. If the raw rows have arbitrary holes, the block construction still applies. Using them as a context additionally requires a dependency order for which the occupied positions are closed.

**Finite-view theorem.** If every principal lower set is finite, the sieve generated by $X_d\hookrightarrow X$ consists exactly of the finite lower subsets of $X$. Every folio layout therefore generates the same sieve.

**Proof.** A finite rank interval sees finitely many occurrences. Adding finitely many finite prerequisite sets keeps the stage finite. Conversely, the ranks in any finite view have a common bound. Take the first cut above that bound. The whole view is present by then. $\square$

**Gluing theorem.** For a well-founded dependency order, a compatible sequence of stage calls $a_d\in F(X_d)$ extends to exactly one call on $X$. Indeed $P_i$ is present as soon as $i$ is read, so the stages cover by §6. This argument even works for infinite principal lower sets, though a stage can then be infinite.

On the product-ordered grid, the diagonal stages are exactly $n+k<d$ inside $X$. Every prime layout generates the same finite-view sieve as the diagonal layout. Their finite prefixes, within-block orders and evaluation costs may differ.

**Example.** Allow arbitrary naturals on the two axes. At each interior position require

$$
a_{m+1,n+1}=a_{m,n+1}+a_{m+1,n}.
$$

Both parents occur on the preceding diagonal. Every interior fiber is a singleton, so the axes alone cover the grid. The diagonal order tells us how to compute each new layer. The topology tells us which data suffice to determine it. See [`interior_forced` and `axes_cover`](../datra-lean/DatraTopology/Examples.lean).

[Lean proofs](../datra-lean/DatraTopology/FolioSum.lean) · `occurrences`, `consolidation`, `stageSieve_iff`, `glue`, `diagonal_block`, `diagonal_stage`, `prime_same_sieve`, `mem_readDiagonal`.

## 8. Which parts of the April construction survive?

The [archived manuscript](../old/datra_maps.md) starts with ordered representatives and ends with ways of laying out infinitely many arguments. The strongest continuity is the passage from a tagged occurrence to its group. The new results separate three questions that need different hypotheses. Can we group the occurrences in order? Can we reconstruct a call from the groups? Can we represent the resulting object by a single atlas?

| April claim or construction | What the current mathematics supports |
|---|---|
| [I.1.5, Ordering Lemma](../old/datra_maps.md?plain=1#L33-L45) | **Uniqueness survives.** Two increasing enumerations from the same well-order with equal image agree by `orderedEnumeration_unique`. At the first disagreement, the smaller value must already occur earlier in the other enumeration. Existence requires the prescribed image to have the source order type. |
| [I.2–3, Serenity and atomicity](../old/datra_maps.md?plain=1#L49-L110) | **A concrete decomposition survives.** §3 decomposes the covered extent into tagged final-region data. This uses disjointness and injectivity. It establishes no atomicity theorem for arbitrary sheaves on the proposed dominion site. |
| [I.4.1–3, Folio](../old/datra_maps.md?plain=1#L111-L119) | **An exact equivalence survives.** For a surjection of linear orders, every section is increasing exactly when the projection is monotone. This is one consolidation in a modern folio. §7 constructs one directly from the cuts. |
| [I.4.4–I.5.3, Charts and cartography](../old/datra_maps.md?plain=1#L120-L158) | **The test for coverage changes.** April’s chart is a family of orders. Today’s Charter retains covered data. The Charter counit tests coverage on atlas transversals. No equivalence of these sites has been established. |
| [I.6.1–3, Repagination](../old/datra_maps.md?plain=1#L159-L176) | **Universal representability fails for the current presheaf category.** The initial presheaf is empty everywhere. Every representable has an identity at its representing object. The preprint treats representable navigations separately. |
| [I.6.4–6, Coalization](../old/datra_maps.md?plain=1#L177-L191) | **The adjunction has a precise successor.** §5 gives a geometric inclusion on stable data transversals. Full faithfulness of the inclusion explains the idempotence. A geometric morphism alone does not imply it. |
| [I.7–8, Totality and restructuring](../old/datra_maps.md?plain=1#L192-L239) | **Totality acquires a descent criterion.** §§3 and 6 isolate the singleton condition and its dependent version. Equality of coalitions alone cannot reconstruct the grouping or prove existence of a common maximal confederation. |
| [II.1–4, Values, override and filling](../old/datra_maps.md?plain=1#L245-L393) | **Pointwise override survives after matching.** §4 proves its restriction law. Neither unique restructuring, the proposed operator calculus, nor the interpretation of every literal follows from it. |
| [II.5, Folio sums](../old/datra_maps.md?plain=1#L394-L451) | **The indexing and grouping construction returns in §7.** The diagonal traversal is executable in Lean. For $C>0$ rows, rank $kC+n$ with $0\leq n<C$ and cuts $dC$ gives the vertical grouping by column. This last specialization is a calculation here. The companion does not identify arbitrary layouts with the preprint’s monoidal horizontal sum. |
| [Future work, dependent identifiers](../old/datra_maps.md?plain=1#L452-L469) | **A value-dependent identifier can be forced by its prerequisites.** §6 proves exactly when it may be hidden. Deciding which supplied argument has that identifier and bounding the cost of matching remain open. |

## 9. From a folio sum to an atlas

The preprint’s [`AtlasMergePresentation`](../datra-lean/Semantics.lean) records a finite tree of tagged inputs. Its horizontal sum carries that presentation through the confederation construction. A prime folio sum can enumerate infinitely many occurrences without ever supplying such a tree. Equality of finite-view sieves compares what can be recovered by restriction. It gives no equality between merge presentations.

**Next target — realizing a layout.** Start with a finite occupied set. Equip its ranks and blocks with cell data and prove that the induced consolidation extends to a pagination with disjoint insertions. Compare the resulting atlas to a specified merge presentation, keeping the source tags visible. For an infinite layout, identify exactly which finite-stage maps are compatible before asking whether a single atlas realizes the family.

**Second target — matching under restriction.** Separate the order of positions from the assignment of supplied inputs. A monotone surjection between chains is characterized by every section being strictly increasing. Indeed an inversion supplies two representatives in the wrong order. This gives a test for one consolidation. It leaves open whether a matching algorithm can choose the same consolidation after restriction. For example, the orders $ABC$ and $BCA$ have no common interior cut. Delete $A$ and both give $BC$. The finest common grouping now has a cut. This example concerns grouping alone.

**Third target — transport along atlas arrows.** Construct an explicit map of positions and compatible maps on their accepted fibers before transporting the signature theorem. A stable transversal can send data from one source region into several target regions. Coverage preservation alone supplies no single target position for that region. For a genuinely dependent family $p:E\to K$ in the atlas presheaf category, compare substitution with the slice adjunction $\Sigma_p\dashv p^*\dashv\Pi_p$. An internal override operation also needs a substitution-stable way to decide whether a supplied value is present.

### Lean integration and verification

The public import [`DatraTopology`](../datra-lean/DatraTopology.lean) is part of the aggregate [`datra`](../datra.lean) target. All new declarations live under `Datra.Topology`.

| Current Lean source | Companion result | Remaining comparison |
|---|---|---|
| [`Semantics`](../datra-lean/Semantics.lean) | [`Basic`](../datra-lean/DatraTopology/Basic.lean) proves the order, coverage, coalition and observation results | Extend the regional equivalence from the root to every cell, naturally in page arrows. |
| [`Executable.DataTransformation`](../datra-lean/Executable/DataTransformation.lean) checks identity, composition and naturality | [`Omission`](../datra-lean/DatraTopology/Omission.lean) identifies covers and the matching families that need unique gluing | Construct the relevant context functor for an executable action and prove descent for it. |
| [`Executable.Atlas.TotalMap`](../datra-lean/Executable/Atlas/TotalMap.lean) interprets executable singleton evidence | [`Arguments`](../datra-lean/DatraTopology/Arguments.lean) derives descent directly from that interpretation | Connect production completion to certificates for the accepted fibers of [dependent calls](../datra-lean/DatraTopology/Dependent.lean). |
| [`Executable.Atlas.CharterAdjunction`](../datra-lean/Executable/Atlas/CharterAdjunction.lean) and [`Executable.Atlas.Coalition`](../datra-lean/Executable/Atlas/Coalition.lean) implement atlas operations | [`Basic`](../datra-lean/DatraTopology/Basic.lean) proves the semantic Charter cover criterion and coalition observation theorem | Relate cached witnesses and executable equality to the resulting observations. |

The [alignment plan](../datra-haskell/temp-docs/LEAN_LIQUIDHASKELL_ALIGNMENT_PLAN.md#follow-up-after-core-alignment--datratopology) schedules runtime correspondence after the core audit. The [folio module](../datra-lean/DatraTopology/FolioSum.lean) already uses the decoder from [`Executable.Ordinal`](../datra-lean/Executable/Ordinal.lean). A proof of the Haskell traversal still needs the ordered, filtered output and its occurrence tags.

Run `lake build DatraTopology` for this companion and `lake build` for the aggregate import.
