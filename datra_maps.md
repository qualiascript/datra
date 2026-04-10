# DaTra Maps : A Representable Topos Type Theory for Partial Maps With Partially Variable Argument Order Repagination.

## Section I: Foundations

I.1.1. An **Order** is an isomorphism `F : X -> X` where `X` is a conatural number, `X : N+`.

I.1.2. An **Order's Cardinality** given `F : X -> X` is `X`. It is the conatural number that acts as both its domain
and codomain. Given `A : Ord`, we denote its cardinality as `|A|`.

I.1.3. The **Category of Orders** is denoted `Ord` and has orders as its objects. An **Order Embedding** is a morphism
in `Ord`, `Emb : A -> B`. It is a monomorphism `F : |A| -> |B|` with the property that for any `x , y : |A|`,
`A x < A y` iff `F A x < F A y`.

I.1.4. An **Order Embedding's Image** given `Emb : A -> B` is the domain of the monomorphism `M : B' -> B` so that for
each `b : B` there exists a `m : B'` so that `M m = b` iff there exists a `a : A` so that `Emb a = b`. It is denoted
`Img Emb`.

I.1.5. A **Trivial Order** of cardinality `X : N+` is the order `id X`.

I.1.6. A **Trivial Order Embedding**, given `X, Y : N+`, is an order embedding on trivial orders `Emb : id X -> id Y`.

I.1.7. **Ordering Lemma**: given two orders `A, B : Ord` and a subset of `B` denoted `B'`, there exists a unique order
embedding with image `B'`. Proof: let `X, Y : A -> B` be order embeddings with image `B'`. Let `X', Y' : A -> B'` be
isomorphisms so that `X' a = X a` and `Y' a = Y a` for all `a : A`. Then, for the monic `M : B' -> B`, we have that
`X = M . X'` and `Y = M . Y'`. Let `Z : B' -> |B'|` be an isomorphism so that for all `x, y : B'` so that `x < y`,
`Z x < Z y`. We seek to show `Z` is unique by the following argument: assume `Z' : B' -> |B'|` is another isomorphism
sharing the same property. If they are distinct, there is `z : B'` so that `Z z =/= Z' z`. Let `z' : B'` be the value
so that `Z' z' = Z z`. Naturally, `z =/= z'`, so that either `z < z'` or `z' < z`. In the former case, `Z z < Z z'` but
`Z' z < Z' z' = Z z`, thus `z` does not exist. Analogous for the other case. As such, `Z` is unique, so that for
`X', Y' : A -> B'`, there are unique isomorphisms `X'', Y'' : A -> |B'|`, that is, `X'', Y'' : A -> A` so that
`X'' = Z . X'` and `Y'' = Z . Y'`. As such, `X''` and `Y''` have the property that for all `a, b : A`, if `X a < X b`,
`X'' a < X'' b`, and analogous for `Y` and `Y''`.  We may then consider `X'', Y'' : |B'| -> |id |B'||` by isomorphism,
and by analogy to `Z`, `X'' = Y''`, so that `X = Y`.

I.1.8. An **Order Embedding's Complement**, given an order embedding `Emb : A -> B` with image `B'`, is the order
embedding on image `X`, where `x : X` iff it is not the case that `x : B'`. It is denoted `Comp Emb`.

I.2.1. A **Regime** is a morphism `R : X -> A` where `X : N+`, denoted its **Cardinality** as `X = |R|`.

I.2.2. A **Regime's Region Set**, given a regime `R : X -> A`, is denoted `Rgo R`, and it is defined as the subobject
of `X * A`, which we denote as `Rgo R <: X * A`, with the property that `(x, a) : Rgo R` iff `R x = a`

I.2.3. A **Regime Inclusion** of two regimes `R1 : X -> A`, `R2 : Y -> A` is a monomorphism `RegInc : Rgo R1 -> Rgo R2`
whose projection `F : X -> Y` is a trivial order embedding on `X` and `Y`. The order embedding of a regime inclusion is
denoted `OrdEmb RegInc`.

I.2.4. A **Regime Reduction** of two regimes `R1 : X -> A`, `R2 : Y -> A` is an epimorphism `RegRed : Rgo R1 -> Rgo R2`
so that, given any section `Sec : Rgo R2 -> Rgo R2` so that `RegRed . Sec = id`, it is a regime inclusion.

I.2.5. An **Expansion** is a regime inclusion `Exp : N -> M` with the property that for `(n, k) : Rgo N`,
`(n', k') : Exp (n, k)` we have `k <: k'`. 

I.2.6. The **Category of Regimes** `Reg` has as its objects regimes, and morphisms for `X, Y : Dom`, `F : X -> Y`
denoted **Annexations**, which are defined as expansions `Anx : X -> Y` with the property that for `(n, k) : Rgo X`,
`(n', k') : Anx (n, k)` we have `k = k'`.

I.2.7. The **Subexpansion Family** of an expansion `Exp : N -> M` is the collection obtained by precomposing `Exp` with
all annexations in the Yoneda embedding of `N`, that is, `Exp . Anx_i` for all `Anx_i : Yo N`.

I.2.8. The **Category of Dominions** `Dom` has as its objects regimes, and morphisms for `M, N : Dom`, `F : M -> N`,
denoted **Consolidations**, are regime inclusions `Cons : Z -> M` so that for `(m, z) : Rgo Z`,
`(m', z') : Cons (m, z)`, we have `z : z'`. Additionally, consolidations must fulfill the condition that the unique
`Exp : N -> M` so that `OrdEmb Exp = Comp OrdEmb Cons`, is an Expansion.

I.2.9. The **Serene Dominion Site** `SerDom` is the site induced on `Dom` by the **Serenity Axiom**: a dominion's
covering family consists of the consolidations whose expansions are part of a given subexpansion family. Lemma:
`SerDom` is a site. Proof: given a dominion `M`, its maximal sieve is the subexpansion family of expansion `id Reg M`.
Stability under base change is induced by precomposing the given expansion with the consolidation's expansion, thus
obtaining another subexpansion family. The local character condition is induced by the fact that, if by pulling back a
sieve on the consolidations whose expansions are annexations, one obtains subexpansion families, that is in itself a
subexpansion family.

I.3.1. The **Category of Domanial Sets** is the category of sheaves on `SerDom`. It is denoted `DomSet`, and as it is
a category of sheaves, it is a topos.

I.3.2. A **Domanial Atom** is a domanial set that is the Yoneda Embedding of a regime with cardinality `1`.

I.3.3. **Domanial Atomicity Lemma**: all domanial sets are coproducts of atoms. Proof: given a representable domanial
set `X`, by the serenity axiom, there is an expansion family `Exp : 1 -> X` on each region. By the property that each
matching family has a unique amalgamation, this is isomorphic to the coproduct of `|X|` domanial atoms. As coproducts
are associative, the coproduct of representable domanial sets, which are coproducts of atoms, is itself a coproduct of
atoms. Given a pushout of coproducts of domanial atoms, between `F : A -> B` and `G: A -> C` the result can be
calculated atom-wise, by creating equivalence classes on isomorphic atoms in `F` and `G` and calculating the coproduct
of the resulting atom set. By the density theorem, all domanial sets are the result of colimits, which can be composed
of coproducts and pushouts, thus this is sufficient.

I.3.4. A **Federation** is a collection of domanial sets whose coproduct in the presheaf category `[op Dom, Set]` is
isomorphic to its sheafification to `DomSet`. A **federalization** is a sheafification from `[op Dom, Set]` to
`DomSet`. Lemma: federations are sets of domanial sets whose elements are pairwise disjoint. Proof: Given a presheaf
coproduct, if two of its elements have common inhabitants, this does not respect the serenity axiom, and as such its
federalization cannot be an isomorphism.

I.3.5. A **Domanial Map** is a regime `DMap : X -> DomSet`. A **Domanial Map's Territory** is the coproduct in
`DomSet` on diagram `DMap`.

I.3.6. A **Region of a Domanial Map** is an element of its region set, so that for `DMap : X -> DomSet`, we have
`(x, k) : Rgo DMap <: X * DomSet`. A **Region's Indexing** is the projection on the first component, and a **Region's
Territory**, or **Arrow** is the projection on the second component.

I.4.1. A **Reordering** of an order embedding `A, B : Ord`, `Emb : A -> B` with an order of cardinality `B` denoted a
**Reorder** `Reo : B -> B` is the order embedding with origin `A` and image `I`, where `i : I` iff there exists
`b : Img Emb` so that `i = Reo b`.

I.4.2. A **Pagination** is an epimorphism `Pag : B -> A` where `A, B : N` and `B > 0`. 

I.4.3. A **Pagination's Fiber Map**, given a pagination `Pag : B -> A`, is a monomorphism `FibM : A -> 2 ^ B` so that
for any `a : A`, `x : FibM a` iff `Pag x = a`. It is denoted `Fib Pag`.

I.4.4. A **Folio** is a pagination `Fol : |B| -> |A|` along with two orders `A, B : Ord` so that given any section
of `Fol`, that is, a morphism `Sec : |A| -> |B|` so that `Fol . Sec = id |A|`, `Sec` is an order embedding with origin
`A` and target `B`.

I.4.5. A **Chart** of cardinality `K` is a monomorphism `Chrt : X -> Ord`, so that for any `x : X`, `|Chrt x| = K`,
and there exists `y : X` so that `Chrt y = id K`. The **Trivial Chart** is the chart `Chrt : 1 -> Ord`.

I.4.6. A **Complete Chart** of cardinality `K` is a chart `Chrt : X -> Ord` of cardinality `K` so that for any `k : K`
there exists `x : X` so that for all `a, b : N`, `a < b <= k`, `Chrt x a > Chrt x b`.

I.4.7. A **Navigable Pagination**, given a chart `Chrt : X -> Ord` with cardinality `B`, is a pagination `Pag : B -> A`
so that, for any `x : X`, `Pag` is a folio on `id A` and `Chrt x`.

I.4.8. A **Collapsed Pagination** is an epimorphism `Pag : B -> 1`, so that `Pag ~= B`. Lemma: if a pagination is
navigable by the complete chart, it is a collapsed pagination. Proof: given pagination `Pag : B -> A`, for any
`a : A`, `Pag` has all sections `Emb : A -> B` so that if `x, y : A`, `x < y`, `Emb x < Emb y`. Furthermore, `Pag`
has all sections `Emb' : A -> B` so that if `x, y : A`, `x < y`, `Emb' x > Emb' y`. This is only vacuously true if
there are no `x, y : A` so that `x < y`, which is the case if `A = 1`.

I.4.9. A **Chart's Minimal Pagination** is a pagination `Pag : B -> A` that is navigable by `Chrt : X -> Ord` so that,
given a distinct pagination `Pag' : B -> C` navigable by `Chrt`, for `FibM = Fib Pag`, `FibM' = Fib Pag'`, if
`x : N` is the smallest value so that for any `y : N`, `y < n`, `FibM y = FibM' x`, then `|FibM x| < |FibM' x|`.
Lemma: given a chart, its minimal pagination is unique up to isomorphism. Proof: `Pag` navigates all sections so that
if `x, y : A`, `x < y`, `Emb x < Emb y`, hence it is uniquely determined by `F : A -> N` so that for `a : A`,
`F a = |FibM a|`.

I.5.1. The **Category of Atlases** `Atl` has as its objects domanial maps `DMap : A -> DomSet`, and its morphisms
`F : X -> Y`, `X, Y : Atl` are denoted **Incorporations**, and are defined as follows: An incorporation between
`X` and `Y` is a regime reduction `RegRed : Rgo X -> Rgo Y`. Given the morphism `Fibr : Y -> 2 ^ X` so that for
`y : Y`, `x : Fibr y` iff `RegRed x = y`, let `RegCop : Y -> DomSet` so that `RegCop y` is the coproduct in `DomSet`
on diagram `Fibr y`. Then, incorporations fulfill the condition that for all `y = (n, y') : Rgo Y`, `y' <: RegCop y`.

I.5.2. A **Regional Pagination**, given an incorporation `Inc : Rgx X -> Rgo Y` is the pagination obtained on the order
value projection of `Rgo X` and `Rgo Y`. Lemma: all incorporations have a regional pagination that is navigable by the
trivial chart. Proof: It is an epimorphism whose sections have a trivial order embedding.

I.5.3. The **Cartographic Atlases Site** `CartAtl` is induced on `Atl` by the **Cartography Axiom**: given any atlas,
its covering families are the incorporations whose regional paginations are navigated by a given chart. Lemma:
`CartAtl` is a site. Proof: the maximal sieve is determined by the trivial chart. Stability under base change is
conferred by the incorporation precomposition's regional pagination. The local character condition is conferred by the
incorporation whose regional pagination is minimal under the chart, which yields another minimal regional pagination
so that the original chart can be reconstructed by incorporation composition.

I.6.1. The **Category of Data Transformation Maps**, or simply **DaTra Maps**, is the category of sheaves on the
Cartographic Atlas Site. It is denoted the `DaTra` topos.

I.6.2. The **Repagination** of a representable DaTra map morphism `A, B : DaTra`, `F : A -> B` is a morphism on the
atlas's region sets `Rep : Rgo A -> (Rgo B) ^ 2` with the property that, by projecting to its indexing, one obtains
the fiber map of the incorporation `Inc : Rgo B -> Rgo A`. The **Repagination's size** is `|A|`, and the
**Repagination's Page Count** is `|B|`.

I.6.3. The **Repagination Theorem** states that all DaTra morphisms are repagination. In other words, all DaTra maps
are representable. Proof: by the universal property, morphisms whose origin is the coproduct of representable DaTra
maps are equivalent to a collection of morphisms from each representable DaTra map. Each representable DaTra map is
equivalent to its region set, which forms a federation by virtue of being pairwise disjoint at the projection of their
indexing. As such, each coproduct of representable DaTra maps has a canonical representation as a domanial set. Given a
wide pushout of representable DaTra maps, by the universal property and cartography axiom, it is the result of the
incorporation of the coproduct of the pushout targets defined as follows: it is the incorporation with the minimal
pagination on the chart containing the collection of orders that navigate by the minimal pagination of each component
in the pushout's targets. By the Density Theorem, as coproducts and pushouts preserve representability, all DaTra maps
are representable.

I.6.4. The **DaTra Free Functor** `DaTraFree : DomSet -> DaTra` maps domanial sets to the DaTra maps whose region set
has cardinality `1`, and whose unique arrow is the given domanial set. The **DaTra Forgetful Functor**
`DaTraForget : DaTra -> DomSet` maps DaTra maps to the federation equivalent to its region set. Lemma: `DaTraFree` is
left adjoint to `DaTraForget`. Proof: given `X : DomSet`, `Y : DaTra`, `hom(DaTraFree X, Y)` consists of
repaginations `Rep : 1 -> (Rgo Y) ^ 2`, that is `Rep <: Rgo Y`. Furthermore, `hom(X, DaTraForget Y)` consists of the
subobjects of `Y`'s region set federation. Thus, `hom(DaTraFree X, Y) ~= hom(X, DaTraForget Y)`.

I.6.5. The **Coalizing Geometric Morphism** is the geometric morphism consisting of the pair of `DaTraFree` and
`DaTraForget` Lemma: `DaTraFree` and `DaTraForget` form a geometric morphism. Proof: it is sufficient to show that
`DaTraFree` preserves all limits. This can be trivially seen by reversing all arrows.

I.6.6. The **Coalizing Comonad** is the comonad defined as `Coa = DaTraFree . DaTraForget`. A **DaTra Map's
Coalition**, Given any `x : DaTra`, is the result of `Coa x`. Lemma: `Coa` is an idempotent comonad. Proof: as it is a
comonad induced by a geometric morphism.

I.7.1. A **DaTra Enumeration**, or **DaTra Total Map** is a DaTra Map whose arrows are domanial sets with origin `1`.
A **DaTra Partial Map** is a DaTra map that is not a DaTra enumeration.

I.7.2. A **DaTra Sequence** is a DaTra Map with cardinality `N`. A **DaTra Literal** is a DaTra map that is not a
DaTra sequence. 

I.7.3. A **DaTra Collection** is a DaTra map whose arrows are identity morphisms in `DomSet`. An **Element of a DaTra
Collection** at index `k : |DaTraCol|` is defined as `DaTraCol_k = DaTraFree . (DaTraCol k)`.

I.7.4. A **DaTra Remapping** is a DaTra map that is a repagination with the property that all region are sent to a
region set so that the coproduct of its arrows equals the given region's arrow.

I.7.5. **The DaTra Federation** of a DaTra map is the coalition of the federalization of the given DaTra map's arrows.
Note that a DaTra map's region set is always a federation, however the federalization of the DaTra map's arrows may
not necessitate the indexing of all arrows. **A DaTra Federation** is a DaTra map that acts as a DaTra federation for
some DaTra map.

I.7.6. A **DaTra Confederation** is a DaTra map whose **Arrow Set**, defined as the second projection of each region
in the region set, viewed as a constant presheaf in `[op Dom, Set]`, has trivial federalization. As such, it is a DaTra
map whose coalizing is a DaTra Federation.

I.7.7. A **Maximal Confederation** of a confederation `X : DaTra` is the target of the repagination `F : X -> Y`, so
that `Y` is a confederation and for any other repagination `G : X -> Y'` so that `Y'` is a confederation, `F` has a
larger or equal page count.

I.8.1. A **DaTra Reordering** of a DaTra map `X : A -> B` given an order embedding `OrdEm : |B| -> C` is the DaTra map
`Y : A' -> B'` where `B'` is the DaTra map so that for any `x, x' : |B'|`, `B' x = B x'` where `x' = Img OrdEm x`.
Trivially, `Coa X = Coa Y`. It is denoted as `Reord X OrdEm = Y`.

I.8.2. The **Reindexing** of two DaTra maps `X, Y : DaTra`, `X: A -> B`, `Y: A' -> B'`, if it exists, is the unique
order embedding `OrdEm : |B| -> |B'|` so that `Y = Reord X OrdEm`. A reindexing exists if for any `x : |B|` there
exists `x' : |B'|` so that `B x = B' x'`, and for any other `x''` so that `B x = B' x''`, `x' = x''`. It is denoted as
`ReInx X Y = ReOrd`. Lemma: if `X : A -> B` is a DaTra confederation, given any order embedding `OrdEm : |B| -> C`,
there exists `Y : DaTra` so that `OrdEm = ReInx X Y`. Proof: given any order embedding, one can obtain
`Y = Reord X OrdEm`. Given another `OrdEm'` so that `Y = Reord X OrdEm'`, if there existed `(x, d) : X` so that
`OrdEm x =/= OrdEm' x`, let `E = (OrdEm x, y) : Rgo Y`, ` E' = (OrdEm' x, y') : Rgo Y`. Then, given any
`d' : 1 -> d`, `d' : E` and `d' : E'`. However, as `E =/= E'`, there exists `n, n' : |B|` so that `n =/= n'`,
`E = X n`, `E' = X n'`. Since `X` is a confederation, `OrdEm = OrdEm'`.

I.8.3. A **DaTra Restructuring** of a DaTra map `X : DaTra` is a DaTra map `Y : DaTra`, `Y : Y' -> X'` so that there
exists `Z : DaTra` so that `Z : X -> X'` is a DaTra remapping and `Coa X = Coa Y`. As such, `Y` is itself a DaTra
remapping. Lemma: if `X, Y : DaTra` are confederations, `Y` is a restructuring of `X` iff there exists `Z : DaTra`
so that `Z` is a maximal confederation for both `X` and `Y`. Proof: `Z` has the property that the arrows in its arrow
set are pairwise disjoint, but there is no DaTra coproduct of arity higher than `1` equal to any arrow, which can be
used in a repagination. Specifically, for the arrow with the highest cardinality, if it exists, it has no coproduct
decomposition whose cardinality lies in `N+`. For the other arrows, they have no decomposition whose cardinality lie in
`N`. Thus, `Z`'s only remapping is `id Z`. Thus, given any other `Z'` that is a remapping of `X` and `Y`, there exists
a maximal confederation `Z_i` so that there is a remapping `Rem: Z' -> Z_i`.

## Section II: DaTra Maps

> Note: In order to differentiate between DaTra notation and mathematical notation, square brackets will be used for
> DaTra notation, so that `[X]` means that the inside ought to be considered as DaTra notation.

II.1.1. The **DaTra Natural Numbers Set** is the federation of the total DaTra map of cardinality `N` so that given any
region, its arrow is `1`. As such, it is denoted `[N]`. Its elements can be written in DaTra by their base 10 decimal
expansion, such as `[123]`.

II.1.2. The **ASCII Map** is the DaTra federation of the total DaTra map of cardinality `N`, so that given any region,
its arrow is `[1130914162]`, which as we will later see, is the natural number encoding for the DaTra string `[\Char\]`.

II.1.3. A **DaTra String** is a DaTra literal enumeration so that given any arrow, its target is the ASCII Map. A
**DaTra Canonical String** is a string so that given any arrow, let the region of the ASCII Map in its target be
`(n, k) : 128 * {[\Char\]}`, then `48 <= n < 57` or `65 <= n <= 90` or `97 <= n <= 122` or `n = 95` or `n = 39`. As
such, we denote a canonical string by writing the ASCII characters corresponding to each value in sequential order,
enclosed by `\` characters, for instance, `[\String\]`.

II.1.4. A **String's Natural Encoding** is defined on region sets as follows: given a DaTra string `Str`, its regions
are `(n, x, Char) : Rgo Str`. Then, its natural encoding is the coproduct of `128 ^ n * x` for all `n`. By usual base
128 reasoning, given two distinct DaTra strings, their natural encoding is distinct. The natural encoding of `[\Char\]`
is `[1130914162]`.

II.1.5. The **Imbue Operator** given two DaTra coalitions `A, B : DaTra` is a coalition whose arrow has origin `A * B`
and target `B`, and it is a projection of the first component. It is denoted using the `<~` symbol, for instance,
`[\x\ <- N]`.

II.1.6. The **Type Definition Operator** is similar to the imbue operator, but its first argument is a canonical string
not enclosed in `\`. It uses the `:` symbol, and is defined as `[A : B] = [\A\ <~ B]`. A **DaTra Labeled Type** is the
result of the application of the type definition operator, and `B` is denoted a **DaTra Type**. For instance, the
**ASCII Character Type** is defined as `[Char : 128]`. In fact, by slight abuse of notation, we will redefine DaTra
strings to be enumerations whose target is the ASCII Character Type. In practice, a more inclusive encoding such as
UTF-8 might be preferred.

II.1.7. The **Assignment Operator** is defined on a DaTra type, along with a DaTra coalition with origin `1` and target
as the same target as the DaTra type. In that case, it is the pullback of the two DaTra coalitions. It is denoted using
the `:=` symbol. For instance, `[x : N := 3]` yields a coalition with origin `[\x\]` and target as the third arrow of
`N`. As such, this provides the semantics for assigning labels to values. In this context, `x` is denoted a **Simple
Identifier**, as it maps one canonical string to its value.

II.1.8. The **DaTra Literal Notation** is a notation system for denoting a DaTra literal. Given any DaTra literal, it
can be written in full by writing each of its arrows, in the sequential order induced by its indexing. Then, delineate
between regions using the `;` symbol, and enclose the literal starting with `[` and ending with `]`. For instance, this
is a DaTra literal: `[a : N := 1; b : N * N]`.

II.1.9. The **Federation Operator** coalizes DaTra confederations, but is undefined on DaTra maps that are not DaTra
confederations. It is denoted by enclosing a DaTra map in `{` at the beginning and `}` and the end, and if the DaTra
map is written in literal notation, it handles literals stripped of their `[]` enclosing. For instance, we have that
`[{a : N; b : N}]` is a valid application of the federation operator, but `[{N; N}]` is not, as it has non-trivial
federalization. One can still coalize `[N; N]`, however, by using the **Coalition Operator** `><`, which is defined as
`[>< X] = Coa X`.

II.2.1. The **Union Operator** is equivalent to a pullback in the `DaTra` category, and as such is defined on DaTra
maps with isomorphic targets. In case it is defined, its action is to compute the pushout of the origins of each pair
of arrows and use it as the new arrow origin. It is denoted using the `&` symbol. For instance,
`[[x : N := 1; y : N; z : N := 2] & [x : N; y : N := 2; z : N := 3]]` is equal to
`[x : N := 1; y : N := 2, >< [z : N := 2, z : N := 3]]`. Note the usage of the coalition operator.

II.2.2. The **Override Operator** given two DaTra maps, `X, Y : DaTra` is equivalent to the composition of the
projection `Pr_Y : X & Y -> Y` with `Y`, `Y . Pr_Y`. As such, it is similar to the union operation, but prefers the
values provided by the second map in case of conflict, instead of coalizing. It is denoted using the `<<` operator.
For instance, `[[x : N := 1; y : N; z : N := 2] << [x : N; y : N := 2; z : N := 3]]` is equal to
`[x : N := 1; y : N := 2; z : N := 3]`. Hence, the override operator provides the semantics for overriding
default values in `DaTra`, with the origins of the arrows of the first map playing the role of the default values.

II.2.3. The **Binary Sum Operator** is the coproduct of two DaTra maps, which is a coalition regardless of whether the
original DaTra maps were coalitions. It is denoted using the `+` operator, for instance `[5] = [2 + 3]`.

II.2.4. The **Binary Product operator** is the product of two DaTra maps. More specifically, it is the coalition of all
arrows with origin as an inhabitant of the first map, and target as an inhabitant of the second map. In this context,
the inhabitant of a map is a total DaTra map. It is denoted using the `*` operator, for instance `[15] = [3 * 5]`.

II.2.5. The **Vertical Sum Operator**, or the **Option Operator**, is defined on any two DaTra maps, and yields a new
DaTra map whose arrows are DaTra maps of cardinality `2`, whose first arrow is the arrow at the same index in the
first map, and second arrow is the arrow at the same index in the second map. If either arrow does not exist, it is
skipped, so that the map at that arrow has cardinality `1`. If both arrows do not exist, the operation stops. We will
define the operation more rigorously later on. It is denoted using the `|` symbol, as `[A | B]`. For instance,
`[[x : N := 1; y : N := 2] | [x' : N := 4; y' : N := 3]] = [[x : N := 1; x' : N := 4]; [y : N := 2; y' : N := 3]]`.
Clearly, the vertical sum operator's result is in the coalition of the coproduct of the two DaTra maps.

II.2.6. The **Horizontal Sum Operator**, or the **Sequential Operator**, is defined on any two DaTra maps, and yields
a new DaTra map whose first arrow is the first DaTra map, and second arrow is the second DaTra map. It is denoted using
the `;` operator, as `A ; B`. It has already been implicitly used in the DaTra literal notation. Similarly to the
vertical sum, the result is in the coalition of the coproduct, and it will be more rigorously defined later on.
Trivially, all DaTra maps are the potentially infinite sequential sum of coalitions.

II.2.7. The **Concatenation Operator** is defined on a DaTra literal and a DaTra map, and yields a DaTra map. Let `X`
be the cardinality of the literal, then for all `x : X`, the resulting map has as its `x`th arrow the `x`th arrow of
the literal, and as its `X + y`th arrow the `y`th arrow of the DaTra map. As such, is in the coalition of the
coproduct. It is denoted using the `,` symbol, so for instance `[[x : N, y : N]] , [z : N]] = [x : N, y : N, z : N]`.
In particular, it yields the concatenation of the two strings, so that `[\Hello_\, \world\] = [\Hello_world\]`.

II.3.1. The **Map Application Operator**, or **Map Filling Operator**, of two DaTra maps `Y, X : DaTra` is defined if
there is a unique restructuring of `X` denoted `X'`, so that there exists a trivial order embedding
`OrdEm : id |X'| -> id |Y|` so that for all `(n, d) : Rgo X'`, `Y OrdEm n` has the same target as `d`. Furthermore,
there is an additional constraint that `OrdEm` is unique, which is trivially the case if `X`, `Y` have confederations
as targets. It is defined as follows: let `Y'` be the DaTra map with cardinality `|Y|` so that for all
`(n', d') : Rgo Y'`, if `n' : Img OrdEm`, for `(n, d) : Rgo X'` so that `n' = OrdEm n`,`d' = d`, and otherwise,
`d' = Y n`. Then, the map application of `X` to `Y`, denoted using the `<&` symbol as `[Y <& X]`, is defined as
`[Y <& X] = Y'`. By definition, `Y' = [Y << Y']`, so that if `X`, `Y` have the same target, `[Y <& X] = [Y << X]`.
Hence, map application is an extension of the override operator to allow the DaTra restructuring of `X` when unique. 

II.3.2. The **Function Type Operator** is defined on two DaTra maps, `A, B : DaTra`. It is denoted using the `->`
symbol, and defined as follows: let `A : V -> A'`, let `F = (Coa A') ^ (Coa B)`, where `^` is the internal homset,
applied contravariantly as to account for the arrow reversal in the adjunction, then `[A -> B] = [(A ; B) <~ F]`, A
**DaTra Function** is the result of applying the assignment operator to a function type, so that for `[A -> B := C]`,
the resulting function is a map of form `[[A, B] -> F := C]`. The **Origin Map** of a DaTra function `[A -> B := C]`
is `A`, and the **Target Map** is `B`.

II.3.3. The **Function Application Operator**, or **Access Operator**, is defined on a DaTra function, along with a
DaTra map with the property that the map application of the given map on the origin map yields a total map. Then, for
`[A -> B := C]`, `A = [X -> A']`, denoting the map as `M : X' -> A'`, let `V = [A <& M]`, then `V : 1 -> A'`. Let `B'`
be the coalizing morphism `B' : Coa B -> B`. As such, the function application operator is defined as `R = B' . C . V`. 
It is denoted by the `.` symbol, with the value to be applied as the first argument and function as second argument,
so that for `F = [A -> B := C]`, `A : V -> A'`, `x : V' -> A'` so that `[A <& x] : 1 -> A'`, we have `[x . F] = R`.

II.3.4. The **Run Operator**, given a DaTra function `[F : A -> B]`, is denoted using the postfix `.` symbol, and is
defined iff `A` is a total map, as `[F .] = [[] . F]`. 

II.3.5. The **Specification Operator**, given a DaTra function `[F : A -> B]` and a DaTra map `X` so that `[A <& X]` is
defined, yields the DaTra function `[F : (A <& X) -> B]`. As such, it delays the execution of the function and simply
fills in values in the origin map. It is denoted by the space symbol, as `[F X]`. As such, if it is defined, we have
that `[F X .] = [X . F] = [[] . (F X)]`. In fact, `[F X .]` is considered the default notation for function
application. We do not seek to make the space operator eagerly apply a function, as to allow a function to be specified
in successive steps before application is forced, such as `[F X Y .]`.

/# TODO: function body; interval types and slice operator `@`; folio patterns, folio sums, diagonal sum; future work
section; intro section
