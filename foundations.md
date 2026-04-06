# DaTra Maps Foundations

1.1. An **Order** is an isomorphism `F : X -> X` where `X` is a conatural number, `X :: N+`.

1.2. An **Order's Cardinality** given `F : X -> X` is `X`. It is the conatural number that acts as both its domain and
codomain. Given `A :: Ord`, we denote its cardinality as `|A|`.

1.3. The **category of Orders** is denoted `Ord` and has orders as its objects.

1.4. An **Order Embedding** is a morphism in `Ord`, `Emb : A -> B`. It is a monomorphism `F : |A| -> |B|` with the
property that for any `x , y :: |A|`, `A x < A y` iff `F A x < F A y`.

1.5. An **Order Embedding's Image** given `Emb : A -> B` is the domain of the monomorphism `M : B' -> B` so that for
each `b :: B` there exists a `m :: B'` so that `M m = b` iff there exists a `a :: A` so that `Emb a = b`. It is denoted
`Img Emb`.

1.6. A **Trivial Order** of cardinality `X :: N+` is the order `id X`.

1.7. A **Trivial Order Embedding**, given `X, Y :: N+`, is an order embedding on trivial orders `Emb : id X -> id Y`.

1.8. **Ordering Lemma**: given two orders `A, B :: Ord` and a subset of `B` denoted `B'`, there exists a unique order
embedding with image `B'`. Proof: let `X, Y : A -> B` be order embeddings with image `B'`. Let `X', Y' : A -> B'` be
isomorphisms so that `X' a = X a` and `Y' a = Y a` for all `a :: A`. Then, for the monic `M : B' -> B`, we have that
`X = M . X'` and `Y = M . Y'`. Let `Z : B' -> |B'|` be an isomorphism so that for all `x, y :: B'` so that `x < y`,
`Z x < Z y`. We seek to show `Z` is unique by the following argument: assume `Z' : B' -> |B'|` is a distinct isomorphism
sharing the same property. Then, there is `z :: B'` so that `Z z =/= Z' z`. Let `z' :: B'` be the value so that
`Z' z' = Z z`. Naturally, `z =/= z'`, so that either `z < z'` or `z' < z`. In the former case, `Z z < Z z'` but
`Z' z < Z' z' = Z z`, a contradiction. Analogous for the other case. As such, `Z` is unique, so that for
`X', Y' : A -> B'`, there are unique isomorphisms `X'', Y'' : A -> |B'|`, that is, `X'', Y'' : A -> A` so that
`X'' = Z . X'` and `Y'' = Z . Y'`. As such, `X''` and `Y''` have the property that for all `a, b :: A`, if `X a < X b`,
`X'' a < X'' b`, and analogous for `Y` and `Y''`.  We may then consider `X'', Y'' : |B'| -> |id |B'||` by isomorphism,
and by analogy to `Z`, `X'' = Y''`, so that `X = Y`.

1.9. An **Order Embedding's Complement**, given an order embedding `Emb : A -> B` with image `B'`, is the order
embedding on image `X`, where `x :: X` iff it is not the case that `x :: B'`. It is denoted `Comp Emb`.

2.1. A **Regime** is a morphism `R : X -> A` where `X :: N+`, denoted its **Cardinality** as `X = |R|`.

2.2. A **Regime's Region Set**, given a regime `R : X -> A`, is denoted `Rgo R`, and it is defined as the subobject
of `X * A`, which we denote as `Rgo R <: X * A`, with the property that `(x, a) :: Rgo R` iff `R x = a`

2.3. A **Regime Inclusion** of two regimes `R1 : X -> A`, `R2 : Y -> A` is a monomorphism `RegInc : Rgo R1 -> Rgo R2`
whose projection `F : X -> Y` is a trivial order embedding on `X` and `Y`. The order embedding of a regime inclusion is
denoted `OrdEmb RegInc`.

2.4. An **Expansion** is a regime inclusion `Exp : N -> M` with the property that for `(n, k) :: Rgo N`,
`(n', k') :: Exp (n, k)` we have `k <: k'`. An **Annexation** `Anx : N -> M` is an expansion so that `k = k'`.

2.5. The **Category of Dominions** `Dom` has as its objects regimes, and morphisms for `M, N :: Reg`, `F : M -> N`,
denoted **Consolidations**, are regime inclusions `Cons : Z -> M` so that for `(m, z) :: Rgo Z`,
`(m', z') :: Cons (m, z)`, we have `z :: z'`. Additionally, consolidations must fulfill the condition that the unique
`Exp : N -> M` so that `OrdEmb Exp = Comp OrdEmb Cons`, is an Expansion.

2.6. The **Expansion Family** of an expansion `Exp : N -> M` consists of all expansions obtained by precomposing `Exp`
with annexations `Anx : K -> N`.

2.7. The **Serene Dominion Site** `SerDom` is the site induced on `Dom` by the **Serenity Axiom**: a dominion's
covering family consists of the consolidations whose expansions are part of a given expansion family. Lemma: `SerDom`
is a site. Proof: given a dominion `M`, its maximal sieve is the expansion family of `id Reg M`. Stability under
base change is induced by precomposing the given expansion with the consolidation's expansion, thus obtaining another
expansion family. The local character condition is induced by the fact that, if by pulling back a sieve on the
consolidations whose expansions are annexations, one obtains expansion families, that is itself an expansion family.

3.1. The **Category of Domanial Sets** is the category of sheaves on `SerDom`. It is denoted `DomSet`, and as it is
a category of sheaves, it is a topos.

3.2. A **Domanial Atom** is a domanial set that is the Yoneda Embedding of a regime with cardinality `1`.

3.3. **Domanial Atomicity Lemma**: all domanial sets are coproducts of atoms. Proof: given a representable domanial set
`X`, by the serenity axiom, there is an expansion family `Exp : 1 -> X` on each region. By the property that each
matching family has a unique amalgamation, this is isomorphic to the coproduct of `|X|` domanial atoms. As coproducts
are associative, the coproduct of representable domanial sets, which are coproducts of atoms, is itself a coproduct of
atoms. Given a pushout of coproducts of domanial atoms, between `F : A -> B` and `G: A -> C` the result can be
calculated atom-wise, by creating equivalence classes on isomorphic atoms in `F` and `G` and calculating the coproduct
of the resulting atom set. By the density theorem, all domanial sets are the result of colimits, which can be composed
of coproducts and pushouts, thus this is sufficient.

3.4. A **Federation** is a constant presheaf in `[op Dom, Set]`, that is a set, that is isomorphic to the result of its
sheafification to `DomSet`. Lemma: federations are sets whose elements are pairwise disjoint. Proof: Given a set, if
two of its elements have common inhabitants, this does not respect the serenity axiom, and as such its sheafification
cannot be an isomorphism.

3.5. A **Domanial Map** is a regime `DMap : X -> DomSet`. A **Domanial Map's Territory** is the coproduct of all
`DMap x` for `x :: X`.

4.1. A **Reordering** of an order embedding `A, B :: Ord`, `Emb : A -> B` with an order of cardinality `B` denoted a
**Reorder** `Reo : B -> B` is the order embedding with origin `A` and image `I`, where `i :: I` iff there exists
`b :: Img Emb` so that `i = Reo b`.

4.2. A **Pagination** is an epimorphism `Pag : B -> A` where `A, B :: N` and `B > 0`. A **Collapsing Pagination** is
an epimorphism `Pag : B -> 1`, so that `Pag ~= B`.

4.3. A **Pagination's Fiber Map**, given a pagination `Pag : B -> A`, is a monomorphism `FibM : A -> 2 ^ B` so that
for any `a :: A`, `x :: FibM a` iff `Pag x = a`. It is denoted `Fib Pag`.

4.4. A **Folio** is a pagination `Fol : |B| -> |A|` along with two orders `A, B :: Ord` so that given any section
of `Fol`, that is, a morphism `Sec : |A| -> |B|` so that `Fol . Sec = id |A|`, `Sec` is an order embedding with origin
`A` and target `B`. A **Folio Strategy** is a folio whose orders have cardinality `N`.

4.5. A **Chart** of cardinality `K` is a monomorphism `Chrt : X -> Ord`, so that for any `x :: X`, `|Chrt x| = K`,
and there exists `y :: X` so that `Chrt y = id K`. The **Trivial Chart** has `X = 1`.

4.6. A **Complete Chart** of cardinality `K` is a chart `Chrt : X -> Ord` of cardinality `K` so that for any `k :: K`
there exists `x :: X` so that for all `a, b :: N`, `a < b <= k`, `Chrt x a > Chrt x b`.

4.7. An **Admitted Pagination**, given a chart `Chrt : X -> Ord` with cardinality `B`, is a pagination `Pag : B -> A`
so that, for any `x :: X`, `Pag` is a folio on `x`.

4.8. **Completeness Lemma**: if the complete chart admits a pagination, it is a collapsing pagination. Proof: given
pagination `Pag : B -> A`, for any `a :: A`, `Pag` has all sections `Emb : A -> B` so that if `x, y :: A`, `x < y`,
`Emb x < Emb y`. Furthermore, `Pag` has all sections `Emb' : A -> B` so that if `x, y :: A`, `x < y`, `Emb' x > Emb' y`.
This is only vacuously true if there are no `x, y :: A` so that `x < y`, which is the case if `A = 1`.

4.9. A **Chart's Minimal Pagination** is a pagination `Pag : B -> A` that is admitted by `Chrt : X -> Ord` so that,
given a distinct pagination `OthPag : B -> C` admitted by `Chrt`, for `FibM = Fib Pag`, `FibM' = Fib OthPag`, if
`x :: N` is the smallest value so that for any `y :: N`, `y < n`, `FibM y = FibM' x`, then `|FibM x| < |FibM' x|`.
Lemma: given a chart, its minimal pagination is unique up to isomorphism. Proof: `Pag` admits all sections so that
if `x, y :: A`, `x < y`, `Emb x < Emb y`, hence it is uniquely determined by `F : A -> N` so that for `a :: A`,
`F a = |FibM a|`.

5.1. The **Category of Atlases** `Atl` has as its objects domanial maps `DMap : W -> DomSet`, and its morphism
`F : X -> Y`, `X, Y :: Atl` are denoted **Incorporations**, which are families of regime inclusions defined as follows:
an incorporation is a monomorphism `Inc : A -> [Rgo Y, Rgo X]` for `A :: N+`, so that for any `a :: A`, `Inc a` is
a regime inclusion `Inc a : Rgo Y -> Rgo X`. Then, let `RegCol : N * N * DomSet -> |X|` be an epimorphism so that for
`x :: |X|`, `z :: N`, `d :: DomSet`, we have `RegCol (x', z, d) = x` iff `Inc x' (z, d) = x`. Let `OrdS : N * N -> N`
be an isomorphism, and let `RegCol' : N * DomSet -> |X|` so that for `n :: N`, `RegCol' n = x` iff there exists
`x', z :: N` so that `OrdS x' z = n` and `RegCol(x', z, d) = x`. Then let `F : |X| -> (N * DomSet) ^ 2` so that
`(n, d) :: F x` iff `RegCol' n d = x`. Let `J_x` be a collection of morphisms with origin `K :: N ^ 2` and target
`DomSet` so that `J_x k = d` for any `(k, d) :: F x`. Then, let `RecCop : |X| -> DomSet`, so that `RecCop x` is the
coproduct in `DomSet` on diagram `J_x`. Finally, Incorporations must follow the following condition: for any
`(x, d) :: Reg X`, `x <: RegCop x`.
