# DaTra Maps Foundations

1.1. An **Order** is an isomorphism `F : X -> X` where `X` is a conatural number, `X :: N+`.

1.2. An **Order's Cardinality** given `F : X -> X` is `X`. It is the conatural number that acts as both its domain and
codomain. Given `A :: Ord`, we denote its cardinality as `|A|`.

1.3. The **category of Orders** is denoted `Ord` and has orders as its objects.

1.4. An **Order Embedding** is a morphism in `Ord`, `Emb : A -> B`. It is a monomorphism `F : |A| -> |B|` with the
property that for any `x , y :: |A|`, `A x < A y` iff `F A x < F A y`.

1.5. An **Order Embedding's Image** given `Emb : A -> B` is the domain of the monomorphism `M : B' -> B` so that for
each `b :: B` there exists a `m :: B'` so that `M m = b` iff there exists a `a :: A` so that `Emb a = b`.

1.6. A **Trivial Order** of cardinality `X :: N+` is the order `id X`.

1.7. A **Trivial Order Embedding**, given `X, Y :: N+`, is an order embedding on trivial orders `Emb : id X -> id Y`.

1.8. Lemma: given two orders `A, B :: Ord` and a subset of `B` denoted `B'`, there exists a unique order embedding
with image `B'`. Proof: let `X, Y : A -> B` be order embeddings with image `B'`. Let `X', Y' : A -> B'` be isomorphisms
so that `X' a = X a` and `Y' a = Y a` for all `a :: A`. Then, for the monic `M : B' -> B`, we have that `X = M . X'`
and `Y = M . Y'`. Let `Z : B' -> |B'|` be an isomorphism so that for all `x, y :: B'` so that `x < y`, `Z x < Z y`.
We seek to show `Z` is unique by the following argument: assume `Z' : B' -> |B'|` is a distinct isomorphism sharing the
same property. Then, there is `z :: B'` so that `Z z =/= Z' z`. Let `z' :: B'` be the value so that `Z' z' = Z z`.
Naturally, `z =/= z'`, so that either `z < z'` or `z' < z`. In the former case, `Z z < Z z'` but `Z' z < Z' z' = Z z`,
a contradiction. Analogous for the other case. As such, `Z` is unique, so that for `X', Y' : A -> B'`, there are unique
isomorphisms `X'', Y'' : A -> |B'|`, that is, `X'', Y'' : A -> A` so that `X'' = Z . X'` and `Y'' = Z . Y'`. As such,
`X''` and `Y''` have the property that for all `a, b :: A`, if `X a < X b`, `X'' a < X'' b`, and analogous for `Y`
and `Y''`.  We may then consider `X'', Y'' : |B'| -> |id |B'||` by isomorphism, and by analogy to `Z`, `X'' = Y''`, so
that `X = Y`.

1.9. An **Order Embedding's Complement**, given an order embedding `Emb : A -> B` with image `B'`, is the order
embedding on image `X`, where `x :: X` iff it is not the case that `x :: B'`. It is denoted `Comp Emb`.

2.1. A **Regime** is a monomorphism `R : X -> A` where `X :: N+`

2.2. A **Regime's Region Set**, given a regime `R : X -> A`, is denoted `Rgo R`, and it is defined as the subobject
of `X * A`, which we denote as `Rgo R <: X * A`, with the property that `(x, a) :: Rgo R` iff `R x = a`

2.3. A **Regime Inclusion** of two regimes `R1 : X -> A`, `R2 : Y -> A` is a monomorphism `RegInc : Rgo R1 -> Rgo R2`
whose projection `F : X -> Y` is a trivial order embedding on `X` and `Y`. The order embedding of a regime inclusion is
denoted `OrdEmb RegInc`.

2.4. The **Category of Dominions** `Dom` has as its objects regimes, and morphisms for `M, N :: Reg`, `F : M -> N`,
denoted **Consolidations**, are regime inclusions `RegInc : Z -> M` so that for `(m, z) :: Rgo Z`,
`(m', z') :: RegInc (m, z)`, we have `z :: z'`. Additionally, consolidations must fulfill the condition that the unique
`RegInc' : N -> M` so that `OrdEmb RecInc' = Comp OrdEmb RecInc` has the property that `(n, k) :: Rgo N`,
`(n', k') :: RegInc (n, k)`, `k <: k'`. 