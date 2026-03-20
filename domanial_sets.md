# Domanial Sets

## 1. Base definitions

1.1.1. The **conatural numbers** are the coproduct of the set of natural numbers with the singleton set containing the
set of natural numbers. We denote it `N+ = N + {N}`

1.1.2. A **universe** is the usual generalization of a Grothendieck Universe to any topos. We denote it `U`.

1.2.1. A **regime** is an monomorphism `Re : N+ -> U`

1.2.2. A **regime's indexing** is its origin, denoted `Ind Re`.

1.2.3. A **regime's size** is the cardinality of its indexing.

1.2.4. An **argument** is the image of an object in a regime's indexing under the regime

1.2.5. A **region of a regime** is a pair consisting of an object in its indexing and its argument

1.2.6. A **regime's territory** is the product of its regions, denoted `Ter Re` 

1.2.7. The **category of regimes** `Reg` consists of morphisms `f : a -> b` where `a` and `b` have the same size and
`a`'s territory is a subobject of `b`'s territory. Note that two regimes with the same territory are isomorphic, so
that regimes are determined by their territory up to isomorphism. Given any `a, b :: Reg`, if there is a morphism
`f : a -> b`, it is unique up to isomorphism.

1.2.8. A **collapsed region of a regime** is a region whose argument is isomorphic to `1`, that is, has a unique
inhabitant.

1.2.9. An **order-preserving morphism between territories** preserves the limits of the territories' indexings, viewed
as a poset ordered by set inclusion.

1.3.1. A **dominion** is the Yoneda embedding in `Reg` of a regime with no collapsed regions. The category of dominions
is denoted **Dom**, to be defined shortly.

1.3.2. A **regime's retreat morphism** is an order-preserving monomorphism `Retr : N+ -> Ind Re` which selects an
object in a regime's indexing iff the argument of the corresponding region is not collapsed.

1.3.2. The **retreat function** `Ret : Reg -> Dom` maps a regime to its canonical dominion, by sending it to the
composition of its retreat morphism with the regime. 

1.3.3. The **category of dominions** `Dom` has dominions as its objects. Given `X :: Dom`, `X = Yo X'` for some
`X' :: Reg`. Then, `x :: X` is a morphism in `Reg`, `x : x' -> X'`. let `Ret_X : X -> Dom` be the function that sends
each `x : x' -> X'` to `Ret x'`. Then, `hom_Dom(X, Y)` is defined as the fiber of `Ret_X` at `Y`. In other words, a
morphism from `X :: Dom` to `Y :: Dom` is a manner by which, by collapsing some of `X`'s territory, its retreat is `Y`.

1.3.4. Lemma: a morphism `X, Y :: Dom`, `f : X -> Y` exists if there is an order-preserving monomorphism
`ex : Ter Y -> Ter X`, sending each object of `Ter Y` to an object of `Ter X` it is a subobject of. We denote `ex` an
**expansion**. Proof sketch: this is induced by the composition of a retreat morphism with a regime morphism.

1.3.5. Given an expansion `ex : Ter Y -> Ter X`, the **new territory of the expansion** is the product of the regions
of `X` whose fiber is uninhabited. We denote it `NewTer ex`

1.3.6. Lemma: Morphisms `f : X -> Y` with expansion `ex : Ter Y -> Ter X` are given by morphisms `co : 1 -> NewTer ex`.
We denote `co` as a **consolidation**. Overall, a dominion morphism `f : X -> Y` is given by an expansion along with a
suitable consolidation. Proof sketch: consolidations are the values of a regime that its retreat morphism forgets.

1.3.7. An **annexation** is a morphism in `Dom`, viewed as an expansion along with a suitable consolidation. Lemma:
up to isomorphism, annexations are given by consolidations. Proof sketch: given any consolidation, one can retrieve its
corresponding expansion by the indexing of the territory not in the new territory.

1.3.8. A **reshuffling** is an annexation with consolidation isomorphic to `1`. As such, it is a morphism in `Dom`
between dominions with the same size. Lemma: reshufflings are unique up to isomorphic. Proof: applying (1.3.7).

1.3.9. The **empty dominion** is the weakly terminal object in `Dom`. It is the unique dominion with size `0`, and as
such it is isomorphic to `1`.

1.4.1. The **category of codominions** is the opposite category of `Dom`, denoted `CoDom`. Its objects are
**codominions**.

1.4.2. The **category of domanial sets** is the category of presheaves on `Dom`, denoted `DomSet = [op Dom, Set]`. The
**category of codomanial sets** is the category of copresheaves on `Dom`, or alternatively the category of presheaves
on `CoDom`, denoted `CoDomSet = [Dom, op Set]`.

1.4.3. Lemma: `DomSet` and `CoDomSet` are topoi. Proof: `DomSet` and `CoDomSet` are categories of presheaves, and all
categories of presheaves are topoi.

## 2. Domanial Sets

2.1.1. A **representable domanial set** is the Yoneda embedding of a dominion.

2.1.2. A **representable annexation** is an inhabitant of a representable domanial set.

2.1.3. A **canonical domanial set** is a representable annexation, viewed as including representable domanial sets
through identity morphisms.

2.1.4. Lemma: all small sets are domanial sets. Proof: the constant presheaves are domanial sets.

2.1.5. A **hereditary category of dominions** is a category of dominions enriched on domanial sets. Its objects are
hereditary dominions. A **hereditary domanial set** is a presheaf on a hereditary category of dominions. We will
henceforth assume dominions and domanial sets are hereditary unless stated otherwise.

2.1.6. The **empty domanial set** `Em :: DomSet` is the Yoneda embedding of the empty dominion.

2.1.7. The **territory of a canonical domanial set** `f : X -> Y` is the territory of `X` as a dominion. Note that this
is not a definition for the territory of any domanial set.

2.1.8. An **inhabitant of a domanial set** `X :: DomSet` is a morphism `f : Em -> X`. Lemma: If `X` is canonical, `f`
is an annexation whose expansion is empty, and as such the consolidation is exactly an inhabitant of `X`'s territory.
As such, if `X` is canonical `hom(Em, X) ~= Ter X`. Proof: Yoneda embeddings are full and faithful.

2.2.1. Lemma: All domanial sets are colimits over the canonical domanial sets. Proof: By the density theorem.

2.2.2. Lemma: All domanial sets are formed by the free application coproducts and pushouts on the canonical domanial
sets. Proof: all colimits can be formed in this manner.

2.2.3. A **domanial sum** is the coproduct of canonical domanial sets. Lemma: the coproduct of domanial sums is a
domanial sum. Proof sketch: for any `X :: DomSet`, `f : +DS -> X` is isomorphic to a family `f_i : DS_i -> X`. If
`DS_i` is canonical for all `i`, it is trivially a domanial sum. Otherwise, `f_i : DS_i -> X` is itself a family
`f_i_j : DS_i_j -> X` where `f_i_j` are canonical, and as such forms a domanial sum.

2.2.4. The **Atlas of a domanial sum** is a morphism `Atl : +DS -> U` mapping each underlying canonical domanial set
the domanial sum comprises to its territory. Lemma: All domanial sums have an atlas. Proof: trivial.

2.2.5. A **cartographic domanial set** is a domanial set that has an atlas. That is, it is a domanial set which is
fully defined by its underlying territories, along with annexations from each territory in its origin to a territory
in its destination.

2.2.6. The **Cartography theorem** states that pushouts of cartographic domanial sets are cartographic. As a corollary,
all domanial sets are cartographic. Proof sketch: Given a collection of domanial sets `DS_i :: DomSet`, so that
`DS_i : X -> Y_i`, their pushout is the domanial set `&DS :: DomSet` along with a collection of morphisms
`&DS_i : Y_i -> &DS` with the universal property that for any `i`, `DS_i . &DS_i` is equal. As canonical annexations
are given by their consolidations, `DS_i : X -> Y_i` is given by consolidations on each territory. In order for `&DS`
to be minimal, on each `Ter`, its atlas is given the wide pushout of `Ter` with the consolidations of all `DS_i` on
`Ter`. Then, by the Density Theorem, all domanial sets have an atlas.

2.3.1. A **disputed territory** of an atlas is defined as follows: for `D :: DomSet`, `A = Atl Dom`, `i, j :: FinSet`,
`i` distinct from `j`, a disputed territory is an inhabited pullback of `[1, A i]` and `[1, A j]`.

2.3.2. A **serene domanial set** is a domanial set with no disputed territories. As such, a serene domanial set has the
property that the territories of its atlas are pairwise disjoint. Lemma: given a coherent domanial set `X :: DomSet`,
`hom(Em, X)` is isomorphic to the pushout of `hom(1, Ter)` for each `Ter :: Atl X`. Proof: as the territories are 
pairwise disjoint, the pushout is isomorphic to the coproduct of territories, which forms the inhabitants of `X`.

2.3.3. The **Separation Lemma** states that, given two domanial sets `a, b :: DomSet` and a morphism `f : a -> b`,
if `b` is serene, `f` is fully determined by a collection of consolidations on each of the territories of `Atl a`,
where each consolidation is valid only for a unique territory of `Atl b`. Proof: trivial as `b` is serene.

2.3.4. Lemma: if `f : x -> y` is a domanial set, if `x` is serene, so is `f`. Proof: trivial.

2.3.5. A **strongly serene domanial set** is a serene domanial set whose target is serene. Lemma: if `y` is serene,
domanial set `f : x -> y` is strongly serene. Proof: separation is preserved.

2.4.1. Given a collection of domanial sets `DS`, their product `*DS` is the domanial set with the universal property
that a morphism `f: x -> *DS` is a collection of morphisms `f_i : x -> DS_i` for all `i`. Cartographically, its
territories are the products freely generated on each inhabitant of a section of the family of atlases of its
underlying domanial sets, that is, a collection of territories. Lemma: The product of serene domanial sets is serene.
Proof sketch: this can be seen as a consequence of products commuting with coproducts when atomic.

2.4.2. Given a collection of domanial sets `DS` with the same target, that is, `DS_i : X_i -> Y`, their pullback,
denoted `<>DS`, is the universal object with the property that, for each projection `p_i : <>DS -> X_i`, the composition
`p_i . DS_i` is equal. A **serene pullback** is a pullback of strongly serene morphisms.

2.4.3. Lemma: All serene pullbacks are given cartographically as the domanial set whose territories are given by the
pullback of all annexations with origin in one of the atlases of the origin of a morphism the pullback is calculated
on, and target as a given territory of the pullback's target. Proof sketch: by separation.

2.4.4. Lemma: given a serene pullback whose target has an atlas with exactly one territory, it is the domanial set
with one territory whose consolidation is the pushout of all consolidations, or `0` if such a domanial set does not
exist. Proof sketch: by separation.
