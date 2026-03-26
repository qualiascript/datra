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

1.4.2. The **category of predomanial sets** is the category of presheaves on `Dom`, denoted `PreDomSet = [op Dom, Set]`.
Lemma: `PreDomSet` is a topos. Proof: it is a category of presheaves.

## 2. Predomanial sets

2.1.1. A **representable predomanial set** is the Yoneda embedding of a dominion.

2.1.2. A **representable annexation** is an inhabitant of a representable predomanial set.

2.1.3. A **canonical predomanial set** is a representable annexation, viewed as including representable predomanial
sets through identity morphisms.

2.1.4. Lemma: all small sets are predomanial sets. Proof: the constant presheaves are predomanial sets.

2.1.5. The **empty predomanial set** `Em :: PreDomSet` is the Yoneda embedding of the empty dominion.

2.1.6. The **territory of a canonical predomanial set** `f : X -> Y` is the territory of `X` as a dominion. Note that
this is not a definition for the territory of any predomanial set.

2.1.7. An **inhabitant of a predomanial set** `X :: PreDomSet` is a morphism `f : Em -> X`. Lemma: If `X` is canonical,
`f` is an annexation whose expansion is empty, and as such the consolidation is exactly an inhabitant of `X`'s
territory. As such, if `X` is canonical `hom(Em, X) ~= Ter X`. Proof: Yoneda embeddings are full and faithful.

2.2.1. Lemma: All predomanial sets are colimits over the canonical predomanial sets. Proof: By the density theorem.

2.2.2. Lemma: All predomanial sets are formed by the free application of coproducts and pushouts on the canonical
domanial sets. Proof: all colimits can be formed in this manner.

2.2.3. A **predomanial sum** is the coproduct of canonical predomanial sets. Lemma: the coproduct of predomanial sums
is a predomanial sum. Proof sketch: for any `X :: PreDomSet`, `f : +DS -> X` is isomorphic to a family
`f_i : DS_i -> X`. If `DS_i` is canonical for all `i`, it is trivially a predomanial sum. Otherwise, `f_i : DS_i -> X`
is itself a family `f_i_j : DS_i_j -> X` where `f_i_j` are canonical, and as such forms a predomanial sum.

2.2.4. The **Atlas of a predomanial sum** is a morphism `Atl : +DS -> U` mapping each underlying canonical predomanial
set the predomanial sum comprises to its territory. Lemma: All predomanial sums have an atlas. Proof: trivial.

2.2.5. A **cartographic predomanial set** is a predomanial set that has an atlas. That is, it is a predomanial set
which is fully defined by its underlying territories, along with annexations from each territory in its origin to a
territory in its destination.

2.2.6. The **Cartography theorem** states that pushouts of cartographic predomanial sets are cartographic. As a
corollary, all predomanial sets are cartographic. Proof sketch: Given a collection of predomanial sets
`DS_i :: PreDomSet`, so that `DS_i : X -> Y_i`, their pushout is the predomanial set `&DS :: PreDomSet` along with a
collection of morphisms `&DS_i : Y_i -> &DS` with the universal property that for any `i`, `DS_i . &DS_i` is equal. As
canonical annexations are given by their consolidations, `DS_i : X -> Y_i` is given by consolidations on each territory.
In order for `&DS` to be minimal, on each `Ter`, its atlas is given the wide pushout of `Ter` with the consolidations
of all `DS_i` on `Ter`. Then, by the Density Theorem, all predomanial sets have an atlas.

2.3.1. An **indexed atlas** of a predomanial set is a monomorphism `IAtl : N+ -> U` mapping to the underlying
territories of the atlas. As such, it is a precomposition with a predomanial set's atlas, originating in the conatural
numbers. Note that given a predomanial set, it always has an indexed atlas, but it is not necessarily unique.

2.3.2. An **Atlas region** is the product of a predomanial set's territory with its fiber in a canonical indexed atlas,
treated as a singleton set containing a conatural number.

2.3.3. A **disputed territory** is the inhabited fiber product of two territories of an indexed atlas with distinct
indexing. As such, it is the inhabited intersection of two territories. 

2.3.3. A **federalization** of a predomanial set is a predomanial set whose territories are its atlas regions under
some indexed atlas. Lemma: a federalized predomanial set has no disputed territories. Proof: imposed by the
Atlas indexing being monic, as each territory is distinct at the indexing of the atlas regions.

2.3.4. Lemma: the federalization of a predomanial set with no disputed territories is isomorphic to the original
predomanial set. Proof sketch: the atlas indexing is uniquely determined on each inbound morphism.

## 3. Domanial Sets

3.1.1. Given a dominion, let a **region selection** be a monomorphism whose destination is the dominion's regions.

3.1.2. Given a dominion and a region selection, let a **covering sieve** be the collection of inbound morphisms on the
dominion whose consolidation's new territory is a subobject of the region selection. Lemma: a dominion's Yoneda
embedding is a covering sieve. Proof: given by a region expansion that is an isomorphism.

3.1.3. Lemma: a dominion's covering sieves are stable under base change. Proof sketch: by pulling back on a region
selection under an annexation, one obtains another region selection.

3.1.4. Lemma: a dominion's covering sieves preserve the local character condition. Proof sketch: Given a region
selection `A`, if for another sieve `B`, on each pullback of `A`, the corresponding pullback of `B` covers, then
`B` is a region selection that `A` is a subobject of.

3.1.5. Lemma: The covering sieves of a dominion form a site. Proof: by 3.1.2 - 3.1.4.

3.2.1. A **domanial set** is a sheaf on the site induced by `Dom`, along with its covering sieves. It is an object of
the `DomSet` topos.

3.2.2. **Federalization lemma**: the coproduct of domanial set is their federalization. Proof sketch: domanial sets are
cartographic and have no disputed territory, as each matching family has a unique amalgamation. As such, federalization
is the result of sheafification of the predomanial sum. Hence, we consider a federalization to be a morphism in the
category of predomanial sets. 

3.2.3. A **serene domanial set** is a domanial set that is isomorphic to the predomanial sum of its components. Viewed
as a predomanial set, a serene domanial set's federalization is the identity morphism, which we refer to as a **trivial
federalization**, and as such it has no disputed territories.

3.3.1. Given a collection of domanial sets `DS`, we denote its coproduct, referred to as its **federalization** or
**domanial sum**, as `+DS`.

3.3.2. Given a collection of domanial sets `DS`, their product `*DS`, denoted a **domanial product**, is the domanial
set with the universal property that a morphism `f: x -> *DS` is a collection of morphisms `f_i : x -> DS_i` for all
`i`. Cartographically, its territories are the products freely generated on each inhabitant of a section of the family
of atlases of its underlying domanial sets, that is, a collection of territories.

3.3.4. Given a collection of domanial sets `DS` with the same target, that is, `DS_i : X_i -> Y`, their pullback,
denoted `<>DS`, is the universal object with the property that, for each projection `p_i : <>DS -> X_i`, the composition
`p_i . DS_i` is equal. Cartographically, the pullback is the domanial set whose territories are given by the pullback
of all annexations with origin in one of the atlases of some `X_i`, and target as a given territory of `Y`. We refer to
it as a **domanial intersection**.

3.3.5. Given a pullback whose target has an atlas with exactly one territory, it is the domanial set with one territory
whose consolidation is the pushout of all consolidations, or `0` if such a domanial set does not exist. By 
federalization, any pullback can be calculated territory-wise using this method. Note that if any territory is `0`, so
is the overall pullback.

3.3.6. Given a collection of domanial sets `DS` with the same origin, that is, `DS_i : X -> Y_i`, their pushout,
denoted `&DS`, is denoted the **domanial union**. It is calculated territory-wise by 2.2.6, as the wide pushout of each
territory along with their consolidations. Lemma: Given one territory and a collection of consolidations, the
annexation at this territory is given by a morphism from the territory to a subobject of the federalization of the
annexation targets. We will come back for a full definition of domanial unions once we explore the subobject classifier
of `DomSet`. Proof sketch: the coproduct case occurs when all consolidations are distinct on each region.

3.3.7. Lemma: `Set` is a reflective subcategory of `DomSet`. Proof: the constant presheaves in `DomSet` trivially
respect the sheaf condition, as all amalgamations are unique due to there only being one value in the presheaf at any
point. From this point onwards, let us consider `DomSet` to be a category enriched over `DomSet`, which we refer to as
**hereditary domanial sets**. As such, the territories of domanial sets are themselves domanial sets.

3.4.1. A representable domanial set is, by definition, given by an indexed territory. If the indexing is finite, this
can be denoted, in full, as follows: at each indexing `i`, write `i of Ter_i` for the region at that index, delimitated
by commas, all enclosed by parentheses. For instance: `(0 of N, 1 of N * N)`. In fact, as the indexing is inferrable,
this can be simplified further to `(N, N * N)`, however it is useful to explicitly denote the indexing in some cases.

3.4.2. A canonical domanial set has in addition consolidation information. Without loss of generality, one can indicate
the consolidations at each region by writing `:= v`, where `v` is the value picked by the consolidation. For instance,
`(0 of N := 2, 1 of N * N)` denotes a canonical domanial set. Semantically, this is a **partial map**, and in fact,
all domanial sets are collections of partial maps respecting the sheaf condition, i.e. no disputed territory. By
another perspective, since federalization yields another partial map, **all domanial sets are partial maps**.

3.4.3. Each of the operations of domanial sum `+DS`, domanial product `*DS`, domanial union `&DS` and domanial
intersection `<>DS`, can also be denoted infix when applied to two domanial sets, e.g. `A + B`. Furthermore, each of
these operations is associative, and can be calculated for a finite number of objects by repeated application. As such,
the infix notation acts as the canonical form over finite collections domanial sets. Over infinite collections, the
prefix form may also be used.

3.4.4. Federalization may be denoted by introducing an atlas indexing, however it is important to note that all
indexings produce isomorphic domanial sets. We may deliniate different territories as `|` and indicate the indexing
using the `of` keyword, so that `A + B` can be denoted `0 of A | 1 of B`, which is isomorphic to `0 of B | 1 of A`.
We may also simplify it to `A | B`, isomorphic to `B | A`. We denote an **indexed domanial set** as a domanial set
along with a canonical atlas indexing, which can be constructed using the `|` operator. As such, serene domanial sets
are exactly the domanial sets that do not require an explicit indexing in order to apply to some value.

3.4.5. Given a collection of domanial sets, let us denote federalization in another manner: as the full denotation of
each partial map, separated by `,` and enclosed in `{}`. For instance, if `A = (N)`, `B = (N * N)`, denote `A + B` as
`{N, N * N}`. We have that `{N, N * N} = {N * N, N}`. By extension, all atlas indexings are isomorphic, and the
collection of atlas indexings for a federalization of `K` objects is exactly the symmetry group with cardinality `K`.
As such, a federalized domanial set is alternatively a **partial map with variable argument order**, and if it is
serene, it is a partial map with variable argument order that can be automatically pattern-matched to any input value.
