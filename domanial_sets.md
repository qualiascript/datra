# Domanial Sets

## 1. Base definitions

1.1.1. The **conatural numbers** are the coproduct of the set of natural numbers with the singleton set containing the
set of natural numbers. We denote it `N+ = N + {N}`

1.1.2. A **universe** is the usual generalization of a Grothendieck Universe to any topos. We denote it `U`.

1.2.1. A **regime** is a morphism from a conatural number to a universe, `Re : X -> U`, `X :: N+`.

1.2.2. A **regime's order** is its origin, denoted `Ind Re`.

1.2.3. A **regime's size** is the cardinality of its order.

1.2.4. An **argument** is the image of an object in a regime's order under the regime

1.2.5. A **regime's argument set** is the collection of arguments of a regime.

1.2.6. A **region of a regime** is a pair consisting of an object in its order and its argument

1.2.7. A **regime's territory** is the coproduct of its regions, denoted `Ter Re` 

1.2.8. The **category of regimes** `Reg` consists of morphisms `f : a -> b` where `a` and `b` have the same size and
`a`'s territory is a subobject of `b`'s territory. Note that two regimes with the same territory are isomorphic, so
that regimes are determined by their territory up to isomorphism. Given any `a, b :: Reg`, if there is a morphism
`f : a -> b`, it is unique up to isomorphism.

1.2.9. A **collapsed region of a regime** is a region whose argument is isomorphic to `1`, that is, has a unique
inhabitant.

1.3.1. A **dominion** is the Yoneda embedding in `Reg` of a regime with no collapsed regions. The category of dominions
is denoted **Dom**, to be defined shortly.

1.3.2. A **regime's retreat morphism** is an order-preserving monomorphism `Retr : N+ -> Ind Re`, meaning a
monomorphism that preserves the limits of the territories's orders, which selects an object in a regime's order iff
the argument of the corresponding region is not collapsed.

1.3.2. The **retreat function** `Ret : Reg -> Dom` maps a regime to its canonical dominion, by sending it to the
composition of its retreat morphism with the regime. 

1.3.3. The **category of dominions** `Dom` has dominions as its objects. Given `X :: Dom`, `X = Yo X'` for some
`X' :: Reg`. Then, `x :: X` is a morphism in `Reg`, `x : x' -> X'`. let `Ret_X : X -> Dom` be the function that sends
each `x : x' -> X'` to `Ret x'`. Then, `hom_Dom(X, Y)` is defined as the fiber of `Ret_X` at `Y`. In other words, a
morphism from `X :: Dom` to `Y :: Dom` is a manner by which, by collapsing some of `X`'s territory, its retreat is `Y`.

1.3.4. Lemma: a morphism `X, Y :: Dom`, `f : X -> Y` exists if there is an order-preserving monomorphism
`ex : Ter Y -> Ter X`, sending each object of `Ter Y` to an object of `Ter X` it is a subobject of. We denote `ex` an
**expansion**. Proof sketch: this is induced by the composition of a retreat morphism with a regime morphism.

1.3.5. Given an expansion `ex : Ter Y -> Ter X`, the **new territory of the expansion** is the coproduct of the regions
of `X` whose fiber is uninhabited. We denote it `NewTer ex`

1.3.6. Lemma: Morphisms `f : X -> Y` with expansion `ex : Ter Y -> Ter X` are given by morphisms `co : 1 -> NewTer ex`.
We denote `co` as a **consolidation**. Overall, a dominion morphism `f : X -> Y` is given by an expansion along with a
suitable consolidation. Proof sketch: consolidations are the values of a regime that its retreat morphism forgets.

1.3.7. An **annexation** is a morphism in `Dom`, viewed as an expansion along with a suitable consolidation. Lemma:
up to isomorphism, annexations are given by consolidations. Proof sketch: given any consolidation, one can retrieve its
corresponding expansion by the values of the order of the territory not in the new territory.

1.3.8. A **reshuffling** is an annexation with consolidation isomorphic to `1`. As such, it is a morphism in `Dom`
between dominions with the same size. Lemma: reshufflings are unique up to isomorphic. Proof: applying (1.3.7).

1.3.9. The **category of predomanial sets** is the category of presheaves on `Dom`, denoted
`PreDomSet = [op Dom, Set]`. As `PreDomSet` is a category of presheaves, it is a topos.

1.4.1. Given a dominion, let a **region selection** be a monomorphism whose destination is the dominion's regions.

[give name to the condition]
1.4.2. Given a dominion and a region selection, let a **covering sieve** be the collection of inbound morphisms on the
dominion whose consolidation's new territory is a subobject of the region selection. Lemma: a dominion's Yoneda
embedding is a covering sieve. Proof: given by a region expansion that is an isomorphism.

1.4.3. Lemma: a dominion's covering sieves are stable under base change. Proof sketch: by pulling back on a region
selection under an annexation, one obtains another region selection.

1.4.4. Lemma: a dominion's covering sieves preserve the local character condition. Proof sketch: Given a region
selection `A`, if for another sieve `B`, on each pullback of `A`, the corresponding pullback of `B` covers, then
`B` is a region selection that `A` is a subobject of.

1.4.5. Lemma: The covering sieves of a dominion form a site. Proof: by (1.4.2 - 1.4.4)


[give name to the site]
1.4.6. A **domanial set** is a sheaf on the site induced by `Dom`, along with its covering sieves. It is an object of
the `DomSet` category, which is a topos as it is a category of sheaves.

## 2. Domanial Sets

2.1.1. Lemma: `Set` is a reflective subcategory of `DomSet`. Proof: given by the constant presheaves, which trivially
respects the sheaf condition.

2.1.2. As a result, unless stated otherwise, we will consider all categories to be enriched on `DomSet`.

2.1.3. The initial domanial set is `0`. The terminal domanial set is `1`. They are isomorphic to their value in `Set`.

2.1.4. The **representable domanial sets** are the Yoneda embeddings of dominions.

2.1.5. The **atomic domanial sets** are the Yoneda embeddings of dominions with size at most `1`.

2.1.6. **Representable Atomicity Lemma**: all representable domanial sets are coproducts of atomic domanial sets. Proof
sketch: by the sheaf condition, the coproduct of a collection of atomic domanial sets is a domanial set so that
morphisms towards one component are not isomorphic to morphisms towards another component, even if the components are
isomorphic. This is isomorphic to a dominion region.

2.1.7. Lemma: two representable domanial sets that have an isomorphism of argument sets are isomorphic. Proof: by
Representable Atomicity and the property that coproducts are commutative.

2.1.8. Lemma: all domanial sets are colimits over atomic domanial sets. Proof sketch: by the Density Theorem,
Representable Atomicity and domanial sets being a reflective subcategory of predomanial sets.

2.1.9. **Atomicity Lemma**: all domanial sets are coproducts over atomic domanial sets. Proof sketch: by the sheaf
condition, pushouts are the result of the creation of equivalence classes over the coproduct of the components. The
equivalence classes are themselves representable as coproducts. All colimits are combinations of coproducts and
pushouts.

2.2.1. An **order** is an object of the augmented simplex category, enriched on `DomSet`. Its elements are denoted
**order values**.

2.2.2. A **domanial family** is a set-theoretic set whose elements are domanial sets. The elements of a domanial family
are denoted its **components**. A **domanial family's territory** is the coproduct of its components.

2.2.3. A **domanial transformation** is a pair of domanial families, denoted the **domain** and **codomain**, whose
elements are denoted **indices** and **arguments** respectively. Additionally, it has a domanial morphism on each index
with origin in that index and target as an argument, denoted a **domanial arrow**. The domanial family of domanial
arrows of a domanial transformation is denoted an **arrow set**. A **domanial transformation's territory** is the
coproduct of its arrow set.

[NOTE: should be order preserving, instead of allowing reordering]

2.2.4. A **domanial map** is a domanial transformation, along with an order on the domain, or equivalently, an order on
its arrows. The **category of domanial maps**, `DomMap`, has as its objects domanial maps, and morphisms set-theoretic
surjective functions between the origin's arrows set and target's arrow set. A **domanial map's region set** consists
of the pairing of each arrow with its value in the order. Its elements are its **regions**. We denote the pair of an
origin region with the target region the domanial map morphism sends it to as a **region lift**. Each region lift
fulfills the condition that the origin arrow's argument is a subobject of the target arrow's argument, and the target
arrow's index is a subobject of the origin arrow's index. A domanial map morphism's **reordering** is a morphism
induced by the domanial map morphism's mapping of the order value of a region lift's origin to an order value in the
target. Lemma: Domanial map morphisms are fully determined by their reordering. Proof: trivial.

2.2.5. Lemma: given a domanial map morphism `f : a -> b`, `a`'s territory is a subobject of `b`'s territory.
Proof sketch: trivially the case on each arrow lift, and by atomicity, this is sufficient.

2.2.6. A **data map** is a domanial map whose order is included set-theoretically within `N+`. The **category of data
maps** `DataMap` is the full subcategory of domanial maps with this property. A **data map's regime** is obtained by
forgetting the map's domain, and as such there is a forgetful functor `F : CanDomMap -> Reg`.

2.2.7. An **identity map** is a data map whose arrow set has cardinality at most `1`, and whose unique domanial arrow is
an isomorphism. As such, am identity map's territory can be any domanial set. 

2.3.1. A **domanial set's atlas** is the domanial family of domanial maps whose territory is the given domanial set.

2.3.2. A **data atlas** is the subobject of an atlas consisting of its components that are data maps. As such, it is
always inhabited by the identity map.

2.3.3. A **disputed territory** of a domanial family is an inhabited pullback of the homset with origin `1` of each
component in a subset of the family.

2.3.4. A **predomanial sum** is the result of the free application of coproduct on domanial sets, lifted down to 
predomanial sets.

2.3.5. A **federalization** is a morphism from a predomanial set to the result of its sheafification, lifted down to
predomanial sets. A **trivial federalization** is a federalization equal to an isomorphism.

2.3.6. A **federation** is a domanial family whose predomanial sum of its components has a trivial federalization.
A **federation's territory** is the resulting domanial sum. Lemma: a domanial family is a federation iff it has
no disputed territory. Proof: by domanial set's sheaf condition.

2.3.7. A **chart** is a domanial family consisting of all domanial maps whose region sets are federations, and seen
as a federation, their territories are isomorphic to a given domanial set.

2.3.8. **Cartography Lemma**: all domanial sets have a chart that is their atlas. Proof: Given any two regions in a
region set, they are distinct at the order value, and as such, region sets are federations. Hence, by atomicity, all
charts are atlases. Any domanial set has at least one domanial map, given by its identity map. Therefore, a domanial
set's atlas is the chart of its identity map's territory.

2.4.1. A **data transformation map**, or **DaTra map**, is a subset of a data atlas. The category of DaTra maps is
`DaTraMap`, and a DaTra map morphism consists of a domanial morphism between territories, denoted the **morphism's
territory**, along with a set-theoretic function between domanial families, denoted a **reshuffling function**. A
**DaTra map's territory** is the territory of one of its components, as it is unique up to isomorphism.

2.4.2. The **DaTra map free functor** `DaTraMapFree : DomSet -> DaTraMap` maps any domanial set to the DaTra map with
cardinality `1` consisting of the given domanial set's identity map. Such a DaTra map is denoted an **identity DaTra
map**.

2.4.3. The **DaTra map forgetful functor** `DaTraMapForg: DaTraMap -> DomSet` maps a DaTra map to its territory.

2.4.4. Lemma: the DaTra map free functor is the left adjoint of the DaTra map forgetful functor. Proof: given
`X :: DomSet`, `Y :: DaTraMap`, `hom(DaTraMapFree X, Y) ~= hom(X, DaTraMapForg Y)`.

2.4.5. The **Expedition Comonad** `Expd : DaTraMap -> DaTraMap` is a functor defined as
`Expd = DaTraMapFree DaTraMapForg`. Given any DaTra map, the canonicity comonad yields an identity DaTra map with the
same territory. It is an idempotent comonad, so that for any `X :: DaTraMap`, `Expd Expd X = X`. Lemma: the full
subcategory of `DaTraMap` consisting of the image of its objects under `Expd` is isomorphic to `DomSet`. Proof: given
any morphism `f : Expd X -> Expd Y`, its reshuffling function is `id 1`, so that such morphisms are defined by their
territory. As `DaTraMapFree` embeds all domanial sets in `DaTra`, this is sufficient.