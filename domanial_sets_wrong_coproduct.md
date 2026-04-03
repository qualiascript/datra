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

1.3.9. The **category of predomanial sets** is the category of presheaves on `Dom`, denoted `PreDomSet`. As `PreDomSet`
is a category of presheaves, it is a topos.

1.4.1. Given a dominion, let a **region selection** be a monomorphism whose destination is the dominion's regions.

1.4.2. The **serenity axiom** states that a covering sieve on a dominion is a collection of inbound morphisms on the
dominion whose consolidation's new territory is a subobject of a region selection. Lemma: the maximal sieve is a
covering sieve. Proof: given by a region expansion that is an isomorphism.

1.4.3. Lemma: a dominion's covering sieves are stable under base change. Proof sketch: by pulling back on a region
selection under an annexation, one obtains another region selection.

1.4.4. Lemma: a dominion's covering sieves preserve the local character condition. Proof sketch: Given a region
selection `A`, if for another sieve `B`, on each pullback of `A`, the corresponding pullback of `B` covers, then
`B` is a region selection that `A` is a subobject of.

1.4.5. Lemma: The covering sieves of a dominion form a site, denoted the **Serene Domanial Site** `SerDom`. Proof:
by (1.4.2 - 1.4.4)

1.4.6. A **domanial set** is a sheaf on `SerDom`. It is an object of the `DomSet` category, which is a topos as it is
a category of sheaves.

## 2. Domanial Sets

2.1.1. Lemma: `Set` is a reflective subcategory of `DomSet`. Proof: given by the constant presheaves, which trivially
respects the sheaf condition.

2.1.2. As a result, unless stated otherwise, we will consider all categories in section 2 to be enriched on `DomSet`.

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
coproduct of its arrow set. A **domanial transformation's cardinality** is the cardinality of its arrow set.

2.2.4. A **domanial map** is a domanial transformation, along with an order on the domain, or equivalently, an order on
its arrows. Its **region set** is the domanial family composed of the arrows in the domanial transformation, along with
their order. Elements of the region set are denoted **regions**. A **canonical domanial map** is a domanial map whose
order is set-theoretically included in `N+`.

2.2.5. The **category of atlases** `Atl` has as its objects canonical domanial maps, and a morphism between atlases is a
surjective function on region sets denoted an **incorporation**. Incorporations preserve all limits of the origin
atlas's order in the target atlas's order. Additionally, each incorporation has the requirement that each arrow in the
target's arrow set is a subobject of the coproduct of its fibers under the incorporation. Lemma: a subobject of the
coproduct of an arrow set is a subobject of each arrow. Furthermore, a subobject of an arrow, seen as a domanial
morphism, is a domanial morphism whose origin is a subobject of the arrow's origin, and the original arrow's target
is a subobject of its target. Proof: by atomicity.

2.3.1. A **pagination** is a morphism `Pag : X -> 2 ^ Y`, with `X :: N+` denoted its **cardinality** and `Y :: N+`
denoted its **page count**, fulfilling the following conditions: for any `x :: X`, `Pag x` is inhabited. For any
`y :: Y`, there is a unique `x :: X` so that `y :: Pag x`. For any `a, b :: X`, `b' :: Pag b`, for any `a' :: Y` so
that `a' < b'`, if `a' :: Pag a`, then `a <= b`. The **folio** of a pagination `Pag : X -> 2 ^ Y` is the
epimorphism `Fol : Y -> X` sending each `y :: Y` to the unique value `x :: X` so that `y :: Pag x`.

2.3.2. The **pagination of an incorporation** is the pagination `Pag : X -> 2 ^ Y` whose page count is the cardinality
of the origin atlas and whose domain is the cardinality of the target atlas, and whose folio is the incorporation's
action on the origin order. Lemma: all incorporations have a unique pagination. Proof sketch: trivial as incorporations
are surjective and preserve order.

2.3.3. An **admitted order of an incorporation** whose pagination has domain `X` and page count `Y` is an order on `Y`
so that, by sending each `y :: Pag x` for any `x :: X` to its order value, the induced morphism is its folio.
Trivially, all incorporations have an admitted order given by the order sending each value to itself, denoted a
**trivial order**. 

2.3.4. A **chart** of size `X :: N+` is a set whose elements are orders of cardinality `X`. Furthermore, all charts
contain the order that for any element, the order value is the given element, denoted the **trivial order**. The chart
of size `X` containing one order is denoted the **trivial chart**. The chart of size `X` containing all orders of
cardinality `X` is denoted the **complete chart**.

2.3.5. An **admitted order of a pagination** is an order that is admitted by an incorporation with its pagination.
An **admitted chart of a pagination** is a chart so that the pagination admits all orders of the chart.

2.3.6. The **minimal pagination** of a chart is a pagination that admits the chart with the following property: let
`MinPag` be the minimal pagination and `OthPag` be a distinct pagination that admits the chart. Let `y :: N+` be the
largest value so that for all `x :: N+`, `x < y`, `MinPag x` and `OthPag x` are isomorphic. Then, `MinPag y` has
strictly smaller cardinality than `OthPag y`.

2.3.7. A **fitting chart** of an atlas is a chart whose size is the cardinality of the atlas.

2.4.1. The **cartography axiom** states that, given an atlas, a covering sieve is the collections of incorporations
that admit a fitting chart. Lemma: the trivial chart is a maximal sieve. Proof: given any pagination, the trivial
order sends each element to itself.

2.4.2. Lemma: the covering sieves of an atlas are stable under base change. Proof sketch: trivial orders are preserved.

2.4.3. Lemma: the covering sieves of an atlas preserve local character. Proof sketch: let `X` be a chart and `B` be a
sieve that covers all morphisms covered by `X` under pullback. At the minimal pagination, `X` admits all orders, and
since `B` covers the minimal pagination, it is a chart at that morphism. Thus, its behavior globally is determined by
its behavior at the minimal pagination, so that `B` is a chart.

2.4.4. Lemma: The covering sieves of an atlas form a site, denoted the **Cartographic Atlas site** `CartoAtl`, Proof:
by (2.4.1 - 2.4.3)

2.4.5. A **Data Transformation set**, or **DaTra set**, is a sheaf on `CartoAtl`. It is an object of the `DaTra` topos.

## 3. DaTra Maps

3.1.1. A **coalition** is a representable DaTra map with cardinality `1`. Lemma: every DaTra map has a unique coalition
with the same territory. Hence, we refer to the map as being part of the coalition. Proof: given by the complete chart.

3.1.2. The **DaTra free functor** `DaTraFree : DomSet -> DaTra` maps each domanial set to the unique DaTra coalition
with the domanial set as its territory. The **DaTra forgetful functor** `DaTraForget : DaTra -> DomSet` maps each
DaTra map to its territory. Lemma: `DaTraFree` is left adjoint of `DaTraForget`. Proof: given `X :: DomSet`,
`Y :: DaTraMap`, `hom(DaTraFree X, Y) ~= hom(X, DaTraForget Y)`.

3.1.3. Lemma: the pair of `DaTraFree` and `DaTraForget` form a geometric morphism. Proof: trivially, `DaTraFree`
preserves all limits.

3.1.4. The **coalizing comonad** `Coa : DaTra -> DaTra` is defined as `Coa = DaTraFree DaTraForget`. Given any DaTra
map, the coalizing comonad sends it to its coalition. Lemma: the coalizing comonad is idempotent. Proof: trivial.

3.1.5. Since every domanial set has a canonical inclusion to a DaTra map, we will consider `DaTra`, and in fact, all 
categories to be enriched on `DaTra` going forward unless specified otherwise.

[needs rework from this point: coproduct definition is wrong!]

3.1.6. Repagination Lemma: the action of an atlas on a DaTra map is fully determined by the minimal pagination, which,
by contravariance, for `f : x -> y`, it is a pagination with the cardinality of `x` and the page count of `y`'s
cardinality. As such, DaTra morphisms are fully determined by a monomorphism with domain as the cardinality of `x`
whose images are sets so that the coproduct of its element's coalitions is a subobject of the arrow at that fiber's
coalition. We denote this monomorphism as a **repagination**. Proof: by the local character condition.

3.1.7. Given `a, b :: DaTra`, their coproduct in DaTra is the coalition of the DaTra map with cardinality `2` and
`id a` and `id b` as its arrows. Proof: by repagination and commutativity of coproducts.

3.1.8. Representation Lemma: All DaTra maps have the cardinality of their arrow set as a conatural number. As such, all
DaTra maps are representables of `Atl` enriched on `DaTra`. Proof: all DaTra maps are constructed as finite colimits of
representables, by the Density Theorem. As such, it is sufficient to consider the case of binary coproducts and binary
pushouts. For coproducts, their cardinality is `1`. For pushouts, they can be calculated on each region pair at every
order value, which is a subobject of the coproduct of the arrows. This is sufficient.

3.1.9. The **expansion** of a coalition, given a repagination of arbitrary cardinality, is the subobject of the 
coalition whose cardinality is the cardinality of the pagination and whose arrows are the coproducts of each image's
elements, ordered by their fibers. If it exists, it is unique up to isomorphism.



3.2.1. A **DaTra literal** is a DaTra map whose cardinality is a subobject of `N`. A **DaTra sequence** is a DaTra map
whose cardinality is `N`.

3.2.2. A **DaTra enumeration** is a DaTra map with the property that all indices of the map are isomorphic to `1`.

3.2.3. A **DaTra map's size** is the cardinality of an enumeration with the same coalition. By atomicity, any such
enumeration has the same cardinality. A DaTra map that has no size is denoted a **galaxy**, and by convention, we
denote its size as the **galactic size**. As such, the size of any DaTra map is an object of `N+ + {Gal}`, where
`Gal` is an object that represents a galactic size.

3.2.4. The **domanial sum** of two DaTra maps is coproduct of their coalitions. It is denoted by the `+` operator, as
`A + B`. More generally, domanial sums are defined on any collection of DaTra maps.

3.2.5. A **folio pattern** is an epimorphism `Fol : N+ -> N+` with the property that for `a, b :: N+`, if `a < b`,
`Fol a <= Fol b`. A **DaTra folio** is the result of precomposing a folio pattern with a monomorphism, denoted a
**reindexing**, followed by a composition with an order-preserving isomorphism into a conatural number, which is
uniquely determined. Lemma: A DaTra folio whose reindexing has as domain the conatural numbers is a folio in the
previously defined sense. Proof sketch: by constructing its associated pagination, which exists as order is preserved.

3.2.6. The **vertical pattern** of cardinality `K` is the epimorphism `Vert : N+ -> N+` whose pagination has
cardinality `K` on all objects in its image. A **vertical folio** is a folio induced by a reindexing on the vertical
pattern.

3.2.7. An **ordered set** is a DaTra map whose arrows are isomorphisms. An **element of an ordered set** is one of
the arrows, seen as a DaTra map. A **literal ordered set** is an ordered set that is a DaTra literal.

3.2.8. The **vertical sum** is defined on literal ordered sets. Let `K` be the cardinality of the ordered set. Then,
it is the vertical repagination of cardinality `K` on the domanial sum of the ordered set's elements, induced by a
reindexing whose domain is all the arrows of each arrow of the literal, seen as a Datra map. Specifically, on the
arrow at order value `y` of the map at order value `x`, the reindexing sends it to `y * K + x`. The **binary vertical
sum** is defined on two DaTra maps, and is denoted by the operator `|`, as `A | B`. The `K`-ary vertical sum is denoted
by `K` maps, separated by `K - 1` `|` symbols.

3.2.9. The **folio sum** is defined on an ordered set of DaTra maps and a folio pattern, paired with a reindexing whose
domanial sum of its domain is equal to the coalizing of the ordered collection. It is the repagination induced by the
folio pattern and the monomorphism. As such, a vertical sum is a specific case of a folio sum. A **trivial folio sum**
is defined on the vertical folio with cardinality `1`.

3.2.10. The **prime folio sum** is a trivial folio sum, sending the `k`-th arrow of the `n`-th map to `(P n) ^ k`,
where `P n` is the `n`-th prime number. It is of theoretical interest, as it is able to order all arrows of a DaTra
sequence comprised of DaTra sequences.

3.2.11. The **sequential sum** of an ordered set is the trivial folio sum on the reindexing sending each arrow to
its order value. In particular, the **binary sequential sum** is applied on an ordered set of cardinality `2`.
It is denoted using the `;` operator, as `A ; B`. Lemma: sequential sums are associative. Proof: trivial by order
preservation.

3.2.12. The **horizontal sum**, or **concatenation**, of a DaTra literal `A` and a DaTra map `B` is the
order-preserving repagination of their sequential sum with codomain as the coproduct of their cardinalities. It is
denoted as the `,` operator, as `A , B`. Lemma: horizontal sums are associative. Proof: trivial by order preservation.

3.3.1. The **DaTra arrow set** of a DaTra map is the ordered family whose element at order `k` is the DaTra map's 
arrow at order `k`. As such, it is a translation of the arrow set to DaTra maps. As such, this is the sense in which
we will refer to arrow sets from now on.

3.3.2. A **DaTra reshuffling** is an operation defined on a DaTra map, an isomorphism on its cardinality denoted a
**reordering**, and a repagination. It is obtained by coalizing the map and then expanding on the repagination
precomposed with the composition of its arrow set and the reordering, denoted a **remapping**. If the reordering sends
each object to itself, denoted a **trivial reordering**, the reshuffling is denoted a **contraction**. 
