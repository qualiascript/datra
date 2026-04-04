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

2.1.6. **Weak Domanial Atomicity Lemma**: all representable domanial sets are coproducts of atomic domanial sets. Proof
sketch: by the sheaf condition, the coproduct of a collection of atomic domanial sets is a domanial set so that
morphisms towards one component are not isomorphic to morphisms towards another component, even if the components are
isomorphic. This is isomorphic to a dominion region.

2.1.7. Lemma: two representable domanial sets that have an isomorphism of argument sets are isomorphic. Proof: by
Weak Domanial Atomicity and the property that coproducts are commutative.

2.1.8. Lemma: all domanial sets are colimits over atomic domanial sets. Proof sketch: by the Density Theorem,
Weak Domanial Atomicity and domanial sets being a reflective subcategory of predomanial sets.

2.1.9. **Domanial Atomicity Lemma**: all domanial sets are coproducts over atomic domanial sets. Proof sketch: by the
sheaf condition, pushouts are the result of the creation of equivalence classes over the coproduct of the components.
The equivalence classes are themselves representable as coproducts. All colimits are combinations of coproducts and
pushouts.

2.2.1. An **order** is an object of the augmented simplex category, enriched on `DomSet`. Its elements are denoted
**order values**.

2.2.2. A **federalization** is a predomanial set at a constant presheaf, paired with the predomanial set that is the
result of lifting down the given predomanial set's sheafification to predomanial sets. A **trivial federalization**
is a federalization where the paired presheaves are isomorphic, in which case the constant presheaf, viewed as a set,
is denoted a **federation**. Lemma: federations are the sets whose elements are pairwise disjoint, denoted the
**serenity condition** . Proof: by the sheaf condition.

2.2.3. A **domanial family** is a set-theoretic set whose elements are domanial sets. The elements of a domanial family
are denoted its **components**. A **domanial family's territory** is the coproduct of its components.

2.2.4. A **domanial transformation** is a pair of domanial families, denoted the **domain** and **codomain**, whose
elements are denoted **indices** and **arguments** respectively. Additionally, it has a domanial morphism on each index
with origin in that index and target as an argument, denoted a **domanial arrow**. The domanial family of domanial
arrows of a domanial transformation is denoted an **arrow set**. A **domanial transformation's territory** is the
coproduct of its arrow set. A **domanial transformation's cardinality** is the cardinality of its arrow set.

2.2.5. A **domanial map** is a domanial transformation, along with an order on the domain, or equivalently, an order on
its arrows. Its **region set** is the domanial family composed of the arrows in the domanial transformation, along with
their order. Elements of the region set are denoted **regions**. A **canonical domanial map** is a domanial map whose
order is set-theoretically included in `N+`.

2.2.6. The **category of atlases** `Atl` has as its objects canonical domanial maps, and a morphism between atlases is
a surjective function on region sets denoted an **incorporation**. Incorporations preserve all limits of the origin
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

## 3. DaTra Sets

3.1.1. A **coalition** is a representable DaTra set with cardinality `1`. Lemma: every DaTra set has a unique coalition
with the same territory. Hence, we refer to the set as being part of the coalition. Proof: given by the complete chart.

3.1.2. The **DaTra free functor** `DaTraFree : DomSet -> DaTra` sends each domanial set to the unique DaTra coalition
with the domanial set as its territory. The **DaTra forgetful functor** `DaTraForget : DaTra -> DomSet` sends each
DaTra set to its territory. Lemma: `DaTraFree` is left adjoint of `DaTraForget`. Proof: given `X :: DomSet`,
`Y :: DaTra`, `hom(DaTraFree X, Y) ~= hom(X, DaTraForget Y)`.

3.1.3. Lemma: the pair of `DaTraFree` and `DaTraForget` form a geometric morphism. Proof: trivially, `DaTraFree`
preserves all limits.

3.1.4. The **coalizing comonad** `Coa : DaTra -> DaTra` is defined as `Coa = DaTraFree DaTraForget`. Given any DaTra
set, the coalizing comonad sends it to its coalition. Lemma: the coalizing comonad is idempotent. Proof: trivial.

3.1.5. Since every domanial set has a canonical inclusion to a DaTra set, we will consider `DaTra`, and in fact, all 
categories to be enriched on `DaTra` going forward unless specified otherwise.

3.1.6. **DaTra Atomicity lemma**: all DaTra sets are coproducts of representable DaTra sets. Proof: let
`a, b, c :: DaTra` and `f : a -> b`, `g : a -> c`. If `f`, `g` are coalitions, their pushout is also a coalition.
Otherwise, if they are representable, their pushout is part of the coalition of the pushout of the coalitions of the
DaTra seta. Let the minimal chart with a property be defined as the chart so that any other chart with that property
contains as its orders the orders of the minimal chart. By cartography, the pushout is given by the minimal chart to
admit both paginations, which exists by a combinatorial argument. As such, the pushout is the coproduct of all
paginations admitted by the chart. By extension, a pushout on coproducts of representables is given by the minimal
chart that admits all paginations. By the Density Theorem, this is sufficient.

3.1.7. The **arrow set** of a DaTra set is a set-theoretic set whose elements are DaTra sets, fulfilling the following
properties: if such a set exists, it is a set of cardinality larger than `1` but included in `N+` so that the coproduct
of the coalitions of its elements is isomorphic to the given DaTra set, and it is a subobject of any other set with
this property. If such a set does not exist, the arrow set is of cardinality `1` and its unique element is the DaTra
set itself. A **DaTra set's cardinality** is the cardinality of its arrow set. Lemma: all DaTra sets have a
corresponding arrow set. Proof: by serenity and DaTra atomicity.

3.1.8. A **decomposition** of a DaTra set is a domanial set epimorphism with target as the arrow set, with the property
that each element of the target is a subobject of the domanial set coproduct of its fibers. A **lossless
decomposition** adds the requirement that the subobject relation is an isomorphism. A **lossless repagination** is a
repagination whose corresponding folio is a lossless decomposition.

3.1.9. A **repagination** is the precomposition of a pagination `Pag : X -> 2 ^ Y`, `X, Y :: N+` with an isomorphism
with target `X`. As such, it is of form `Pag : A -> 2 ^ Y`, where `Y :: N+`, respecting the pagination properties.
A **repagination family** of a DaTra set is a set whose elements are all repaginations with origin as the arrow
set whose corresponding folio is a decomposition of the given DaTra set.

3.1.10. **Repagination lemma**: DaTra morphisms are fully determined by the elements of the origin's repagination
family. Consequentially, all DaTra sets are representable. Proof: on representable DaTra sets, this is trivially given
by the contravariance of atlas morphisms. By atomicity, a DaTra set morphism is a collection of repaginations for each
arrow in the arrow set. By enrichment, we consider each arrow to itself be a DaTra set. Then, a decomposition of one
arrow is given by any DaTra set morphism, with fibers as the arrow set of the target. By atomicity, this is inductively
sufficient.

3.2.1. A **DaTra sum** is a coproduct in DaTra. As such, by repagination, it is the coalition of any DaTra set whose
arrow set corresponds to the diagram the coproduct is applied on. A **DaTra binary sum** is the coproduct of two DaTra
set. It is denoted using the `+` operator, as `A + B`. 

3.2.2. A **DaTra product** is a product in DaTra. By repagination and the product-exponent adjunction, a binary product
has as its repagination to any other object a repagination from pairs of arrows of both objects. In this sense, pairs
of arrows correspond to DaTra sums of arrows. As such, DaTra products consists of all DaTra sums of one arrow in each
object selected by the diagram. A **DaTra binary product** is the product of two DaTra sets. It is denoted using the
`*` operator, as `A * B`.

3.2.3. A **DaTra exponent** is the internal homset of two DaTra sets, we denote as `A` and `B`. If `A` and `B` are
coalitions, by the adjunction property, this is the domanial set internal homset `[B, A]`. Otherwise, it consists of all
repaginations between `A` and `B`, however, as morphisms are uniquely determined by paginations, it is isomorphic to
either `0` or `1`. As such, we define a **DaTra function type** as the internal homset of two coalitions, reversing
contravariance so that, for all `A, B :: DaTra`, the `->` operator is defined as `A -> B = [Coa B, Coa A]`.

3.2.4. The **DaTra subtyping operator**, denoted by the `in` operator, is given by  `A in B = [A. B]`. It is always
defined whenever both `A` and `B` are not coalitions. If either `A` or `B` is a coalition, the operation is defined iff
the respective object is also initial in `DaTra`.

3.2.5. The **natural numbers set** is the DaTra set with `N` arrows, each `1`. It is also denoted as `N`. The
**conatural numbers set** `N+` has as its arrow at order `0` the value `N`, and as its arrow at order `k :: N+` the
value `k + 1`.

3.2.6. A **total DaTra map** on a set `X` is an inhabitant of `1 -> X`. For instance, `x :: 1 -> N` is a **natural
number**, and as annexations in `DomSet` must provide a value in the new territory, they are denoted using the `:=`
operator, as `(X := x) :: 1 -> X`, for example `N := 1`. Lemma: `(1 -> (X := x)) = x`. Proof: trivial.

3.2.7. A **DaTra map** is a DaTra set with the property that there is a total DaTra map in its coalition. A DaTra map
that is not a total DaTra map is denoted a **DaTra partial map**. A total DaTra map whose arrow set has cardinality
`N+` is denoted a **DaTra sequence**, and a DaTra map that is not a sequence is denoted a **DaTra literal**.

3.2.8. A **collection map** is a DaTra map whose arrow's coalitions are isomorphisms. Its arrows are referred to as
**elements**. A **collection literal** is a collection map that is a DaTra literal.

3.3.1. A **trivial repagination** is a repagination where all sets in its image have cardinality `1`. A **canonical
repagination** is a trivial lossless repagination.

3.3.2. The **DaTra sequential sum**, or **horizontal sum**, of two DaTra maps `A`, `B` is the canonical repagination of
`A + B` with a page count of `2`, sending `A` to `0` and `B` to `1`. It is denoted using the `;` operator, as `A ; B`.

3.3.3. A **folio pattern** is a DaTra sequence that inhabits `N -> 2 ^ N` and that is also a folio, in that it
has a corresponding **DaTra pagination** that inhabits `N -> N` and respects order. Lemma: given any DaTra sequence
`X :: N -> N` that sends infinitely many numbers to positive values, if `K` is the monomorphism into `X` selecting
the positive values, there is a unique folio pattern that, at the`k`-th arrow, sends to a set with cardinality `K k`.
As such, we refer to such a sequence as a folio pattern. Proof: trivial by order preservation.

3.3.4. The **vertical folio pattern** of cardinality `k :: N` is the folio pattern whose images are equal to `k`. The
**trivial folio pattern** is the vertical folio pattern with cardinality `1`.

3.3.5. A **reindexing** is a morphism `Reinx : X -> 2 ^ Y` so that, by precomposing with a monomorphism that selects
the fibers of inhabited sets, one obtains a repagination. A **canonical reindexing** is a reindexing whose
corresponding repagination is canonical.

3.3.6. The **deselector** of a canonical reindexing `Reinx : X -> 2 ^ Y` and a set `S :: 2 ^ X` is the order
preserving monomorphism `Deselect : Y -> S` so that `Deselect y = x'` iff `s :: Reinx x'`. The **deselection**
is the ordered family corresponding to `Y`.

3.3.7. The **DaTra folio sum** of a collection map along with a folio pattern and a canonical reindexing is obtained
as follows: it is the repagination of the reindexing obtained by composing the folio pattern with a morphism sending
each set in its image to its deselection. A **trivial folio sum** is a folio sum on the trivial folio pattern.

3.3.8. The **vertical sum** of cardinality `k :: N` of a collection literal is the folio sum on the vertical folio with
cardinality `k` along the canonical reindexing so that the `i`th arrow the `n`th element is paginated at `i * k + n`.
It is denoted the `|` operator, as `k` maps delineated by `k-1` `|` symbols. For instance, `(A ; B) | (C ; D ; E)`
equals `(A ; C) ; (B ; D) ; E`.

3.3.9. A **prime folio sum** of a collection map, a folio pattern and an epimorphism `ReinxStrat : N * N -> N` denoted
a **reindexing strategy** is the folio sum obtained by sending the `k`th arrow of the `n`th element to `ReinxStrat n k`
in the reindexing. When referring to **the prime folio sum**, it is the trivial prime folio sum whose reindexing
strategy utilizes prime factorization as follows: select the subset of prime numbers so that the `x`th prime number is
selected iff `2^x` is part of `n+1`'s writing in base 2. Then select the `k+1`th smallest number whose prime
factorization utilizes the selected subset of primes.

3.3.10. The **diagonal sum** of a collection map is defined on the **diagonal folio pattern**, `id N`, with the
reindexing strategy so that `k`th arrow of the `n`th element is sent to `n + k + 1` in the reindexing domain and
each image in the reindexing is ordered by `n`. For instance, applied to `(A ; B) ; (C : D ; E) ; F`, it yields
`A ; (B ; C) ; (D ; F) ; E`.

3.3.11. The **concatenation** of a DaTra literal and a DaTra map is the trivial folio sum whose reindexing includes all
arrows of both objects. The reindexing preserves order and has the property that no arrow of the map is ordered before
an arrow of the literal. It is denoted by the `,` operator, as `A , B`. Lemma: concatenation is associative. Proof:
trivial.
