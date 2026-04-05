# DaTra Maps

1.1. A **lossless decomposition** is a decomposition so that the requirement that the subobject relation is an
isomorphism. A **lossless repagination** is a repagination whose corresponding folio is a lossless decomposition.

1.2. A **DaTra sum** is a coproduct in DaTra. As such, by repagination, it is the coalition of any DaTra set whose
arrow set corresponds to the diagram the coproduct is applied on. A **DaTra binary sum** is the coproduct of two DaTra
set. It is denoted using the `+` operator, as `A + B`.

1.3. A **DaTra product** is a product in DaTra. By repagination and the product-exponent adjunction, a binary product
has as its repagination to any other object a repagination from pairs of arrows of both objects. In this sense, pairs
of arrows correspond to DaTra sums of arrows. As such, DaTra products consists of all DaTra sums of one arrow in each
object selected by the diagram. A **DaTra binary product** is the product of two DaTra sets. It is denoted using the
`*` operator, as `A * B`.

1.4. A **DaTra exponent** is the internal homset of two DaTra sets, we denote as `A` and `B`. If `A` and `B` are
coalitions, by the adjunction property, this is the domanial set internal homset `[B, A]`. Otherwise, it consists of
all repaginations between `A` and `B`, however, as morphisms are uniquely determined by paginations, it is isomorphic
to either `0` or `1`. As such, we define a **DaTra function type** as the internal homset of two coalitions, reversing
contravariance so that, for all `A, B :: DaTra`, the `->` operator is defined as `A -> B = [Coa B, Coa A]`.

1.5. The **DaTra subtyping operator**, denoted by the `in` operator, is given by  `A in B = [A. B]`. It is always
defined whenever both `A` and `B` are not coalitions. If either `A` or `B` is a coalition, the operation is defined iff
the respective object is also initial in `DaTra`.

1.6. The **natural numbers set** is the DaTra set with `N` arrows, each `1`. It is also denoted as `N`. The
**conatural numbers set** `N+` has as its arrow at order `0` the value `N`, and as its arrow at order `k :: N+` the
value `k + 1`.

1.7. A **total DaTra map** on a set `X` is an inhabitant of `1 -> X`. For instance, `x :: 1 -> N` is a **natural
number**, and as annexations in `DomSet` must provide a value in the new territory, they are denoted using the `:=`
operator, as `(X := x) :: 1 -> X`, for example `N := 1`. Lemma: `(1 -> (X := x)) = x`. Proof: trivial.

1.8. A **DaTra map** is a DaTra set with the property that there is a total DaTra map in its coalition. A DaTra map
that is not a total DaTra map is denoted a **DaTra partial map**. A total DaTra map whose arrow set has cardinality
`N+` is denoted a **DaTra sequence**, and a DaTra map that is not a sequence is denoted a **DaTra literal**.

1.9. A **collection map** is a DaTra map whose arrow's coalitions are isomorphisms. Its arrows are referred to as
**elements**. A **collection literal** is a collection map that is a DaTra literal.

2.1. A **trivial repagination** is a repagination where all sets in its image have cardinality `1`. A **canonical
repagination** is a trivial lossless repagination.

2.1. The **DaTra sequential sum**, or **horizontal sum**, of two DaTra maps `A`, `B` is the canonical repagination of
`A + B` with a page count of `2`, sending `A` to `0` and `B` to `1`. It is denoted using the `;` operator, as `A ; B`.

3.2.3. A **folio pattern** is a DaTra sequence that inhabits `N -> 2 ^ N` and that is also a folio, in that it
has a corresponding **DaTra pagination** that inhabits `N -> N` and respects order. Lemma: given any DaTra sequence
`X :: N -> N` that sends infinitely many numbers to positive values, if `K` is the monomorphism into `X` selecting
the positive values, there is a unique folio pattern that, at the`k`-th arrow, sends to a set with cardinality `K k`.
As such, we refer to such a sequence as a folio pattern. Proof: trivial by order preservation.

2.4. The **vertical folio pattern** of cardinality `k :: N` is the folio pattern whose images are equal to `k`. The
**trivial folio pattern** is the vertical folio pattern with cardinality `1`.

2.5. A **reindexing** is a morphism `Reinx : X -> 2 ^ Y` so that, by precomposing with a monomorphism that selects
the fibers of inhabited sets, one obtains a repagination. A **canonical reindexing** is a reindexing whose
corresponding repagination is canonical.

2.6. The **deselector** of a canonical reindexing `Reinx : X -> 2 ^ Y` and a set `S :: 2 ^ X` is the order
preserving monomorphism `Deselect : Y -> S` so that `Deselect y = x'` iff `s :: Reinx x'`. The **deselection**
is the ordered family corresponding to `Y`.

2.7. The **DaTra folio sum** of a collection map along with a folio pattern and a canonical reindexing is obtained
as follows: it is the repagination of the reindexing obtained by composing the folio pattern with a morphism sending
each set in its image to its deselection. A **trivial folio sum** is a folio sum on the trivial folio pattern.

2.8. The **vertical sum** of cardinality `k :: N` of a collection literal is the folio sum on the vertical folio with
cardinality `k` along the canonical reindexing so that the `i`th arrow the `n`th element is paginated at `i * k + n`.
It is denoted the `|` operator, as `k` maps delineated by `k-1` `|` symbols. For instance, `(A ; B) | (C ; D ; E)`
equals `(A ; C) ; (B ; D) ; E`.

2.9. A **prime folio sum** of a collection map, a folio pattern and an epimorphism `ReinxStrat : N * N -> N` denoted
a **reindexing strategy** is the folio sum obtained by sending the `k`th arrow of the `n`th element to `ReinxStrat n k`
in the reindexing. When referring to **the prime folio sum**, it is the trivial prime folio sum whose reindexing
strategy utilizes prime factorization as follows: select the subset of prime numbers so that the `x`th prime number is
selected iff `2^x` is part of `n+1`'s writing in base 2. Then select the `k+1`th smallest number whose prime
factorization utilizes the selected subset of primes.

2.10. The **diagonal sum** of a collection map is defined on the **diagonal folio pattern**, `id N`, with the
reindexing strategy so that `k`th arrow of the `n`th element is sent to `n + k + 1` in the reindexing domain and
each image in the reindexing is ordered by `n`. For instance, applied to `(A ; B) ; (C : D ; E) ; F`, it yields
`A ; (B ; C) ; (D ; F) ; E`.

2.11. The **concatenation** of a DaTra literal and a DaTra map is the trivial folio sum whose reindexing includes all
arrows of both objects. The reindexing preserves order and has the property that no arrow of the map is ordered before
an arrow of the literal. It is denoted by the `,` operator, as `A , B`. Lemma: concatenation is associative. Proof:
trivial.
