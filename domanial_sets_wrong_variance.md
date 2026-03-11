# Domanial Sets

## 1. Base definitions

1.1. The **conatural numbers** are the coproduct of the set of natural numbers with the singleton set containing the
set of natural numbers. We denote it `N+ = N + {N}`

1.2. A **universe** is the usual generalization of a Grothendieck Universe to any topos. We denote it `U`.

1.3.1. A **regime** is an monomorphism `Re : N+ -> U`

1.3.2. A **regime's indexing** is its origin, denoted `Ind Re`.

1.3.3. A **regime's size** is the cardinality of its indexing.

1.3.4. A **region of a regime** is a pair consisting of an object in its indexing and its image under the regime, 
referred to as an **argument**.

1.3.5. A **regime's territory** is the product of its regions.

1.3.6. The **category of regimes** `Reg` consists of morphisms `f : a -> b` where `a` and `b` have the same size and
`a`'s territory is a subobject of `b`'s territory. Note that two regimes with the same territory are isomorphic, so
that regimes are determined by their territory up to isomorphism. Given any `a, b : Reg`, `hom(a, b) ~= 1`.

1.3.7. A **collapsed region of a regime** is a region whose argument is isomorphic to `1`.

1.4.1. A **dominion** is a regime with no collapsed regions. The category of dominions is denoted **Dom**, to be
defined shortly.

1.4.2. A **regime's retreat morphism** is an order-preserving monomorphism `Retr : N+ -> Ind Re` which selects an
object in a regime's indexing iff the argument of the corresponding region is not collapsed.

1.4.2. The **retreat function** `Ret : Reg -> Dom` maps a regime to its canonical dominion, by sending it to the
composition of its retreat morphism with the regime. 

1.4.3. The **category of dominions** `Dom` has its homsets `hom_Dom(a, b)` isomorphic to the morphisms in `Reg` with
destination `b` and origin as the objects in the fiber of `Ret` at `a`.

1.4.4. An **annexation** is a morphism in `Dom`. Lemma: annexations are determined by monomorphisms in the dominion's
indexing, denoted as an **expansion**, along with a morphism from `1` to the territory not selected by the expansion,
known as a **consolidation**. Proof sketch: expansions are given by retreat morphisms, and consolidations by the
arguments the retreat morphism did not select, which by definition are uniquely inhabited.

1.4.5. The **initial dominion** is the weakly initial object in the category of dominions. It is the unique dominion up
to isomorphism with size 0, and as such it is isomorphic to `1`.

1.4.6. The **category of codominions** is the opposite category of `Dom`, denoted `CoDom`. Morphisms in `CoDom` are
denoted **coannexations**.

[NOTE: REVERSE VARIANCE!!!!!!!!!!!!!!!!]

1.5. The **category of domanial sets** is the category of presheaves on `Dom`, denoted `DomSet = [op Dom, Set]`. The
**category of codomanial sets** is the category of copresheaves on `Dom`, or alternatively the category of presheaves
on `CoDom`, denoted `CoDomSet = [Dom, op Set]`. Lemma: `DomSet` and `CoDomSet` are topoi. Proof: `DomSet` and `CoDomSet`
are categories of presheaves, and all categories of presheaves are topoi.

## 2. Properties of Domanial Sets

2.1.1. A **representable dominion** is the Yoneda embedding of a dominion, so that for `d :: Dom`, `Yo d :: DomSet`.
This is a domanial set, as it is a presheaf of a dominion. `Yo d` consists of the annexations with destination `d`.

2.1.2. The **terminal domanial set** is the Yoneda embedding of the initial dominion, which is isomorphic to `1`.

2.1.3. Given two domanial sets `a, b :: DomSet`, any morphism `f : a -> b` is a domanial set.

2.1.4. Barring size issues, all sets are domanial sets, given by the constant presheaves.

2.1.5. A morphism from `1` to a representable dominion is the same as an annexation from the initial dominion. As
such, it consists on a consolidation on the entirety of a representable dominion's territory, that is, the
territory of its underlying dominion. Note that not all domanial sets have an underlying dominion, so we do not have
a concept for a domanial set's territory in general.

2.1.6. Consequentially, morphisms from `1` to a representable dominion are isomorphic to the inhabitants of its
territory.

2.1.7. All annexations have a domanial set that represents them. If `x, y :: Dom`, `f : x -> y` corresponds to a
morphism `f : Yo y -> Yo x` by the Yoneda Lemma.

2.1.8. A domanial set `d : a -> b` is denoted **canonical** if both `a` and `b` are representable.

2.1.9. The **initial domanial set** is isomorphic to `0` and has no inhabitants.

2.1.10. Canonical domanial sets can be notated as follows: if they are representable dominions, simply notate its
territory, as indices paired with objects by `:`, with `,` as delimiters, optionally enclosing in parentheses for
clarity. For instance: `(0 : A, 1 : B)`. Otherwise, one can denote the underlying annexation by adding `:=` to a
region not selected by the expansion and following it with the inhabitant the consolidation picked at that region,
which we also refer to as a **default value**. For instance: `(0 : A := a, 1 : B)`.