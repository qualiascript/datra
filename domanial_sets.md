# Domanial Sets

## 1. Base definitions

1.1. The **conatural numbers** are the coproduct of the set of natural numbers with the singleton set containing the
set of natural numbers. We denote it `N+ = N + {N}`

1.2. A **universe** is the usual generalization of a Grothendieck Universe to any topos. We denote it `U`.

1.3.1. A **regime** is an monomorphism `Re : N+ -> U`

1.3.2. A **regime's indexing** is its origin, denoted `Ind Re`.

1.3.3. A **regime's size** is the cardinality of its indexing.

1.3.4. An **argument** is the image of an object in a regime's indexing under the regime

1.3.5. A **region of a regime** is a pair consisting of an object in its indexing and its argument

1.3.6. A **regime's territory** is the product of its regions, denoted `Ter Re` 

1.3.7. The **category of regimes** `Reg` consists of morphisms `f : a -> b` where `a` and `b` have the same size and
`a`'s territory is a subobject of `b`'s territory. Note that two regimes with the same territory are isomorphic, so
that regimes are determined by their territory up to isomorphism. Given any `a, b :: Reg`, if there is a morphism
`f : a -> b`, it is unique up to isomorphism.

1.3.8. A **collapsed region of a regime** is a region whose argument is isomorphic to `1`, that is, has a unique
inhabitant.

1.3.9. An **order-preserving morphism between territories** preserves the limits of the territories' indexings, viewed
as a poset ordered by set inclusion.

1.4.1. A **dominion** is the Yoneda embedding in `Reg` of a regime with no collapsed regions. The category of dominions
is denoted **Dom**, to be defined shortly.

1.4.2. A **regime's retreat morphism** is an order-preserving monomorphism `Retr : N+ -> Ind Re` which selects an
object in a regime's indexing iff the argument of the corresponding region is not collapsed.

1.4.2. The **retreat function** `Ret : Reg -> Dom` maps a regime to its canonical dominion, by sending it to the
composition of its retreat morphism with the regime. 

1.4.3. The **category of dominions** `Dom` has dominions as its objects. Given `X :: Dom`, `X = Yo X'` for some
`X' :: Reg`. Then, `x :: X` is a morphism in `Reg`, `x : x' -> X'`. let `Ret_X : X -> Dom` be the function that sends
each `x : x' -> X'` to `Ret x'`. Then, `hom_Dom(X, Y)` is defined as the fiber of `Ret_X` at `Y`. In other words, a
morphism from `X :: Dom` to `Y :: Dom` is a manner by which, by collapsing some of `X`'s territory, its retreat is `Y`.

1.4.4. Lemma: a morphism `X, Y :: Dom`, `f : X -> Y` exists if there is an order-preserving monomorphism
`ex : Ter Y -> Ter X`, sending each object of `Ter Y` to an object of `Ter X` it is a subobject of. We denote `ex` an
**expansion**. Proof sketch: this is induced by the composition of a retreat morphism with a regime morphism.

1.4.5. Given an expansion `ex : Ter Y -> Ter X`, the **new territory of the expansion** is the product of the regions
of `X` whose fiber is uninhabited. We denote it `NewTer ex`

1.4.6. Lemma: Morphisms `f : X -> Y` with expansion `ex : Ter Y -> Ter X` are given by morphisms `co : 1 -> NewTer ex`.
We denote `co` as a **consolidation**. Overall, a dominion morphism `f : X -> Y` is given by an expansion along with a
suitable consolidation. Proof sketch: consolidations are the values of a regime that its retreat morphism forgets.

1.4.7. An **annexation** is a morphism in `Dom`, viewed as an expansion along with a suitable consolidation.

1.4.8. The **weakly terminal dominion** is the weakly terminal object in `Dom`. It is the unique dominion with size `0`,
and as such it is isomorphic to `1`.

1.4.9. The **category of codominions** is the opposite category of `Dom`, denoted `CoDom`. Its objects are
**codominions**.

1.5.1. The **category of domanial sets** is the category of presheaves on `Dom`, denoted `DomSet = [op Dom, Set]`. The
**category of codomanial sets** is the category of copresheaves on `Dom`, or alternatively the category of presheaves
on `CoDom`, denoted `CoDomSet = [Dom, op Set]`.

1.5.2. Lemma: `DomSet` and `CoDomSet` are topoi. Proof: `DomSet` and `CoDomSet` are categories of presheaves, and all
categories of presheaves are topoi.
