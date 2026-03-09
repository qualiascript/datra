Domanial Sets: Core Structure
Motivation
A recurring problem in programming language design is that function call conventions
are semantically imprecise. Named arguments, positional arguments, default values, and
permutation-invariant argument groups are treated as surface syntax rather than
first-class mathematical objects. Datra addresses this by constructing a topos whose
objects — domanial sets — internalize argument structure at the level of the types
themselves.

The Category of Dominions
Let IdenChar be the set of identifier characters (a-z, A-Z, 0-9, _),
isomorphic to 63 as a finite set. Let IdenStr := List IdenChar be the free monoid
on IdenChar, i.e. the set of identifier strings. There is a canonical map
NumToStr : FinSet -> IdenStr sending each natural number to its decimal string
representation.
Definition. An identifier over X is a function I : X -> IdenStr. A
constant identifier over X, denoted CIden X, is one that is constant as a
function, recovering a simple pair of a name and a type.
Definition. An argument list ArgList is a finite list of identifiers, each
over some type. The product of an argument list is its Args object, given by
the product of the dependent identifier types. A domain is an Args object together
with a finite set of symmetry intervals [a_i, b_i] over its index set, satisfying:

b_i > a_i for all i
b_i <= size for all i
any two intervals have empty intersection
each argument within a symmetry interval has a constant identifier
within each symmetry interval, identifiers are ordered lexicographically

The objects of the category Dominion are domains. Intuitively, a dominion is the
structured space of arguments that a function has authority over — its territory.
Symmetry intervals mark the argument groups that may be provided in any order, since
their members are unambiguously identified by name.
Definition. A morphism f : a -> b in Dominion is an inclusion of a
into b, representing a as a subtype of b. Concretely, it consists of:

A monomorphism f' on argument lists, mapping each argument of a into an argument
of b with a compatible (larger) type
A map from 1 to the product of arguments in b not in the image of f', i.e.
default values for the remaining arguments
A compatibility condition: the symmetry intervals of a, transported along f',
must each be contained within some symmetry interval of b
An order-preservation condition: f' must preserve argument order across and within
non-symmetry regions, taken fiberwise

The initial object of Dominion is the empty domain, isomorphic to 1. A morphism
1 -> a in Dominion is precisely an inhabitant of a — a fully specified
argument map.

Domanial Sets
Definition. A domanial set is a presheaf on Dominion, i.e. a functor
D : Dominion^op -> Set
The category of domanial sets is DomSet := [Dominion^op, Set].
Since DomSet is a presheaf topos, it inherits the full topos structure for free:
all finite limits and colimits, exponentials, and a subobject classifier. In
particular:

Colimits construct compound domanial sets. By the Density Theorem, every
domanial set is a colimit of representables — built from coproducts and pushouts.
Coproducts give sum types; pushouts of inclusions give union types, identifying
inhabitants where the included dominions agree.
The Yoneda embedding よ : Dominion -> DomSet sends each dominion a to its
representable presheaf よa, whose inhabitants at 1 are exactly the inhabitants
of a. This recovers the standard notion of a typed argument map.
Pullbacks give the semantics of default values. Given an inclusion
f : d' -> d (a dominion with fewer required arguments) and an inhabitant
x : 1 -> d (a specific call), the pullback produces a unique x' : 1 -> d'
— the default resolution. Uniqueness ensures determinism: default filling is
never ambiguous.


Relationship to Simplicial and Cubical Sets
Domanial sets follow the same pattern as simplicial and cubical sets — all three are
presheaf toposes on a combinatorially defined base category:
Presheaf toposBase categoryMorphismsApplicationSimplicial setsΔ (finite ordered sets)Order-preserving mapsHomotopy theoryCubical sets□ (finite cubes)Face/degeneracy mapsHoTT / cubical type theoryDomanial setsDominion (typed arg structures)Argument inclusionsTyped function call semantics
The distinguishing feature of Dominion is that its morphisms carry richer
structure than Δ or □ — they track identifier semantics, symmetry intervals, and
default values — making domanial sets a strictly more structured object than
simplicial or cubical sets, tailored specifically to the semantics of function domains.

Dependent Identifiers and Regex Types
A key feature of domanial sets is that identifiers can depend on values. A general
identifier over X is a function X -> IdenStr, not merely a constant string. This
allows coherence conditions on argument names that are still tractable categorically.
In Datra, this surfaces as regex types: argument names that are validated against a
pattern depending on the argument's value. For instance, an argument whose name must
be arg followed by twice its value is expressible as a dependent identifier, and
type-checked at compile time. The symmetry interval condition restricts permutation
groups to constant identifiers, keeping the quotient structure decidable.

Summary
The core structure is:

Dominion is a category whose objects are typed argument structures with
symmetry intervals, and whose morphisms are argument inclusions with default values.
Domanial sets are presheaves on Dominion, forming a topos in which function call
conventions — named, positional, permutation-invariant, and default arguments — are
first-class mathematical objects.

The etymology is deliberate: dominion shares its Latin root dominium with domain,
and a function's dominion is precisely the structured territory of arguments over which
it holds sovereignty.Share