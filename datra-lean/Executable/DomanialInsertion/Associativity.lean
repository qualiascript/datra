import Executable.DomanialInsertion

namespace Datra.Executable.DomanialInsertion

variable {A B C D : Type*}

-- ALIGN: INSERTION-PARTIAL-INVERSE-ASSOCIATIVE-AT.
theorem partialInverseAssociativeAt (third : C → Option D) (second : B → Option C)
    (first : A → Option B) (value : A) :
    composePartialInverses third (composePartialInverses second first) value =
      composePartialInverses (composePartialInverses third second) first value :=
  Option.bind_assoc (first value) second third

-- ALIGN: INSERTION-PARTIAL-INVERSE-ASSOCIATIVE.
theorem associatedPartialInverse (third : C → Option D) (second : B → Option C)
    (first : A → Option B) :
    composePartialInverses third (composePartialInverses second first) =
      composePartialInverses (composePartialInverses third second) first :=
  funext (partialInverseAssociativeAt third second first)

end Datra.Executable.DomanialInsertion
