import Executable.DomanialInsertion

namespace Datra.Executable.DomanialInsertion

variable {A B C : Type*}

-- ALIGN: INSERTION-ACCEPTED-COMPOSITION.
def acceptedCompose (source : A → Prop) (middle : B → Prop) (target : C → Prop)
    (second : DomanialInsertion {x // middle x} {x // target x})
    (first : DomanialInsertion {x // source x} {x // middle x}) :
    DomanialInsertion {x // source x} {x // target x} := first.comp second

-- ALIGN: INSERTION-ACCEPTED-COMPOSITION-APPLY.
theorem acceptedCompose_apply (source : A → Prop) (middle : B → Prop) (target : C → Prop)
    (second : DomanialInsertion {x // middle x} {x // target x})
    (first : DomanialInsertion {x // source x} {x // middle x}) (datum : {x // source x}) :
    (acceptedCompose source middle target second first).map datum = second.map (first.map datum) := rfl

-- ALIGN: INSERTION-ACCEPTED-APPLY.
def acceptedApply (source : A → Prop) (target : B → Prop)
    (mapping : DomanialInsertion {x // source x} {x // target x}) (datum : {x // source x}) :
    {x // target x} := mapping.map datum

end Datra.Executable.DomanialInsertion
