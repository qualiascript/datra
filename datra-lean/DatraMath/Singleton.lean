import Mathlib

namespace Datra.Executable

/-- A singleton certificate names an inhabitant and proves equality for every
value of its carrier. A restricted region requires this carrier to be the
accepted subtype, rather than merely the ambient Haskell datum type. -/
structure SingletonDominion (Carrier : Type*) where
  value : Carrier
  unique : ∀ candidate, candidate = value

namespace SingletonDominion

theorem ext {Carrier : Type*} {left right : SingletonDominion Carrier}
    (same : left.value = right.value) : left = right := by
  cases left
  cases right
  cases same
  rfl

-- ALIGN: SINGLETON-DOMINION-UNIQUENESS.
theorem singletonDominionUnique {Carrier : Type*} (certificate : SingletonDominion Carrier)
    (candidate : Carrier) : candidate = certificate.value := certificate.unique candidate

-- ALIGN: SINGLETON-DOMINION-CONSTRUCTION.
def singletonDominion {Carrier : Type*} (selected : Carrier)
    (unique : ∀ candidate, candidate = selected) : SingletonDominion Carrier :=
  ⟨selected, unique⟩

@[simp] theorem singletonDominion_value {Carrier : Type*} (selected : Carrier)
    (unique : ∀ candidate, candidate = selected) :
    (singletonDominion selected unique).value = selected := rfl

theorem nonempty_subsingleton {Carrier : Type*} (certificate : SingletonDominion Carrier) :
    Nonempty Carrier ∧ Subsingleton Carrier :=
  ⟨⟨certificate.value⟩, ⟨fun left right =>
    (certificate.unique left).trans (certificate.unique right).symm⟩⟩

/-- Change the presentation of the certified carrier without choosing a new
inhabitant or requiring a new uniqueness proof. -/
def reindex {A B : Type*} (certificate : SingletonDominion A) (equiv : A ≃ B) :
    SingletonDominion B :=
  ⟨equiv certificate.value, fun candidate => by
    simpa using congrArg equiv (certificate.unique (equiv.symm candidate))⟩

@[simp] theorem reindex_value {A B : Type*} (certificate : SingletonDominion A) (equiv : A ≃ B) :
    (certificate.reindex equiv).value = equiv certificate.value := rfl

@[simp] theorem reindex_symm {A B : Type*} (certificate : SingletonDominion A) (equiv : A ≃ B) :
    (certificate.reindex equiv).reindex equiv.symm = certificate :=
  ext (equiv.symm_apply_apply certificate.value)

end SingletonDominion
end Datra.Executable
