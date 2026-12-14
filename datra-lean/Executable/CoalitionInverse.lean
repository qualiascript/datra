import Executable.Atlas.Syntax

namespace Datra.Executable
universe u v w t

/-- Identity retains any raw record. A restoring inverse returns a certified
source; its erasure is the only conversion used when composing raw lookups. -/
inductive CoalitionInverse {Object : Type u} (Raw : Object → Type v)
    (Canonical : Object → Type w) (forget : ∀ X, Canonical X → Raw X) :
    Object → Object → Type (max u v w)
  | unchanged {X} : CoalitionInverse Raw Canonical forget X X
  | restoring {X Y} : (Raw Y → Option (Canonical X)) → CoalitionInverse Raw Canonical forget X Y

structure CoalitionRawPreimage {Object : Type u} (Raw : Object → Type v) (X Y : Object) where
  callback : Raw Y → Option (Raw X)

namespace CoalitionInverse
variable {Object : Type u} {Raw : Object → Type v} {Canonical : Object → Type w}
  {forget : ∀ X, Canonical X → Raw X} {X Y Z W : Object}

-- ALIGN: ATLAS-STABLE-RAW-INVERSE-OBSERVATION.
def rawLookup : CoalitionInverse Raw Canonical forget X Y → CoalitionRawPreimage Raw X Y
  | .unchanged => ⟨some⟩
  | .restoring backward => ⟨fun value => (backward value).map (forget X)⟩

def applyRaw (inverse : CoalitionInverse Raw Canonical forget X Y)
    (target : Raw Y) : Option (Raw X) := inverse.rawLookup.callback target

/-- The certified view executes the same inverse on the original raw record. -/
def apply : CoalitionInverse Raw Canonical forget X Y → Canonical Y → Option (Canonical X)
  | .unchanged, value => some value
  | .restoring backward, value => backward (forget Y value)

theorem apply_raw (inverse : CoalitionInverse Raw Canonical forget X Y) (target : Canonical Y) :
    (inverse.apply target).map (forget X) = inverse.applyRaw (forget Y target) := by
  cases inverse <;> rfl

-- ALIGN: ATLAS-STABLE-OWNED-INVERSE-COMPOSITION.
def comp (second : CoalitionInverse Raw Canonical forget Y Z)
    (first : CoalitionInverse Raw Canonical forget X Y) : CoalitionInverse Raw Canonical forget X Z :=
  match second with
  | .unchanged => first
  | .restoring backwardSecond => match first with
    | .unchanged => .restoring backwardSecond
    | .restoring backwardFirst =>
      .restoring (fun target => (backwardSecond target).bind (fun value => backwardFirst (forget Y value)))

theorem applyRaw_comp (second : CoalitionInverse Raw Canonical forget Y Z)
    (first : CoalitionInverse Raw Canonical forget X Y) (target : Raw Z) :
    (second.comp first).applyRaw target = (second.applyRaw target).bind first.applyRaw := by
  cases second <;> cases first <;> simp [comp, applyRaw, rawLookup, Option.map_bind, Option.bind_map]

theorem apply_comp (second : CoalitionInverse Raw Canonical forget Y Z)
    (first : CoalitionInverse Raw Canonical forget X Y) (target : Canonical Z) :
    (second.comp first).apply target = (second.apply target).bind first.apply := by
  cases second <;> cases first <;> simp [comp, apply]

@[simp] theorem unchanged_comp (first : CoalitionInverse Raw Canonical forget X Y) :
    (.unchanged : CoalitionInverse Raw Canonical forget Y Y).comp first = first := rfl

@[simp] theorem comp_unchanged (second : CoalitionInverse Raw Canonical forget X Y) :
    second.comp .unchanged = second := by cases second <;> rfl

theorem comp_assoc (third : CoalitionInverse Raw Canonical forget Z W)
    (second : CoalitionInverse Raw Canonical forget Y Z)
    (first : CoalitionInverse Raw Canonical forget X Y) :
    third.comp (second.comp first) = (third.comp second).comp first := by
  cases third <;> cases second <;> cases first <;>
    simp [comp, Option.bind_assoc]

variable {Primitive : Object → Object → Type t}

/-- The syntax has one inverse interpreter, independent of its raw carrier. -/
def evaluate (primitive : ∀ {X Y}, Primitive X Y → CoalitionInverse Raw Canonical forget X Y)
    {X Y : Object} :
    AtlasHom Primitive X Y → CoalitionInverse Raw Canonical forget X Y
  | .identity => .unchanged
  | .primitive action => primitive action
  | .composite second first => (evaluate primitive second).comp (evaluate primitive first)

variable (primitive : ∀ {X Y}, Primitive X Y → CoalitionInverse Raw Canonical forget X Y)

theorem evaluate_comp (second : AtlasHom Primitive Y Z) (first : AtlasHom Primitive X Y) :
    evaluate primitive (AtlasHom.composeAtlasHoms second first) =
      (evaluate primitive second).comp (evaluate primitive first) := by
  induction first with
  | identity => cases second <;> simp [AtlasHom.composeAtlasHoms, evaluate]
  | primitive action => cases second <;> simp [AtlasHom.composeAtlasHoms, evaluate]
  | composite middle first ihMiddle _ =>
    cases second <;> simp_all [AtlasHom.composeAtlasHoms, evaluate, comp_assoc]

theorem evaluate_raw_comp (second : AtlasHom Primitive Y Z) (first : AtlasHom Primitive X Y)
    (target : Raw Z) :
    (evaluate primitive (AtlasHom.composeAtlasHoms second first)).applyRaw target =
      ((evaluate primitive second).applyRaw target).bind (evaluate primitive first).applyRaw := by
  rw [evaluate_comp, applyRaw_comp]

end CoalitionInverse
end Datra.Executable
