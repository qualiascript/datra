import Executable.Consolidation
import Executable.Chain.Singleton

namespace Datra.Executable
open CategoryTheory

variable {A B C D : Type} {X : Chain A} {Y : Chain B} {Z : Chain C} {W : Chain D}

/-- The transport wrapper exposes only the forward function. -/
structure ConsolidationTransport (A B : Type) where
  run : A → B

namespace ConsolidationTransport

def identity (A : Type) : ConsolidationTransport A A := ⟨id⟩

def comp (f : ConsolidationTransport A B) (g : ConsolidationTransport B C) :
    ConsolidationTransport A C := ⟨g.run ∘ f.run⟩

theorem identity_comp (f : ConsolidationTransport A B) : (identity A).comp f = f := rfl

theorem comp_identity (f : ConsolidationTransport A B) : f.comp (identity B) = f := rfl

theorem comp_assoc (f : ConsolidationTransport A B) (g : ConsolidationTransport B C)
    (h : ConsolidationTransport C D) : (f.comp g).comp h = f.comp (g.comp h) := rfl

end ConsolidationTransport

namespace Consolidation

def transport (f : Consolidation X Y) : ConsolidationTransport A B := ⟨f.map⟩

-- ALIGN: CONSOLIDATION-TRANSPORT.
theorem transport_interpretation (f : Consolidation X Y) :
    f.transport.run = (Datra.Semantics.ConTra.map f.toSemantics : A → B) := rfl

-- ALIGN: CONSOLIDATION-TRANSPORT-ID.
theorem transport_identity (X : Chain A) :
    (identity X).transport = ConsolidationTransport.identity A := rfl

-- ALIGN: CONSOLIDATION-TRANSPORT-COMP.
theorem transport_comp (f : Consolidation X Y) (g : Consolidation Y Z) :
    (f.comp g).transport = f.transport.comp g.transport := rfl

-- ALIGN: CONSOLIDATION-IDENTITY-FUNCTIONS.
theorem identity_functions (X : Chain A) :
    (identity X).map = id ∧ (identity X).preimage = id := ⟨rfl, rfl⟩

-- ALIGN: CONSOLIDATION-COMP-FUNCTIONS.
theorem comp_functions (f : Consolidation X Y) (g : Consolidation Y Z) :
    (f.comp g).map = g.map ∘ f.map ∧ (f.comp g).preimage = f.preimage ∘ g.preimage :=
  ⟨rfl, rfl⟩

noncomputable def arrow (f : Consolidation X Y) : X.toSemantics ⟶ Y.toSemantics :=
  f.toSemantics

theorem identity_interpretation (X : Chain A) : (identity X).arrow = 𝟙 X.toSemantics := rfl

-- ALIGN: CONSOLIDATION-COMP-INTERPRETATION.
theorem comp_interpretation (f : Consolidation X Y) (g : Consolidation Y Z) :
    (f.comp g).arrow = f.arrow ≫ g.arrow := rfl

/-- A collapse can select any section. The same semantic arrow can therefore
induce different executable lookups. -/
private def collapse (index : Nat) : Consolidation Chain.spine Chain.singletonChain where
  map _ := ()
  preimage _ := index
  monotone _ _ _ := le_rfl
  rightInverse _ := rfl

theorem transport_does_not_determine_preimage :
    ∃ f g : Consolidation Chain.spine Chain.singletonChain,
      f.transport = g.transport ∧ f.toSemantics = g.toSemantics ∧
      f.preimage () ≠ g.preimage () :=
  ⟨collapse 0, collapse 1, rfl, rfl, Nat.zero_ne_one⟩

end Consolidation

/-- A reversed arrow still retains the complete consolidation. -/
structure Coconsolidation {A B : Type} (source : Chain A) (target : Chain B) where
  unop : Consolidation target source

def Consolidation.op (f : Consolidation X Y) : Coconsolidation Y X := ⟨f⟩

namespace Coconsolidation

def identity (X : Chain A) : Coconsolidation X X := (Consolidation.identity X).op

def comp (f : Coconsolidation X Y) (g : Coconsolidation Y Z) : Coconsolidation X Z :=
  (g.unop.comp f.unop).op

theorem identity_comp (f : Coconsolidation X Y) : (identity X).comp f = f :=
  congrArg Consolidation.op (Consolidation.comp_identity f.unop)

theorem comp_identity (f : Coconsolidation X Y) : f.comp (identity Y) = f :=
  congrArg Consolidation.op (Consolidation.identity_comp f.unop)

theorem comp_assoc (f : Coconsolidation X Y) (g : Coconsolidation Y Z)
    (h : Coconsolidation Z W) : (f.comp g).comp h = f.comp (g.comp h) :=
  congrArg Consolidation.op (Consolidation.comp_assoc h.unop g.unop f.unop).symm

def transport (f : Coconsolidation X Y) : ConsolidationTransport B A :=
  f.unop.transport

noncomputable def toSemantics (f : Coconsolidation X Y) :
    Opposite.op X.toSemantics ⟶ Opposite.op Y.toSemantics := Quiver.Hom.op f.unop.arrow

-- ALIGN: COCONSOLIDATION-OP-UNOP.
theorem op_unop (f : Coconsolidation X Y) : f.unop.op = f := rfl

-- ALIGN: COCONSOLIDATION-UNOP-OP.
theorem unop_op (f : Consolidation X Y) : f.op.unop = f := rfl

theorem identity_interpretation (X : Chain A) :
    (identity X).toSemantics = 𝟙 (Opposite.op X.toSemantics) := rfl

-- ALIGN: COCONSOLIDATION-COMP-FUNCTIONS.
theorem comp_functions (f : Coconsolidation X Y) (g : Coconsolidation Y Z) :
    (f.comp g).unop.map = f.unop.map ∘ g.unop.map ∧
    (f.comp g).unop.preimage = g.unop.preimage ∘ f.unop.preimage := ⟨rfl, rfl⟩

-- ALIGN: COCONSOLIDATION-TRANSPORT-PREIMAGE.
theorem transport_preimage (f : Coconsolidation X Y) (value : A) :
    f.transport.run (f.unop.preimage value) = value := f.unop.rightInverse value

-- ALIGN: COCONSOLIDATION-TRANSPORT-COMP.
theorem transport_comp (f : Coconsolidation X Y) (g : Coconsolidation Y Z) :
    (f.comp g).transport = g.transport.comp f.transport := rfl

-- ALIGN: COCONSOLIDATION-COMP-INTERPRETATION.
theorem comp_interpretation (f : Coconsolidation X Y) (g : Coconsolidation Y Z) :
    (f.comp g).toSemantics = f.toSemantics ≫ g.toSemantics := rfl

end Coconsolidation
end Datra.Executable
