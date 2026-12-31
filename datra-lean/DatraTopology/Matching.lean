import DatraTopology.Argumentative

/-!
# Base change of a partial matcher

A raw view needs its own restriction maps, for example by keeping the
input occurrences assigned to surviving slots by a fixed reference run.
Rerouting on a smaller signature is a separate operation.
-/

namespace Datra.Topology.Signature.Matching

open CategoryTheory Opposite Datra.Executable

universe u
variable {I : Type u} {R : I → Type u} {T : (Set I)ᵒᵖ ⥤ Type u}

/-- Failure includes rejection and ambiguity. Only successful calls are compared. -/
abbrev Matcher (T : (Set I)ᵒᵖ ⥤ Type u) (R : I → Type u) :=
  ∀ X, T.obj X → Option ((assignments R).obj X)

variable (m : Matcher T R)

/-- A trace keeps the answer on *every* view, including the original one. -/
def Stable (X : (Set I)ᵒᵖ) (t : T.obj X) (a : (assignments R).obj X) : Prop :=
  ∀ ⦃Y⦄ (f : X ⟶ Y), m Y (T.map f t) = some ((assignments R).map f a)

theorem Stable.success {X} {t : T.obj X} {a : (assignments R).obj X}
    (h : Stable m X t a) : m X t = some a := by
  simpa using h (𝟙 X)

theorem Stable.restrict {X Y} {t : T.obj X} {a : (assignments R).obj X}
    (h : Stable m X t a) (f : X ⟶ Y) :
    Stable m Y (T.map f t) ((assignments R).map f a) := by
  intro Z g
  simpa using h (f ≫ g)

def traces : (Set I)ᵒᵖ ⥤ Type u where
  obj X := {p : T.obj X × (assignments R).obj X // Stable m X p.1 p.2}
  map f p := ⟨(T.map f p.val.1, (assignments R).map f p.val.2), p.property.restrict m f⟩
  map_id X := by funext p; apply Subtype.ext; simp
  map_comp f g := by funext p; apply Subtype.ext; simp

def answer : traces m ⟶ assignments R where
  app _ p := p.val.2

/-- Any natural family of successful runs lands in the stable graph. -/
theorem maximal {P : (Set I)ᵒᵖ ⥤ Type u} (raw : P ⟶ T) (out : P ⟶ assignments R)
    (runs : ∀ X p, m X (raw.app X p) = some (out.app X p)) (X) (p : P.obj X) :
    Stable m X (raw.app X p) (out.app X p) := by
  intro Y f
  exact (congrArg (m Y) (congrFun (raw.naturality f) p).symm).trans
    ((runs Y (P.map f p)).trans (congrArg some (congrFun (out.naturality f) p)))

attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- A sheafification test for any proposed presentation of the assignment
sheaf. Only the non-forced singleton views can detect extra syntax. -/
theorem sheafification_iff (q : T ⟶ assignments R) :
    (assignmentTopology R).W q ↔
      ∀ i : I, ¬ Nonempty (SingletonDominion (R i)) →
        Function.Bijective (q.app (op ({i} : Set I))) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨inj, surj⟩ i hi
    let Y : Set I := {i}
    constructor
    · intro a b eq
      have h := inj.equalizerSieve_mem a b eq Y ⟨i, rfl, hi⟩ (𝟙 Y)
      change T.map (𝟙 Y).op a = T.map (𝟙 Y).op b at h
      simpa using h
    · intro a
      obtain ⟨b,h⟩ := surj.imageSieve_mem (U := Y) a Y ⟨i,rfl,hi⟩ (𝟙 Y)
      exact ⟨b, by simpa using h⟩
  · intro h
    constructor
    · constructor
      rintro X a b eq _ ⟨i,rfl,hi⟩ f
      apply (h i hi).injective
      exact (congrFun (q.naturality f.op) a).trans
        ((congrArg ((assignments R).map f.op) eq).trans (congrFun (q.naturality f.op) b).symm)
    · constructor
      rintro X a _ ⟨i,rfl,hi⟩ f
      exact (h i hi).surjective _

theorem answer_isSheafification_iff :
    (assignmentTopology R).W (answer m) ↔
      ∀ i : I, ¬ Nonempty (SingletonDominion (R i)) →
        Function.Bijective ((answer m).app (op ({i} : Set I))) :=
  sheafification_iff _

/-- Remembering two spellings of one value, for example an omitted
default and its explicit spelling, obstructs sheafification. -/
theorem spelling_obstruction (i : I) (hi : ¬ Nonempty (SingletonDominion (R i)))
    (x y : (traces m).obj (op ({i} : Set I))) (ne : x ≠ y)
    (eq : (answer m).app _ x = (answer m).app _ y) :
    ¬ (assignmentTopology R).W (answer m) :=
  fun h => ne (((answer_isSheafification_iff m).mp h i hi).injective eq)

open Argumentative

/-- For any subpresheaf of normalized presentations, for example the
image of the stable traces, only realizability remains to be checked. -/
theorem normalized_iff (includeOrder : T ⟶ presentations R)
    (emb : ∀ X, Function.Injective (includeOrder.app X)) :
    (assignmentTopology R).W (includeOrder ≫ forgetOrder R) ↔
    ∀ i : I, ¬ Nonempty (SingletonDominion (R i)) →
      Function.Surjective ((includeOrder ≫ forgetOrder R).app (op ({i} : Set I))) := by
  rw [sheafification_iff]
  refine ⟨fun h i hi => (h i hi).surjective, fun h i hi => ⟨?_, h i hi⟩⟩
  intro a b eq
  apply emb
  exact Prod.ext eq (Order.unique Set.subsingleton_singleton _ _)

end Datra.Topology.Signature.Matching
