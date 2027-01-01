import Executable.AtlasMapFederation

/-! Construct navigations into the actual raw federation action. The left
inverse in this file is chosen on syntax. Interpreting that decoder on
observations is an additional property. -/

namespace Datra.Executable.AtlasMapFederation
open CategoryTheory Opposite AtlasConfederation
open Datra.Semantics (Atl IsAtlasMap)
open StableConfederalData.Federation (native native_present)
open StableDataTransversal (Raw)

noncomputable section

variable {I : Type} {family : Family I}

namespace Native

variable {A B X Y : Atlas}

/-- Keep identity, primitive and composite inputs disjoint even when
a primitive acts like an identity. Evaluation still postcomposes by u. -/
def send (u : Atlas.Morphism A B) : {X : Atlas} → Atlas.Hom X A → Atlas.Hom X B
  | _, .identity => .composite .identity (.primitive u)
  | _, .primitive f => .composite (.primitive u) (.primitive f)
  | _, .composite g f => .composite (send u g) f

theorem natural (u : Atlas.Morphism A B) (f : Atlas.Hom X Y) (p : Atlas.Hom Y A) :
    send u (AtlasHom.presheafCompose p f) = AtlasHom.presheafCompose (send u p) f := by
  induction f with
  | identity | primitive => rfl
  | composite g f ih _ => exact congrArg (fun k => AtlasHom.composite k f) (ih p)

theorem interpret (u : Atlas.Morphism A B) (p : Atlas.Hom X A) :
    (send u p).finiteSemantics = p.finiteSemantics ≫ u.finiteSemantics := by
  have comp {R S T : Atlas} (g : Atlas.Hom S T) (f : Atlas.Hom R S) :
      Atlas.Hom.finiteSemantics (.composite g f) =
        f.finiteSemantics ≫ g.finiteSemantics := by
    rw [Atlas.Hom.finiteSemantics_materialize, Atlas.Hom.finiteSemantics_materialize f,
      Atlas.Hom.finiteSemantics_materialize g]
    rfl
  induction p with
  | identity | primitive =>
      simp only [send, comp, Atlas.Hom.finiteSemantics_materialize]
      rfl
  | composite g f ih _ =>
      rw [send, comp, comp g f, ih u, Category.assoc]

theorem injective (u : Atlas.Morphism A B) :
    Function.Injective (send u (X := X)) := by
  intro p
  induction p with
  | identity =>
      intro q eq
      cases q with
      | identity => rfl
      | primitive => cases eq
      | composite g f => cases g <;> cases eq
  | primitive f =>
      intro q eq
      cases q with
      | identity => cases eq
      | primitive g => cases eq; rfl
      | composite g k => cases g <;> cases eq
  | composite g f ih _ =>
      intro q eq
      cases q with
      | identity | primitive => cases g <;> cases eq
      | composite j k =>
          simp only [send, AtlasHom.composite.injEq] at eq
          obtain ⟨rfl, he, hf⟩ := eq
          exact congrArg₂ AtlasHom.composite (ih u (eq_of_heq he)) (eq_of_heq hf)

/-- Family syntax quantifies over all intermediate confederations.
Raise only the primitive universe to put Yoneda and the raw report
in the same universe. Lowering a path preserves every constructor. -/
abbrev Input (A B : Atlas) := ULift.{2} (Atlas.Morphism A B)

def lower : {A B : Atlas} → AtlasHom Input A B → Atlas.Hom A B
  | _, _, .identity => .identity
  | _, _, .primitive u => .primitive u.down
  | _, _, .composite g f => .composite (lower g) (lower f)

def raisePath : {A B : Atlas} → Atlas.Hom A B → AtlasHom Input A B
  | _, _, .identity => .identity
  | _, _, .primitive u => .primitive (ULift.up u)
  | _, _, .composite g f => .composite (raisePath g) (raisePath f)

theorem lower_raise (p : Atlas.Hom X Y) : lower (raisePath p) = p := by
  induction p <;> simp_all [lower, raisePath]

theorem raise_lower (p : AtlasHom Input X Y) : raisePath (lower p) = p := by
  induction p <;> simp_all [lower, raisePath]

theorem lower_compose (g : AtlasHom Input Y B) (f : AtlasHom Input X Y) :
    lower (AtlasHom.presheafCompose g f) = AtlasHom.presheafCompose (lower g) (lower f) := by
  induction f with
  | identity | primitive => rfl
  | composite a b ih _ => exact congrArg (fun p => AtlasHom.composite p (lower b)) (ih g)

abbrev Report (family : Family I) :=
  StableConfederalData.Singleton.Value (StableConfederalData.represented ⟨I, family⟩)

def forgotten (family : Family I) : DataTransformation Input (Raw (Report family)) where
  storedAction := ⟨fun f p => Raw.reindex (lower f) p⟩
  identity _ := rfl
  composition := by
    intro X Y Z g f p
    change Raw.reindex (lower (AtlasHom.presheafCompose g f)) p = _
    rw [lower_compose, Raw.reindex_composition]

variable (family : Family I) (i : I) (u : Atlas.Morphism A (family.component i).owner)

/-- Choose the actual target witness, tag and identity report. -/
def component {X : Atlas} (p : Yoneda Input A X) : Raw (Report family) X :=
  native i (send u (lower p.getYoneda))

theorem component_natural (f : AtlasHom Input X Y) (p : Yoneda Input A Y) :
    component family i u (mapYoneda f p) =
      (forgotten family).action f (component family i u p) := by
  unfold component mapYoneda
  rw [lower_compose, natural]
  rfl

theorem component_injective (X : Atlas) :
    Function.Injective (component family i u (X := X)) := by
  rintro ⟨p⟩ ⟨q⟩ eq
  simp only [component, native, Raw.mk.injEq, heq_eq_eq, true_and, and_true] at eq
  exact congrArg Yoneda.mk ((Function.LeftInverse.injective raise_lower) (injective u eq))

def navigationAt : Navigation Input A (Raw (Report family)) :=
  navigation (atlasWitness A)
    (.primitive (dataTransformationNatural (yoneda A) (forgotten family)
      (fun {_} => component family i u) (component_natural family i u)))
    ⟨trivial, Or.inr rfl⟩
    (fun {X} => Function.partialInv (component family i u (X := X)))
    (fun {X} => Function.partialInv_left (component_injective family i u X))

theorem navigationAt_into :
    NavigationInto (forgotten family) (navigationAt family i u) := rfl

theorem navigationAt_route (a : Federation family) (p : Yoneda Input A X) :
    routes a.interpret _ (fromNative a (mapNavigation (navigationAt family i u) p)) =
      ⟨i, (lower p.getYoneda).finiteSemantics ≫ u.finiteSemantics⟩ := by
  rw [fromNative_routes, ← interpret]
  exact native_present a i (send u (lower p.getYoneda))


-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ACTION.
theorem fromNative_reindex (a : Federation family) (f : Atlas.Hom X Y)
    (p : Raw (Report family) Y) :
    fromNative a (Raw.reindex f p) =
      a.interpret.toDaTra.map f.finiteSemantics.op (fromNative a p) := by
  apply (routes a.interpret _).injective
  rw [routes_natural, fromNative_routes, fromNative_routes]
  unfold StableConfederalData.Federation.routeEquiv
  simp only [Equiv.coe_fn_mk, StableConfederalData.Federation.native_route, Raw.reindex,
    StableDataTransversal.finite_presheafCompose, Category.assoc]

/-- The actual path into a selected component supplies a raw navigation
at every executable source, with matching owner and observations. -/
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ROUTE.
theorem represents_route (a : Federation family)
    (f : A.toSemantics ⟶ (family.component i).owner.toSemantics) :
    ∃ n : Navigation Input A (Raw (Report family)), n.atlas.owner = A ∧
      NavigationInto (forgotten family) n ∧
      ∀ {X} (p : Yoneda Input A X),
        routes a.interpret _ (fromNative a (mapNavigation n p)) =
          ⟨i, (lower p.getYoneda).finiteSemantics ≫ f⟩ := by
  let g : Atlas.Morphism A (family.component i).owner := .primitive (Atlas.Realization.primitive f)
  refine ⟨navigationAt family i g, rfl, navigationAt_into family i g, ?_⟩
  intro X p
  rw [navigationAt_route, show g.finiteSemantics = f from Atlas.Realization.realizes f]

/-- Owner coverage is a different quantifier from surjectivity at
executable sources. Require only owners of sources of incoming monos. -/
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-COVERAGE.
theorem covers_iff_owners (a : Federation family) :
    (∀ sem : Datra.Semantics.Navigation a.interpret.toDaTra,
      ∃ (A : Atlas) (n : Navigation Input A (Raw (Report family))),
        n.atlas.owner = A ∧ NavigationInto (forgotten family) n ∧ A.toSemantics = sem.A) ↔
    ∀ (j : I) {X : Atl} (f : X ⟶ (family.component j).owner.toSemantics), Mono f →
      ∃ A : Atlas, A.toSemantics = X := by
  constructor
  · intro h j X f hf
    obtain ⟨A, _, _, _, eq⟩ := h (AtlasMapFederation.navigationAt a.interpret j f)
    exact ⟨A, eq⟩
  · intro h sem
    let p := routes a.interpret sem.A (sem.hom.app (op sem.A) (ULift.up (𝟙 sem.A)))
    obtain ⟨A, eq⟩ := h p.1 p.2 (navigation_mono (F := a.interpret) sem)
    obtain ⟨n, hn, ht, _⟩ := represents_route family p.1 a (A := A) (eqToHom eq ≫ p.2)
    exact ⟨A, n, hn, ht, eq⟩

/-- The raw callback on navigations with the matching Atlas owner.
This quantifies over all pointwise left inverses in Lean. -/
abbrev Callback (family : Family I) :=
  ∀ {A : Atlas} (n : Navigation Input A (Raw (Report family))),
    n.atlas.owner = A → NavigationInto (forgotten family) n →
      {m : RawAtlasMap // ExpeditionOwner m n}

theorem represents (choose : Callback family) (f : A.toSemantics ⟶
    (family.component i).owner.toSemantics) : IsAtlasMap A.toSemantics := by
  let g : Atlas.Morphism A (family.component i).owner := .primitive (Atlas.Realization.primitive f)
  obtain ⟨m, hm⟩ := choose (navigationAt family i g) rfl (navigationAt_into family i g)
  have eq : A = m.owner.toAtlas := congrArg AtlasOwner.value hm
  rw [eq]
  exact m.value.isAtlasMap

open StableConfederalData

universe v
variable {V : Atlas → Type v} (r : Singleton.Restriction (represented ⟨I, family⟩) V)

/-- The two identity lookup laws of the public Kan eliminator identify
exactly the two images that the raw decoder must distinguish. -/
theorem kan_collision {R : Sort*} (read : Raw V X → R)
    (law : Raw.Balanced r.action read) (f : Atlas.Morphism X A) :
    read (r.observe (component family i u ⟨.primitive ⟨f⟩⟩)) =
      read (r.observe (component family i u ⟨.composite .identity (.primitive ⟨f⟩)⟩)) := by
  let path : Atlas.Hom X (family.component i).owner := .composite (.primitive u) (.primitive f)
  have move := r.lookup path .identity (native (family := family) i path).value
  exact (law move.1).trans (law move.2).symm

-- ALIGN: ATLAS-MAP-FEDERATION-KAN-DECODER.
theorem no_kan_decoder (read : Raw V A → Option (Yoneda Input A A))
    (law : Raw.Balanced r.action read) :
    ¬ ∀ p : Yoneda Input A A, read (r.observe (component family i u p)) = some p := by
  intro recover
  have eq := kan_collision family i u r read law .identity
  rw [recover, recover] at eq
  cases eq

end Native

end
end Datra.Executable.AtlasMapFederation
