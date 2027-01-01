import Executable.StableConfederalData.Federation
import Executable.DataTransformationMap
import Executable.Atlas.Realization

namespace Datra.Executable.AtlasMapFederation
open CategoryTheory Opposite
open Datra.Semantics (Atl StaAtlTravInc AtlasFederation IsAtlasMap IsAtlasMapFederation)
open StableConfederalData.Federation (Route reports routeEquiv route_reindex)
open DataTransformationHom (Operation)

noncomputable section

variable {F : AtlasFederation} {A X Y : Atl}

/-- Transport the component lookup to the forgotten presheaf itself. -/
-- ALIGN: ATLAS-MAP-FEDERATION-ROUTES.
def routes (F : AtlasFederation) (X : Atl) :
    F.toDaTra.obj (op X) ≃ Route F.val X :=
  ((StableDataTransversal.interpretationIso (reports F.val)).symm.app (op X)).toEquiv.trans
    routeEquiv

theorem routes_natural (f : Y ⟶ X) (v : F.toDaTra.obj (op X)) :
    routes F Y (F.toDaTra.map f.op v) = ⟨(routes F X v).1, f ≫ (routes F X v).2⟩ := by
  let η := (StableDataTransversal.interpretationIso (reports F.val)).inv
  have h := congrFun (η.naturality f.op) v
  exact (congrArg (routeEquiv (S := F.val) (X := Y)) h).trans
    (route_reindex f (η.app (op X) v))

/-- A navigation has a single selected component. Every application
precomposes the same Atlas arrow into that component. -/
-- ALIGN: ATLAS-MAP-FEDERATION-NAVIGATION.
theorem navigation_path (n : Datra.Semantics.Navigation F.toDaTra)
    (f : X ⟶ n.A) :
    let p := routes F n.A (n.hom.app (op n.A) (ULift.up (𝟙 n.A)))
    routes F X (n.hom.app (op X) (ULift.up f)) = ⟨p.1, f ≫ p.2⟩ := by
  have h := congrFun (n.hom.naturality f.op) (ULift.up (𝟙 n.A))
  change n.hom.app (op X) (ULift.up (f ≫ 𝟙 n.A)) =
    F.toDaTra.map f.op (n.hom.app (op n.A) (ULift.up (𝟙 n.A))) at h
  rw [Category.comp_id] at h
  exact (congrArg (routes F X) h).trans (routes_natural f _)

theorem navigation_mono (n : Datra.Semantics.Navigation F.toDaTra) :
    Mono (routes F n.A (n.hom.app (op n.A) (ULift.up (𝟙 n.A)))).2 where
  right_cancellation {X} f g eq := by
    have monic := (NatTrans.mono_iff_mono_app n.hom).mp n.mono (op X)
    have cancel := (CategoryTheory.mono_iff_injective _).mp monic
    apply ULift.up_injective
    apply cancel
    apply (routes F X).injective
    rw [navigation_path n f, navigation_path n g, eq]

def navigationAt (F : AtlasFederation) (i : F.val.Index)
    (u : A ⟶ StaAtlTravInc.obj (F.val.component i)) [Mono u] :
    Datra.Semantics.Navigation F.toDaTra where
  A := A
  hom := uliftYonedaEquiv.symm ((routes F A).symm ⟨i, u⟩)
  mono := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro Y
    apply (CategoryTheory.mono_iff_injective _).mpr
    rintro ⟨f⟩ ⟨g⟩ h
    change F.toDaTra.map f.op ((routes F A).symm ⟨i, u⟩) =
      F.toDaTra.map g.op ((routes F A).symm ⟨i, u⟩) at h
    have h' := congrArg (routes F Y.unop) h
    rw [routes_natural, routes_natural, Equiv.apply_symm_apply] at h'
    exact congrArg ULift.up ((cancel_mono u).mp (eq_of_heq (Sigma.mk.inj h').2))

/-- Characterize the representing objects without constructing a decoder
for an arbitrary semantic mono. -/
-- ALIGN: ATLAS-MAP-FEDERATION-MAP-CRITERION.
theorem map_iff (F : AtlasFederation) :
    IsAtlasMapFederation F ↔
      ∀ (i : F.val.Index) {A : Atl} (u : A ⟶ StaAtlTravInc.obj (F.val.component i)),
        Mono u → IsAtlasMap A := by
  constructor
  · intro h i A u hu
    exact h (navigationAt F i u)
  · intro h n
    exact h _ _ (navigation_mono (F := F) n)

variable {V : Atl → Type 1}

/-- The executable callback must cover precisely the objects admitting
a mono into some selected component. The supplied executable navigation
can use a different component or path. -/
-- ALIGN: ATLAS-MAP-FEDERATION-COVERAGE.
theorem covers_iff (d : DataTransformationMap Operation V) (F : AtlasFederation) :
    d.CoversRepresentatives F.toDaTra ↔
      ∀ (i : F.val.Index) {A : Atl} (u : A ⟶ StaAtlTravInc.obj (F.val.component i)),
        Mono u → ∃ n : Navigation Operation A V, NavigationInto d.underlying n ∧
          n.atlas.owner.toSemantics = A := by
  constructor
  · intro covers i A u hu
    exact covers (navigationAt F i u)
  · intro h n
    exact h _ _ (navigation_mono (F := F) n)

theorem empty_covers (d : DataTransformationMap Operation V) (F : AtlasFederation)
    (empty : IsEmpty F.val.Index) : d.CoversRepresentatives F.toDaTra :=
  (covers_iff d F).mpr (fun i => (empty.false i).elim)

open AtlasConfederation

variable {I : Type} {family : Family I}

/-- Apply the semantic comparison to the actual stored triple. -/
def fromNative (a : Federation family) {B : Atlas}
    (p : StableDataTransversal.Raw
      (StableConfederalData.Singleton.Value (StableConfederalData.represented ⟨I, family⟩)) B) :
    a.interpret.toDaTra.obj (op B.toSemantics) :=
  (StableConfederalData.forgetFederationIso a).hom.app _
    ((StableConfederalData.federationObservation a).present p)

theorem fromNative_routes (a : Federation family) {B : Atlas}
    (p : StableDataTransversal.Raw
      (StableConfederalData.Singleton.Value (StableConfederalData.represented ⟨I, family⟩)) B) :
    routes a.interpret _ (fromNative a p) =
      routeEquiv (S := family.interpret) ((StableConfederalData.federationObservation a).present p) :=
  congrArg (routeEquiv (S := family.interpret) (X := B.toSemantics))
    (congrFun (NatTrans.congr_app (StableConfederalData.forgetFederationIso a).hom_inv_id _)
      ((StableConfederalData.federationObservation a).present p))

-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ONTO.
theorem fromNative_onto_iff (a : Federation family) (B : Atlas) :
    Function.Surjective (fromNative a (B := B)) ↔
      ∀ i : I, Function.Surjective (Atlas.Hom.finiteSemantics
        (X := B) (Y := (family.component i).owner)) := by
  constructor
  · intro onto i f
    obtain ⟨p, hp⟩ := onto ((routes a.interpret B.toSemantics).symm ⟨i, f⟩)
    apply (StableConfederalData.Federation.reachable_iff a i f).mp
    refine ⟨p, ?_⟩
    exact (fromNative_routes a p).symm.trans ((congrArg (routes a.interpret _) hp).trans
      ((routes a.interpret _).apply_symm_apply _))
  · intro onto x
    obtain ⟨i, f, h⟩ : ∃ i f, routes a.interpret B.toSemantics x = ⟨i, f⟩ :=
      ⟨_, _, rfl⟩
    obtain ⟨p, hp⟩ := (StableConfederalData.Federation.reachable_iff (A := B) a i f).mpr (onto i f)
    exact ⟨p, (routes a.interpret _).injective ((fromNative_routes a p).trans (hp.trans h.symm))⟩

/-- At an executable source each semantic route has a native presentation.
Choosing a component and an identity report reduces the construction to
realizing its incoming Atlas arrow. -/
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-REPRESENTATIVE.
theorem fromNative_onto (a : Federation family) (B : Atlas) :
    Function.Surjective (fromNative a (B := B)) :=
  (fromNative_onto_iff a B).mpr fun i =>
    Atlas.Hom.finiteSemantics_surjective B (family.component i).owner

/-- The navigation callback is checked at the result of applying forget
to this federation. The implementation cannot substitute another target
with the same value type. -/
structure Package (family : Family I)
    (forget : Federation family → DataTransformation Operation V) where
  federation : Federation family
  choose : ∀ {A} (n : Navigation Operation A V),
    NavigationInto (forget federation) n → {m : RawAtlasMap // ExpeditionOwner m n}

namespace Package

variable {forget : Federation family → DataTransformation Operation V}
  (a : Package family forget)

def forgottenMap : DataTransformationMap Operation V :=
  dataTransformationMap (forget a.federation) a.choose

-- ALIGN: ATLAS-MAP-FEDERATION-RETAINED.
theorem retained : a.forgottenMap.underlying = forget a.federation := rfl

-- ALIGN: ATLAS-MAP-FEDERATION-CHOOSE.
theorem chosen (n : Navigation Operation A V) (h : NavigationInto (forget a.federation) n) :
    dataTransformationMapAtlasMap a.forgottenMap n h = (a.choose n h).val ∧
    ExpeditionOwner (dataTransformationMapAtlasMap a.forgottenMap n h) n :=
  ⟨rfl, (a.choose n h).property⟩

/-- An observation covering each semantic value and commuting with each
input action, together with representative coverage, is the standard
presentation of the stored map at the canonical forgotten object. -/
-- ALIGN: ATLAS-MAP-FEDERATION-INTERPRET.
def interpret (p : a.forgottenMap.Presentation a.federation.interpret.toDaTra) :
    Datra.Semantics.AtlasMapFederation :=
  ⟨a.federation.interpret, a.forgottenMap.isDaTraMap p.covers⟩

-- ALIGN: ATLAS-MAP-FEDERATION-FEDERATION.
theorem interpret_federation (p : a.forgottenMap.Presentation a.federation.interpret.toDaTra) :
    (a.interpret p).val = a.federation.interpret := rfl

-- ALIGN: ATLAS-MAP-FEDERATION-FORGOTTEN.
theorem interpret_forgotten (p : a.forgottenMap.Presentation a.federation.interpret.toDaTra) :
    p.interpret.obj = (a.interpret p).val.toDaTra := rfl

end Package

end
end Datra.Executable.AtlasMapFederation
