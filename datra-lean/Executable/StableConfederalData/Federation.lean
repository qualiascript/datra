import Executable.StableConfederalData.Forget

namespace Datra.Executable.StableConfederalData.Federation
open CategoryTheory Opposite AtlasConfederation
open Datra.Semantics (Atl StaAtlTrav StaAtlTravInc StableAtlasFamily StableAtlasFamilyHom
  stableAtlasAtom stableAtlasAtomFunctor StaDaTrav DaTra)
open StableDataTransversal (Representative Value Raw introduce move eliminate extension)

noncomputable section

/-- Restrict the representable of the family to singleton sources. -/
abbrev reports (S : StableAtlasFamily) : StaDaTrav.{3} :=
  singletonReports (uliftYoneda.obj S)

/-- Keep the occurrence and the whole Atlas arrow into its component. -/
abbrev Route (S : StableAtlasFamily) (X : Atl) :=
  Σ i : S.Index, X ⟶ StaAtlTravInc.obj (S.component i)

variable {S : StableAtlasFamily} {X Y : Atl}

def follow (p : Representative (reports S) X) : Route S X :=
  ⟨p.value.down.index (), p.arrow ≫ StaAtlTravInc.map (p.value.down.component ())⟩

def route : Value (reports S) X → Route S X :=
  eliminate follow (by
    rintro _ _ ⟨u, a, x⟩
    change (⟨x.down.index (), (u ≫ StaAtlTravInc.map a) ≫
        StaAtlTravInc.map (x.down.component ())⟩ : Route S X) =
      ⟨x.down.index (), u ≫ StaAtlTravInc.map (a ≫ x.down.component ())⟩
    rw [Category.assoc, StaAtlTravInc.map_comp])

def select (S : StableAtlasFamily) (i : S.Index) :
    stableAtlasAtom (S.component i) ⟶ S where
  index _ := i
  component _ := 𝟙 _

theorem select_factor {B : StaAtlTrav} (a : stableAtlasAtom B ⟶ S) :
    stableAtlasAtomFunctor.map (a.component ()) ≫ select S (a.index ()) = a := by
  apply StableAtlasFamilyHom.ext
  · funext i
    cases i
    rfl
  · intro i
    cases i
    exact heq_of_eq (Category.comp_id (a.component ()))

/-- Place all reindexing on the Atlas side and use the identity
component at the selected tag. -/
def present (p : Route S X) : Value (reports S) X :=
  introduce (F := reports S) p.2 (ULift.up (select S p.1))

theorem route_present (p : Route S X) : route (present p) = p := by
  change (⟨p.1, p.2 ≫ StaAtlTravInc.map (𝟙 (S.component p.1))⟩ : Route S X) = p
  rw [StaAtlTravInc.map_id, Category.comp_id]

theorem present_route (v : Value (reports S) X) : present (route v) = v := by
  induction v using Quot.inductionOn with
  | _ p =>
    have h := move (F := reports S) p.arrow (p.value.down.component ())
      (ULift.up (select S (p.value.down.index ())))
    change _ = introduce (F := reports S) p.arrow (ULift.up
      (stableAtlasAtomFunctor.map (p.value.down.component ()) ≫
        select S (p.value.down.index ()))) at h
    rw [select_factor] at h
    exact h

/-- There are no further identifications, even if two tags have identical
component Atlases. No separation premise is needed for this calculation. -/
-- ALIGN: STACONFDA-ROUTE.
def routeEquiv : Value (reports S) X ≃ Route S X :=
  ⟨route, present, present_route, route_present⟩

-- ALIGN: STACONFDA-ROUTE-REINDEX.
theorem route_reindex (f : Y ⟶ X) (v : Value (reports S) X) :
    route (StableDataTransversal.reindex f v) = ⟨(route v).1, f ≫ (route v).2⟩ := by
  induction v using Quot.inductionOn with
  | _ p =>
    change (⟨p.value.down.index (), (f ≫ p.arrow) ≫
        StaAtlTravInc.map (p.value.down.component ())⟩ : Route S Y) =
      ⟨p.value.down.index (), f ≫ p.arrow ≫ StaAtlTravInc.map (p.value.down.component ())⟩
    rw [Category.assoc]

variable {I : Type} {family : Family I} {A : Atlas}

/-- Read a tag from the actual stored singleton morphism. -/
-- ALIGN: STACONFDA-ROUTE-STORED.
theorem native_route (a : AtlasConfederation.Federation family)
    (p : Raw (Singleton.Value (represented ⟨I, family⟩)) A) :
    route (S := family.interpret) ((federationObservation a).present p) =
      ⟨(run p.value.payload).index (), p.arrow.finiteSemantics ≫
        StaAtlTravInc.map ((run p.value.payload).interpret.component ())⟩ := rfl

/-- At a chosen tag we can always supply the singleton report with its
actual owner and identity component. The Atlas arrow is the only input. -/
def native (i : I) (u : Atlas.Hom A (family.component i).owner) :
    Raw (Singleton.Value (represented ⟨I, family⟩)) A :=
  ⟨family.component i, u, family.component i, rfl,
    (AtlasHom.primitive ⟨fun _ => i, fun _ => .identity⟩ :
      Syntax (Singleton.family (family.component i).owner) ⟨I, family⟩)⟩

-- ALIGN: STACONFDA-ROUTE-PRESENT.
theorem native_present (a : AtlasConfederation.Federation family) (i : I)
    (u : Atlas.Hom A (family.component i).owner) :
    route (S := family.interpret) ((federationObservation a).present (native i u)) =
      ⟨i, u.finiteSemantics⟩ :=
  route_present (S := family.interpret) (X := A.toSemantics) ⟨i, u.finiteSemantics⟩

/-- Include each stored stable primitive and normalize at every join. -/
def underlying {B C : Atlas} (p : Component B C) : Atlas.Hom B C :=
  p.expandNormalized (fun a => a.underlying.underlying.underlying.hom)

theorem underlying_interpret {B C : Atlas} (p : Component B C) :
    (underlying p).finiteSemantics = StaAtlTravInc.map (evaluate p) := by
  induction p with
  | @identity B =>
    exact (Atlas.Hom.finiteSemantics_identity B).trans
      (StaAtlTravInc.map_id (stable (atlasWitness B))).symm
  | primitive a => rfl
  | composite g f hg hf =>
    change Atlas.Hom.finiteSemantics (AtlasHom.composeAtlasHoms (underlying g) (underlying f)) =
      StaAtlTravInc.map (evaluate f ≫ evaluate g)
    rw [Atlas.Hom.finiteSemantics_compose, hg, hf, StaAtlTravInc.map_comp]

/-- A tagged arrow is reachable exactly when its single Atlas arrow has a
native implementation. No extra choice of intermediate Atlas is needed. -/
-- ALIGN: STACONFDA-ROUTE-REACHABLE.
theorem reachable_iff (a : AtlasConfederation.Federation family) (i : I)
    (f : A.toSemantics ⟶ (family.component i).owner.toSemantics) :
    (∃ p : Raw (Singleton.Value (represented ⟨I, family⟩)) A,
      route (S := family.interpret) ((federationObservation a).present p) = ⟨i, f⟩) ↔
      ∃ u : Atlas.Hom A (family.component i).owner, u.finiteSemantics = f := by
  constructor
  · rintro ⟨p, hp⟩
    rw [native_route] at hp
    obtain ⟨rfl, heq⟩ := Sigma.mk.inj hp
    refine ⟨AtlasHom.composeAtlasHoms (underlying ((run p.value.payload).component ())) p.arrow, ?_⟩
    rw [Atlas.Hom.finiteSemantics_compose, underlying_interpret]
    exact eq_of_heq heq
  · rintro ⟨u, rfl⟩
    exact ⟨native i u, native_present a i u⟩

end
end Datra.Executable.StableConfederalData.Federation
