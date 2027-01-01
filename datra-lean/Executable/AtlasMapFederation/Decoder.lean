import Executable.AtlasMapFederation.Probe
import Executable.Atlas.Owners

/-! Navigation decoders are part of the input. This file constructs a
fresh representative when proving coverage, while testing the entire
optional output of any supplied decoder, even outside its image. -/

namespace Datra.Executable.AtlasMapFederation.Native
open CategoryTheory Opposite AtlasConfederation
open Datra.Semantics (IsAtlasMap IsAtlasMapFederation)
open StableDataTransversal (Raw)

noncomputable section

variable {I : Type} {family : Family I} (a : Federation family) {A X : Atlas}

def denote (p : Yoneda Input A X) : X.toSemantics ⟶ A.toSemantics :=
  (lower p.getYoneda).finiteSemantics

theorem denote_onto (X A : Atlas) : Function.Surjective (denote (X := X) (A := A)) := by
  intro f
  obtain ⟨h, rfl⟩ := Atlas.Hom.finiteSemantics_surjective X A f
  exact ⟨⟨raisePath h⟩, congrArg Atlas.Hom.finiteSemantics (lower_raise h)⟩

abbrev Value (a : Federation family) (X : Atlas) :=
  a.interpret.toDaTra.obj (op X.toSemantics)

/-- Exact analogue of the decoder condition in Navigation.Presentation
at executable owners. The result forgets syntax only inside Some. -/
def Respects (n : Navigation Input A (Raw (Report family))) : Prop :=
  ∀ {X : Atlas} (x y : Raw (Report family) X), fromNative a x = fromNative a y →
    (navigationPreimage n x).map denote = (navigationPreimage n y).map denote

theorem respects_iff (n : Navigation Input A (Raw (Report family))) :
    Respects a n ↔ ∃ d : ∀ {X : Atlas}, Value a X → Option (X.toSemantics ⟶ A.toSemantics),
      ∀ {X : Atlas} (p : Raw (Report family) X),
        (navigationPreimage n p).map denote = d (X := X) (fromNative a p) := by
  constructor
  · intro h
    refine ⟨fun {X} x => (navigationPreimage n
      (Function.surjInv (fromNative_onto a X) x)).map denote, ?_⟩
    exact fun {X} p => h _ _ (Function.surjInv_eq (fromNative_onto a X) _).symm
  · rintro ⟨d, hd⟩ X p q eq
    rw [hd p, hd q, eq]

variable (i : I) (u : Atlas.Morphism A (family.component i).owner)

def post (f : X.toSemantics ⟶ A.toSemantics) : Value a X :=
  (routes a.interpret _).symm ⟨i, f ≫ u.finiteSemantics⟩

theorem post_injective (hu : Mono u.finiteSemantics) (X : Atlas) :
    Function.Injective (post a i u (X := X)) := by
  intro f g eq
  have h := (routes a.interpret _).symm.injective eq
  exact (cancel_mono u.finiteSemantics).mp (eq_of_heq (Sigma.mk.inj h).2)

theorem post_component (p : Yoneda Input A X) :
    fromNative a (component family i u p) = post a i u (denote p) :=
  (routes a.interpret _).eq_symm_apply.mpr (navigationAt_route family i u a p)

/-- Recover exact input paths on the image. If the input was presented
differently, lift the semantic partial inverse to a representative. -/
def decode (p : Raw (Report family) X) : Option (Yoneda Input A X) :=
  match Function.partialInv (component family i u) p with
  | some x => some x
  | none => (Function.partialInv (post a i u (X := X)) (fromNative a p)).map
      (Function.surjInv (denote_onto X A))

theorem decode_component (p : Yoneda Input A X) :
    decode a i u (component family i u p) = some p := by
  rw [decode, Function.partialInv_left (component_injective family i u X)]

theorem decode_denote (hu : Mono u.finiteSemantics) (p : Raw (Report family) X) :
    (decode a i u p).map denote =
      Function.partialInv (post a i u (X := X)) (fromNative a p) := by
  unfold decode
  split
  next q h =>
    have hp := (Function.partialInv_of_injective (component_injective family i u X) q p).mp h
    rw [← hp, post_component, Function.partialInv_left (post_injective a i u hu X)]
    rfl
  next =>
    cases Function.partialInv (post a i u (X := X)) (fromNative a p) with
    | none => rfl
    | some f => exact congrArg some (Function.surjInv_eq (denote_onto X A) f)

def liftNavigation : Navigation Input A (Raw (Report family)) :=
  { navigationAt family i u with
    preimage := ⟨fun p => decode a i u p⟩
    leftInverse := fun p => decode_component a i u p }

theorem lift_respects (hu : Mono u.finiteSemantics) : Respects a (liftNavigation a i u) := by
  intro X x y eq
  exact (decode_denote a i u hu x).trans
    ((congrArg (Function.partialInv (post a i u (X := X))) eq).trans
      (decode_denote a i u hu y).symm)

/-- These are the ownership, action, unit and decoder conditions of a
navigation presentation, using the actual stored raw action. -/
structure Presented (n : Navigation Input A (Raw (Report family))) : Prop where
  owner : n.atlas.owner = A
  into : NavigationInto (forgotten family) n
  unit : ∀ {X} (p : Yoneda Input A X),
    fromNative a (mapNavigation n (mapYoneda p.getYoneda ⟨.identity⟩)) =
      fromNative a (mapNavigation n p)
  decode : Respects a n

variable {a} {n : Navigation Input A (Raw (Report family))}

def selected (a : Federation family) (n : Navigation Input A (Raw (Report family))) :=
  routes a.interpret _ (fromNative a (mapNavigation n ⟨.identity⟩))

theorem Presented.path (h : Presented a n) (p : Yoneda Input A X) :
    routes a.interpret _ (fromNative a (mapNavigation n p)) =
      ⟨(selected a n).1, denote p ≫ (selected a n).2⟩ := by
  rw [← h.unit p]
  have between := (navigationInto_iff _ _).mp h.into
  have eq : mapNavigation n (mapYoneda p.getYoneda ⟨.identity⟩) =
      Raw.reindex (lower p.getYoneda) (mapNavigation n ⟨.identity⟩) :=
    between.square p.getYoneda ⟨.identity⟩
  rw [eq, fromNative_reindex, routes_natural]
  rfl

theorem Presented.mono (h : Presented a n) : Mono (selected a n).2 := by
  apply Probe.mono_of_point
  intro f g same
  obtain ⟨p, rfl⟩ := denote_onto Probe.point A f
  obtain ⟨q, rfl⟩ := denote_onto Probe.point A g
  have eq := h.decode (mapNavigation n p) (mapNavigation n q) (by
    apply (routes a.interpret _).injective
    rw [h.path p, h.path q, same])
  rw [navigationLeftInverse, navigationLeftInverse] at eq
  exact Option.some.inj eq

variable (a)

theorem lift_presented (hu : Mono u.finiteSemantics) : Presented a (liftNavigation a i u) where
  owner := rfl
  into := rfl
  unit := by
    intro X p
    change fromNative a (component family i u (mapYoneda p.getYoneda ⟨.identity⟩)) =
      fromNative a (component family i u p)
    rw [post_component, post_component]
    apply congrArg (post a i u (X := X))
    change Atlas.Hom.finiteSemantics (lower (AtlasHom.presheafCompose .identity p.getYoneda)) = _
    rw [lower_compose, StableDataTransversal.finite_presheafCompose, lower,
      Atlas.Hom.finiteSemantics_identity, Category.comp_id]
    rfl
  decode := lift_respects a i u hu

/-- The equality concerns the full component arrow at every input,
while the optional decoder remains defined on all presentations. -/
theorem mono_route (f : A.toSemantics ⟶ (family.component i).owner.toSemantics) (hf : Mono f) :
    ∃ n : Navigation Input A (Raw (Report family)), Presented a n ∧
      ∀ {X} (p : Yoneda Input A X),
        routes a.interpret _ (fromNative a (mapNavigation n p)) = ⟨i, denote p ≫ f⟩ := by
  let g : Atlas.Morphism A (family.component i).owner := .primitive (Atlas.Realization.primitive f)
  have same : g.finiteSemantics = f := Atlas.Realization.realizes f
  refine ⟨liftNavigation a i g, lift_presented a i g (same.symm ▸ hf), ?_⟩
  intro X p
  rw [← same]
  exact navigationAt_route family i g a p

/-- It suffices to test presented navigations at executable owners.
The two-page test witnesses any failure even at a semantic source with
no supplied realization. No equality of arbitrary owners is assumed. -/
theorem map_iff_presented :
    IsAtlasMapFederation a.interpret ↔
      ∀ {A : Atlas} (n : Navigation Input A (Raw (Report family))),
        Presented a n → IsAtlasMap A.toSemantics := by
  constructor
  · intro h A n p
    exact (map_iff _).mp h (selected a n).1 (selected a n).2 p.mono
  · intro h
    apply (Probe.mono_test _).mpr
    intro j f hf
    obtain ⟨n, p, _⟩ := mono_route a j (A := Probe.atlas) f hf
    exact Probe.not_map (h n p)

/-- The raw owner is retained when constructing coverage at the origin. -/
def chooseMap (X : RawAtlasOwner) (h : IsAtlasMap X.toAtlas.toSemantics) : RawAtlasMap := by
  refine ⟨X, AtlasMap.atlasMap X.toAtlas ?_⟩
  rw [FolioData.ValidElement.originElement_interpretation]
  intro d
  let x := X.toAtlas.toSemantics.Fo.originElement
  let y := (FolioData.ValidElement.fromFinite X.toAtlas.pages).obj x
  have covered : X.toAtlas.Covered y d := (X.toAtlas.covered_interpretation x d).mpr (h d)
  exact ⟨_, X.toAtlas.findAtlasCoverage_spec y d covered⟩

/-- A witness that a navigation is presented at this *stored* owner. -/
abbrev PresentedCallback (a : Federation family) :=
  ∀ (X : RawAtlasOwner) (n : Navigation Input X.toAtlas (Raw (Report family))),
    Presented a n → {m : RawAtlasMap // m.owner = X ∧ ExpeditionOwner m n}

theorem map_iff_callback :
    IsAtlasMapFederation a.interpret ↔ Nonempty (PresentedCallback a) := by
  constructor
  · intro h
    refine ⟨fun X n p => ⟨chooseMap X ((map_iff_presented a).mp h n p), rfl, ?_⟩⟩
    exact congrArg atlasOwner p.owner
  · rintro ⟨choose⟩
    apply (Probe.mono_test _).mpr
    intro j f hf
    obtain ⟨n, p, _⟩ := mono_route a j (A := Probe.atlas) f hf
    obtain ⟨m, hm, _⟩ := choose Probe.stored n p
    apply Probe.not_map
    exact (congrArg (fun X : RawAtlasOwner => IsAtlasMap X.toAtlas.toSemantics) hm).mp m.value.isAtlasMap

/-- Every semantic navigation has an executable source. Its presented
navigation uses exactly the same route, on every input, after transporting
along the source equality. -/
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-COVERAGE.
theorem cover_navigation (sem : Datra.Semantics.Navigation a.interpret.toDaTra) :
    ∃ (A : Atlas) (n : Navigation Input A (Raw (Report family))) (e : A.toSemantics = sem.A),
      Presented a n ∧ ∀ {X} (p : Yoneda Input A X),
        fromNative a (mapNavigation n p) =
          sem.hom.app (op X.toSemantics) (ULift.up (denote p ≫ eqToHom e)) := by
  obtain ⟨X, eq⟩ := Atlas.Realization.onto sem.A
  let r := routes a.interpret sem.A (sem.hom.app (op sem.A) (ULift.up (𝟙 sem.A)))
  haveI h : Mono r.2 := navigation_mono (F := a.interpret) sem
  have mono : Mono (eqToHom eq ≫ r.2) := by infer_instance
  obtain ⟨n, hn, path⟩ := mono_route a r.1 (A := X) _ mono
  refine ⟨X, n, eq, hn, ?_⟩
  intro Y p
  apply (routes a.interpret _).injective
  rw [path p, navigation_path sem, Category.assoc]

end
end Datra.Executable.AtlasMapFederation.Native
