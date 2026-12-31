import Semantics

/-!
# Base change for structured data and dependent arguments

Elementary order criteria, stable restriction, and observations of atlas data.
These constructions use the definitions of the Datra preprint directly.
-/

namespace Datra.Topology

open CategoryTheory Datra.Semantics

/-- An increasing enumeration is unique if it exists. At the first
disagreement, the smaller value must already occur earlier in the other
enumeration, so the two enumerations cannot have the same range. -/
theorem orderedEnumeration_unique {A B : Type*} [LinearOrder A] [WellFoundedLT A]
    [LinearOrder B] {f g : A → B} (hf : StrictMono f) (hg : StrictMono g)
    (same : Set.range f = Set.range g) : f = g := by
  funext a
  induction a using WellFoundedLT.induction with
  | ind a earlier =>
    rcases lt_trichotomy (f a) (g a) with h | h | h
    · obtain ⟨b, hb⟩ := (show f a ∈ Set.range g from same ▸ Set.mem_range_self a)
      have before := hg.lt_iff_lt.mp (hb.trans_lt h)
      exact False.elim ((hf before).ne ((earlier b before).trans hb))
    · exact h
    · obtain ⟨b, hb⟩ := (show g a ∈ Set.range f from same.symm ▸ Set.mem_range_self a)
      have before := hf.lt_iff_lt.mp (hb.trans_lt h)
      exact False.elim ((hg before).ne ((earlier b before).symm.trans hb))

/-- A surjection groups positions into ordered blocks exactly when every
choice of one representative per block preserves strict order. -/
theorem monotone_iff_sections_strictMono {A B : Type*} [LinearOrder A] [LinearOrder B]
    {q : A → B} (onto : Function.Surjective q) :
    Monotone q ↔ ∀ s : B → A, Function.RightInverse s q → StrictMono s := by
  constructor
  · intro mono s sectionLaw i j hij
    by_contra! h
    have reverse := mono h
    rw [sectionLaw j, sectionLaw i] at reverse
    exact (not_le_of_gt hij) reverse
  · intro ordered a b hab
    by_contra! inversion
    choose r hr using onto
    -- Keep these two representatives and choose the others arbitrarily.
    let s := fun i => if i = q a then a else if i = q b then b else r i
    have sectionLaw : Function.RightInverse s q := by
      intro i
      by_cases ha : i = q a
      · simp [s, ha]
      by_cases hb : i = q b
      · simp [s, hb, inversion.ne]
      · simp [s, ha, hb, hr]
    have bad := ordered s sectionLaw inversion
    exact (not_lt_of_ge hab) (by simpa [s, inversion.ne] using bad)

/-- Apply the section criterion to the chains used by the preprint. -/
theorem consolidation_section {X Y : Con} (p : ConHom X Y) (s : Y.Obj → X.Obj)
    (hs : Function.RightInverse s p.toFun) : StrictMono s :=
  (monotone_iff_sections_strictMono p.point_surjective).mp p.monotone s hs

/-- Following a page arrow leaves the origin unchanged. In particular,
coverage is both preserved and reflected within a single atlas. -/
theorem covered_map_iff (X : Atl) {x y : X.El} (u : x ⟶ y) (t : X.Da.obj x) :
    Covered X y (X.Da.map u t) ↔ Covered X x t := by
  unfold Covered
  rw [originImage_map]

/-- Final regions tag the elements of the covered extent uniquely. -/
noncomputable def regionalDecomposition (X : Atl) :
    (Σ k : TerritoryIndex X, territory X k) ≃ coalition X := by
  let includeRegion : (Σ k : TerritoryIndex X, territory X k) → {v : extent X // Covered X X.Fo.originElement v} :=
    fun p => ⟨originImage X (X.Pa.cell X.Fo.lastBase p.1) p.2,
      by exact ⟨p.1, p.2, originImage_origin X _⟩⟩
  refine Equiv.ofBijective includeRegion ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have same : originImage X (X.Pa.cell X.Fo.lastBase i) a =
        originImage X (X.Pa.cell X.Fo.lastBase j) b := congrArg Subtype.val h
    have hij : i = j := by
      by_contra different
      exact X.disjoint X.Fo.lastBase i j different a b same
    subst j
    have eq : a = b := (X.Da.map (X.Fo.toOrigin (X.Pa.cell X.Fo.lastBase i))).injective same
    cases eq
    rfl
  · rintro ⟨v, hv⟩
    obtain ⟨i, a, h⟩ := hv
    rw [originImage_origin] at h
    exact ⟨⟨i, a⟩, Subtype.ext h.symm⟩

/-! ### Persistence of optional arguments -/

section Defaults

variable {C : Type*} [Category C] (K : C ⥤ Type*) (D : ∀ X, Set (K.obj X))

/-- A retained optional position remains optional after specialization. -/
def PersistentDefaults : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), K.map f ⁻¹' D Y ⊆ D X

/-- Every retained member of U can be omitted in the source of f. -/
def MayOmit {Y : C} (U : Set (K.obj Y)) : Presieve Y :=
  fun X f => K.map f ⁻¹' U ⊆ D X

/-- It suffices to test downward closure on the identity and U = D Y. -/
theorem persistentDefaults_iff :
    PersistentDefaults K D ↔
      ∀ {Y : C} (U : Set (K.obj Y)) {X Z : C} (f : X ⟶ Y) (g : Z ⟶ X),
        MayOmit K D U f → MayOmit K D U (g ≫ f) := by
  constructor
  · intro h Y U X Z f g hf i hi
    apply h g
    apply hf
    simpa only [Set.mem_preimage, K.map_comp, types_comp_apply] using hi
  · intro h X Y f
    have hid : MayOmit K D (D Y) (𝟙 Y) := by
      intro i hi
      simpa using hi
    simpa only [Category.comp_id, MayOmit] using h (D Y) (𝟙 Y) f hid

/-- The sieve records changes of context, while U records positions. -/
def omissionSieve (h : PersistentDefaults K D) {Y : C} (U : Set (K.obj Y)) : Sieve Y where
  arrows := MayOmit K D U
  downward_closed := fun hf g => (persistentDefaults_iff K D).mp h U _ g hf

/-- First restrict the question or first ask it on the composite. -/
theorem omissionSieve_pullback (h : PersistentDefaults K D) {X Y : C}
    (f : X ⟶ Y) (U : Set (K.obj Y)) :
    (omissionSieve K D h U).pullback f = omissionSieve K D h (K.map f ⁻¹' U) := by
  apply Sieve.ext
  intro Z g
  change (K.map (g ≫ f) ⁻¹' U ⊆ D Z) ↔ (K.map g ⁻¹' (K.map f ⁻¹' U) ⊆ D Z)
  rw [K.map_comp]
  rfl

/-- The truth value is maximal precisely when the omission is already
permitted in the given context. -/
theorem omissionSieve_top_iff (h : PersistentDefaults K D) {Y : C}
    (U : Set (K.obj Y)) : omissionSieve K D h U = ⊤ ↔ U ⊆ D Y := by
  rw [← Sieve.id_mem_iff_eq_top]
  change (K.map (𝟙 Y) ⁻¹' U ⊆ D Y) ↔ U ⊆ D Y
  rw [K.map_id]
  rfl

end Defaults

/-- Supplied arguments have already been matched to positions. -/
abbrev PartialSection {I : Type*} (R : I → Type*) := ∀ i, Option (R i)

namespace PartialSection

variable {I J : Type*} {R : I → Type*}

def reindex (f : J → I) (a : PartialSection R) : PartialSection (R ∘ f) :=
  fun j => a (f j)

def fill (defaults supplied : PartialSection R) : PartialSection R :=
  fun i => (supplied i).or (defaults i)

/-- Reindexing commutes with right-biased override. -/
theorem reindex_fill (f : J → I) (d a : PartialSection R) :
    reindex f (fill d a) = fill (reindex f d) (reindex f a) := rfl

/-- Every position has a value. -/
def Complete (a : PartialSection R) : Prop := ∀ i, ∃ v, a i = some v

theorem Complete.reindex {a : PartialSection R} (ha : Complete a) (f : J → I) :
    Complete (PartialSection.reindex f a) :=
  fun j => ha (f j)

/-- A missing middle argument disappears when we keep only the endpoints. -/
example : ∃ a : PartialSection (fun _ : Fin 3 => Nat),
    ¬ Complete a ∧ Complete (reindex (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2) a) := by
  refine ⟨fun i => if i = 1 then none else some 7, ?_, ?_⟩
  · intro h
    simpa using h 1
  · intro i
    fin_cases i <;> exact ⟨(7 : Nat), rfl⟩

end PartialSection

/-- A sieve covers if it contains every arrow from a designated object.
For transitivity it suffices to test the identity of each such object. -/
def topologyFromObjects {C : Type*} [Category C] (P : C → Prop) :
    GrothendieckTopology C where
  sieves X := {S | ∀ (Y : C), P Y → ∀ f : Y ⟶ X, S f}
  top_mem' _ _ _ _ := trivial
  pullback_stable' _ _ _ f h Y hY g := h Y hY (g ≫ f)
  transitive' := by
    intro X S hS R hR Y hY f
    have h : R (𝟙 Y ≫ f) := hR (hS Y hY f) Y hY (𝟙 Y)
    simpa using h

/-- Test a sieve of transversals on all Atlas Maps. -/
def charterTopology : GrothendieckTopology AtlTrav :=
  topologyFromObjects (fun X : AtlTrav => IsAtlasMap X.obj)

/-- The chart inclusion alone tests whether a sieve covers.
Every transversal from a map factors through this inclusion. -/
theorem charter_cover_iff {X : AtlTrav} (S : Sieve X) :
    S ∈ charterTopology X ↔ S (chartCounitTrav X) := by
  constructor
  · intro h
    exact h _ (chart_isAtlasMap X.obj) (chartCounitTrav X)
  · intro h Y hY f
    let A : AtlTravMap := ⟨Y, hY⟩
    have factor : AtlTravMapInc.map (chartHomEquiv A X f) ≫ chartCounitTrav X = f :=
      (chartHomEquiv A X).symm_apply_apply f
    exact factor ▸ S.downward_closed h (AtlTravMapInc.map (chartHomEquiv A X f))

universe v

/-- Observe a stable data transversal on one-page inputs. -/
def onDominions : StaDaTrav.{v} ⥤ (DomInsᵒᵖ ⥤ Type v) :=
  (Functor.whiskeringLeft _ _ _).obj DomInc.op

/-- A domanial observation can be made on an atlas by taking its coalition. -/
def viaCoalition : (DomInsᵒᵖ ⥤ Type v) ⥤ StaDaTrav.{v} :=
  (Functor.whiskeringLeft _ _ _).obj Coa.op

/-- The inverse and direct image adjunction on presheaves. -/
noncomputable def observationAdjunction : onDominions.{v} ⊣ viaCoalition.{v} :=
  dominionAdjunction.op.whiskerLeft (Type v)

/-- To observe a structured input, restrict it along the coalition counit,
then run the observation on the resulting one-page input. -/
theorem observation_factorization {F : StaDaTrav.{v}} {Q : DomInsᵒᵖ ⥤ Type v}
    (a : F ⟶ viaCoalition.obj Q) (X : StaAtlTrav) (x : F.obj (Opposite.op X)) :
    a.app (Opposite.op X) x =
      (observationAdjunction.homEquiv F Q |>.symm a).app (Opposite.op (Coa.obj X))
        (F.map (dominionAdjunction.counit.app X).op x) := by
  let b := (observationAdjunction.homEquiv F Q).symm a
  have h : a = observationAdjunction.unit.app F ≫ viaCoalition.map b :=
    ((observationAdjunction.homEquiv F Q).apply_symm_apply a).symm
  exact congrArg (fun t : F ⟶ viaCoalition.obj Q => t.app (Opposite.op X) x) h

/-- Equal restrictions cannot be distinguished by a domanial observation. -/
theorem observation_eq {F : StaDaTrav.{v}} {Q : DomInsᵒᵖ ⥤ Type v}
    (a : F ⟶ viaCoalition.obj Q) (X : StaAtlTrav) (x y : F.obj (Opposite.op X))
    (h : F.map (dominionAdjunction.counit.app X).op x =
         F.map (dominionAdjunction.counit.app X).op y) :
    a.app (Opposite.op X) x = a.app (Opposite.op X) y := by
  rw [observation_factorization a X x, observation_factorization a X y, h]

/-- The restriction itself is an observation, so the criterion is exact. -/
theorem observation_iff {F : StaDaTrav.{v}} (X : StaAtlTrav)
    (x y : F.obj (Opposite.op X)) :
    (∀ (Q : DomInsᵒᵖ ⥤ Type v) (a : F ⟶ viaCoalition.obj Q),
      a.app (Opposite.op X) x = a.app (Opposite.op X) y) ↔
    F.map (dominionAdjunction.counit.app X).op x =
    F.map (dominionAdjunction.counit.app X).op y := by
  constructor
  · intro h
    exact h (onDominions.obj F) (observationAdjunction.unit.app F)
  · intro h Q a
    exact observation_eq a X x y h

/-- Restriction to one-page inputs preserves finite limits pointwise. -/
theorem onDominions_leftExact : Limits.PreservesFiniteLimits onDominions.{v} := by
  unfold onDominions
  infer_instance

/-- Coalizing a one-page input recovers the original dominion. -/
theorem observation_counit_iso : IsIso observationAdjunction.{v}.counit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro Q
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro D
  change IsIso (Q.map (coaDomIncIso D.unop).inv.op)
  infer_instance

/-- The direct image exhibits a geometric inclusion. -/
noncomputable def viaCoalition_fullyFaithful : viaCoalition.{v}.FullyFaithful := by
  letI := observation_counit_iso.{v}
  exact observationAdjunction.fullyFaithfulROfIsIsoCounit

end Datra.Topology
