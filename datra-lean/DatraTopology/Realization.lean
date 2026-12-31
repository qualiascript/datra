import DatraTopology.FolioSum

/-!
# Finite folio sums as atlas merges

Sort the occupied blocks and their members, then parenthesize each list
to the right. A singleton stays a singleton. Inserting an extra empty
merge would change the stored atlas even when its tag set is unchanged.
-/

namespace Datra.Topology.FolioSum

open CategoryTheory Datra.Semantics

universe u v w z

/-- A shape retains the input labels before any atlas is supplied. -/
inductive Shape (ι : Type) where
  | empty
  | leaf (label : ι)
  | join (left right : Shape ι)
  deriving DecidableEq

variable {ι : Type}

namespace Shape

def labels : Shape ι → List ι
  | .empty => []
  | .leaf i => [i]
  | .join a b => a.labels ++ b.labels

def pack : List (Shape ι) → Shape ι
  | [] => .empty
  | [a] => a
  | a :: b :: rest => .join a (pack (b :: rest))

@[simp] theorem labels_pack (xs : List (Shape ι)) :
    (pack xs).labels = xs.flatMap labels := by
  induction xs using pack.induct with
  | case1 => rfl
  | case2 a => simp [pack]
  | case3 a b rest ih => rw [pack, labels, ih]; simp

/-- Assemble the actual preprint confederation, retaining both input
presentations and their component morphisms at every binary node. -/
def realize (F : ι → AtlConf) : Shape ι → AtlConf
  | .empty => stableAtlasUnit
  | .leaf i => F i
  | .join a b => stableAtlasMerge (a.realize F) (b.realize F)

/-- Evaluate the same tree directly at the atlas level. -/
def atlas (F : ι → Atl) : Shape ι → Atl
  | .empty => AtlI
  | .leaf i => F i
  | .join a b => AtlMerge (a.atlas F) (b.atlas F)

theorem forget_realize (t : Shape ι) (F : ι → AtlConf) :
    (t.realize F).toAtlas = t.atlas (fun i => (F i).toAtlas) := by
  induction t with
  | empty | leaf => rfl
  | join a b ha hb => rw [realize, stableAtlasMerge_toAtlas, ha, hb, atlas]

end Shape

noncomputable section

variable (L : FolioSum ι) (X : Finset ι)

def blockOf (i : ι) : ℕ := L.blockNumber (L.rank i)

def occupied : List ℕ := (X.image L.blockOf).sort (· ≤ ·)

def members (d : ℕ) : List ι :=
  letI := LinearOrder.lift' L.rank L.rank.injective
  (X.filter fun i => L.blockOf i = d).sort (· ≤ ·)

@[simp] theorem mem_members {d : ℕ} {i : ι} :
    i ∈ L.members X d ↔ i ∈ X ∧ L.blockOf i = d := by
  simp [members]

theorem members_sorted (d : ℕ) :
    (L.members X d).Pairwise (fun i j => L.rank i < L.rank j) := by
  letI := LinearOrder.lift' L.rank L.rank.injective
  exact Finset.sort_sorted_lt (X.filter fun i => L.blockOf i = d)

theorem members_eq_block {d : ℕ} {i : ι} :
    i ∈ L.members X d ↔ i ∈ L.block (X : Set ι) d := by
  rw [mem_members]
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨hi, L.blockNumber_spec _⟩
  · exact fun h => ⟨h.1, L.blockNumber_rank h⟩

def shape : Shape ι :=
  Shape.pack ((L.occupied X).map fun d =>
    Shape.pack ((L.members X d).map Shape.leaf))

theorem labels_shape :
    (L.shape X).labels = (L.occupied X).flatMap (L.members X) := by
  simp [shape, Shape.labels_pack, List.flatMap_map, Shape.labels]

@[simp] theorem mem_labels_shape (i : ι) :
    i ∈ (L.shape X).labels ↔ i ∈ X := by
  rw [labels_shape, List.mem_flatMap]
  constructor
  · rintro ⟨d, _, hi⟩
    exact ((L.mem_members X).mp hi).1
  · intro hi
    exact ⟨L.blockOf i, Finset.mem_sort _ |>.mpr (Finset.mem_image_of_mem _ hi),
      (L.mem_members X).mpr ⟨hi, rfl⟩⟩

theorem labels_sorted :
    (L.shape X).labels.Pairwise (fun i j => L.rank i < L.rank j) := by
  rw [labels_shape, List.pairwise_flatMap]
  refine ⟨fun d _ => L.members_sorted X d, ?_⟩
  apply (Finset.sort_sorted_lt (X.image L.blockOf)).imp
  intro d e h i hi j hj
  have a := (L.members_eq_block X).mp hi
  have b := (L.members_eq_block X).mp hj
  exact a.2.2.trans_le ((L.grows.monotone h).trans b.2.1)

theorem labels_nodup : (L.shape X).labels.Nodup :=
  (L.labels_sorted X).imp fun h eq => (ne_of_lt h) (congrArg L.rank eq)

end

namespace Shape

variable (F : ι → AtlConf)

/-- A tag names an original input occurrence and a component of that input. -/
def origin : (t : Shape ι) → (t.realize F).Index → Σ i, (F i).Index
  | .empty, x => nomatch x
  | .leaf i, x => ⟨i, x⟩
  | .join a _, .inl x => origin a x
  | .join _ b, .inr y => origin b y

theorem origin_mem (t : Shape ι) (x : (t.realize F).Index) :
    (t.origin F x).1 ∈ t.labels := by
  induction t with
  | empty => exact Empty.elim x
  | leaf => exact List.mem_singleton_self _
  | join a b ha hb =>
    cases x with
    | inl x => exact List.mem_append_left _ (ha x)
    | inr x => exact List.mem_append_right _ (hb x)

theorem origin_component (t : Shape ι) (x : (t.realize F).Index) :
    (t.realize F).component x = (F (t.origin F x).1).component (t.origin F x).2 := by
  induction t with
  | empty => exact Empty.elim x
  | leaf => rfl
  | join a b ha hb =>
    cases x with
    | inl x => exact ha x
    | inr x => exact hb x

theorem origin_injective (t : Shape ι) (hd : t.labels.Nodup) :
    Function.Injective (t.origin F) := by
  induction t with
  | empty => intro x; exact Empty.elim x
  | leaf => exact fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  | join a b ha hb =>
    obtain ⟨da, db, disj⟩ := List.nodup_append'.mp hd
    have diff (x : (a.realize F).Index) (y : (b.realize F).Index)
        (e : a.origin F x = b.origin F y) : False := by
      have m := a.origin_mem F x
      rw [e] at m
      exact disj m (b.origin_mem F y)
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (ha da h)
    · exact False.elim (diff x y h)
    · exact False.elim (diff y x h.symm)
    · exact congrArg Sum.inr (hb db h)

theorem origin_preimage (t : Shape ι) (i : ι) (hi : i ∈ t.labels) (x : (F i).Index) :
    ∃ y, t.origin F y = ⟨i, x⟩ := by
  induction t with
  | empty => cases hi
  | leaf j =>
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨x, rfl⟩
  | join a b ha hb =>
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨y, hy⟩ := ha h
      exact ⟨Sum.inl y, hy⟩
    · obtain ⟨y, hy⟩ := hb h
      exact ⟨Sum.inr y, hy⟩

/-- Interpret the shape on both objects and arrows in any monoidal category. -/
def interpret {D : Type u} [Category.{v} D] {C : Type w} [Category.{z} C]
    [MonoidalCategory C] (G : ι → D ⥤ C) : Shape ι → D ⥤ C
  | .empty => (Functor.const D).obj (MonoidalCategory.tensorUnit C)
  | .leaf i => G i
  | .join a b => (a.interpret G).prod' (b.interpret G) ⋙ MonoidalCategory.tensor C

theorem interpret_obj {D : Type u} [Category.{v} D] (G : ι → D ⥤ AtlConf)
    (t : Shape ι) (d : D) :
    (t.interpret G).obj d = t.realize (fun i => (G i).obj d) := by
  induction t with
  | empty | leaf => rfl
  | join a b ha hb => exact congrArg₂ stableAtlasMerge ha hb

end Shape

variable (L : FolioSum ι) (X : Finset ι) (F : ι → AtlConf)

/-- Exact tag accounting, including when several labels carry equal atlases. -/
noncomputable def tags :
    ((L.shape X).realize F).Index ≃ {p : Σ i, (F i).Index // p.1 ∈ X} :=
  Equiv.ofBijective (fun x => ⟨(L.shape X).origin F x,
    (L.mem_labels_shape X _).mp ((L.shape X).origin_mem F x)⟩) (by
      constructor
      · intro x y h
        exact (L.shape X).origin_injective F (L.labels_nodup X) (congrArg Subtype.val h)
      · rintro ⟨⟨i, x⟩, h⟩
        obtain ⟨y, hy⟩ := (L.shape X).origin_preimage F i ((L.mem_labels_shape X i).mpr h) x
        exact ⟨y, Subtype.ext hy⟩)

/-- An infinite set of distinct occurrences cannot be the leaves of a
single stored merge presentation, regardless of the component data. -/
theorem no_infinite_presentation {α : Type*} [Infinite α] (p : AtlasMergePresentation) :
    ¬ Nonempty (α ≃ p.Leaf) := by
  rintro ⟨e⟩
  exact not_injective_infinite_finite e e.injective

/-! ### Two singleton blocks -/

/-- Occupied ranks 0 and 1 in the layout of unit-width blocks. -/
def unitWidths : FolioSum ℕ where
  rank := Function.Embedding.refl _
  cut := id
  start := rfl
  grows := strictMono_id

@[simp] theorem unitWidths_blockOf (n : ℕ) : unitWidths.blockOf n = n := by
  have h := unitWidths.blockNumber_spec n
  change unitWidths.blockOf n ≤ n ∧ n < unitWidths.blockOf n + 1 at h
  omega

theorem unitWidths_members (X : Finset ℕ) (n : ℕ) (h : n ∈ X) :
    unitWidths.members X n = [n] := by
  have e : X.filter (fun i => unitWidths.blockOf i = n) = {n} := by
    ext i
    simp only [Finset.mem_filter, unitWidths_blockOf, Finset.mem_singleton]
    exact ⟨And.right, fun eq => ⟨eq.symm ▸ h, eq⟩⟩
  unfold members
  rw [e, Finset.sort_singleton]

theorem binary_shape :
    unitWidths.shape (Finset.range 2) = .join (.leaf 0) (.leaf 1) := by
  have e : unitWidths.occupied (Finset.range 2) = [0,1] := by
    have h : unitWidths.blockOf = id := funext unitWidths_blockOf
    rw [occupied, h, Finset.image_id, Finset.sort_range]
    rfl
  rw [shape, e, List.map_cons, List.map_cons, List.map_nil,
    unitWidths_members _ 0 (by decide), unitWidths_members _ 1 (by decide)]
  rfl

/-- Put the two projections in the two occupied slots. -/
def inputs (C : Type u) [Category.{v} C] (n : ℕ) : C × C ⥤ C :=
  if n = 0 then CategoryTheory.Prod.fst C C else CategoryTheory.Prod.snd C C

noncomputable def binary (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    C × C ⥤ C :=
  (unitWidths.shape (Finset.range 2)).interpret (inputs C)

/-- This is equality of bifunctors, including their morphism actions. -/
theorem binary_eq_tensor (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    binary C = MonoidalCategory.tensor C := by
  rw [binary, binary_shape]
  rfl

theorem binary_eq_atlasHorizontal : binary AtlConf = AtlHorSum := by
  rw [binary_eq_tensor]
  rfl

theorem binary_forget (A B : AtlConf) :
    ((binary AtlConf).obj (A, B)).toAtlas = AtlMerge A.toAtlas B.toAtlas := by
  rw [binary_eq_atlasHorizontal]
  rfl

theorem binary_eq_horizontal : binary StaConfDaMon = HorSum :=
  binary_eq_tensor _

open scoped CategoryTheory.MonoidalCategory.ExternalProduct

/-- The current presheaf horizontal sum is the pointwise left Kan
extension along the opposite of the two-slot atlas realization. -/
theorem horizontal_isDay (A B : StaConfDaMon) :
    ∃ η : StaConfDaInc.obj A ⊠ StaConfDaInc.obj B ⟶
      ((prodOpEquiv AtlConf (D := AtlConf)).inverse ⋙ (binary AtlConf).op) ⋙
        StaConfDaInc.obj (HorSum.obj (A,B)),
      Nonempty (Functor.LeftExtension.mk (StaConfDaInc.obj (HorSum.obj (A,B))) η).IsPointwiseLeftKanExtension := by
  rw [binary_eq_tensor]
  exact ⟨MonoidalCategory.DayConvolution.unit (StaConfDaInc.obj A) (StaConfDaInc.obj B),
    ⟨MonoidalCategory.DayConvolution.isPointwiseLeftKanExtensionUnit (StaConfDaInc.obj A) (StaConfDaInc.obj B)⟩⟩

end Datra.Topology.FolioSum
