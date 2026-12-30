import Executable.Atlas.Merge.DataInterpretation

namespace Datra.Executable
open CategoryTheory Opposite
noncomputable section

namespace FolioData.Comparison

variable {origin final : Page} {s : FolioData origin final} {t : Datra.Semantics.Folio}
  (c : Comparison s t)

/-- Identify a particular pair of finite pages before applying the cell
equivalence. Padding may choose a page strictly below the requested index. -/
def atIndex (i : Fin s.depth) (j : Fin t.length) (same : i = c.index.symm j) :
    (s.toSemantics.core.obj i).unop.Obj ≃ (t.core.obj j).unop.Obj :=
  (Equiv.cast (congrArg (fun n => (s.toSemantics.core.obj n).unop.Obj) same)).trans (c.cell j)

theorem atIndex_natural {i j : Fin s.depth} {k l : Fin t.length}
    (left : i = c.index.symm k) (right : j = c.index.symm l)
    (h : i ≤ j) (h' : k ≤ l) (x : (s.toSemantics.core.obj j).unop.Obj) :
    c.atIndex i k left ((s.toSemantics.core.map (homOfLE h)).unop x) =
      (t.core.map (homOfLE h')).unop (c.atIndex j l right x) := by
  subst i j
  exact c.natural h' x

theorem padded_index (n : ℕ) :
    s.toSemantics.paddedIndex n = c.index.symm (t.paddedIndex n) := by
  apply Fin.ext
  change min n (s.depth - 1) = min n (t.length - 1)
  rw [c.length_eq]

def padded (n : ℕ) :
    (s.toSemantics.core.obj (s.toSemantics.paddedIndex n)).unop.Obj ≃
      (t.core.obj (t.paddedIndex n)).unop.Obj :=
  c.atIndex _ _ (c.padded_index n)

theorem padded_natural {i j : ℕ} (h : i ≤ j)
    (x : (s.toSemantics.core.obj (s.toSemantics.paddedIndex j)).unop.Obj) :
    c.padded i ((s.toSemantics.core.map (homOfLE (s.toSemantics.paddedIndex_mono h))).unop x) =
      (t.core.map (homOfLE (t.paddedIndex_mono h))).unop (c.padded j x) :=
  c.atIndex_natural (c.padded_index i) (c.padded_index j) _ _ x

theorem element_atIndex (i : Fin s.depth) (j : Fin t.length) (same : i = c.index.symm j)
    (x : (s.toSemantics.core.obj i).unop.Obj) :
    c.elementEquiv ⟨op i, x⟩ = ⟨op j, c.atIndex i j same x⟩ := by
  subst i
  rfl

theorem origin_eq : c.elementEquiv s.toSemantics.originElement = t.originElement := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (t.origin_unique _)

end FolioData.Comparison

open Datra.Semantics

def originRanks (A : Atl) (x : A.El) : Set ℕ :=
  Set.range fun a : A.Da.obj x => (extent A).toDom.rank (originImage A x a)

/-- What a child must preserve to be placed in a bouquet. An atom may
change its local rank when mapping to the origin, so compare the image
there instead of imposing rank preservation on arbitrary Atlas actions. -/
structure Atlas.OriginComparison (X : Atlas) (A : Atl) where
  folio : FolioData.Comparison X.pages A.Fo
  ranks : ∀ x : X.toSemantics.El, originRanks X.toSemantics x = originRanks A (folio.elementEquiv x)

def domRanks (D : DomIns) : Set ℕ := Set.range D.toDom.rank

theorem originRanks_origin (A : Atl) :
    originRanks A A.Fo.originElement = domRanks (extent A) := by
  unfold originRanks domRanks
  apply congrArg Set.range
  funext a
  rw [originImage_origin]

theorem Atlas.OriginComparison.extent_ranks {X : Atlas} {A : Atl} (c : X.OriginComparison A) :
    domRanks (Datra.Semantics.extent X.toSemantics) = domRanks (Datra.Semantics.extent A) := by
  rw [← originRanks_origin, ← originRanks_origin, c.ranks]
  exact congrArg (originRanks A) c.folio.origin_eq

theorem Atlas.OriginComparison.padded_ranks {X : Atlas} {A : Atl} (c : X.OriginComparison A)
    (n : ℕ) (x : X.toSemantics.page n) :
    originRanks X.toSemantics ⟨op (X.toSemantics.Fo.paddedIndex n), x⟩ =
      originRanks A ⟨op (A.Fo.paddedIndex n), c.folio.padded n x⟩ :=
  (c.ranks _).trans (congrArg (originRanks A)
    (c.folio.element_atIndex _ _ (c.folio.padded_index n) x))

namespace AtlasMerge

variable {X Y : Atlas} {A B : Atl}
  (l : X.OriginComparison A) (r : Y.OriginComparison B)

def bouquetIndex : Fin (bouquetLength X.toSemantics.Fo Y.toSemantics.Fo) ≃o
    Fin (bouquetLength A.Fo B.Fo) :=
  Fin.castOrderIso (congrArg Nat.succ (congrArg₂ max l.folio.length_eq r.folio.length_eq))

/-- At positive pages transport each tagged occurrence using its own
child's padded page. This keeps the two copies of a repeated Atlas distinct. -/
def bouquetCell :
    (n : Fin (bouquetLength A.Fo B.Fo)) →
    (bouquetChain X.toSemantics.Fo Y.toSemantics.Fo ((bouquetIndex l r).symm n)).Obj ≃
      (bouquetChain A.Fo B.Fo n).Obj :=
  Fin.cases (Equiv.refl Unit) fun n =>
    ofLex.trans ((Equiv.sumCongr (l.folio.padded n.val) (r.folio.padded n.val)).trans toLex)

theorem bouquetCell_natural {i j : Fin (bouquetLength A.Fo B.Fo)} (h : i ≤ j)
    (x : (bouquetChain X.toSemantics.Fo Y.toSemantics.Fo ((bouquetIndex l r).symm j)).Obj) :
    bouquetCell l r i (bouquetConMap X.toSemantics.Fo Y.toSemantics.Fo
      ((bouquetIndex l r).symm.monotone h) x) =
      bouquetConMap A.Fo B.Fo h (bouquetCell l r j x) := by
  induction i using Fin.cases with
  | zero => exact @Subsingleton.elim Unit _ _ _
  | succ i =>
    induction j using Fin.cases with
    | zero => have : i.val + 1 ≤ 0 := h; omega
    | succ j =>
      have hij : i.val ≤ j.val := Nat.succ_le_succ_iff.mp h
      change Lex (Sum (X.toSemantics.page j.val) (Y.toSemantics.page j.val)) at x
      obtain ⟨v, rfl⟩ := toLex.surjective x
      cases v with
      | inl a => exact congrArg (fun v => toLex (Sum.inl v)) (l.folio.padded_natural hij a)
      | inr b => exact congrArg (fun v => toLex (Sum.inr v)) (r.folio.padded_natural hij b)

/-- Reuse the raw merge's finite comparison, then transport the two
summands along their child comparisons. -/
def bouquetComparison :
    FolioData.Comparison (rawAtlas X Y).pages (AtlMerge A B).Fo where
  length_eq := (folio_length_interpretation X Y).trans
    (congrArg Nat.succ (congrArg₂ max l.folio.length_eq r.folio.length_eq))
  cell n := (finitePageEquiv X Y ((bouquetIndex l r).symm n)).trans (bouquetCell l r n)
  natural h x :=
    (congrArg (bouquetCell l r _) (finitePageEquiv_interval X Y
      ((bouquetIndex l r).symm.monotone h) x)).trans (bouquetCell_natural l r h _)

theorem sum_ranks {D E D' E' : DomIns} (left : domRanks D = domRanks D')
    (right : domRanks E = domRanks E') :
    domRanks (domSum D E) = domRanks (domSum D' E') := by
  ext n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show n = 2 * k by omega]
    exact (sum_rank_left_exists D E k).trans
      ((Set.ext_iff.mp left k).trans (sum_rank_left_exists D' E' k).symm)
  · rw [show n = 2 * k + 1 by omega]
    exact (sum_rank_right_exists D E k).trans
      ((Set.ext_iff.mp right k).trans (sum_rank_right_exists D' E' k).symm)

theorem bouquet_zero_ranks (A B : Atl) (x : (bouquetChain A.Fo B.Fo 0).Obj) :
    domRanks (bouquetDom A B ⟨op (0 : Fin (bouquetLength A.Fo B.Fo)), x⟩) =
      domRanks (domSum (extent A) (extent B)) := by
  ext n
  exact imageDom_rank_exists (𝟙 (domSum (extent A) (extent B))) n

theorem bouquet_left_ranks (A B : Atl) (n : Fin (bouquetDepth A.Fo B.Fo)) (x : A.page n.val) :
    domRanks (bouquetDom A B ⟨op n.succ, toLex (Sum.inl x)⟩) =
      (fun k => 2 * k) '' originRanks A ⟨op (A.Fo.paddedIndex n.val), x⟩ := by
  ext k
  rw [originRanks, ← Set.range_comp]
  exact imageDom_rank_exists (bouquetRootIndex A B n.succ (toLex (Sum.inl x))) k

theorem bouquet_right_ranks (A B : Atl) (n : Fin (bouquetDepth A.Fo B.Fo)) (y : B.page n.val) :
    domRanks (bouquetDom A B ⟨op n.succ, toLex (Sum.inr y)⟩) =
      (fun k => 2 * k + 1) '' originRanks B ⟨op (B.Fo.paddedIndex n.val), y⟩ := by
  ext k
  rw [originRanks, ← Set.range_comp]
  exact imageDom_rank_exists (bouquetRootIndex A B n.succ (toLex (Sum.inr y))) k

theorem bouquetCell_ranks (n : Fin (bouquetLength A.Fo B.Fo))
    (x : (bouquetChain X.toSemantics.Fo Y.toSemantics.Fo ((bouquetIndex l r).symm n)).Obj) :
    domRanks (bouquetDom X.toSemantics Y.toSemantics ⟨op ((bouquetIndex l r).symm n), x⟩) =
      domRanks (bouquetDom A B ⟨op n, bouquetCell l r n x⟩) := by
  induction n using Fin.cases with
  | zero =>
    exact (bouquet_zero_ranks X.toSemantics Y.toSemantics x).trans
      ((sum_ranks l.extent_ranks r.extent_ranks).trans (bouquet_zero_ranks A B _).symm)
  | succ n =>
    let m : Fin (bouquetDepth X.toSemantics.Fo Y.toSemantics.Fo) :=
      ⟨n.val, by
        change n.val < max X.pages.depth Y.pages.depth
        rw [l.folio.length_eq, r.folio.length_eq]
        exact n.isLt⟩
    change Lex (Sum (X.toSemantics.page n.val) (Y.toSemantics.page n.val)) at x
    obtain ⟨v, rfl⟩ := toLex.surjective x
    cases v with
    | inl a =>
      exact (bouquet_left_ranks X.toSemantics Y.toSemantics m a).trans
        ((congrArg (Set.image (fun k => 2 * k)) (l.padded_ranks n.val a)).trans
          (bouquet_left_ranks A B n (l.folio.padded n.val a)).symm)
    | inr b =>
      exact (bouquet_right_ranks X.toSemantics Y.toSemantics m b).trans
        ((congrArg (Set.image (fun k => 2 * k + 1)) (r.padded_ranks n.val b)).trans
          (bouquet_right_ranks A B n (r.folio.padded n.val b)).symm)

theorem bouquet_ranks (x : (rawAtlas X Y).toSemantics.El) :
    domRanks ((AtlMerge X.toSemantics Y.toSemantics).Da.obj ((finiteComparison X Y).elementEquiv x)) =
      domRanks ((AtlMerge A B).Da.obj ((bouquetComparison l r).elementEquiv x)) :=
  bouquetCell_ranks l r ((bouquetComparison l r).index x.1.unop)
    ((finiteComparison X Y).elementEquiv x).2

/-- Equal rank ranges give the unique bijection preserving the stored rank. -/
def rankEquiv {D E : DomIns} (same : domRanks D = domRanks E) : D ≃ E :=
  (Equiv.ofInjective D.toDom.rank D.toDom.rank.injective).trans
    ((Equiv.setCongr same).trans (Equiv.ofInjective E.toDom.rank E.toDom.rank.injective).symm)

theorem rankEquiv_rank {D E : DomIns} (same : domRanks D = domRanks E) (a : D) :
    E.toDom.rank (rankEquiv same a) = D.toDom.rank a :=
  Equiv.apply_ofInjective_symm E.toDom.rank.injective
    ((Equiv.setCongr same) ((Equiv.ofInjective D.toDom.rank D.toDom.rank.injective) a))

/-- Compose the original raw comparison with the two child transports.
Only the merge itself has to preserve ranks along its internal arrows. -/
def transportedComparison : (rawAtlas X Y).RankComparison (AtlMerge A B) where
  folio := bouquetComparison l r
  dataEquiv x := ((rawRankComparison X Y).dataEquiv x).trans (rankEquiv (bouquet_ranks l r x))
  data_rank x a := (rankEquiv_rank (bouquet_ranks l r x) _).trans
    ((rawRankComparison X Y).data_rank x a)
  source_map_rank := (rawRankComparison X Y).source_map_rank
  target_map_rank _ _ := rfl

end AtlasMerge

def Atlas.RankComparison.toOriginComparison {X : Atlas} {A : Atl} (c : X.RankComparison A) :
    X.OriginComparison A where
  folio := c.folio
  ranks x := by
    ext n
    have same (a : X.toSemantics.Da.obj x) :
        (Datra.Semantics.extent A).toDom.rank (Datra.Semantics.originImage A _ (c.dataEquiv x a)) =
          (Datra.Semantics.extent X.toSemantics).toDom.rank (Datra.Semantics.originImage X.toSemantics x a) :=
      (c.target_map_rank (A.Fo.toOrigin _) _).trans
        ((c.data_rank x a).trans (c.source_map_rank (X.toSemantics.Fo.toOrigin x) a).symm)
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨c.dataEquiv x a, (same a).trans ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := (c.dataEquiv x).surjective b
      exact ⟨a, (same a).symm.trans hb⟩

end
end Datra.Executable
