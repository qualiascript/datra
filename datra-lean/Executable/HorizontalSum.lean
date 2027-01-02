import Semantics

namespace Datra.Executable.HorizontalSum
open Datra.Semantics CategoryTheory Opposite MonoidalCategory

noncomputable section

/-- A HorizontalSumGenerator after interpreting its two indexing families,
survey arrow and reports. The Day value identifies generators related by lookup. -/
structure Generator (F G : StaConfDa) (X : StableAtlasFamily) where
  left : StableAtlasFamily
  right : StableAtlasFamily
  survey : X ⟶ left ⊗ right
  first : (StaConfDaInc.obj F).obj (op left)
  second : (StaConfDaInc.obj G).obj (op right)

variable {F G F' G' : StaConfDa} {X Y Z L R L' R' : StableAtlasFamily}

def Generator.reindex (f : Y ⟶ X) (g : Generator F G X) : Generator F G Y :=
  ⟨g.left, g.right, f ≫ g.survey, g.first, g.second⟩

def Generator.map (a : F ⟶ F') (b : G ⟶ G') (g : Generator F G X) : Generator F' G' X :=
  ⟨g.left, g.right, g.survey, (StaConfDaInc.map a).app _ g.first, (StaConfDaInc.map b).app _ g.second⟩

/-- Move the same lookup from the end of the survey to its report.
Either factor can stand still by taking its identity arrow. -/
inductive Move (F G : StaConfDa) (X : StableAtlasFamily) :
    Generator F G X → Generator F G X → Prop where
  | restrict {L R L' R' : StableAtlasFamily}
      (u : X ⟶ L ⊗ R) (a : L ⟶ L') (b : R ⟶ R')
      (x : (StaConfDaInc.obj F).obj (op L')) (y : (StaConfDaInc.obj G).obj (op R')) :
      Move F G X ⟨L', R', u ≫ (a ⊗ₘ b), x, y⟩
        ⟨L, R, u, (StaConfDaInc.obj F).map a.op x, (StaConfDaInc.obj G).map b.op y⟩

abbrev Value (F G : StaConfDa) (X : StableAtlasFamily) := Quot (Move F G X)

def introduce (u : X ⟶ L ⊗ R) (x : (StaConfDaInc.obj F).obj (op L))
    (y : (StaConfDaInc.obj G).obj (op R)) : Value F G X :=
  Quot.mk _ ⟨L, R, u, x, y⟩

theorem move_left (u : X ⟶ L ⊗ R) (a : L ⟶ L')
    (x : (StaConfDaInc.obj F).obj (op L')) (y : (StaConfDaInc.obj G).obj (op R)) :
    introduce (F := F) (G := G) (u ≫ (a ⊗ₘ 𝟙 R)) x y =
      introduce u ((StaConfDaInc.obj F).map a.op x) y := by
  have fixed : (StaConfDaInc.obj G).map (𝟙 R).op y = y := congrFun ((StaConfDaInc.obj G).map_id _) y
  simpa only [fixed, introduce] using
    Quot.sound (Move.restrict (F := F) (G := G) u a (𝟙 R) x y)

theorem move_right (u : X ⟶ L ⊗ R) (b : R ⟶ R')
    (x : (StaConfDaInc.obj F).obj (op L)) (y : (StaConfDaInc.obj G).obj (op R')) :
    introduce (F := F) (G := G) (u ≫ (𝟙 L ⊗ₘ b)) x y =
      introduce u x ((StaConfDaInc.obj G).map b.op y) := by
  have fixed : (StaConfDaInc.obj F).map (𝟙 L).op x = x := congrFun ((StaConfDaInc.obj F).map_id _) x
  simpa only [fixed, introduce] using
    Quot.sound (Move.restrict (F := F) (G := G) u (𝟙 L) b x y)

def reindex (f : Y ⟶ X) : Value F G X → Value F G Y :=
  Quot.map (Generator.reindex f) (by
    rintro _ _ ⟨u, a, b, x, y⟩
    simp only [Generator.reindex, ← Category.assoc]
    exact .restrict (f ≫ u) a b x y)

def map (a : F ⟶ F') (b : G ⟶ G') : Value F G X → Value F' G' X :=
  Quot.map (Generator.map a b) (by
    rintro _ _ ⟨u, l, r, x, y⟩
    simp only [Generator.map]
    have hx := congrFun ((StaConfDaInc.map a).naturality l.op) x
    have hy := congrFun ((StaConfDaInc.map b).naturality r.op) y
    simp only [types_comp_apply] at hx hy
    rw [hx, hy]
    exact .restrict u l r _ _)

def horizontalSum (F G : StaConfDa) : StaConfDaPresheaf where
  obj X := Value F G X.unop
  map f := reindex f.unop
  map_id _ := by
    funext v
    induction v using Quot.inductionOn with
    | _ g =>
      change Quot.mk _ (g.reindex (𝟙 _)) = Quot.mk _ g
      simp [Generator.reindex]
  map_comp f g := by
    funext v
    induction v using Quot.inductionOn with
    | _ w =>
      change Quot.mk _ (w.reindex (g.unop ≫ f.unop)) =
        Quot.mk _ ((w.reindex f.unop).reindex g.unop)
      simp [Generator.reindex]

def horizontalSumHom (a : F ⟶ F') (b : G ⟶ G') : horizontalSum F G ⟶ horizontalSum F' G' where
  app _ := map a b
  naturality _ _ _ := by
    funext v
    induction v using Quot.inductionOn with
    | _ g => rfl

abbrev convolution (F G : StaConfDa) :=
  DayConvolution.convolution (StaConfDaInc.obj F) (StaConfDaInc.obj G)

abbrev dayUnit (F G : StaConfDa) := DayConvolution.unit (StaConfDaInc.obj F) (StaConfDaInc.obj G)

/-- Insert the two reports into the actual preprint Day convolution, then
restrict that value along the survey arrow. -/
def Generator.interpret (g : Generator F G X) : (convolution F G).obj (op X) :=
  (convolution F G).map g.survey.op ((dayUnit F G).app (op g.left, op g.right) (g.first, g.second))

/-- Swap the reports and postcompose the same survey with the symmetry. -/
def Generator.exchange (g : Generator F G X) : Generator G F X :=
  ⟨g.right, g.left, g.survey ≫ (β_ _ _).hom, g.second, g.first⟩

theorem Generator.interpret_exchange (g : Generator F G X) :
    g.exchange.interpret =
      (StaConfDaInc.map (β_ F G).hom).app (op X) g.interpret := by
  change _ = (StaConfDaInc.map (staConfDaBraiding F G).hom).app _ _
  rw [staConfDaInc_map_braiding_hom]
  have n := congrFun ((DayConvolution.braiding (StaConfDaInc.obj F) (StaConfDaInc.obj G)).hom.naturality
    g.survey.op) ((dayUnit F G).app (op g.left, op g.right) (g.first, g.second))
  have h := congrFun (DayConvolution.unit_app_braiding_hom_app
    (StaConfDaInc.obj F) (StaConfDaInc.obj G) (op g.left) (op g.right)) (g.first, g.second)
  simp only [types_comp_apply] at n h
  simp only [Generator.interpret, Generator.exchange, op_comp, FunctorToTypes.map_comp_apply]
  exact (congrArg ((convolution G F).map g.survey.op) h).symm.trans n.symm

theorem Move.sound {p q : Generator F G X} (step : Move F G X p q) :
    p.interpret = q.interpret := by
  cases step with
  | restrict u a b x y =>
    simp only [Generator.interpret, op_comp, op_tensorHom, FunctorToTypes.map_comp_apply]
    apply congrArg
    exact (congrFun (DayConvolution.unit_naturality
      (StaConfDaInc.obj F) (StaConfDaInc.obj G) a.op b.op) (x, y)).symm

def interpret : Value F G X → (convolution F G).obj (op X) :=
  Quot.lift Generator.interpret (fun _ _ step => step.sound)

/-- The identity survey is the constructor horizontalSumValue. -/
def generatorUnit (F G : StaConfDa) :
    externalProduct (StaConfDaInc.obj F) (StaConfDaInc.obj G) ⟶
      tensor StableAtlasFamilyᵒᵖ ⋙ horizontalSum F G where
  app P xy := introduce (F := F) (G := G) (𝟙 (P.1.unop ⊗ P.2.unop)) xy.1 xy.2
  naturality P Q f := by
    funext xy
    change introduce (F := F) (G := G) (𝟙 (Q.1.unop ⊗ Q.2.unop))
        ((StaConfDaInc.obj F).map f.1 xy.1) ((StaConfDaInc.obj G).map f.2 xy.2) =
      introduce (F := F) (G := G) ((f.1.unop ⊗ₘ f.2.unop) ≫ 𝟙 _) xy.1 xy.2
    have step := Quot.sound (Move.restrict (F := F) (G := G)
      (𝟙 (Q.1.unop ⊗ Q.2.unop)) f.1.unop f.2.unop xy.1 xy.2)
    rw [Category.id_comp] at step
    rw [Category.comp_id]
    exact step.symm

def toDay (F G : StaConfDa) : horizontalSum F G ⟶ convolution F G where
  app _ := interpret
  naturality X Y f := by
    funext v
    induction v using Quot.inductionOn with
    | _ g =>
      change (g.reindex f.unop).interpret = (convolution F G).map f g.interpret
      simp only [Generator.reindex, Generator.interpret, op_comp, FunctorToTypes.map_comp_apply]
      rfl

def fromDay (F G : StaConfDa) : convolution F G ⟶ horizontalSum F G :=
  Functor.descOfIsLeftKanExtension _ (dayUnit F G) _ (generatorUnit F G)

theorem fromDay_unit (L R : StableAtlasFamily)
    (x : (StaConfDaInc.obj F).obj (op L)) (y : (StaConfDaInc.obj G).obj (op R)) :
    (fromDay F G).app (op (L ⊗ R)) ((dayUnit F G).app (op L, op R) (x, y)) =
      introduce (F := F) (G := G) (𝟙 (L ⊗ R)) x y :=
  congrFun (Functor.descOfIsLeftKanExtension_fac_app _ (dayUnit F G) _
    (generatorUnit F G) (op L, op R)) (x, y)

theorem recover (g : Generator F G X) :
    (fromDay F G).app (op X) g.interpret = Quot.mk _ g := by
  have natural := congrFun ((fromDay F G).naturality g.survey.op)
    ((dayUnit F G).app (op g.left, op g.right) (g.first, g.second))
  simp only [types_comp_apply] at natural
  rw [fromDay_unit] at natural
  refine natural.trans ?_
  change introduce (F := F) (G := G) (g.survey ≫ 𝟙 _) g.first g.second = Quot.mk _ g
  rw [Category.comp_id]
  rfl

/-- The reindexing equations identify exactly the descriptions identified
by the semantic Day tensor, at every survey object. -/
def interpretationIso (F G : StaConfDa) : horizontalSum F G ≅ StaConfDaInc.obj (F ⊗ G) where
  hom := toDay F G
  inv := fromDay F G
  hom_inv_id := by
    apply NatTrans.ext
    funext X
    funext v
    induction v using Quot.inductionOn with
    | _ g => exact recover g
  inv_hom_id := by
    apply Functor.hom_ext_of_isLeftKanExtension _ (dayUnit F G)
    apply NatTrans.ext
    funext P
    funext xy
    change (toDay F G).app _ ((fromDay F G).app (op (P.1.unop ⊗ P.2.unop))
        ((dayUnit F G).app (op P.1.unop, op P.2.unop) (xy.1, xy.2))) =
      (dayUnit F G).app P xy
    rw [fromDay_unit]
    exact FunctorToTypes.map_id_apply (convolution F G) ((dayUnit F G).app P xy)

/-- Mapping both reports commutes with interpretation in the semantic tensor. -/
theorem interpret_map (a : F ⟶ F') (b : G ⟶ G') :
    horizontalSumHom a b ≫ toDay F' G' = toDay F G ≫ StaConfDaInc.map (a ⊗ₘ b) := by
  rw [staConfDaInc_map_tensorHom]
  apply NatTrans.ext
  funext X v
  induction v using Quot.inductionOn with
  | _ g =>
    have natural := congrFun
      ((DayConvolution.map (StaConfDaInc.map a) (StaConfDaInc.map b)).naturality g.survey.op)
      ((dayUnit F G).app (op g.left, op g.right) (g.first, g.second))
    have unit := congrFun (DayConvolution.unit_app_map_app
      (StaConfDaInc.map a) (StaConfDaInc.map b) (op g.left) (op g.right)) (g.first, g.second)
    exact (congrArg ((convolution F' G').map g.survey.op) unit.symm).trans natural.symm

/-- A raw source's size can distinguish two descriptions of the same report. -/
theorem left_count_cannot_descend (u : X ⟶ L ⊗ R) (a : L ⟶ L')
    (different : Nat.card L.Index ≠ Nat.card L'.Index)
    (x : (StaConfDaInc.obj F).obj (op L')) (y : (StaConfDaInc.obj G).obj (op R)) :
    ¬∃ read : Value F G X → Nat, ∀ g : Generator F G X,
      read (Quot.mk _ g) = Nat.card g.left.Index := by
  rintro ⟨read, agrees⟩
  have eq := congrArg read (move_left (F := F) (G := G) u a x y)
  unfold introduce at eq
  rw [agrees, agrees] at eq
  exact different eq.symm

end
end Datra.Executable.HorizontalSum
