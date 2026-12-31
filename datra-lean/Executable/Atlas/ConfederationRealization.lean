import Executable.Atlas.ConfederationResult
import DatraTopology.MergeDiagram

/-! Interpreting a finite layout through the executable confederation fold. -/

namespace Datra.Executable.AtlasConfederation.Realization

open CategoryTheory Datra.Semantics Datra.Topology
open Datra.Topology.FolioSum (Shape)

variable {ι : Type}

/-- The two summands of a join remain distinct even for equal labels. -/
def Tag (I : ι → Type) : Shape ι → Type
  | .empty => Empty
  | .leaf i => I i
  | .join l r => Tag I l ⊕ Tag I r

variable {I : ι → Type} (F : (i : ι) → Family (I i))

/-- Keep the whole family at a leaf. In particular there is no extra
merge with an empty family at the end of a singleton block. -/
def family : (t : Shape ι) → Family (Tag I t)
  | .empty => ofTree .empty
  | .leaf i => F i
  | .join l r => merge (family l) (family r)

theorem interpret (t : Shape ι) :
    (family F t).interpret = t.realize (fun i => (F i).interpret) := by
  induction t with
  | empty =>
    change (ofTree .empty).interpret = stableAtlasUnit
    unfold Family.interpret stableAtlasUnit
    congr 1
    funext i
    exact Empty.elim i
  | leaf => rfl
  | join l r hl hr =>
    rw [family, interpret_merge, hl, hr, FolioSum.Shape.realize]

/-- The rank-polymorphic eliminator evaluates the very same binary tree.
This comparison is at the object level. -/
noncomputable def forgetIso (t : Shape ι) :
    (family F t).forgetTags Atlas.toSemantics ≅ t.atlas (fun i => (F i).interpret.toAtlas) :=
  (family F t).forgetTagsIso ≪≫ eqToIso
    ((congrArg StableAtlasFamily.toAtlas (interpret F t)).trans
      (t.forget_realize (fun i => (F i).interpret)))

theorem pageCount (t : Shape ι) :
    (family F t).forgetTags (fun a => a.pages.length) =
      (t.atlas (fun i => (F i).interpret.toAtlas)).Fo.length := by
  exact (family F t).forgetTags_length.trans (congrArg (fun a : Atl => a.Fo.length)
    ((congrArg StableAtlasFamily.toAtlas (interpret F t)).trans
      (t.forget_realize (fun i => (F i).interpret))))

/-- Follow the same summand in the interpreted tree at every join. -/
def address : (t : Shape ι) → Tag I t ≃ (t.realize (fun i => (F i).interpret)).Index
  | .empty => Equiv.refl Empty
  | .leaf i => Equiv.refl (I i)
  | .join l r => Equiv.sumCongr (address l) (address r)

private theorem origin_witness (t : Shape ι) (x : Tag I t) :
    let p := t.origin (fun i => (F i).interpret) (address F t x)
    (family F t).component x = (F p.1).component p.2 := by
  induction t with
  | empty => exact Empty.elim x
  | leaf => rfl
  | join l r hl hr =>
    cases x with
    | inl i => exact hl i
    | inr j => exact hr j

variable (L : FolioSum ι) (X : Finset ι)

/-- Recover the occupied input and its original tag from a stored tag. -/
noncomputable def tags :
    Tag I (L.shape X) ≃ {p : Σ i, I i // p.1 ∈ X} :=
  (address F (L.shape X)).trans (L.tags X (fun i => (F i).interpret))

/-- The occurrence names the original witness, before semantic interpretation. -/
theorem selected (x : Tag I (L.shape X)) :
    let p := (tags F L X x).val
    (family F (L.shape X)).component x = (F p.1).component p.2 :=
  origin_witness F (L.shape X) x

/-- Tree ranks are sparse. Recover the selected component by the actual
rank of its tag, regardless of the layout's enumeration of leaves. -/
theorem lookup_selected (x : Tag I (L.shape X)) :
    let f := family F (L.shape X)
    let p := (tags F L X x).val
    (f.indices.lookupRank (f.indices.rank x)).map f.component = some ((F p.1).component p.2) := by
  intro f p
  rw [Dominion.lookupRank_roundTrip, Option.map_some]
  exact congrArg some (selected F L X x)

/-- Binary realization retains both input presentations as well as the
two tag summands. -/
theorem binary {A B : Type} (f : Family A) (g : Family B) :
    (merge f g).interpret = (FolioSum.binary AtlConf).obj (f.interpret, g.interpret) := by
  rw [interpret_merge, FolioSum.binary_eq_atlasHorizontal]
  rfl

end Datra.Executable.AtlasConfederation.Realization
