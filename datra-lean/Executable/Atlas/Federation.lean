import Executable.Atlas.Confederation

namespace Datra.Executable.AtlasConfederation
open CategoryTheory Datra.Semantics

/-- The paper tests for a pair of singleton insertions. An element of
either carrier gives such an insertion with no comparison across carriers. -/
theorem singleton_insertion_iff (X : DomIns) :
    Nonempty (oneDominion ⟶ X) ↔ Nonempty X := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f ()⟩
  · rintro ⟨x⟩
    exact ⟨⟨fun _ => x, fun _ _ _ => Subsingleton.elim (α := Unit) _ _⟩⟩

theorem noCommonElement_iff (X Y : DomIns) :
    NoCommonElement X Y ↔ IsEmpty X ∨ IsEmpty Y := by
  rw [NoCommonElement, singleton_insertion_iff, singleton_insertion_iff,
    not_and_or, not_nonempty_iff, not_nonempty_iff]

/-- For two one-page registers, every padded page still has one cell.
The two tags are distinct even if both components are the same Atlas. -/
theorem onePagePair_iff (X Y : DomIns) :
    IsAtlasFederation (stableAtlasMerge (stableAtlasAtom (DomInc.obj X))
      (stableAtlasAtom (DomInc.obj Y))) ↔ IsEmpty X ∨ IsEmpty Y := by
  rw [← noCommonElement_iff]
  constructor
  · intro separates
    obtain ⟨_, orders | ⟨_, _, empty⟩⟩ :=
      separates (Sum.inl ()) (Sum.inr ()) (by intro h; cases h)
    · exact False.elim (orders rfl)
    · exact empty
  · intro empty i j different
    change Unit ⊕ Unit at i j
    rcases i with ⟨⟩ | ⟨⟩ <;> rcases j with ⟨⟩ | ⟨⟩
    · exact False.elim (different rfl)
    · exact ⟨0, .inr ⟨OrderIso.refl _, (), empty⟩⟩
    · exact ⟨0, .inr ⟨OrderIso.refl _, (), fun h => empty h.symm⟩⟩
    · exact False.elim (different rfl)

/-- The two raw hints exposed by atlasFederationSeparation. -/
inductive Separation where
  | differentPageOrderTypes (page : Nat)
  | separatedCorrespondingPageElements (page : Nat) (position : Ordinal)
  deriving DecidableEq

/-- The caller's ordinal must identify the very cell whose data separate
these two actual components at the given page of the full spine. -/
def Separation.Valid (X Y : Atl) : Separation → Prop
  | .differentPageOrderTypes p => pageOrdinal X p ≠ pageOrdinal Y p
  | .separatedCorrespondingPageElements p position =>
    ∃ (e : AtlasPageIndex X p ≃o AtlasPageIndex Y p) (k : AtlasPageIndex X p),
      position.toSemantics = _root_.Ordinal.typein (fun i j : AtlasPageIndex X p => i < j) k ∧
      NoCommonElement (pageElementData X p k) (pageElementData Y p (e k))

variable {I : Type} (f : Family I)

/-- The callback can depend on both tags. It is only defined for distinct
ranks, so an equal-rank observation cannot demand a certificate. -/
def separationAt {B : I → I → Type*}
    (supply : ∀ i j, f.indices.rank i ≠ f.indices.rank j → B i j)
    (i j : I) : Option (B i j) :=
  if h : f.indices.rank i = f.indices.rank j then none else some (supply i j h)

section
variable {B : I → I → Type*} (supply : ∀ i j, f.indices.rank i ≠ f.indices.rank j → B i j)

-- ALIGN: ATLAS-FEDERATION-EQUAL-RANK.
theorem separationAt_same (i : I) : separationAt f supply i i = none := by
  simp [separationAt]

-- ALIGN: ATLAS-FEDERATION-DISTINCT.
theorem separationAt_distinct (i j : I) (different : i ≠ j) :
    separationAt f supply i j =
      some (supply i j (fun h => different (f.indices.rank_injective h))) :=
  dif_neg (fun h => different (f.indices.rank_injective h))

end

variable (hint : ∀ i j, f.indices.rank i ≠ f.indices.rank j → Separation)

/-- The public observer only needs evidence on returned hints. A hint on
its own does not certify order inequality or the selected pair of data. -/
def Certifies : Prop :=
  ∀ i j result, separationAt f (B := fun _ _ => Separation) hint i j = some result →
    result.Valid (f.component i).owner.toSemantics (f.component j).owner.toSemantics

theorem Certifies.interpret (verified : Certifies f hint) : IsAtlasFederation f.interpret := by
  intro i j different
  have valid := verified i j _ (separationAt_distinct f (B := fun _ _ => Separation) hint i j different)
  cases selected : hint i j (fun h => different (f.indices.rank_injective h)) with
  | differentPageOrderTypes page =>
    rw [selected] at valid
    exact ⟨page, .inl valid⟩
  | separatedCorrespondingPageElements page position =>
    rw [selected] at valid
    obtain ⟨e, k, _, empty⟩ := valid
    exact ⟨page, .inr ⟨e, k, empty⟩⟩

end Datra.Executable.AtlasConfederation
