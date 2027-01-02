import Executable.AtlasMapFederation.Decoder

namespace Datra.Executable.AtlasMapFederation
open CategoryTheory Opposite AtlasConfederation
open Native (Input Report forgotten)
open StableDataTransversal (Raw)

noncomputable section

variable {I : Type} {family : Family I} {A : Atlas}

/-- The actual forgotten action fixes the target of the stored callback.
Its domain includes every navigation admitted by the public contract. -/
structure Package (family : Family I) where
  federation : Federation family
  choose : ∀ {A} (n : Navigation Input A (Raw (Report family))),
    NavigationInto (forgotten family) n → {m : RawAtlasMap // ExpeditionOwner m n}

namespace Package

variable (a : Package family)

def forgottenMap : DataTransformationMap Input (Raw (Report family)) :=
  dataTransformationMap (forgotten family) a.choose

-- ALIGN: ATLAS-MAP-FEDERATION-RETAINED.
theorem retained : a.forgottenMap.underlying = forgotten family := rfl

-- ALIGN: ATLAS-MAP-FEDERATION-CHOOSE.
theorem chosen (n : Navigation Input A (Raw (Report family))) (h : NavigationInto (forgotten family) n) :
    dataTransformationMapAtlasMap a.forgottenMap n h = (a.choose n h).val ∧
    ExpeditionOwner (dataTransformationMapAtlasMap a.forgottenMap n h) n :=
  ⟨rfl, (a.choose n h).property⟩

/-- Apply the *stored* callback at every presented navigation. A representative
exists at the exact owner of every semantic navigation. -/
-- ALIGN: ATLAS-MAP-FEDERATION-INTERPRET.
def interpret : Datra.Semantics.AtlasMapFederation := by
  refine ⟨a.federation.interpret, ?_⟩
  intro sem
  obtain ⟨X, n, eq, p, _⟩ := Native.cover_navigation a.federation sem
  let result := dataTransformationMapAtlasMap a.forgottenMap n p.into
  have same : X = result.owner.toAtlas :=
    p.owner.symm.trans (congrArg AtlasOwner.value (a.chosen n p.into).2)
  change Datra.Semantics.IsAtlasMap sem.A
  rw [← eq, same]
  exact result.value.isAtlasMap

-- ALIGN: ATLAS-MAP-FEDERATION-FEDERATION.
theorem interpret_federation : a.interpret.val = a.federation.interpret := rfl

/-- Each value has a representative, and lookup uses the very action
retained in the data transformation map. -/
-- ALIGN: ATLAS-MAP-FEDERATION-FORGOTTEN.
theorem interpret_forgotten :
    (∀ X, Function.Surjective (fromNative a.federation (B := X))) ∧
    (∀ {X Y : Atlas} (f : AtlasHom Input X Y) (p : Raw (Report family) Y),
      fromNative a.federation (a.forgottenMap.underlying.action f p) =
        a.interpret.val.toDaTra.map (Native.lower f).finiteSemantics.op (fromNative a.federation p)) :=
  ⟨fromNative_onto a.federation, fun f p => Native.fromNative_reindex family a.federation (Native.lower f) p⟩

/-- The represented identity would determine a tag in the empty family. -/
def empty (f : Federation family) [IsEmpty I] : Package family where
  federation := f
  choose n _ := isEmptyElim (α := I) (Native.selected f n).1

end Package
end
end Datra.Executable.AtlasMapFederation
