import Executable.Atlas.Transversal

namespace Datra.Executable
open CategoryTheory

/-- Atlas-map objects store their extent and a coverage callback there.
The owner index retains the Atlas carried by the Haskell existential witness. -/
structure AtlasMap (X : Atlas) where
  extent : X.Element
  isOrigin : extent = FolioData.ValidElement.originElement X.pages
  coversExtent : (datum : X.cellData extent.val.cell) →
    {w : X.CoverageWitness // w.Valid ∧ X.coverageWitnessCovers extent datum w = true}

/-- The executable wrapper retains the raw membership action as well as its
coverage law on the accepted carrier. -/
structure RawAtlasMap where
  owner : RawAtlasOwner
  value : AtlasMap owner.toAtlas

/-- Nominal indices are erased in this raw model; the identity observation
retains the whole owner, extent and stored coverage callback. -/
-- ALIGN: ATLAS-MAP-INDEX-IDENTITY.
def RawAtlasMap.identity (value : RawAtlasMap) : RawAtlasMap := value

-- ALIGN: ATLAS-MAP-INDEX-IDENTITY-AGREEMENT.
theorem RawAtlasMap.identity_agrees (first second : RawAtlasMap)
    (same : second.identity = first.identity) : first = second := same.symm

/-- Revealing a phantom object index leaves the entire stored owner and
coverage payload unchanged. -/
-- ALIGN: ATLAS-MAP-INDEX.
def RawAtlasMap.forIndices (value : RawAtlasMap) : RawAtlasMap := value

theorem RawAtlasMap.forIndices_retains (value : RawAtlasMap) :
    value.forIndices = value ∧ value.forIndices.owner = value.owner := ⟨rfl, rfl⟩

theorem RawAtlasMap.forIndices_identity (value : RawAtlasMap) :
    value.forIndices.identity = value.identity := rfl

-- ALIGN: ATLAS-MAP-OWNER-AGREEMENT.
theorem RawAtlasMap.owner_agrees (value : RawAtlasMap) (owner : RawAtlasOwner)
    (sameOwner : value.owner = owner) (source : PageElement value.owner.pagination.pages) :
    value.owner.pagination.pages.traceValid source = owner.pagination.pages.traceValid source ∧
      HEq (value.owner.accepts source) (owner.accepts (sameOwner ▸ source)) := by
  subst owner
  exact ⟨rfl, HEq.rfl⟩

-- ALIGN: ATLAS-MAP-COVERAGE-OWNER-AGREEMENT.
theorem RawAtlasMap.coverage_agrees (value : RawAtlasMap) (owner : RawAtlasOwner)
    (sameOwner : value.owner = owner) :
    HEq value.owner.toAtlas.coverageWitnessCovers owner.toAtlas.coverageWitnessCovers := by
  subst owner
  rfl

namespace AtlasMap
variable {X : Atlas}

-- ALIGN: ATLAS-MAP-PUBLIC-CONSTRUCTION.
def atlasMap (X : Atlas)
    (covers : (datum : X.cellData (FolioData.ValidElement.originElement X.pages).val.cell) →
      {w : X.CoverageWitness // w.Valid ∧
        X.coverageWitnessCovers (FolioData.ValidElement.originElement X.pages) datum w = true}) : AtlasMap X :=
  ⟨FolioData.ValidElement.originElement X.pages, rfl, covers⟩

-- ALIGN: ATLAS-MAP-EXTENT-COVERAGE.
def extentCovered (value : AtlasMap X) (datum : X.cellData value.extent.val.cell) :
    {covered : X.CertifiedCoveredElement // covered.val.source = value.extent} :=
  ⟨X.atlasCoveredByWitness value.extent datum
    (value.coversExtent datum).val (value.coversExtent datum).property.2, rfl⟩

-- ALIGN: ATLAS-MAP-EXTENT-OWNER.
def withExtent {Result : Sort*} (value : AtlasMap X)
    (useExtent : (owner : Atlas) → owner = X → (extent : owner.Element) →
      extent = FolioData.ValidElement.originElement owner.pages →
      Dominion (owner.cellData extent.val.cell) →
      (owner.cellData extent.val.cell →
        {covered : owner.CertifiedCoveredElement // covered.val.source = extent}) → Result) : Result :=
  useExtent X rfl value.extent value.isOrigin (X.dataAt value.extent) value.extentCovered

def toExtent (value : AtlasMap X) (source : X.Element) : source ⟶ value.extent :=
  source.toOrigin ≫ eqToHom value.isOrigin.symm

def coversDatum (value : AtlasMap X) (source : X.Element) (datum : X.cellData source.val.cell) :
    X.CoverageWitness :=
  (value.coversExtent ((X.data.action.normalizedMap (value.toExtent source)).map datum)).val

-- ALIGN: ATLAS-MAP-COVERAGE.
theorem coversDatum_spec (value : AtlasMap X) (source : X.Element) (datum : X.cellData source.val.cell) :
    (value.coversDatum source datum).Valid ∧
      X.coverageWitnessCovers source datum (value.coversDatum source datum) = true := by
  have valid := (value.coversExtent ((X.data.action.normalizedMap (value.toExtent source)).map datum)).property
  exact ⟨valid.1, Atlas.coverageWitnessAlongArrow (value.toExtent source) datum _ valid.2⟩

theorem allCovered (value : AtlasMap X) (source : X.Element) (datum : X.cellData source.val.cell) :
    X.Covered source datum :=
  Atlas.coverageWitnessCovers_sound (value.coversDatum_spec source datum).1
    (value.coversDatum_spec source datum).2

-- ALIGN: ATLAS-MAP-OBJECT-INTERPRETATION.
theorem isAtlasMap (value : AtlasMap X) : Datra.Semantics.IsAtlasMap X.toSemantics := by
  intro datum
  exact (X.covered_interpretation X.toSemantics.Fo.originElement datum).mp
    (value.allCovered ((FolioData.ValidElement.fromFinite X.pages).obj X.toSemantics.Fo.originElement) datum)

noncomputable def toSemantics (value : AtlasMap X) : Datra.Semantics.AtlMap :=
  ⟨X.toSemantics, value.isAtlasMap⟩

noncomputable def toTransversalSemantics (value : AtlasMap X) : Datra.Semantics.AtlTravMap :=
  ⟨WideSubcategory.mk X.toSemantics, value.isAtlasMap⟩

/-- The runtime wrapper adds no arrow restriction and carries no object proof.
Those proofs are supplied separately when interpreting its endpoints. -/
structure Hom (X Y : Atlas) where
  hom : Atlas.Hom X Y

namespace Hom
variable {X Y Z : Atlas}

-- ALIGN: ATLAS-MAP-HOM-RETAINED-ARROW.
theorem retained_hom (arrow : Atlas.Hom X Y) : (⟨arrow⟩ : Hom X Y).hom = arrow := rfl

-- ALIGN: ATLAS-MAP-HOM-OWNED-DATA.
def acceptedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Hom X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Atlas.Morphism.AcceptedImage X Y source := f.hom.materialize.acceptedImage source

def identity (X : Atlas) : Hom X X := ⟨.identity⟩

def comp (second : Hom Y Z) (first : Hom X Y) : Hom X Z :=
  ⟨AtlasHom.composeAtlasHoms second.hom first.hom⟩

-- ALIGN: ATLAS-MAP-HOM-IDENTITY-ARROW.
theorem identity_hom : (identity X).hom = AtlasHom.identity := rfl

-- ALIGN: ATLAS-MAP-HOM-COMPOSITION-ARROW.
theorem comp_hom (second : Hom Y Z) (first : Hom X Y) :
    (comp second first).hom = AtlasHom.composeAtlasHoms second.hom first.hom := rfl

def materialize (f : Hom X Y) : Atlas.Morphism X Y := f.hom.materialize

def mapObject (f : Hom X Y) : X.Element → Y.Element := f.hom.mapObject

def image (f : Hom X Y) (source : X.Element) : Atlas.Morphism.Image X Y source :=
  f.materialize.image source

def mapData (f : Hom X Y) : X.DataElement → Y.DataElement := f.hom.mapData

noncomputable def toSemantics (source : AtlasMap X) (target : AtlasMap Y) (f : Hom X Y) :
    source.toSemantics ⟶ target.toSemantics := f.hom.finiteSemantics

-- ALIGN: ATLAS-MAP-HOM-IDENTITY.
theorem toSemantics_identity (source : AtlasMap X) :
    (identity X).toSemantics source source = 𝟙 source.toSemantics :=
  Atlas.Hom.finiteSemantics_identity X

-- ALIGN: ATLAS-MAP-HOM-COMPOSITION.
theorem toSemantics_comp (source : AtlasMap X) (middle : AtlasMap Y) (target : AtlasMap Z)
    (second : Hom Y Z) (first : Hom X Y) :
    (comp second first).toSemantics source target =
      first.toSemantics source middle ≫ second.toSemantics middle target :=
  Atlas.Hom.finiteSemantics_compose second.hom first.hom

-- ALIGN: ATLAS-MAP-HOM-DATA.
theorem mapData_interpretation (source : AtlasMap X) (target : AtlasMap Y) (f : Hom X Y)
    (datum : X.SemanticDataElement) :
    f.mapData (Atlas.fromSemanticData X datum) =
      Atlas.fromSemanticData Y (Atlas.mapSemanticData (f.toSemantics source target) datum) :=
  (f.hom.mapData_interpretation datum).symm

end Hom

/-- The dependent object result retains the same owner as Haskell's
AtlasWitness; the two rank-polymorphic actions remain explicit fields. -/
structure InclusionFunctor where
  object : {X : Atlas} → AtlasMap X → {atlas : Atlas // atlas = X}
  hom : {X Y : Atlas} → Hom X Y → Atlas.Hom X Y

def inclusionFunctor : InclusionFunctor :=
  ⟨fun {X} _ => ⟨X, rfl⟩, Hom.hom⟩

-- ALIGN: ATLAS-MAP-CONSTRUCTOR-OWNER.
theorem included_owner (value : AtlasMap X) : (inclusionFunctor.object value).val = X := rfl

-- ALIGN: ATLAS-MAP-INCLUSION.
theorem inclusion_interpretation {Y : Atlas} (source : AtlasMap X) (target : AtlasMap Y)
    (f : Hom X Y) :
    (inclusionFunctor.hom f).finiteSemantics =
      Datra.Semantics.AtlMapInc.map (f.toSemantics source target) := rfl

end AtlasMap

/-- The full-subcategory wrapper retains the complete executable transversal. -/
structure AtlasTransversalMap (X Y : Atlas) where
  transversal : Atlas.Transversal X Y

namespace AtlasTransversalMap
variable {X Y Z : Atlas}

-- ALIGN: ATLAS-TRANSVERSAL-MAP-RETAINED-ARROW.
theorem retained_transversal (arrow : Atlas.Transversal X Y) :
    (⟨arrow⟩ : AtlasTransversalMap X Y).transversal = arrow := rfl

def hom (f : AtlasTransversalMap X Y) : AtlasMap.Hom X Y :=
  ⟨f.transversal.underlying.underlying.hom⟩

def identity (X : Atlas) : AtlasTransversalMap X X := ⟨.identity⟩

def comp (second : AtlasTransversalMap Y Z) (first : AtlasTransversalMap X Y) :
    AtlasTransversalMap X Z := ⟨Atlas.Transversal.comp second.transversal first.transversal⟩

-- ALIGN: ATLAS-TRANSVERSAL-MAP-COMPOSITION-ARROW.
theorem comp_transversal (second : AtlasTransversalMap Y Z) (first : AtlasTransversalMap X Y) :
    (comp second first).transversal =
      Atlas.Transversal.comp second.transversal first.transversal := rfl

-- ALIGN: ATLAS-TRANSVERSAL-MAP-OWNED-DATA.
def acceptedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : AtlasTransversalMap X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Atlas.Morphism.AcceptedImage X Y source := f.transversal.underlying.acceptedImage source

def mapCovered (f : AtlasTransversalMap X Y) :
    X.CertifiedCoveredElement → Y.CertifiedCoveredElement := f.transversal.mapCovered

def objectInsertion (f : AtlasTransversalMap X Y) :
    DomanialInsertion X.TransposalElement Y.TransposalElement :=
  f.transversal.underlying.underlying.objectInsertion

noncomputable def toSemantics (source : AtlasMap X) (target : AtlasMap Y)
    (f : AtlasTransversalMap X Y) :
    source.toTransversalSemantics ⟶ target.toTransversalSemantics := f.transversal.toSemantics

-- ALIGN: ATLAS-TRANSVERSAL-MAP-IDENTITY.
theorem toSemantics_identity (source : AtlasMap X) :
    (identity X).toSemantics source source = 𝟙 source.toTransversalSemantics :=
  Atlas.Transversal.toSemantics_identity X

-- ALIGN: ATLAS-TRANSVERSAL-MAP-COMPOSITION.
theorem toSemantics_comp (source : AtlasMap X) (middle : AtlasMap Y) (target : AtlasMap Z)
    (second : AtlasTransversalMap Y Z) (first : AtlasTransversalMap X Y) :
    (comp second first).toSemantics source target =
      first.toSemantics source middle ≫ second.toSemantics middle target :=
  Atlas.Transversal.toSemantics_comp second.transversal first.transversal

structure InclusionFunctor where
  object : {X : Atlas} → AtlasMap X → {atlas : Atlas // atlas = X}
  hom : {X Y : Atlas} → AtlasTransversalMap X Y → Atlas.Transversal X Y

def inclusionFunctor : InclusionFunctor :=
  ⟨AtlasMap.inclusionFunctor.object, AtlasTransversalMap.transversal⟩

-- ALIGN: ATLAS-TRANSVERSAL-MAP-INCLUSION.
theorem inclusion_interpretation (source : AtlasMap X) (target : AtlasMap Y)
    (f : AtlasTransversalMap X Y) :
    (inclusionFunctor.hom f).toSemantics =
      Datra.Semantics.AtlTravMapInc.map (f.toSemantics source target) := rfl

end AtlasTransversalMap
end Datra.Executable
