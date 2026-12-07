import Executable.Atlas.Elements
import Executable.Atlas.Normalized
import Executable.Atlas.Presentation
import Executable.PageElementLookup

namespace Datra.Executable
open CategoryTheory CategoryTheory.Idempotents
universe v w

/-- Materialized operations and symbolic arrows are distinct types. A symbolic
primitive may contain a whole materialized operation, as it does in Haskell. -/
inductive AtlasMorphism {Object : Type v} (Primitive : Object → Object → Type w) :
    Object → Object → Type (max v w)
  | primitive {X Y} : Primitive X Y → AtlasMorphism Primitive X Y
  | identity {X} : AtlasMorphism Primitive X X
  | composite {X Y Z} : AtlasMorphism Primitive Y Z → AtlasMorphism Primitive X Y →
      AtlasMorphism Primitive X Z

namespace AtlasMorphism
variable {Object : Type v} {Primitive : Object → Object → Type w}

noncomputable def evaluate (object : Object → NormalizedAtlas)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {X Y : Object} : AtlasMorphism Primitive X Y → (object X ⟶ object Y)
  | .primitive f => primitive f
  | .identity => 𝟙 _
  | .composite second first => evaluate object primitive first ≫ evaluate object primitive second

-- ALIGN: ATLAS-MATERIALIZED-IDENTITY.
theorem evaluate_identity (object : Object → NormalizedAtlas)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y)) (X : Object) :
    (evaluate object primitive (.identity : AtlasMorphism Primitive X X)).f = (object X).p := rfl

-- ALIGN: ATLAS-MATERIALIZED-COMPOSITION.
theorem evaluate_composite (object : Object → NormalizedAtlas)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {X Y Z : Object} (second : AtlasMorphism Primitive Y Z) (first : AtlasMorphism Primitive X Y) :
    (evaluate object primitive (.composite second first)).f =
      (evaluate object primitive first).f ≫ (object Y).p ≫ (evaluate object primitive second).f :=
  normalized_composition _ _

end AtlasMorphism

namespace AtlasHom
variable {Object : Type v} {Primitive : Object → Object → Type w}

def materialize {X Y : Object} : AtlasHom (AtlasMorphism Primitive) X Y → AtlasMorphism Primitive X Y
  | .primitive operation => operation
  | .identity => .identity
  | .composite second first => .composite second.materialize first.materialize

-- ALIGN: ATLASHOM-RAW-COMPOSITE-MATERIALIZATION.
theorem materialize_composite {X M Y : Object}
    (second : AtlasHom (AtlasMorphism Primitive) M Y)
    (first : AtlasHom (AtlasMorphism Primitive) X M) :
    materialize (.composite second first) = .composite second.materialize first.materialize := rfl

-- ALIGN: ATLASHOM-MATERIALIZE.
theorem evaluate_materialize (object : Object → NormalizedAtlas)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {X Y : Object} (hom : AtlasHom (AtlasMorphism Primitive) X Y) :
    AtlasMorphism.evaluate object primitive hom.materialize =
      evaluate object (AtlasMorphism.evaluate object primitive) hom := by
  induction hom with
  | primitive => rfl
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      simp only [materialize, AtlasMorphism.evaluate, evaluate, ih₁, ih₂]

theorem materialize_presheafCompose (object : Object → NormalizedAtlas)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {X Y Z : Object} (second : AtlasHom (AtlasMorphism Primitive) Y Z)
    (first : AtlasHom (AtlasMorphism Primitive) X Y) :
    AtlasMorphism.evaluate object primitive (presheafCompose second first).materialize =
      AtlasMorphism.evaluate object primitive first.materialize ≫
        AtlasMorphism.evaluate object primitive second.materialize := by
  simp only [evaluate_materialize, evaluate_presheafCompose]

end AtlasHom
end Datra.Executable
namespace Datra.Executable
open CategoryTheory

/-- The primitive object operation is normalized at both boundaries. -/
def normalizedObject {X Y : Atlas} (object : X.Element → Y.Element) (x : X.Element) : Y.Element :=
  (object x.normalize).normalize

/-- The object-map symbol is interpreted by `object`. Its dependent component
retains the corresponding target cell, and its two witnesses are the checked
page-arrow and normalized data-naturality contracts. -/
structure PrimitiveAtlasMorphism (X Y : Atlas) where
  object : X.Element → Y.Element
  component : (x : X.Element) →
    DomanialInsertion (X.cellData x.val.cell) (Y.cellData (object x).val.cell)
  arrow : ∀ {x y : X.Element}, (x ⟶ y) →
    (normalizedObject object x ⟶ normalizedObject object y)
  naturality : ∀ {x y : X.Element} (f : x ⟶ y) (datum : X.cellData x.val.cell),
    (component y.normalize).map ((X.data.action.normalizedMap f).map datum) =
      (Y.data.action.normalizedMap (arrow f)).map ((component x.normalize).map datum)

namespace PrimitiveAtlasMorphism
variable {X Y : Atlas}

/-- Expose a component on the runtime membership subtypes of its actual owners.
The reindexing preserves both directions of the stored insertion. -/
-- ALIGN: ATLAS-PRIMITIVE-COMPONENT-MEMBERSHIP.
def componentAccepted {SourceOwner TargetOwner : Type}
    {source : AtlasAllocation SourceOwner} {target : AtlasAllocation TargetOwner}
    (operation : PrimitiveAtlasMorphism source.toAtlas target.toAtlas)
    (occurrence : source.toAtlas.Element) :
    DomanialInsertion (source.AcceptedDatum occurrence.val)
      (target.AcceptedDatum (operation.object occurrence).val) :=
  (operation.component occurrence).reindex (source.acceptedCarrierEquiv occurrence)
    (target.acceptedCarrierEquiv (operation.object occurrence))

theorem componentAccepted_map {SourceOwner TargetOwner : Type}
    {source : AtlasAllocation SourceOwner} {target : AtlasAllocation TargetOwner}
    (operation : PrimitiveAtlasMorphism source.toAtlas target.toAtlas)
    (occurrence : source.toAtlas.Element) (datum : source.AcceptedDatum occurrence.val) :
    ((operation.componentAccepted occurrence).map datum).val =
      ((operation.component occurrence).map
        ((source.acceptedCarrierEquiv occurrence).symm datum)).val := rfl

theorem componentAccepted_preimage {SourceOwner TargetOwner : Type}
    {source : AtlasAllocation SourceOwner} {target : AtlasAllocation TargetOwner}
    (operation : PrimitiveAtlasMorphism source.toAtlas target.toAtlas)
    (occurrence : source.toAtlas.Element)
    (datum : target.AcceptedDatum (operation.object occurrence).val) :
    ((operation.componentAccepted occurrence).preimage datum).map Subtype.val =
      ((operation.component occurrence).preimage
        ((target.acceptedCarrierEquiv (operation.object occurrence)).symm datum)).map
          Subtype.val := by
  simp only [componentAccepted, DomanialInsertion.reindex, Option.map_map,
    Function.comp_def, AtlasAllocation.acceptedCarrierEquiv_val]

-- ALIGN: ATLAS-PRIMITIVE-OBJECT-VALIDITY.
theorem object_trace_valid (f : PrimitiveAtlasMorphism X Y) (source : X.Element) :
    Y.pages.traceValid (f.object source).val = true :=
  FolioData.ValidElement.traceValid Y.pagination.folio.valid _

/-- Public observation retains the naturality law of the stored component. -/
-- ALIGN: ATLAS-PRIMITIVE-STORED-NATURALITY.
theorem stored_naturality (f : PrimitiveAtlasMorphism X Y)
    {source target : X.Element} (arrow : source ⟶ target)
    (datum : X.cellData source.val.cell) :
    (f.component target.normalize).map ((X.data.action.normalizedMap arrow).map datum) =
      (Y.data.action.normalizedMap (f.arrow arrow)).map
        ((f.component source.normalize).map datum) :=
  f.naturality arrow datum

-- ALIGN: ATLAS-PRIMITIVE-STORED-PAGE-LAW.
theorem stored_page_law (f : PrimitiveAtlasMorphism X Y)
    {source target : X.Element} (arrow : source ⟶ target) :
    Nonempty (normalizedObject f.object source ⟶ normalizedObject f.object target) :=
  ⟨f.arrow arrow⟩

/-- Assembly retains the supplied object operation and the entire dependent
insertion, including its partial inverse. The owner Atlases are the parameters. -/
-- ALIGN: ATLAS-PRIMITIVE-ASSEMBLY-RETENTION.
theorem assembly_retains (object : X.Element → Y.Element)
    (component : (source : X.Element) →
      DomanialInsertion (X.cellData source.val.cell) (Y.cellData (object source).val.cell))
    (arrow : ∀ {source target : X.Element}, (source ⟶ target) →
      (normalizedObject object source ⟶ normalizedObject object target))
    (naturality : ∀ {source target : X.Element} (edge : source ⟶ target)
      (datum : X.cellData source.val.cell),
      (component target.normalize).map ((X.data.action.normalizedMap edge).map datum) =
        (Y.data.action.normalizedMap (arrow edge)).map ((component source.normalize).map datum)) :
    let action : PrimitiveAtlasMorphism X Y := ⟨object, component, arrow, naturality⟩
    action.object = object ∧ HEq action.component component :=
  ⟨rfl, HEq.rfl⟩

-- ALIGN: ATLAS-PRIMITIVE-PAGE-FUNCTOR.
def pageFunctor (f : PrimitiveAtlasMorphism X Y) : X.Element ⥤ Y.Element where
  obj := normalizedObject f.object
  map := f.arrow
  map_id := fun _ => Subsingleton.elim _ _
  map_comp := fun _ _ => Subsingleton.elim _ _

-- ALIGN: ATLAS-PRIMITIVE-NATURALITY.
def dataTransformation (f : PrimitiveAtlasMorphism X Y) :
    X.data.toFunctor ⟶ f.pageFunctor ⋙ Y.data.toFunctor where
  app x := (f.component x.normalize).toSemantics
  naturality {x y} q := by
    apply Function.Embedding.ext
    intro datum
    exact f.naturality q datum

theorem source_normalized (f : PrimitiveAtlasMorphism X Y) (x : X.Element) :
    f.pageFunctor.obj x.normalize = f.pageFunctor.obj x := by
  simp only [pageFunctor, normalizedObject, FolioData.ValidElement.normalize_idempotent]

theorem target_normalized (f : PrimitiveAtlasMorphism X Y) (x : X.Element) :
    (f.pageFunctor.obj x).normalize = f.pageFunctor.obj x :=
  FolioData.ValidElement.normalize_idempotent _

theorem component_normalized (f : PrimitiveAtlasMorphism X Y) (x : X.Element) :
    HEq (f.component x.normalize.normalize) (f.component x.normalize) := by
  rw [FolioData.ValidElement.normalize_idempotent]

/- The Haskell transport package retains both owners, both selected cells, and
their accepted insertion while an equality witness changes the phantom index.
Here those ownership constraints are carried directly by the indices. -/
structure OwnedAtlasInsertion (X Y : Atlas) (source : X.Element) (target : Y.Element) where
  insertion : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell)

-- ALIGN: ATLAS-OWNED-INSERTION-APPLY.
def applyOwnedInsertion {source : X.Element} {target : Y.Element}
    (packet : OwnedAtlasInsertion X Y source target) (datum : X.cellData source.val.cell) :
    Y.cellData target.val.cell := packet.insertion.map datum

def transportOwnedInsertion {source : X.Element} {target mapped : Y.Element}
    (same : target = mapped) (packet : OwnedAtlasInsertion X Y source target) :
    OwnedAtlasInsertion X Y source mapped := same ▸ packet

theorem transportOwnedInsertion_self {source : X.Element} {target : Y.Element}
    (same : target = target) (packet : OwnedAtlasInsertion X Y source target) :
    transportOwnedInsertion same packet = packet := rfl

def coherencePacket (X : Atlas) (source target : X.Element) (same : source = target) :
    OwnedAtlasInsertion X X source target :=
  transportOwnedInsertion same ⟨DomanialInsertion.identity _⟩

-- ALIGN: ATLAS-COHERENT-INSERTION-TRANSPORT.
def coherentInsertionAt (X : Atlas) (source target : X.Element) (same : source = target) :
    DomanialInsertion (X.cellData source.val.cell) (X.cellData target.val.cell) :=
  (coherencePacket X source target same).insertion

/-- Transport of the coherence insertion is natural at the selected normalized
cells. Haskell retains this law in a checked certificate before specializing
the phantom cell indices. -/
-- ALIGN: ATLAS-COHERENT-INSERTION-NATURALITY.
theorem coherentInsertion_naturality (X : Atlas) {source target : X.Element}
    (edge : source ⟶ target) (sourceMapped targetMapped : X.Element)
    (sourceSame : source.normalize = sourceMapped) (targetSame : target.normalize = targetMapped)
    (mappedEdge : sourceMapped.normalize ⟶ targetMapped.normalize)
    (datum : X.cellData source.val.cell) :
    (coherentInsertionAt X target.normalize targetMapped targetSame).map
        ((X.data.action.normalizedMap edge).map datum) =
      (X.data.action.normalizedMap mappedEdge).map
        ((coherentInsertionAt X source.normalize sourceMapped sourceSame).map datum) := by
  subst sourceMapped
  subst targetMapped
  have sameEdge : mappedEdge = FolioData.ValidElement.normalizeArrow
      (FolioData.ValidElement.normalizeArrow edge) := Subsingleton.elim _ _
  rw [sameEdge]
  change (X.data.action.normalizedMap edge).map datum =
    (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
      (FolioData.ValidElement.normalizeArrow edge))).map datum
  rw [AtlasAction.normalizedMap_normalizeArrow, AtlasAction.normalizedMap_normalizeArrow]

-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-ACTION.
def identity (X : Atlas) : PrimitiveAtlasMorphism X X where
  object := id
  component source := coherentInsertionAt X source source rfl
  arrow := fun arrow => FolioData.ValidElement.normalizeArrow
    (FolioData.ValidElement.normalizeArrow arrow)
  naturality := by
    intro source target arrow datum
    exact coherentInsertion_naturality X arrow source.normalize target.normalize rfl rfl
      (FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)) datum

-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-COMPONENT.
theorem identity_component (X : Atlas) (source : X.Element) :
    (identity X).component source = DomanialInsertion.identity _ := rfl

-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-OBSERVATION.
theorem identity_observe (X : Atlas) (source : X.Element)
    (datum : X.cellData source.val.cell) {Result : Type*}
    (observe : (cell : X.Element) → X.cellData cell.val.cell → Result) :
    observe ((identity X).object source) (((identity X).component source).map datum) =
      observe source datum := rfl

/-- The raw identity object callback preserves the complete occurrence. -/
-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-OBJECT.
theorem identity_object (X : Atlas) (source : X.Element) :
    (identity X).object source = source := rfl

-- ALIGN: ATLAS-IDENTITY-ACTION-ELEMENTS.
theorem identity_elements (X : Atlas) (source : X.Element) :
    (identity X).pageFunctor.obj source = source.normalize := source.normalize_idempotent

/-- The normalized identity callback preserves page arrows. -/
-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-PAGE.
theorem identity_preserves_arrow (X : Atlas) {source target : X.Element}
    (arrow : source ⟶ target) :
    Nonempty ((identity X).pageFunctor.obj source ⟶ (identity X).pageFunctor.obj target) :=
  ⟨(identity X).arrow arrow⟩

/-- Evaluate every raw callback at the same normalized source used by public
morphism application. This also gives restrictions valid callbacks on padding. -/
def normalized (operation : PrimitiveAtlasMorphism X Y) : PrimitiveAtlasMorphism X Y where
  object := normalizedObject operation.object
  component source := operation.component source.normalize
  arrow := fun arrow => FolioData.ValidElement.normalizeArrow
    (operation.arrow (FolioData.ValidElement.normalizeArrow arrow))
  naturality := by
    intro source target arrow datum
    have law := operation.naturality (FolioData.ValidElement.normalizeArrow arrow) datum
    rw [AtlasAction.normalizedMap_normalizeArrow] at law
    change (operation.component target.normalize.normalize).map
        ((X.data.action.normalizedMap arrow).map datum) =
      (Y.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
        (operation.arrow (FolioData.ValidElement.normalizeArrow arrow)))).map
          ((operation.component source.normalize.normalize).map datum)
    rw [AtlasAction.normalizedMap_normalizeArrow]
    exact law

/-- Normalized assembly keeps the chosen insertion itself, so its inverse is
unchanged on every target datum, including unsuccessful lookups. -/
-- ALIGN: ATLAS-NORMALIZED-ACTION-RETENTION.
theorem normalized_retains (operation : PrimitiveAtlasMorphism X Y) :
    operation.normalized.object = normalizedObject operation.object ∧
      ∀ source, HEq (operation.normalized.component source)
        (operation.component source.normalize) :=
  ⟨rfl, fun _ => HEq.rfl⟩

-- ALIGN: ATLAS-NORMALIZED-OBJECT-VALIDITY.
theorem normalized_object_trace_valid (operation : PrimitiveAtlasMorphism X Y)
    (source : X.Element) :
    Y.pages.traceValid (operation.normalized.object source).val = true :=
  operation.normalized.object_trace_valid source

-- ALIGN: ATLAS-NORMALIZED-OBJECT-ELEMENT.
theorem normalized_object_element (operation : PrimitiveAtlasMorphism X Y) (source : X.Element) :
    operation.normalized.object source = operation.pageFunctor.obj source := rfl

/-- Naturality of the actual composed components, before packaging the
complete morphism. Both steps use the same intermediate owning Atlas. -/
-- ALIGN: ATLAS-COMPOSITE-NATURALITY.
theorem composed_naturality {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) {source target : X.Element}
    (arrow : source ⟶ target) (datum : X.cellData source.val.cell) :
    ((first.component target.normalize).comp
      (second.component (first.object target.normalize).normalize.normalize)).map
        ((X.data.action.normalizedMap arrow).map datum) =
      (Z.data.action.normalizedMap (second.arrow (first.arrow arrow))).map
        (((first.component source.normalize).comp
          (second.component (first.object source.normalize).normalize.normalize)).map datum) := by
  have firstStep := congrArg
    (second.component (first.object target.normalize).normalize.normalize).map
    (first.naturality arrow datum)
  have secondStep := second.naturality (first.arrow arrow) ((first.component source.normalize).map datum)
  exact firstStep.trans secondStep

def rawCompositionPacket {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element) :
    OwnedAtlasInsertion X Z source (second.object (first.object source).normalize.normalize) :=
  ⟨(first.component source).comp (second.component (first.object source).normalize.normalize)⟩

def compositionPacket {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element) (selected : Z.Element)
    (same : second.object (first.object source).normalize.normalize = selected) :
    OwnedAtlasInsertion X Z source selected :=
  transportOwnedInsertion same (rawCompositionPacket second first source)

def compositeComponentAt {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element) (selected : Z.Element)
    (same : second.object (first.object source).normalize.normalize = selected) :
    DomanialInsertion (X.cellData source.val.cell) (Z.cellData selected.val.cell) :=
  (compositionPacket second first source selected same).insertion

/-- Collapse a composition only after retaining the complete, normalized
object action and both partial inverses. No coverage condition is imposed on
the intermediate Atlas or either factor. -/
-- ALIGN: ATLAS-COMPOSITE-ACTION.
def comp {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z) (first : PrimitiveAtlasMorphism X Y) :
    PrimitiveAtlasMorphism X Z where
  object source := second.object (first.object source).normalize.normalize
  component source := compositeComponentAt second first source _ rfl
  arrow := fun arrow => second.arrow (first.arrow arrow)
  naturality := composed_naturality second first

-- ALIGN: ATLAS-COMPOSITE-ACTION-ELEMENTS.
theorem comp_elements {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element) :
    normalizedObject (comp second first).object source =
      normalizedObject second.object (normalizedObject first.object source) := rfl

-- ALIGN: ATLAS-COMPOSITE-COMPONENT.
theorem comp_component {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element) :
    (comp second first).component source = (first.component source).comp
      (second.component (first.object source).normalize.normalize) := rfl

-- ALIGN: ATLAS-COMPOSITE-COMPONENT-APPLY.
theorem comp_component_apply {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    ((first.component source).comp
      (second.component (first.object source).normalize.normalize)).map datum =
      (second.component (first.object source).normalize.normalize).map
        ((first.component source).map datum) := rfl

/-- Every dependent observation retains both the composed occurrence and datum. -/
-- ALIGN: ATLAS-COMPOSITE-ACTION-OBSERVATION.
theorem comp_observe {Z : Atlas} (second : PrimitiveAtlasMorphism Y Z)
    (first : PrimitiveAtlasMorphism X Y) (source : X.Element)
    (datum : X.cellData source.val.cell) {Result : Type*}
    (observe : (cell : Z.Element) → Z.cellData cell.val.cell → Result) :
    observe ((comp second first).object source)
        (((comp second first).component source).map datum) =
      observe (second.object (first.object source).normalize.normalize)
        (((first.component source).comp
          (second.component (first.object source).normalize.normalize)).map datum) := rfl

noncomputable def finitePageFunctor (f : PrimitiveAtlasMorphism X Y) :
    X.toSemantics.El ⥤ Y.toSemantics.El :=
  FolioData.ValidElement.fromFinite X.pages ⋙ f.pageFunctor ⋙
    (FolioData.ValidElement.elementsEquivalence Y.pages).functor ⋙ Y.pages.toSemantics.collapseElements

private theorem finiteTarget_eq (f : PrimitiveAtlasMorphism X Y) (x : X.Element) :
    (FolioData.ValidElement.fromFinite Y.pages).obj (Y.pages.toSemantics.collapseElements.obj
      ((FolioData.ValidElement.elementsEquivalence Y.pages).functor.obj (f.pageFunctor.obj x))) =
      f.pageFunctor.obj x :=
  (FolioData.ValidElement.fromFinite_collapse _).trans (f.target_normalized x)

noncomputable def finiteDataTransformation (f : PrimitiveAtlasMorphism X Y) :
    X.toSemantics.Da ⟶ f.finitePageFunctor ⋙ Y.toSemantics.Da where
  app x := f.dataTransformation.app ((FolioData.ValidElement.fromFinite X.pages).obj x) ≫
    Y.data.toFunctor.map (eqToHom (f.finiteTarget_eq _).symm)
  naturality := by
    intro x y q
    let I := FolioData.ValidElement.fromFinite X.pages
    let J := FolioData.ValidElement.fromFinite Y.pages
    let R := (FolioData.ValidElement.elementsEquivalence Y.pages).functor ⋙
      Y.pages.toSemantics.collapseElements
    change X.data.toFunctor.map (I.map q) ≫
        (f.dataTransformation.app (I.obj y) ≫ Y.data.toFunctor.map (eqToHom (f.finiteTarget_eq _).symm)) =
      (f.dataTransformation.app (I.obj x) ≫ Y.data.toFunctor.map (eqToHom (f.finiteTarget_eq _).symm)) ≫
        Y.data.toFunctor.map (J.map (R.map (f.pageFunctor.map (I.map q))))
    rw [← Category.assoc, f.dataTransformation.naturality, Category.assoc]
    simp only [Functor.comp_map]
    have he : f.pageFunctor.map (I.map q) ≫ eqToHom (f.finiteTarget_eq _).symm =
        eqToHom (f.finiteTarget_eq _).symm ≫ J.map (R.map (f.pageFunctor.map (I.map q))) :=
      Subsingleton.elim _ _
    rw [← Y.data.toFunctor.map_comp, he, Y.data.toFunctor.map_comp, Category.assoc]

-- ALIGN: ATLAS-PRIMITIVE-INTERPRETATION.
noncomputable def toSemantics (f : PrimitiveAtlasMorphism X Y) : X.toSemantics ⟶ Y.toSemantics where
  Pa := f.finitePageFunctor
  Da := f.finiteDataTransformation

noncomputable def toNormalized (f : PrimitiveAtlasMorphism X Y) :
    normalizedAtlas X.toSemantics ⟶ normalizedAtlas Y.toSemantics := normalizedHom f.toSemantics

-- ALIGN: ATLAS-PRIMITIVE-PAGE-INTERPRETATION.
theorem page_interpretation (f : PrimitiveAtlasMorphism X Y) (x : X.Element) :
    f.toSemantics.tall.Pa.obj ((FolioData.ValidElement.elementsEquivalence X.pages).functor.obj x) =
      (FolioData.ValidElement.elementsEquivalence Y.pages).functor.obj (f.pageFunctor.obj x) := by
  change Y.pages.toSemantics.includeElements.obj (Y.pages.toSemantics.collapseElements.obj
    ((FolioData.ValidElement.elementsEquivalence Y.pages).functor.obj
      (f.pageFunctor.obj ((FolioData.ValidElement.fromFinite X.pages).obj
        (X.pages.toSemantics.collapseElements.obj
          ((FolioData.ValidElement.elementsEquivalence X.pages).functor.obj x)))))) = _
  rw [FolioData.ValidElement.fromFinite_collapse, f.source_normalized,
    ← FolioData.ValidElement.normalize_toSemantics, f.target_normalized]

-- ALIGN: ATLAS-PRIMITIVE-DATA-INTERPRETATION.
theorem data_interpretation (f : PrimitiveAtlasMorphism X Y) (x : X.toSemantics.El) :
    HEq (f.finiteDataTransformation.app x)
      (f.dataTransformation.app ((FolioData.ValidElement.fromFinite X.pages).obj x)) :=
  Datra.Semantics.embedding_comp_map_eqToHom_heq Y.data.toFunctor (f.finiteTarget_eq _).symm _

end PrimitiveAtlasMorphism
end Datra.Executable

namespace Datra.Executable.Atlas
open CategoryTheory

/-- The concrete materialized and symbolic types instantiate the shared syntax
with checked primitive actions on owned executable Atlases. -/
abbrev Morphism := AtlasMorphism PrimitiveAtlasMorphism
abbrev Hom := AtlasHom Morphism

noncomputable def Morphism.toSemantics {X Y : Atlas} (f : Morphism X Y) :
    normalizedAtlas X.toSemantics ⟶ normalizedAtlas Y.toSemantics :=
  AtlasMorphism.evaluate (Object := Atlas) (Primitive := PrimitiveAtlasMorphism)
    (fun X : Atlas => normalizedAtlas X.toSemantics) (@PrimitiveAtlasMorphism.toNormalized) f

def Hom.materialize {X Y : Atlas} (f : Hom X Y) : Morphism X Y := AtlasHom.materialize f

noncomputable def Hom.toSemantics {X Y : Atlas} (f : Hom X Y) :
    normalizedAtlas X.toSemantics ⟶ normalizedAtlas Y.toSemantics :=
  Morphism.toSemantics (Hom.materialize f)

/-- Evaluate the runtime object operation without passing through Mathlib. -/
-- ALIGN: ATLAS-MATERIALIZED-OBJECT-MAP.
def Morphism.mapObject {X Y : Atlas} : Morphism X Y → X.Element → Y.Element
  | .primitive operation, x => normalizedObject operation.object x
  | .identity, x => x.normalize
  | .composite second first, x => (Morphism.mapObject second) ((Morphism.mapObject first) x)

-- ALIGN: ATLAS-PRIMITIVE-MATERIALIZED-OBJECT.
theorem Morphism.primitive_object {X Y : Atlas} (operation : PrimitiveAtlasMorphism X Y) :
    Morphism.mapObject (.primitive operation) = normalizedObject operation.object := rfl

def Morphism.isIdentity {X Y : Atlas} : Morphism X Y → Bool
  | .primitive _ => false
  | .identity => true
  | .composite _ _ => false

-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-OBJECTS.
theorem Morphism.identity_objects {X : Atlas} (morphism : Morphism X X)
    (identity : morphism.isIdentity = true) (source : X.Element) :
    morphism.mapObject source = source.normalize := by
  cases morphism <;> simp_all [Morphism.isIdentity, Morphism.mapObject]

theorem Morphism.mapObject_source_normalized {X Y : Atlas} (f : Morphism X Y) (x : X.Element) :
    f.mapObject x.normalize = f.mapObject x := by
  induction f with
  | primitive f => exact f.source_normalized x
  | identity => exact x.normalize_idempotent
  | composite second first ih₂ ih₁ =>
      simp only [mapObject, ih₁]

theorem Morphism.mapObject_target_normalized {X Y : Atlas} (f : Morphism X Y) (x : X.Element) :
    (f.mapObject x).normalize = f.mapObject x := by
  induction f with
  | primitive f => exact f.target_normalized x
  | identity => exact x.normalize_idempotent
  | composite second first ih₂ ih₁ => exact ih₂ ((Morphism.mapObject first) x)

-- ALIGN: ATLAS-MATERIALIZED-OBJECT-NORMALIZATION.
theorem Morphism.mapObject_normalized {X Y : Atlas} (f : Morphism X Y) (x : X.Element) :
    f.mapObject x.normalize = f.mapObject x ∧ (f.mapObject x).normalize = f.mapObject x :=
  ⟨f.mapObject_source_normalized x, f.mapObject_target_normalized x⟩

-- ALIGN: ATLAS-MATERIALIZED-OBJECT-INTERPRETATION.
theorem Morphism.mapObject_interpretation {X Y : Atlas} (f : Morphism X Y) (x : X.Element) :
    (FolioData.ValidElement.elementsEquivalence Y.pages).functor.obj (f.mapObject x) =
      f.toSemantics.f.Pa.obj ((FolioData.ValidElement.elementsEquivalence X.pages).functor.obj x) := by
  induction f with
  | primitive f => exact (f.page_interpretation x).symm
  | identity => exact FolioData.ValidElement.normalize_toSemantics x
  | composite second first ih₂ ih₁ =>
      change (FolioData.ValidElement.elementsEquivalence _).functor.obj
        ((Morphism.mapObject second) ((Morphism.mapObject first) x)) =
        (Morphism.toSemantics second).f.Pa.obj ((Morphism.toSemantics first).f.Pa.obj
          ((FolioData.ValidElement.elementsEquivalence _).functor.obj x))
      rw [ih₂, ih₁]

def Hom.mapObject {X Y : Atlas} (f : Hom X Y) (x : X.Element) : Y.Element :=
  f.materialize.mapObject x

/-- Direct traversal of symbolic syntax. The Atlas indices retain the owners
that Haskell recovers from its source and intermediate witnesses. -/
-- ALIGN: ATLASHOM-SYMBOLIC-OBJECT-MAP.
def Hom.symbolicObject {X Y : Atlas} : Hom X Y → X.Element → Y.Element
  | .primitive operation, x => operation.mapObject x
  | .identity, x => x.normalize
  | .composite second first, x => Hom.symbolicObject second (Hom.symbolicObject first x)

-- ALIGN: ATLASHOM-MATERIALIZED-SYMBOLIC-OBJECT.
theorem Hom.materialize_symbolicObject {X Y : Atlas} (hom : Hom X Y) :
    hom.materialize.mapObject = hom.symbolicObject := by
  induction hom with
  | primitive => rfl
  | identity => rfl
  | composite second first ihSecond ihFirst =>
      funext source
      change Morphism.mapObject (Hom.materialize second)
        (Morphism.mapObject (Hom.materialize first) source) =
        Hom.symbolicObject second (Hom.symbolicObject first source)
      rw [ihFirst, ihSecond]

theorem Hom.symbolicObject_source_normalized {X Y : Atlas} (hom : Hom X Y) (source : X.Element) :
    hom.symbolicObject source.normalize = hom.symbolicObject source := by
  rw [← Hom.materialize_symbolicObject]
  exact Morphism.mapObject_source_normalized (Hom.materialize hom) source

theorem Hom.symbolicObject_target_normalized {X Y : Atlas} (hom : Hom X Y) (source : X.Element) :
    (hom.symbolicObject source).normalize = hom.symbolicObject source := by
  rw [← Hom.materialize_symbolicObject]
  exact Morphism.mapObject_target_normalized (Hom.materialize hom) source

-- ALIGN: ATLASHOM-SYMBOLIC-OBJECT-NORMALIZATION.
theorem Hom.symbolicObject_normalized {X Y : Atlas} (hom : Hom X Y) (source : X.Element) :
    hom.symbolicObject source.normalize = hom.symbolicObject source ∧
      (hom.symbolicObject source).normalize = hom.symbolicObject source :=
  ⟨hom.symbolicObject_source_normalized source, hom.symbolicObject_target_normalized source⟩

-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSE-OBJECT.
theorem Hom.symbolicObject_compose {X M Y : Atlas} (second : Hom M Y) (first : Hom X M) :
    ∀ source : X.Element,
      Hom.symbolicObject (AtlasHom.composeAtlasHoms second first) source =
        Hom.symbolicObject second (Hom.symbolicObject first source) := by
  induction first generalizing Y with
  | identity =>
      intro source
      have h := (Hom.symbolicObject_source_normalized second source).symm
      cases second <;> simpa only [AtlasHom.composeAtlasHoms, Hom.symbolicObject] using h
  | primitive operation =>
      intro source
      cases second with
      | identity => exact (Morphism.mapObject_target_normalized operation source).symm
      | primitive => rfl
      | composite => rfl
  | composite middle first ihMiddle _ =>
      intro source
      cases second with
      | identity => exact (Hom.symbolicObject_target_normalized (AtlasHom.composite middle first) source).symm
      | primitive operation => exact ihMiddle (.primitive operation) (Hom.symbolicObject first source)
      | composite third second => exact ihMiddle (.composite third second) (Hom.symbolicObject first source)

-- ALIGN: ATLASHOM-MATERIALIZED-COMPOSE-OBJECT.
theorem Hom.materialize_compose_object {X M Y : Atlas} (second : Hom M Y) (first : Hom X M)
    (source : X.Element) :
    Morphism.mapObject (Hom.materialize (AtlasHom.composeAtlasHoms second first)) source =
      Morphism.mapObject (Hom.materialize second) (Morphism.mapObject (Hom.materialize first) source) := by
  simp only [Hom.materialize_symbolicObject]
  exact Hom.symbolicObject_compose second first source

def TransposalElement.mapMorphism {X Y : Atlas} (f : Morphism X Y) (x : X.TransposalElement) :
    Y.TransposalElement := ⟨f.mapObject x.val, f.mapObject_target_normalized x.val⟩

def TransposalElement.mapHom {X Y : Atlas} (f : Hom X Y) (x : X.TransposalElement) :
    Y.TransposalElement := mapMorphism f.materialize x

theorem TransposalElement.mapHom_evaluate {X Y : Atlas} (f : Hom X Y) (x : X.TransposalElement) :
    mapHom f x = AtlasHom.evaluate (fun X : Atlas => X.TransposalElement)
      (@mapMorphism) f x := by
  induction f with
  | primitive f => rfl
  | identity => exact Subtype.ext x.property
  | composite second first ih₂ ih₁ =>
      change mapHom second (mapHom first x) = _
      rw [ih₂, ih₁]
      rfl

-- ALIGN: ATLAS-TRANSPOSAL-HOM-COMPOSITION-OBJECT.
theorem TransposalElement.mapHom_compose {X Y Z : Atlas} (second : Hom Y Z) (first : Hom X Y)
    (x : X.TransposalElement) :
    mapHom (AtlasHom.composeAtlasHoms second first) x = mapHom second (mapHom first x) := by
  simp only [mapHom_evaluate, AtlasHom.evaluate_composeAtlasHoms]
  rfl

noncomputable def Hom.finiteSemantics {X Y : Atlas} (f : Hom X Y) : X.toSemantics ⟶ Y.toSemantics :=
  restrictTall f.toSemantics.f

-- ALIGN: ATLAS-SYMBOLIC-OBJECT-INTERPRETATION.
theorem TransposalElement.mapHom_interpretation {X Y : Atlas} (f : Hom X Y)
    (x : X.TransposalElement) :
    (mapHom f x).toSemantics = f.finiteSemantics.Pa.obj x.toSemantics := by
  have hx := FolioData.ValidElement.normalize_toSemantics x.val
  rw [x.property] at hx
  unfold toSemantics mapHom
  change Y.pages.toSemantics.collapseElements.obj
      ((FolioData.ValidElement.elementsEquivalence Y.pages).functor.obj (f.materialize.mapObject x.val)) =
    Y.pages.toSemantics.collapseElements.obj (f.toSemantics.f.Pa.obj
      (X.pages.toSemantics.includeElements.obj
        (X.pages.toSemantics.collapseElements.obj
          ((FolioData.ValidElement.elementsEquivalence X.pages).functor.obj x.val))))
  rw [f.materialize.mapObject_interpretation]
  exact congrArg (fun z => Y.pages.toSemantics.collapseElements.obj (f.toSemantics.f.Pa.obj z)) hx

-- ALIGN: ATLAS-CONCRETE-IDENTITY.
theorem Hom.identity_coherence (X : Atlas) :
    (Hom.toSemantics (.identity : Hom X X)).f = X.toSemantics.coherence := rfl

-- ALIGN: ATLAS-CONCRETE-COMPOSITION.
theorem Hom.composition {X Y Z : Atlas} (second : Hom Y Z) (first : Hom X Y) :
    Hom.toSemantics (AtlasHom.presheafCompose second first) =
      Hom.toSemantics first ≫ Hom.toSemantics second :=
  AtlasHom.materialize_presheafCompose (fun X : Atlas => normalizedAtlas X.toSemantics)
    (@PrimitiveAtlasMorphism.toNormalized) second first

theorem Hom.categoricalComposition {X Y Z : Atlas} (second : Hom Y Z) (first : Hom X Y) :
    Hom.toSemantics (AtlasHom.composeAtlasHoms second first) =
      Hom.toSemantics first ≫ Hom.toSemantics second := by
  simp only [Hom.toSemantics, Hom.materialize, Morphism.toSemantics,
    AtlasHom.evaluate_materialize, AtlasHom.evaluate_composeAtlasHoms]

theorem Hom.normalized_finiteSemantics {X Y : Atlas} (f : Hom X Y) :
    normalizedHom f.finiteSemantics = f.toSemantics :=
  (normalizedHomEquiv X.toSemantics Y.toSemantics).apply_symm_apply f.toSemantics

theorem Hom.finiteSemantics_identity (X : Atlas) :
    Hom.finiteSemantics (.identity : Hom X X) = 𝟙 X.toSemantics :=
  restrictTall_tall (𝟙 X.toSemantics)

theorem Hom.finiteSemantics_compose {X Y Z : Atlas} (second : Hom Y Z) (first : Hom X Y) :
    Hom.finiteSemantics (AtlasHom.composeAtlasHoms second first) =
      first.finiteSemantics ≫ second.finiteSemantics := by
  apply finiteToNormalized.map_injective
  change normalizedHom _ = normalizedHom _
  rw [Hom.normalized_finiteSemantics, Hom.categoricalComposition]
  exact (congrArg₂ (fun f g => f ≫ g) first.normalized_finiteSemantics.symm
    second.normalized_finiteSemantics.symm).trans
      (finiteToNormalized.map_comp first.finiteSemantics second.finiteSemantics).symm

/-- The dependent insertion returned by mapAtlasMorphismData. Its partial
inverse is retained, including through composition. -/
def Morphism.component {X Y : Atlas} : (f : Morphism X Y) → (x : X.Element) →
    DomanialInsertion (X.cellData x.val.cell) (Y.cellData (f.mapObject x).val.cell)
  | .primitive operation, x => operation.component x.normalize
  | .identity, _ => DomanialInsertion.identity _
  | .composite second first, x =>
      (Morphism.component first x).comp
        (Morphism.component second (Morphism.mapObject first x))

/-- A complete action retains both maps of every component insertion. -/
def Morphism.action {X Y : Atlas} : Morphism X Y → PrimitiveAtlasMorphism X Y
  | .primitive operation => operation
  | .identity => PrimitiveAtlasMorphism.identity X
  | .composite second first => PrimitiveAtlasMorphism.comp (Morphism.action second) (Morphism.action first)

abbrev Morphism.Image (X Y : Atlas) (source : X.Element) :=
  (target : Y.Element) × DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell)

def Morphism.image {X Y : Atlas} (f : Morphism X Y) (source : X.Element) : Morphism.Image X Y source :=
  ⟨f.mapObject source, f.component source⟩

private def Morphism.composeImage {X Y Z : Atlas} (second : Morphism Y Z) {source : X.Element}
    (first : Morphism.Image X Y source) : Morphism.Image X Z source :=
  ⟨second.mapObject first.1, first.2.comp (second.component first.1)⟩

theorem Morphism.image_normalize {X Y : Atlas} (f : Morphism X Y) (source : X.Element) :
    f.image source.normalize = f.image source := by
  induction f with
  | primitive operation =>
      apply Sigma.ext
      · exact operation.source_normalized source
      · exact operation.component_normalized source
  | identity =>
      apply Sigma.ext
      · exact source.normalize_idempotent
      · rfl
  | composite second first _ ihFirst =>
      exact congrArg (Morphism.composeImage second) (ihFirst source)

-- ALIGN: ATLAS-NORMALIZED-ACTION.
theorem Morphism.normalized_action_image {X Y : Atlas}
    (operation : Datra.Executable.PrimitiveAtlasMorphism X Y) (source : X.Element) :
    Morphism.image (.primitive operation.normalized) source = Morphism.image (.primitive operation) source := by
  have normal : Morphism.image (.primitive operation.normalized) source =
      Morphism.image (.primitive operation) source.normalize := by
    apply Sigma.ext
    · exact operation.target_normalized source.normalize
    · rfl
  exact normal.trans (Morphism.image_normalize (.primitive operation) source)

def Morphism.primitiveImage {X Y : Atlas} : (f : Morphism X Y) → (source : X.Element) →
    Option (Morphism.Image X Y source)
  | .primitive action, source => some (Morphism.image (.primitive action.normalized) source)
  | .identity, _ => none
  | .composite _ _, _ => none

theorem Morphism.primitiveImage_agrees {X Y : Atlas} (f : Morphism X Y)
    (source : X.Element) (image : Morphism.Image X Y source)
    (found : f.primitiveImage source = some image) : image = f.image source := by
  cases f with
  | primitive action =>
      simp only [primitiveImage, Option.some.injEq] at found
      rw [← found]
      exact normalized_action_image action source
  | identity => simp [primitiveImage] at found
  | composite => simp [primitiveImage] at found

-- ALIGN: ATLAS-COMPLETE-ACTION.
theorem Morphism.action_image {X Y : Atlas} (f : Morphism X Y) (source : X.Element) :
    Morphism.image (.primitive f.action) source = f.image source := by
  induction f with
  | primitive => rfl
  | identity =>
      apply Sigma.ext
      · exact source.normalize_idempotent
      · rfl
  | @composite A B C second first ihSecond ihFirst =>
      change Morphism.composeImage (.primitive (Morphism.action second))
        (Morphism.image (.primitive (Morphism.action first)) source) =
        Morphism.composeImage second (Morphism.image first source)
      rw [ihFirst]
      exact congrArg (fun result : Morphism.Image B C (Morphism.mapObject first source) =>
        (⟨result.1, (Morphism.component first source).comp result.2⟩ : Morphism.Image A C source))
        (ihSecond (Morphism.mapObject first source))

-- ALIGN: ATLAS-COMPLETE-ACTION-OBJECT.
theorem Morphism.action_object {X Y : Atlas} (f : Morphism X Y) (source : X.Element) :
    normalizedObject f.action.object source = f.mapObject source :=
  congrArg Sigma.fst (f.action_image source)

/-- An evaluated image keeps the actual allocations and the source occurrence
in its indices, so its insertion acts on their accepted runtime carriers. -/
structure Morphism.AcceptedImage {SourceOwner TargetOwner : Type}
    (X : AtlasAllocation SourceOwner) (Y : AtlasAllocation TargetOwner)
    (source : X.toAtlas.Element) where
  target : Y.toAtlas.Element
  insertion : DomanialInsertion (X.AcceptedDatum source.val) (Y.AcceptedDatum target.val)

namespace Morphism
variable {SourceOwner TargetOwner : Type}
variable {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
variable {source : X.toAtlas.Element}

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-CONSTRUCTION.
def ownedImage (target : Y.toAtlas.Element)
    (insertion : DomanialInsertion (X.AcceptedDatum source.val) (Y.AcceptedDatum target.val)) :
    AcceptedImage X Y source := ⟨target, insertion⟩

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-OBJECT.
def imageObject (image : AcceptedImage X Y source) : Y.toAtlas.Element := image.target

def imageSource (_image : AcceptedImage X Y source) : X.toAtlas.Element := source

def imageSourceOwner (_image : AcceptedImage X Y source) : AtlasAllocation SourceOwner := X

def imageTargetOwner (_image : AcceptedImage X Y source) : AtlasAllocation TargetOwner := Y

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-ELIMINATION.
def withImage {Result : Sort*} (image : AcceptedImage X Y source)
    (useImage : (packet : AcceptedImage X Y source) → packet = image → Result) : Result :=
  useImage image rfl

/-- Change only the membership proofs used by the categorical carriers. -/
def acceptImage (image : Image X.toAtlas Y.toAtlas source) : AcceptedImage X Y source :=
  ownedImage image.1 (image.2.reindex (X.acceptedCarrierEquiv source)
    (Y.acceptedCarrierEquiv image.1))

def acceptedImage (f : Morphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    AcceptedImage X Y source := acceptImage (f.image source)

-- ALIGN: ATLAS-PRIMITIVE-DATA-IMAGE.
def actionAcceptedImage (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) : AcceptedImage X Y source :=
  acceptedImage (.primitive action.normalized) source

-- ALIGN: ATLAS-PRIMITIVE-DATA-IMAGE-AGREEMENT.
theorem primitive_acceptedImage (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) :
    acceptedImage (.primitive action) source = actionAcceptedImage action source :=
  (congrArg acceptImage (normalized_action_image action source)).symm

-- ALIGN: ATLAS-PRIMITIVE-DATA-IMAGE-OBSERVATION.
def primitiveAcceptedImage (f : Morphism X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Option (AcceptedImage X Y source) :=
  (f.primitiveImage source).map acceptImage

theorem primitiveAcceptedImage_agrees (f : Morphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) (image : AcceptedImage X Y source)
    (found : primitiveAcceptedImage f source = some image) : image = acceptedImage f source := by
  obtain ⟨raw, foundRaw, same⟩ := Option.map_eq_some_iff.mp found
  rw [← same, f.primitiveImage_agrees source raw foundRaw]
  rfl

theorem acceptImage_map (image : Image X.toAtlas Y.toAtlas source)
    (datum : X.AcceptedDatum source.val) :
    ((acceptImage image).insertion.map datum).val =
      (image.2.map ((X.acceptedCarrierEquiv source).symm datum)).val := rfl

theorem acceptImage_preimage (image : Image X.toAtlas Y.toAtlas source)
    (datum : Y.AcceptedDatum image.1.val) :
    ((acceptImage image).insertion.preimage datum).map Subtype.val =
      (image.2.preimage ((Y.acceptedCarrierEquiv image.1).symm datum)).map Subtype.val := by
  simp only [acceptImage, ownedImage, DomanialInsertion.reindex, Option.map_map,
    Function.comp_def, AtlasAllocation.acceptedCarrierEquiv_val]

/-- The runtime evaluator uses the normalized complete action. Equality of the
whole accepted image retains forward execution, inverse success and failure,
and the target occurrence, with both owning carriers fixed. -/
theorem accepted_normalized_action_image (f : Morphism X.toAtlas Y.toAtlas)
    (source : X.toAtlas.Element) :
    acceptedImage (.primitive f.action.normalized) source = f.acceptedImage source :=
  congrArg acceptImage ((normalized_action_image f.action source).trans (f.action_image source))

end Morphism

abbrev DataElement (X : Atlas) := (x : X.Element) × X.cellData x.val.cell
abbrev SemanticDataElement (X : Atlas) := (x : X.toSemantics.El) × X.toSemantics.Da.obj x

def Morphism.mapData {X Y : Atlas} (f : Morphism X Y) (source : X.DataElement) : Y.DataElement :=
  ⟨f.mapObject source.1, (f.component source.1).map source.2⟩

theorem Morphism.mapData_normalize {X Y : Atlas} (f : Morphism X Y) (source : X.DataElement) :
    f.mapData ⟨source.1.normalize, source.2⟩ = f.mapData source :=
  congrArg (fun image : Morphism.Image X Y source.1 =>
    (⟨image.1, image.2.map source.2⟩ : Y.DataElement)) (f.image_normalize source.1)

noncomputable def fromSemanticData (X : Atlas) (source : X.SemanticDataElement) : X.DataElement :=
  ⟨(FolioData.ValidElement.fromFinite X.pages).obj source.1, source.2⟩

noncomputable def toSemanticData (X : Atlas) (source : X.DataElement) : X.SemanticDataElement :=
  ⟨(X.transposalElement source.1).toSemantics, (X.transposalElement source.1).dataToSemantics source.2⟩

theorem fromSemanticData_toSemanticData (X : Atlas) (source : X.DataElement) :
    fromSemanticData X (toSemanticData X source) = ⟨source.1.normalize, source.2⟩ := by
  apply Sigma.ext
  · exact (X.transposalElement source.1).fromFinite_toSemantics
  · exact cast_heq _ _

def mapSemanticData {X Y : Atlas} (f : X.toSemantics ⟶ Y.toSemantics)
    (source : X.SemanticDataElement) : Y.SemanticDataElement :=
  ⟨f.Pa.obj source.1, f.Da.app source.1 source.2⟩

/-- The finite-to-executable conversion retains both the cell and its datum. -/
theorem fromSemanticData_injective (X : Atlas) : Function.Injective (fromSemanticData X) := by
  rintro ⟨source, datum⟩ ⟨target, other⟩ h
  have cells := FolioData.ValidElement.fromFinite_injective X.pages (congrArg Sigma.fst h)
  change source = target at cells
  subst target
  have values := eq_of_heq (Sigma.mk.inj h).2
  change datum = other at values
  subst other
  rfl

/-- Equality of page actions and dependent data images determines an Atlas
arrow. This avoids exposing implementation-specific equality transports. -/
theorem semanticHom_ext {X Y : Atlas} (f g : Datra.Semantics.AtlHom X.toSemantics Y.toSemantics)
    (pages : f.Pa = g.Pa)
    (data : ∀ source, mapSemanticData f source = mapSemanticData g source) : f = g := by
  cases f with
  | mk fp fd =>
    cases g with
    | mk gp gd =>
      dsimp at pages
      subst gp
      have components : fd = gd := by
        ext source datum
        exact eq_of_heq (Sigma.mk.inj (data ⟨source, datum⟩)).2
      cases components
      rfl

noncomputable def Morphism.finiteSemantics {X Y : Atlas} : Morphism X Y → (X.toSemantics ⟶ Y.toSemantics)
  | .primitive operation => operation.toSemantics
  | .identity => 𝟙 _
  | .composite second first => Morphism.finiteSemantics first ≫ Morphism.finiteSemantics second

theorem Morphism.normalized_finiteSemantics {X Y : Atlas} (f : Morphism X Y) :
    normalizedHom f.finiteSemantics = f.toSemantics := by
  induction f with
  | primitive => rfl
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      change normalizedHom (Morphism.finiteSemantics first ≫ Morphism.finiteSemantics second) = _
      rw [show normalizedHom (Morphism.finiteSemantics first ≫ Morphism.finiteSemantics second) =
          normalizedHom (Morphism.finiteSemantics first) ≫ normalizedHom (Morphism.finiteSemantics second)
          from finiteToNormalized.map_comp _ _]
      rw [ih₁, ih₂]
      rfl

theorem Morphism.mapData_interpretation {X Y : Atlas} (f : Morphism X Y) (source : X.SemanticDataElement) :
    fromSemanticData Y (mapSemanticData f.finiteSemantics source) =
      f.mapData (fromSemanticData X source) := by
  induction f with
  | @primitive A B operation =>
      obtain ⟨x, datum⟩ := source
      apply Sigma.ext
      · exact operation.finiteTarget_eq ((FolioData.ValidElement.fromFinite _).obj x)
      · have map_eqToHom_apply {C : Type 1} [Category.{0} C] (G : C ⥤ Datra.Semantics.DomIns)
            {a b : C} (h : a = b) (value : G.obj a) :
            HEq (G.map (eqToHom h) value) value := by
          cases h
          simp only [eqToHom_refl]
          rw [G.map_id]
          rfl
        change HEq
          (B.data.toFunctor.map (eqToHom (operation.finiteTarget_eq _).symm)
            ((operation.component ((FolioData.ValidElement.fromFinite _).obj x).normalize).map datum))
          ((operation.component ((FolioData.ValidElement.fromFinite _).obj x).normalize).map datum)
        exact map_eqToHom_apply _ (operation.finiteTarget_eq _).symm _
  | identity =>
      obtain ⟨x, datum⟩ := source
      apply Sigma.ext
      · exact (FolioData.ValidElement.normalize_fromFinite _ x).symm
      · rfl
  | composite second first ih₂ ih₁ =>
      change fromSemanticData _ (mapSemanticData (Morphism.finiteSemantics second)
          (mapSemanticData (Morphism.finiteSemantics first) source)) =
        Morphism.mapData second (Morphism.mapData first (fromSemanticData _ source))
      rw [ih₂, ih₁]

theorem Hom.finiteSemantics_materialize {X Y : Atlas} (f : Hom X Y) :
    f.finiteSemantics = f.materialize.finiteSemantics := by
  change restrictTall f.materialize.toSemantics.f = _
  rw [← f.materialize.normalized_finiteSemantics]
  exact restrictTall_tall _

def Hom.mapData {X Y : Atlas} (f : Hom X Y) (source : X.DataElement) : Y.DataElement :=
  f.materialize.mapData source

theorem Hom.mapData_interpretation {X Y : Atlas} (f : Hom X Y) (source : X.SemanticDataElement) :
    fromSemanticData Y (mapSemanticData f.finiteSemantics source) =
      f.mapData (fromSemanticData X source) := by
  rw [f.finiteSemantics_materialize]
  exact f.materialize.mapData_interpretation source

/-- Reading an accepted image back through its carrier equivalence gives the
finite semantic data action, with the same dependent target occurrence. -/
-- ALIGN: ATLAS-MATERIALIZED-DATA-INTERPRETATION.
theorem Morphism.acceptedImage_interpretation {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Morphism X.toAtlas Y.toAtlas) (source : X.toAtlas.SemanticDataElement) :
    let runtime := fromSemanticData X.toAtlas source
    let image := f.acceptedImage runtime.1
    (⟨image.target, (Y.acceptedCarrierEquiv image.target).symm
      (image.insertion.map (X.acceptedCarrierEquiv runtime.1 runtime.2))⟩ : Y.toAtlas.DataElement) =
        fromSemanticData Y.toAtlas (mapSemanticData f.finiteSemantics source) := by
  simpa [acceptedImage, acceptImage, ownedImage, DomanialInsertion.reindex, image, mapData]
    using (f.mapData_interpretation source).symm

def Hom.acceptedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Hom X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Morphism.AcceptedImage X Y source := f.materialize.acceptedImage source

-- ALIGN: ATLASHOM-DATA-IMAGE-EXACT.
theorem Hom.acceptedImage_materialize {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Hom X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    f.acceptedImage source = f.materialize.acceptedImage source := rfl

-- ALIGN: ATLASHOM-DATA-INTERPRETATION.
theorem Hom.acceptedImage_interpretation {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (f : Hom X.toAtlas Y.toAtlas) (source : X.toAtlas.SemanticDataElement) :
    let runtime := fromSemanticData X.toAtlas source
    let image := f.acceptedImage runtime.1
    (⟨image.target, (Y.acceptedCarrierEquiv image.target).symm
      (image.insertion.map (X.acceptedCarrierEquiv runtime.1 runtime.2))⟩ : Y.toAtlas.DataElement) =
        fromSemanticData Y.toAtlas (mapSemanticData f.finiteSemantics source) := by
  rw [f.finiteSemantics_materialize]
  exact f.materialize.acceptedImage_interpretation source

end Datra.Executable.Atlas
