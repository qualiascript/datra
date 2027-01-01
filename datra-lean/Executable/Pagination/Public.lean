import Executable.Pagination
import Executable.PageElements.Public

namespace Datra.Executable.Pagination

open CategoryTheory
variable {P Q R : Pagination}

/-- The continuation observes the original folio through its new owner.
The result type is independent of the bound owner. -/
-- ALIGN: PAGINATION-WITH-SCOPE.
def withScope {origin final : Page} (pages : Folio origin final) {Result : Sort*}
    (use : (value : Pagination) → value = fromPageElements pages → Result) : Result :=
  use (fromPageElements pages) rfl

-- ALIGN: PAGINATION-FOLIO.
theorem domain_folio (P : Pagination) :
    (PageElementDomain.ofFolio P.pages P.folio).folio = P.folio := rfl

-- ALIGN: PAGINATION-CARDINALITY.
theorem cardinality (P : Pagination) : P.pages.length = P.toSemantics.Fo.length :=
  (P.pages.toSemantics_length P.folio.valid).symm

/-- A public callback acts on every occurrence, including inputs with no
witness of membership in the generating folio. -/
abbrev Action (P Q : Pagination) := PageElement P.pages ⥤ PageElement Q.pages

def Preserves (object : PageElement P.pages → PageElement Q.pages) : Prop :=
  ∀ {x y : PageElement P.pages}, x.Arrow y →
    (object x).precedes (object y) ∧ (object x).transported (object y)

-- ALIGN: PAGINATION-RAW-CONSTRUCTOR.
def paginationMorphism (object : PageElement P.pages → PageElement Q.pages)
    (proof : Preserves object) : Action P Q where
  obj := object
  map edge := ⟨(proof edge).1, (proof edge).2⟩

-- ALIGN: PAGINATION-RAW-CALLBACK.
theorem callback (object : PageElement P.pages → PageElement Q.pages)
    (proof : Preserves object) : (paginationMorphism object proof).obj = object := rfl

-- ALIGN: PAGINATION-RAW-ELEMENT.
theorem map_element (object : PageElement P.pages → PageElement Q.pages)
    (proof : Preserves object) (x : PageElement P.pages) {Result : Sort*}
    (use : PageElement Q.pages → Result) :
    use ((paginationMorphism object proof).obj x) = use (object x) := rfl

-- ALIGN: PAGINATION-RAW-ARROW.
theorem map_arrow (f : Action P Q) {x y : PageElement P.pages} (edge : x.Arrow y) :
    let result := PageElement.packArrow (f.map edge)
    result.left = f.obj x ∧ result.right = f.obj y ∧ result.hom = f.map edge :=
  PageElement.packArrow_endpoints _

theorem unpack_arrow (f : Action P Q) {x y : PageElement P.pages} (edge : x.Arrow y)
    {Result : Sort*} (use : (a b : PageElement Q.pages) → a.Arrow b → Result) :
    PageElement.withArrow (PageElement.packArrow (f.map edge)) use =
      use (f.obj x) (f.obj y) (f.map edge) :=
  PageElement.withArrow_pack _ _

-- ALIGN: PAGINATION-RAW-IDENTITY.
theorem identity (P : Pagination) : (𝟭 (PageElement P.pages)).obj = id := rfl

-- ALIGN: PAGINATION-RAW-COMPOSITION.
theorem composition (second : Action Q R) (first : Action P Q) :
    (first ⋙ second).obj = second.obj ∘ first.obj := rfl

-- ALIGN: PAGINATION-CATEGORY-IDENTITY.
theorem identity_arrow {x y : PageElement P.pages} (edge : x.Arrow y) :
    PageElement.packArrow ((𝟭 (PageElement P.pages)).map edge) = PageElement.packArrow edge := rfl

-- ALIGN: PAGINATION-CATEGORY-COMPOSITION.
theorem composition_arrow (second : Action Q R) (first : Action P Q)
    {x y : PageElement P.pages} (edge : x.Arrow y) :
    PageElement.packArrow ((first ⋙ second).map edge) =
      PageElement.packArrow (second.map (first.map edge)) := rfl

-- ALIGN: PAGINATION-RAW-NORMALIZATION.
theorem normalization (P : Pagination) (last : Nat) (limit : Int) :
    (PageElement.normalization (owner := P.pages) last limit).obj =
      PageElement.normalize last limit := rfl

/-- Haskell narrows the trace count to a signed machine word. The final
page coordinate is computed in Natural before any such conversion. -/
def traceLimit (P : Pagination) : Int := (ISize.ofNat P.pages.length).toInt

def Fits (P : Pagination) : Prop := P.pages.length < 2 ^ (System.Platform.numBits - 1)

theorem traceLimit_eq (fits : Fits P) : P.traceLimit = P.pages.depth :=
  (ISize.toInt_ofNat_of_lt_two_pow_numBits fits).trans
    (congrArg Nat.cast (P.pages.length_eq_depth P.folio.valid))

-- ALIGN: PAGINATION-COHERENCE.
def coherence (P : Pagination) : Action P P :=
  PageElement.normalization (P.pages.length - 1) P.traceLimit

-- ALIGN: PAGINATION-NORMALIZE-ELEMENT.
theorem normalize_element (P : Pagination) (x : PageElement P.pages) :
    P.coherence.obj x = x.normalize (P.pages.length - 1) P.traceLimit := rfl

-- ALIGN: PAGINATION-NORMALIZE-ARROW.
theorem normalize_arrow {x y : PageElement P.pages} (edge : x.Arrow y) :
    PageElement.packArrow (P.coherence.map edge) =
      PageElement.packArrow (PageElement.normalizeArrow (P.pages.length - 1) P.traceLimit edge) := rfl

-- ALIGN: PAGINATION-COHERENCE-IDEMPOTENT.
theorem coherence_idempotent (P : Pagination) : P.coherence ⋙ P.coherence = P.coherence :=
  CategoryTheory.Functor.ext (fun x => PageElement.normalize_idempotent _ _ x)

/-- Agreement on the owning domain is an extra property of the callback. -/
def Restricts (action : Action P Q) (f : PaginationMorphism P Q) : Prop :=
  ∀ x : P.Element, action.obj x.val = (f.mapObject x).val

theorem Restricts.arrow {action : Action P Q} {f : PaginationMorphism P Q}
    (h : Restricts action f) {x y : P.Element} (edge : x ⟶ y) :
    HEq (action.map (show x.val ⟶ y.val from edge)) (f.mapArrow edge) := by
  have agree {a b c d : PageElement Q.pages} (ha : a = c) (hb : b = d)
      (first : a.Arrow b) (second : c.Arrow d) : HEq first second := by
    cases ha
    cases hb
    exact heq_of_eq (Subsingleton.elim _ _)
  exact agree (h x) (h y) _ _

theorem restricts_identity (P : Pagination) :
    Restricts (𝟭 (PageElement P.pages)) (PaginationMorphism.identity P) := fun _ => rfl

theorem Restricts.comp {first : Action P Q} {second : Action Q R}
    {f : PaginationMorphism P Q} {g : PaginationMorphism Q R}
    (left : Restricts first f) (right : Restricts second g) :
    Restricts (first ⋙ second) (f.comp g) :=
  fun x => (congrArg second.obj (left x)).trans (right (f.mapObject x))

def owningCoherence (P : Pagination) : PaginationMorphism P P :=
  ⟨FolioData.ValidElement.normalize, FolioData.ValidElement.normalizeArrow⟩

theorem coherence_restricts (fits : Fits P) : Restricts P.coherence P.owningCoherence := by
  intro x
  rw [normalize_element, traceLimit_eq fits, P.pages.length_eq_depth P.folio.valid]
  rfl

/-- Semantic pagination uses finite elements. First insert a finite input
into the tall spine, perform the action, then collapse its output. -/
noncomputable def finite (f : PaginationMorphism P Q) : P.toSemantics ⟶ Q.toSemantics :=
  P.pages.toSemantics.includeElements ⋙ f.toTallFunctor ⋙ Q.pages.toSemantics.collapseElements

open FolioData.ValidElement

/-- On a genuine input, the finite interpretation returns the entire
occurrence obtained by applying the callback and normalizing its result. -/
theorem Restricts.finite_obj {action : Action P Q} {f : PaginationMorphism P Q}
    (h : Restricts action f) (fits : Fits Q) (x : P.pages.toSemantics.El) :
    ((fromFinite Q.pages).obj ((finite f).obj x)).val =
      Q.coherence.obj (action.obj ((fromFinite P.pages).obj x).val) := by
  rw [h, coherence_restricts fits]
  exact congrArg Subtype.val (fromFinite_collapse (f.mapObject ((fromFinite P.pages).obj x)))

theorem tall_identity (P : Pagination) :
    (PaginationMorphism.identity P).toTallFunctor = 𝟭 P.pages.toSemantics.TallEl :=
  CategoryTheory.Functor.ext (fun x => functor_inverse_obj x)

theorem tall_comp (f : PaginationMorphism P Q) (g : PaginationMorphism Q R) :
    (f.comp g).toTallFunctor = f.toTallFunctor ⋙ g.toTallFunctor := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
  simp only [PaginationMorphism.toTallFunctor, Functor.comp_obj, inverse_functor_obj]
  rfl

theorem tall_coherence (P : Pagination) :
    P.owningCoherence.toTallFunctor =
      P.pages.toSemantics.collapseElements ⋙ P.pages.toSemantics.includeElements := by
  refine CategoryTheory.Functor.ext (fun x => ?_)
  have h := normalize_toSemantics ((elementsEquivalence P.pages).inverse.obj x)
  rw [functor_inverse_obj] at h
  exact h

theorem finite_identity (P : Pagination) :
    finite (PaginationMorphism.identity P) = 𝟙 P.toSemantics := by
  unfold finite
  rw [tall_identity]
  exact P.pages.toSemantics.collapse_include

theorem finite_coherence (P : Pagination) : finite P.owningCoherence = 𝟙 P.toSemantics := by
  unfold finite
  rw [tall_coherence]
  exact CategoryTheory.Functor.ext (G := 𝟭 P.pages.toSemantics.El) (fun x => by
    simp only [Functor.comp_obj, Functor.id_obj, Datra.Semantics.Folio.collapse_include_obj])

/-- The second operation must give the same finite answer when its
input is replaced by the genuine representative of a padded occurrence. -/
def Descends (f : PaginationMorphism P Q) : Prop :=
  ∀ x : P.Element, (f.mapObject x.normalize).normalize = (f.mapObject x).normalize

theorem descends_iff (f : PaginationMorphism P Q) :
    Descends f ↔ f.toTallFunctor ⋙ Q.pages.toSemantics.collapseElements =
      P.pages.toSemantics.collapseElements ⋙ finite f := by
  let F := elementsEquivalence P.pages
  let G := elementsEquivalence Q.pages
  have atElement (x : P.Element) :
      f.toTallFunctor.obj (F.functor.obj x) = G.functor.obj (f.mapObject x) := by
    simp only [PaginationMorphism.toTallFunctor, Functor.comp_obj, F, inverse_functor_obj]
    rfl
  have atFinite (x : P.Element) :
      (fromFinite Q.pages).obj
        ((P.pages.toSemantics.collapseElements ⋙ finite f).obj (F.functor.obj x)) =
        (f.mapObject x.normalize).normalize := by
    change (fromFinite Q.pages).obj (Q.pages.toSemantics.collapseElements.obj
      (f.toTallFunctor.obj (P.pages.toSemantics.includeElements.obj
        (P.pages.toSemantics.collapseElements.obj (F.functor.obj x))))) = _
    rw [← normalize_toSemantics, atElement]
    exact fromFinite_collapse _
  have atTall (x : P.Element) :
      (fromFinite Q.pages).obj
        ((f.toTallFunctor ⋙ Q.pages.toSemantics.collapseElements).obj (F.functor.obj x)) =
        (f.mapObject x).normalize := by
    rw [Functor.comp_obj, atElement]
    exact fromFinite_collapse _
  constructor
  · intro h
    refine CategoryTheory.Functor.ext (fun z => ?_)
    obtain ⟨x, rfl⟩ : ∃ x, F.functor.obj x = z :=
      ⟨F.inverse.obj z, functor_inverse_obj z⟩
    exact fromFinite_injective Q.pages ((atTall x).trans ((h x).symm.trans (atFinite x).symm))
  · intro h x
    rw [← atFinite, ← h, atTall]

theorem descends_identity (P : Pagination) : Descends (PaginationMorphism.identity P) :=
  fun x => normalize_idempotent x

theorem descends_coherence (P : Pagination) : Descends P.owningCoherence :=
  fun x => normalize_idempotent x.normalize

theorem Descends.comp {f : PaginationMorphism P Q} {g : PaginationMorphism Q R}
    (hf : Descends f) (hg : Descends g) : Descends (f.comp g) := by
  intro x
  change (g.mapObject (f.mapObject x.normalize)).normalize = (g.mapObject (f.mapObject x)).normalize
  rw [← hg, hf x, hg]

theorem finite_comp (f : PaginationMorphism P Q) (g : PaginationMorphism Q R) (hg : Descends g) :
    finite (f.comp g) = finite f ≫ finite g := by
  conv_lhs => unfold finite
  rw [tall_comp, Functor.assoc, (descends_iff g).mp hg]
  rfl

end Datra.Executable.Pagination
