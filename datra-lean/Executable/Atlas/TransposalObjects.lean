import Executable.Atlas.Transposal

namespace Datra.Executable.Atlas.RawObject

/-- Keep the actual raw function at each primitive. Two extensions of one
owning operation can act differently outside its genuine carrier. -/
structure Primitive (X Y : Atlas) where
  operation : PrimitiveAtlasMorphism X Y
  object : PageElement X.pages → PageElement Y.pages
  trace : ∀ x, X.pages.traceValid x = true → Y.pages.traceValid (object x) = true
  agrees : ∀ x : X.Element, object x.val = (operation.object x).val

abbrev Operation := AtlasMorphism Primitive
abbrev Arrow := AtlasHom Operation

variable {X M Y : Atlas}

def erase {X Y : Atlas} : Operation X Y → Atlas.Morphism X Y
  | .primitive p => .primitive p.operation
  | .identity => .identity
  | .composite second first => .composite (erase second) (erase first)

def hom (arrow : Arrow X Y) : Atlas.Hom X Y :=
  arrow.expandPrimitives (fun p => .primitive (erase p))

theorem erase_materialize (arrow : Arrow X Y) :
    erase arrow.materialize = (hom arrow).materialize := by
  induction arrow with
  | primitive => rfl
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      exact congrArg₂ AtlasMorphism.composite ih₂ ih₁

theorem hom_compose (second : Arrow M Y) (first : Arrow X M) :
    hom (AtlasHom.composeAtlasHoms second first) = AtlasHom.composeAtlasHoms (hom second) (hom first) := by
  induction first generalizing Y with
  | identity => cases second <;> rfl
  | primitive => cases second <;> rfl
  | composite middle first ih _ =>
      cases second with
      | identity => rfl
      | primitive op => exact congrArg (fun f => AtlasHom.composite f (hom first)) (ih (.primitive op))
      | composite third second =>
          exact congrArg (fun f => AtlasHom.composite f (hom first)) (ih (.composite third second))

/-- The materialized identity normalizes even a malformed input. -/
def object {X Y : Atlas} : Operation X Y → PageElement X.pages → PageElement Y.pages
  | .primitive p, x => normalizeElement Y (p.object (normalizeElement X x))
  | .identity, x => normalizeElement X x
  | .composite second first, x => object second (object first x)

theorem normalized (op : Operation X Y) (x : PageElement X.pages) :
    object op (normalizeElement X x) = object op x ∧
      normalizeElement Y (object op x) = object op x := by
  induction op with
  | primitive p => simp only [object, normalizeElement, PageElement.normalize_idempotent, and_self]
  | identity => simp only [object, normalizeElement, PageElement.normalize_idempotent, and_self]
  | composite second first ih₂ ih₁ =>
      exact ⟨congrArg (object second) (ih₁ x).1, (ih₂ (object first x)).2⟩

theorem trace (op : Operation X Y) (x : PageElement X.pages) (valid : X.pages.traceValid x = true) :
    Y.pages.traceValid (object op x) = true := by
  induction op with
  | @primitive X Y p =>
      exact Y.pages.traceValid_normalize Y.pagination.folio.valid _
        (p.trace _ (X.pages.traceValid_normalize X.pagination.folio.valid _ valid))
  | @identity X => exact X.pages.traceValid_normalize X.pagination.folio.valid _ valid
  | composite second first ih₂ ih₁ => exact ih₂ _ (ih₁ _ valid)

theorem object_owning (op : Operation X Y) (x : X.Element) :
    object op x.val = ((erase op).mapObject x).val := by
  induction op with
  | primitive p =>
      change normalizeElement _ (p.object x.normalize.val) = _
      rw [p.agrees x.normalize]
      rfl
  | identity => rfl
  | composite second first ih₂ ih₁ =>
      exact (congrArg (object second) (ih₁ x)).trans (ih₂ _)

/-- Collapse the raw evaluator into one action, retaining its function on the
entire input type. Both extra normalizations in the action are redundant. -/
def package (op : Operation X Y) : TransposalObjects X Y :=
  transposalObjects (object op) (trace op) (object op) (fun x =>
    (normalized op (normalizeElement X x)).2.trans (normalized op x).1)

def objects (arrow : Arrow X Y) : TransposalObjects X Y := package arrow.materialize

theorem map_source (arrow : Arrow X Y) (x : TransposalElementData X) :
    ((objects arrow).map x).source = object arrow.materialize x.source ∧
      (TransposalElementData.valid X x → TransposalElementData.valid Y ((objects arrow).map x)) :=
  ⟨(objects arrow).element_eq x, (objects arrow).map_valid x⟩

/-- The structural endpoints are recovered from the Hom. A primitive can
ignore the caller's witness. An identity uses the caller as its actual source. -/
theorem witnesses (f : Atlas.Hom X Y) (witness : AtlasWitness)
    (actual : Hom.sourceOwner witness f = atlasOwner X) :
    Hom.sourceWitness witness f = atlasWitness X ∧
      Hom.targetWitness witness f = atlasWitness Y := by
  refine ⟨AtlasWitness.owner_injective _ _ ((Hom.sourceWitness_owner f witness).trans actual), ?_⟩
  induction f generalizing witness with
  | primitive p => exact Morphism.targetWitness_eq p
  | identity => exact AtlasWitness.owner_injective _ _ actual
  | composite second first _ ih₁ =>
      exact Hom.targetWitness_eq second _ (congrArg AtlasWitness.owner (ih₁ witness actual))

private def join {N : Atlas} (second : Operation N Y) (first : Operation X M)
    (same : M = N) : Operation X Y := .composite (same.symm ▸ second) first

/-- Follow actual witnesses even when a nominal source is presented with
another owner. Only a composite needs an equality of stored middle owners. -/
def materializeAt {X Y : Atlas} (arrow : Arrow X Y) (witness : AtlasWitness)
    (compatible : Hom.ownersCompatible witness (hom arrow)) :
    Operation (Hom.sourceWitness witness (hom arrow)).owner
      (Hom.targetWitness witness (hom arrow)).owner :=
  match arrow with
  | .identity => .identity
  | .primitive op =>
      let endpoints := witnesses (hom (.primitive op)) witness (Morphism.owners (erase op)).1
      cast (congrArg₂ Operation (congrArg AtlasWitness.owner endpoints.1.symm)
        (congrArg AtlasWitness.owner endpoints.2.symm)) op
  | .composite second first =>
      let mid := Hom.targetWitness witness (hom first)
      join (materializeAt second mid compatible.2.1) (materializeAt first witness compatible.1)
        (congrArg AtlasOwner.value (((Hom.targetWitness_owner (hom first) witness).trans
          compatible.2.2).trans (Hom.sourceWitness_owner (hom second) mid).symm))

def homTransposalObjects (arrow : Arrow X Y) (witness : AtlasWitness)
    (compatible : Hom.ownersCompatible witness (hom arrow)) :=
  package (materializeAt arrow witness compatible)

-- ALIGN: ATLAS-TRANSPOSAL-HOM-ELEMENT.
theorem retains (arrow : Arrow X Y) (witness : AtlasWitness)
    (compatible : Hom.ownersCompatible witness (hom arrow)) :
    let op := materializeAt arrow witness compatible
    let stored := homTransposalObjects arrow witness compatible
    transposalObjectsSourceOwner stored = Hom.sourceOwner witness (hom arrow) ∧
      transposalObjectsTargetOwner stored = Hom.targetOwner witness (hom arrow) ∧
      stored.element = object op ∧
      (∀ x, stored.map x = ⟨object op x.source⟩) ∧
      ∀ x, TransposalElementData.valid (Hom.sourceWitness witness (hom arrow)).owner x →
        TransposalElementData.valid (Hom.targetWitness witness (hom arrow)).owner (stored.map x) := by
  intro op stored
  exact ⟨Hom.sourceWitness_owner _ _, Hom.targetWitness_owner _ _, rfl,
    fun x => TransposalElementData.source_injective _ _ (stored.element_eq x), stored.map_valid⟩

private theorem join_agrees {A B C D : Atlas} (g : Operation C D) (f : Operation A B)
    (same : B = C) (second : Operation M Y) (first : Operation X M)
    (source : A = X) (middle : B = M) (target : D = Y)
    (hg : HEq g second) (hf : HEq f first) :
    HEq (join g f same) (AtlasMorphism.composite second first) := by
  cases same
  cases source
  cases middle
  cases target
  cases eq_of_heq hg
  cases eq_of_heq hf
  rfl

/-- On the true endpoints the witness traversal preserves the entire syntax,
including every primitive raw callback, before object evaluation. -/
theorem materializeAt_agrees (arrow : Arrow X Y) (witness : AtlasWitness)
    (compatible : Hom.ownersCompatible witness (hom arrow))
    (actual : Hom.sourceOwner witness (hom arrow) = atlasOwner X) :
    HEq (materializeAt arrow witness compatible) arrow.materialize := by
  induction arrow generalizing witness with
  | @identity X =>
      have h : witness = atlasWitness X := AtlasWitness.owner_injective _ _ actual
      subst witness
      rfl
  | primitive op =>
      rw [materializeAt]
      exact cast_heq _ op
  | composite second first ih₂ ih₁ =>
      obtain ⟨hs, hm⟩ := witnesses (hom first) witness actual
      have mid := congrArg AtlasWitness.owner hm
      have ht := Hom.targetWitness_eq (hom second) _ mid
      rw [materializeAt]
      exact join_agrees _ _ _ _ _ (congrArg AtlasWitness.owner hs) mid
        (congrArg AtlasWitness.owner ht)
        (ih₂ _ _ (Hom.sourceOwner_eq (hom second) _ mid)) (ih₁ _ _ actual)

theorem objects_agree (arrow : Arrow X Y) (witness : AtlasWitness)
    (compatible : Hom.ownersCompatible witness (hom arrow))
    (actual : Hom.sourceOwner witness (hom arrow) = atlasOwner X) :
    HEq (homTransposalObjects arrow witness compatible) (objects arrow) := by
  have congruent : ∀ {A B : Atlas} (op : Operation A B), A = X → B = Y →
      HEq op arrow.materialize → HEq (package op) (objects arrow) := by
    intro A B op hs ht h
    cases hs
    cases ht
    cases eq_of_heq h
    rfl
  obtain ⟨hs, ht⟩ := witnesses (hom arrow) witness actual
  exact congruent _ (congrArg AtlasWitness.owner hs) (congrArg AtlasWitness.owner ht)
    (materializeAt_agrees arrow witness compatible actual)

theorem owning (arrow : Arrow X Y) (x : X.TransposalElement) :
    (objects arrow).map (TransposalElementData.ofElement x) =
      TransposalElementData.ofElement (TransposalElement.mapHom (hom arrow) x) := by
  apply TransposalElementData.source_injective
  rw [(map_source arrow _).1]
  exact (object_owning arrow.materialize x.val).trans
    (congrArg (fun op : Atlas.Morphism X Y => (op.mapObject x.val).val) (erase_materialize arrow))

theorem interpretation (arrow : Arrow X Y) (x : X.TransposalElement) :
    ∃ y : Y.TransposalElement,
      (objects arrow).map (TransposalElementData.ofElement x) = TransposalElementData.ofElement y ∧
      y.toSemantics = (hom arrow).finiteSemantics.Pa.obj x.toSemantics :=
  ⟨_, owning arrow x, TransposalElement.mapHom_interpretation (hom arrow) x⟩

theorem identity_object (op : Operation X X) (identity : (erase op).isIdentity = true)
    (x : PageElement X.pages) : object op x = normalizeElement X x := by
  cases op <;> simp_all [erase, Morphism.isIdentity, object]

-- ALIGN: ATLAS-TRANSPOSAL-HOM-IDENTITY-OBJECT.
theorem identity (arrow : Arrow X X) (isIdentity : (hom arrow).materializesIdentity = true)
    (x : TransposalElementData X) (valid : TransposalElementData.valid X x) :
    ((objects arrow).map x).source = x.source := by
  rw [(map_source arrow x).1, identity_object, TransposalElementData.normalized_source x valid]
  rw [erase_materialize, Hom.materialize_identity_case, isIdentity]

theorem compose_object (second : Arrow M Y) (first : Arrow X M) (x : PageElement X.pages) :
    object (AtlasHom.composeAtlasHoms second first).materialize x =
      object second.materialize (object first.materialize x) := by
  induction first generalizing Y with
  | identity =>
      rw [AtlasHom.composeAtlasHoms_right_identity]
      exact (normalized second.materialize x).1.symm
  | primitive op =>
      cases second with
      | identity => exact (normalized op x).2.symm
      | primitive => rfl
      | composite => rfl
  | composite middle first ih _ =>
      cases second with
      | identity => exact (normalized (AtlasMorphism.composite middle.materialize first.materialize) x).2.symm
      | primitive op => exact ih (.primitive op) (object first.materialize x)
      | composite third second => exact ih (.composite third second) (object first.materialize x)

/-- The simplifying composition agrees before any trace or payload check. -/
-- ALIGN: ATLAS-TRANSPOSAL-HOM-COMPOSITION-OBJECT.
theorem compose (second : Arrow M Y) (first : Arrow X M) (x : TransposalElementData X) :
    (objects (AtlasHom.composeAtlasHoms second first)).map x =
      (objects second).map ((objects first).map x) := by
  apply TransposalElementData.source_injective
  rw [(map_source _ _).1, (map_source second _).1, (map_source first x).1, compose_object]

end Datra.Executable.Atlas.RawObject
