import Executable.Atlas.RawImageSyntax
import Executable.Folio.Prefix

namespace Datra.Executable.Atlas

variable {A : Type} {X : AtlasAllocation A}

/-- An admitted occurrence has an arrow to the origin even before the
stored cell is known to be the one selected by its position. Apply the
allocation's own action on that normalized arrow and rank its output. -/
def admittedOriginRank (X : AtlasAllocation A) (image : AdmittedImage X) : Nat :=
  letI := X.atlasDescription.ownership
  let action := X.atlasDescription.action
  let origin := FolioData.ValidElement.originElement X.toAtlas.pages
  let admitted := Bool.and_eq_true_iff.mp image.property
  let reaches := X.toAtlas.cellTrace_hasOrigin image.val.1 admitted.1
  let arrow : image.val.1.Arrow origin.val := ⟨reaches.1, reaches.2⟩
  let domain : action.domain.contains image.val.1 = true := by
    dsimp only [action]
    rw [X.atlasDescription.ownership.domain_eq]
    exact admitted.1
  let insertion := action.mapData (action.normalize_valid _ domain)
    (action.validElement origin.normalize)
    (PageElement.normalizeArrow (X.toAtlas.pages.depth - 1) X.toAtlas.pages.depth arrow)
  (action.dataAtValid origin.normalize).rank (insertion.map ⟨image.val.2, admitted.2⟩)

theorem admittedOriginRank_certified (X : AtlasAllocation A) (image : TransversalImage X.toAtlas) :
    admittedOriginRank X (RawImageAction.ofCertified X image) =
      X.toAtlas.originImageRank image.1 image.2 := by
  letI := X.atlasDescription.ownership
  let origin := FolioData.ValidElement.originElement X.toAtlas.pages
  let action := X.atlasDescription.action
  symm
  refine (AtlasMembershipAction.canonical_rank X.atlasDescription.pagination action
    X.atlasDescription.laws origin (X.toAtlas.originImage image.1 image.2)).trans ?_
  apply congrArg (action.dataAtValid origin.normalize).rank
  apply Subtype.ext
  exact AtlasMembershipAction.canonical_map X.atlasDescription.pagination action
    X.atlasDescription.laws image.1.toOrigin image.2

/-- Clamping changes the page number and trace. The expected carrier,
position and genuine page of the stored cell stay the same. -/
theorem normalizedImage_payload_iff (X : AtlasAllocation A) (image : RawTransversalImage X) :
    X.toAtlas.pages.payloadMatches (normalizeRawTransversalImage X image).1 ↔
      X.toAtlas.pages.payloadMatches image.1 := by
  let pages := X.toAtlas.pages
  let matchesCell (page : Page) (genuine : Nat) :=
    ∃ value : page.Carrier, page.chain.position value = image.1.position ∧
      (⟨page.Carrier, page.chain, value, genuine⟩ : PageElementCell) = image.1.cell
  let limit := pages.depth - 1
  change matchesCell (pages.pageAt (min image.1.page limit)) (min (min image.1.page limit) limit) ↔
    matchesCell (pages.pageAt image.1.page) (min image.1.page limit)
  rw [pages.pageAt_clamp limit _ (le_refl _), min_assoc, min_self]

/-- The callback domain has passed both trace and membership tests.
The two cached scalars belong to the chosen region, even when another
region yields the same origin rank. -/
structure AdmittedCovered (X : AtlasAllocation A) where
  source : AdmittedImage X
  region : AdmittedImage X
  page : Nat
  rank : Nat
  finalPage : region.val.1.page = X.toAtlas.coverageFinalPage
  cachedPage : page = region.val.1.page
  cachedRank : rank = admittedOriginRank X region
  covers : admittedOriginRank X source = rank

namespace AdmittedCovered

def ofCertified (X : AtlasAllocation A) (covered : X.toAtlas.CertifiedCoveredElement) :
    AdmittedCovered X := by
  have valid := covered.property.2
  simp only [coverageWitnessCovers, coverageWitnessValid, Bool.and_eq_true, beq_iff_eq] at valid
  refine ⟨RawImageAction.ofCertified X covered.data,
    RawImageAction.ofCertified X ⟨covered.val.witness.region, covered.val.witness.datum⟩,
    covered.val.witness.regionPage, covered.val.witness.regionOriginRank,
    valid.1.1, valid.1.2.1, ?_, ?_⟩
  · rw [admittedOriginRank_certified]
    exact valid.1.2.2
  · rw [admittedOriginRank_certified]
    exact valid.2.2

structure Owned (input : AdmittedCovered X) : Prop where
  source : X.toAtlas.pages.payloadMatches input.source.val.1
  region : X.toAtlas.pages.payloadMatches input.region.val.1

theorem ofCertified_owned (X : AtlasAllocation A) (covered : X.toAtlas.CertifiedCoveredElement) :
    (ofCertified X covered).Owned :=
  ⟨rawTransversalImage_payload X covered.data, rawTransversalImage_payload X
    ⟨covered.val.witness.region, covered.val.witness.datum⟩⟩

theorem rank_at (input : AdmittedImage X) (payload : X.toAtlas.pages.payloadMatches input.val.1) :
    let image := transversalImageOfRaw X input.val input.property payload
    X.toAtlas.originImageRank image.1 image.2 = admittedOriginRank X input := by
  let image := transversalImageOfRaw X input.val input.property payload
  have same : RawImageAction.ofCertified X image = input :=
    Subtype.ext (rawTransversalImage_ofRaw X _ _ _)
  exact (admittedOriginRank_certified X image).symm.trans (congrArg _ same)

/-- Reopen both dependent pairs at their original cells. In particular the
region is the one the callback selected, with its original caches. -/
def certify (input : AdmittedCovered X) (owns : input.Owned) : X.toAtlas.CertifiedCoveredElement := by
  let source := transversalImageOfRaw X input.source.val input.source.property owns.source
  let region := transversalImageOfRaw X input.region.val input.region.property owns.region
  refine coverTransversalImage X.toAtlas source ⟨region.1, region.2, input.page, input.rank⟩ ?_
  simp only [transversalImageWitnessCovers, coverageWitnessCovers, coverageWitnessValid,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨input.finalPage, input.cachedPage, input.cachedRank.trans (rank_at _ owns.region).symm⟩,
    input.cachedPage.trans input.finalPage, (rank_at _ owns.source).trans input.covers⟩

theorem ofCertified_certify (input : AdmittedCovered X) (owns : input.Owned) :
    ofCertified X (input.certify owns) = input := rfl

theorem certify_ofCertified (X : AtlasAllocation A) (input : X.toAtlas.CertifiedCoveredElement) :
    (ofCertified X input).certify (ofCertified_owned X input) = input := rfl

theorem representable (input : AdmittedCovered X) :
    (∃ covered, ofCertified X covered = input) ↔ input.Owned := by
  constructor
  · rintro ⟨covered, rfl⟩
    exact ofCertified_owned X covered
  · exact fun owns => ⟨input.certify owns, ofCertified_certify _ _⟩

end AdmittedCovered

namespace RawImageSyntax

variable {Index : Type*} {Owner : Index → Type}
  {allocation : ∀ i, AtlasAllocation (Owner i)} {S M T : Index}

/-- The map is defined on the whole runtime domain. The law fixes the
normalized dependent pair, leaving the choice of covering witness intact. -/
structure CoveredAction (allocation : ∀ i, AtlasAllocation (Owner i)) (S T : Index) where
  witness : AtlasAllocation (Owner S)
  owner : witness.atlasDescription = (allocation S).atlasDescription
  arrow : Arrow allocation S T
  forward : AdmittedCovered (allocation S) → AdmittedCovered (allocation T)
  image : ∀ input, (RawImageAction.normalization (allocation T)).apply (forward input).source =
    execute arrow.materialize input.source

namespace CoveredAction

theorem witness_eq (action : CoveredAction allocation S T) : action.witness = allocation S :=
  congrArg AtlasAllocation.mk action.owner

theorem endpoints (action : CoveredAction allocation S T) :
    Hom.SymbolicOwned (atlasWitness action.witness.toAtlas) (hom action.arrow) ∧
      Hom.targetWitness (atlasWitness action.witness.toAtlas) (hom action.arrow) =
        atlasWitness (allocation T).toAtlas :=
  owners action.arrow _ (congrArg AtlasAllocation.toAtlas action.witness_eq)

def comp (second : CoveredAction allocation M T) (first : CoveredAction allocation S M) :
    CoveredAction allocation S T where
  witness := first.witness
  owner := first.owner
  arrow := AtlasHom.composeAtlasHoms second.arrow first.arrow
  forward := second.forward ∘ first.forward
  image input := by
    rw [Function.comp_apply, second.image, compose, ← first.image]
    exact ((action second.arrow.materialize).normalized_input _).symm

/-- The materialized image forces ownership of the returned source even
when the callback did not normalize its occurrence. -/
theorem source_owned (f : CoveredAction allocation S T) (input : AdmittedCovered (allocation S))
    (payload : (allocation S).toAtlas.pages.payloadMatches input.source.val.1) :
    (allocation T).toAtlas.pages.payloadMatches (f.forward input).source.val.1 := by
  apply (normalizedImage_payload_iff (allocation T) (f.forward input).source.val).mp
  have same := (congrArg Subtype.val (f.image input)).trans
    (materialize_certified f.arrow input.source payload)
  rw [← RawImageAction.normalization_apply, same]
  exact rawTransversalImage_payload (allocation T) _

/-- The image contract does not compare regions. Only the region selected
on a genuine input still needs evidence of its own cell. -/
def OwnsRegions (f : CoveredAction allocation S T) : Prop :=
  ∀ input, input.Owned → (allocation T).toAtlas.pages.payloadMatches (f.forward input).region.val.1

theorem owns (f : CoveredAction allocation S T) (regions : f.OwnsRegions)
    (input : AdmittedCovered (allocation S)) (carrier : input.Owned) : (f.forward input).Owned :=
  ⟨f.source_owned input carrier.source, regions input carrier⟩

theorem OwnsRegions.comp {second : CoveredAction allocation M T} {first : CoveredAction allocation S M}
    (right : second.OwnsRegions) (left : first.OwnsRegions) : (second.comp first).OwnsRegions :=
  fun input carrier => right _ (first.owns left input carrier)

/-- Interpretation keeps the stored map on the original input and reads
the target witness chosen by that map. -/
def certify (f : CoveredAction allocation S T) (regions : f.OwnsRegions) :
    CoveredActionData (allocation S).toAtlas (allocation T).toAtlas where
  witness := atlasWitness f.witness.toAtlas
  witness_owner := congrArg atlasOwner (congrArg AtlasAllocation.toAtlas f.witness_eq)
  hom := hom f.arrow
  forward input := (f.forward (AdmittedCovered.ofCertified _ input)).certify
    (f.owns regions _ (AdmittedCovered.ofCertified_owned _ input))
  image input := by
    apply transversalImageIdentity_agrees
    apply (transversalImageIdentity_raw (allocation T) _ _).mpr
    apply (rawTransversalImageIdentity_iff (allocation T) _ _).mpr
    have eq := materialize_certified f.arrow (RawImageAction.ofCertified (allocation S) input.data)
      (rawTransversalImage_payload (allocation S) input.data)
    simp only [RawImageAction.ofCertified, transversalImageOfRaw_raw] at eq
    exact (congrArg Subtype.val (f.image (AdmittedCovered.ofCertified _ input))).trans eq

theorem certify_forward (f : CoveredAction allocation S T) (regions : f.OwnsRegions)
    (input : (allocation S).toAtlas.CertifiedCoveredElement) :
    AdmittedCovered.ofCertified (allocation T) ((f.certify regions).forward input) =
      f.forward (AdmittedCovered.ofCertified (allocation S) input) := rfl

/-- The region condition is also necessary for a lift preserving the whole
callback result. A replacement region of equal rank would not suffice. -/
theorem certifiable_iff (f : CoveredAction allocation S T) :
    (∃ lifted : CoveredActionData (allocation S).toAtlas (allocation T).toAtlas,
      lifted.hom = hom f.arrow ∧ lifted.witness = atlasWitness f.witness.toAtlas ∧
      ∀ input, AdmittedCovered.ofCertified (allocation T) (lifted.forward input) =
        f.forward (AdmittedCovered.ofCertified (allocation S) input)) ↔ f.OwnsRegions := by
  constructor
  · rintro ⟨lifted, _, _, agrees⟩ input owns
    obtain ⟨covered, rfl⟩ := input.representable.mpr owns
    rw [← agrees]
    exact (AdmittedCovered.ofCertified_owned _ _).region
  · exact fun regions => ⟨f.certify regions, rfl, rfl, f.certify_forward regions⟩

theorem hom_comp (second : Arrow allocation M T) (first : Arrow allocation S M) :
    hom (AtlasHom.composeAtlasHoms second first) =
      AtlasHom.composeAtlasHoms (hom second) (hom first) := by
  induction first generalizing T with
  | identity => simp only [hom, AtlasHom.composeAtlasHoms_right_identity]
  | primitive => cases second <;> rfl
  | composite middle first ih _ =>
    cases second with
    | identity => rfl
    | primitive op => exact congrArg (fun g => AtlasHom.composite g (hom first)) (ih (.primitive op))
    | composite last next =>
      exact congrArg (fun g => AtlasHom.composite g (hom first)) (ih (.composite last next))

/-- The entire package commutes with composition, including the symbolic
Hom and the particular witness returned by each implementation. -/
theorem certify_comp (second : CoveredAction allocation M T) (first : CoveredAction allocation S M)
    (right : second.OwnsRegions) (left : first.OwnsRegions) :
    (second.comp first).certify (right.comp left) =
      composeCoveredActionData (second.certify right) (first.certify left) := by
  unfold certify comp composeCoveredActionData
  congr 1
  exact hom_comp second.arrow first.arrow

theorem interpretation (f : CoveredAction allocation S T) (regions : f.OwnsRegions)
    (input : (allocation S).toAtlas.CertifiedCoveredElement) :
    normalizeTransversalImage (allocation T).toAtlas ((f.certify regions).forward input).data =
      fromSemanticData (allocation T).toAtlas (mapSemanticData (hom f.arrow).materialize.finiteSemantics
        (toSemanticData (allocation S).toAtlas input.data)) :=
  ((f.certify regions).image input).trans (mapData_finite _ _)

end CoveredAction
end RawImageSyntax
end Datra.Executable.Atlas
