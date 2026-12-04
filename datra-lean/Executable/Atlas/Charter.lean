import Executable.Atlas.Map
import Executable.Atlas.Construction
import Executable.Atlas.OrderedMorphism

namespace Datra.Executable.Charter
open CategoryTheory

/-- The mathematical datum obtained by forgetting the canonical cache. -/
structure CellData (X : Atlas) (cell : PageElementCell) where
  value : X.cellData cell

@[ext] theorem CellData.ext {X : Atlas} {cell : PageElementCell} {a b : CellData X cell}
    (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

def CellData.Valid {X : Atlas} (source : X.Element) (datum : CellData X source.val.cell) : Prop :=
  X.Covered source datum.value

abbrev CertifiedCellData (X : Atlas) (source : X.Element) :=
  {datum : CellData X source.val.cell // datum.Valid source}

/-- The invariant can be indexed by the same genuine cell as the runtime
family. Its existential occurrence only supplies a presentation of that cell. -/
def CellData.Covered {X : Atlas} {cell : PageElementCell} (datum : CellData X cell) : Prop :=
  ∃ (source : X.Element) (sameCell : cell = source.val.cell),
    X.Covered source (cast (congrArg X.cellData sameCell) datum.value)

theorem CellData.covered_iff_valid {X : Atlas} (source : X.Element)
    (datum : CellData X source.val.cell) : datum.Covered ↔ datum.Valid source := by
  constructor
  · rintro ⟨target, sameCell, covered⟩
    exact (X.covered_cast_iff sameCell datum.value).mp covered
  · intro covered
    exact ⟨source, rfl, covered⟩

abbrev IndexedCellData (X : Atlas) (cell : PageElementCell) :=
  {datum : CellData X cell // datum.Covered}

def indexedCellEquiv (X : Atlas) (source : X.Element) :
    IndexedCellData X source.val.cell ≃ CertifiedCellData X source where
  toFun datum := ⟨datum.val, (CellData.covered_iff_valid source datum.val).mp datum.property⟩
  invFun datum := ⟨datum.val, (CellData.covered_iff_valid source datum.val).mpr datum.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def chartedUnrank (X : Atlas) (source : X.Element) (candidate : Nat) :
    Option (CertifiedCellData X source) :=
  (X.coveredPageElementAt source candidate).attach.map
    (fun datum => ⟨⟨datum.val⟩, Atlas.coveredPageElementAt_sound datum.property⟩)

/-- Charter uses the first coverage-enumeration rank, matching its executable
Dominion, rather than reusing the rank of the unrestricted source datum. -/
def chartedDominion (X : Atlas) (source : X.Element) : Dominion (CertifiedCellData X source) where
  rank datum := X.findAtlasCoverageRank source datum.val.value datum.property
  unrank := chartedUnrank X source
  coherence datum := by
    unfold chartedUnrank
    have h := X.findAtlasCoverageRank_roundtrip source datum.val.value datum.property
    rw [Option.attach_eq_some _ ⟨datum.val.value, h⟩]
    rfl

/-- The original insertion is only required to be a left inverse. A candidate
outside its image must pass the target rank check before it can be charted. -/
def chartedPreimage {X : Atlas} {source target : X.Element} (arrow : source ⟶ target)
    (datum : CertifiedCellData X target) : Option (CertifiedCellData X source) :=
  let original := X.data.action.normalizedMap arrow
  match original.preimage datum.val.value with
  | none => none
  | some candidate =>
      if same : (X.dataAt target).rank (original.map candidate) =
          (X.dataAt target).rank datum.val.value then
        some ⟨⟨candidate⟩, (X.covered_map_iff arrow candidate).mp
          (by rw [(X.dataAt target).rank_injective same]; exact datum.property)⟩
      else none

def chartedInsertion {X : Atlas} {source target : X.Element} (arrow : source ⟶ target) :
    DomanialInsertion (CertifiedCellData X source) (CertifiedCellData X target) where
  map datum := ⟨⟨(X.data.action.normalizedMap arrow).map datum.val.value⟩,
    (X.covered_map_iff arrow datum.val.value).mpr datum.property⟩
  preimage := chartedPreimage arrow
  leftInverse datum := by
    simp only [chartedPreimage, DomanialInsertion.leftInverse, dite_true]

theorem chartedPreimage_sound {X : Atlas} {source target : X.Element} (arrow : source ⟶ target)
    (datum : CertifiedCellData X target) (candidate : CertifiedCellData X source)
    (found : chartedPreimage arrow datum = some candidate) :
    (chartedInsertion arrow).map candidate = datum := by
  simp only [chartedPreimage] at found
  split at found
  · contradiction
  · split at found
    · rename_i value same
      have equal := Option.some.inj found
      subst candidate
      apply Subtype.ext
      apply CellData.ext
      exact (X.dataAt target).rank_injective same
    · contradiction

def indexedDominion (X : Atlas) (source : X.Element) : Dominion (IndexedCellData X source.val.cell) where
  rank datum := (chartedDominion X source).rank (indexedCellEquiv X source datum)
  unrank candidate := ((chartedDominion X source).unrank candidate).map (indexedCellEquiv X source).symm
  coherence datum := by simp only [Dominion.coherence, Option.map_some, Equiv.symm_apply_apply]

def indexedInsertion {X : Atlas} {source target : X.Element} (arrow : source ⟶ target) :
    DomanialInsertion (IndexedCellData X source.val.cell) (IndexedCellData X target.val.cell) where
  map datum := (indexedCellEquiv X target).symm
    ((chartedInsertion arrow).map (indexedCellEquiv X source datum))
  preimage datum := ((chartedInsertion arrow).preimage (indexedCellEquiv X target datum)).map
    (indexedCellEquiv X source).symm
  leftInverse datum := by
    simp only [Equiv.apply_symm_apply, DomanialInsertion.leftInverse, Option.map_some,
      Equiv.symm_apply_apply]

/-- Restrict the data family to covered values at each genuine cell; retain
the original pagination and its normalized data action. -/
def chartAtlas (X : Atlas) : Atlas where
  pagination := X.pagination
  cellData := IndexedCellData X
  data :=
    { action := { dataAt := indexedDominion X, mapData := indexedInsertion }
      identity := fun source datum => by
        apply Subtype.ext
        apply CellData.ext
        exact X.data.identity source.normalize datum.val.value
      composition := fun first second datum => by
        apply Subtype.ext
        apply CellData.ext
        exact X.data.composition (FolioData.ValidElement.normalizeArrow first)
          (FolioData.ValidElement.normalizeArrow second) datum.val.value
      coherence := fun source datum => by
        apply Subtype.ext
        apply CellData.ext
        change (X.data.action.normalizedMap
          (FolioData.ValidElement.normalizeArrow source.toNormalized)).map datum.val.value = _
        rw [AtlasAction.normalizedMap_normalizeArrow]
        exact X.data.coherence source datum.val.value
      disjoint := fun hp hv hb ho leftArrow rightArrow left right same => by
        have values := congrArg (fun datum => datum.val.value) same
        change (X.data.action.normalizedMap
          (FolioData.ValidElement.normalizeArrow leftArrow)).map left.val.value =
          (X.data.action.normalizedMap
            (FolioData.ValidElement.normalizeArrow rightArrow)).map right.val.value at values
        simp only [AtlasAction.normalizedMap_normalizeArrow] at values
        exact X.data.disjoint hp hv hb ho leftArrow rightArrow left.val.value right.val.value values }

theorem chartAtlas_originImage_value (X : Atlas) (source : X.Element)
    (datum : IndexedCellData X source.val.cell) :
    ((chartAtlas X).originImage source datum).val.value = X.originImage source datum.val.value := by
  change (X.data.action.normalizedMap
    (FolioData.ValidElement.normalizeArrow source.toOrigin)).map datum.val.value = _
  rw [AtlasAction.normalizedMap_normalizeArrow]
  rfl

theorem chartAtlas_covered (X : Atlas) (source : X.Element)
    (datum : IndexedCellData X source.val.cell) : (chartAtlas X).Covered source datum := by
  obtain ⟨index, regionDatum, sameRank⟩ :=
    (CellData.covered_iff_valid source datum.val).mp datum.property
  have regionCovered : X.Covered (X.territory index).element regionDatum :=
    ⟨index, regionDatum, rfl⟩
  let chartedRegion : IndexedCellData X (X.territory index).element.val.cell :=
    ⟨⟨regionDatum⟩, (CellData.covered_iff_valid _ _).mpr regionCovered⟩
  refine ⟨index, chartedRegion, ?_⟩
  apply ((chartAtlas X).originImageRank_eq_iff _ _ _ _).mpr
  apply Subtype.ext
  apply CellData.ext
  rw [chartAtlas_originImage_value, chartAtlas_originImage_value]
  exact (X.originImageRank_eq_iff _ _ _ _).mp sameRank

/-- Reuse the original Atlas search and wrap its retained region datum.
The charted Atlas has its own ranking, so the public constructor recomputes
its witness caches from that same region. -/
def chartCoverageWitness (X : Atlas) (source : X.Element)
    (datum : IndexedCellData X source.val.cell) :
    {w : (chartAtlas X).CoverageWitness // w.Valid ∧
      (chartAtlas X).coverageWitnessCovers source datum w = true} := by
  let covered := (CellData.covered_iff_valid source datum.val).mp datum.property
  let original := X.findAtlasCoverage source datum.val.value covered
  have originalSpec := X.findAtlasCoverage_spec source datum.val.value covered
  let chartedRegion : IndexedCellData X original.region.val.cell :=
    ⟨⟨original.datum⟩, (CellData.covered_iff_valid _ _).mpr originalSpec.1.covered⟩
  have conditions : original.region.normalize.val.page = (chartAtlas X).coverageFinalPage ∧
      (chartAtlas X).originImageRank source.normalize datum =
        (chartAtlas X).originImageRank original.region.normalize chartedRegion := by
    refine ⟨originalSpec.1.finalPage, ?_⟩
    apply ((chartAtlas X).originImageRank_eq_iff _ _ _ _).mpr
    apply Subtype.ext
    apply CellData.ext
    rw [chartAtlas_originImage_value, chartAtlas_originImage_value,
      X.originImage_normalize, X.originImage_normalize]
    exact originalSpec.1.originImage_eq originalSpec.2
  refine ⟨(chartAtlas X).atlasCoverageWitness source original.region datum chartedRegion conditions, ?_⟩
  have checked := (chartAtlas X).atlasCoverageWitness_spec source original.region
    datum chartedRegion conditions
  refine ⟨checked.1, ?_⟩
  simpa only [Atlas.coverageWitnessCovers, Atlas.originImageRank_normalize] using checked.2

def chartAtlasMap (X : Atlas) : AtlasMap (chartAtlas X) :=
  AtlasMap.atlasMap (chartAtlas X)
    (chartCoverageWitness X (FolioData.ValidElement.originElement X.pages))

/-- The runtime carrier retains a datum and its canonical coverage code. -/
structure CachedCellData (X : Atlas) (cell : PageElementCell) where
  value : X.cellData cell
  code : Nat

def CachedCellData.Valid {X : Atlas} (source : X.Element)
    (datum : CachedCellData X source.val.cell) : Prop :=
  X.coverageRankCanonical source datum.value datum.code = true

abbrev CertifiedCachedCellData (X : Atlas) (source : X.Element) :=
  {datum : CachedCellData X source.val.cell // datum.Valid source}

-- ALIGN: CHARTER-CELL-CONSTRUCTOR.
def chartCellData {X : Atlas} (source : X.Element) (datum : X.cellData source.val.cell)
    (witness : {w : X.CoverageWitness // w.Valid})
    (covers : X.coverageWitnessCovers source datum witness.val = true) : CertifiedCachedCellData X source :=
  let valid := (X.coverageWitnessValid_iff witness.val).mpr witness.property
  ⟨⟨datum, X.atlasCoverageRank source datum witness.val valid covers⟩,
    X.atlasCoverageRank_canonical source datum witness.val valid covers⟩

-- ALIGN: CHARTER-CELL-CACHE-EXTENSIONALITY.
theorem CachedCellData.ext {X : Atlas} {source : X.Element}
    {left right : CachedCellData X source.val.cell}
    (leftValid : left.Valid source) (rightValid : right.Valid source)
    (same : left.value = right.value) : left = right := by
  rcases left with ⟨left, leftCode⟩
  rcases right with ⟨right, rightCode⟩
  simp only at same
  subst right
  have codes := X.coverageRankCanonicalUnique source left leftCode rightCode leftValid rightValid
  subst rightCode
  rfl

def CachedCellData.accepted {X : Atlas} {source : X.Element} {datum : CachedCellData X source.val.cell}
    (valid : datum.Valid source) : X.coverageRankCandidate source datum.value datum.code = true := by
  have selected : X.atlasCoverageRankWithin source datum.value datum.code = some datum.code := by
    simpa only [CachedCellData.Valid, Atlas.coverageRankCanonical, beq_iff_eq] using valid
  exact (Atlas.atlasCoverageRankWithin_sound selected).2

-- ALIGN: CHARTER-CELL-MEMBERSHIP.
def chartedDatumValid (X : Atlas) (source : X.Element)
    (datum : CachedCellData X source.val.cell) : Bool :=
  X.coverageRankCandidate source datum.value datum.code &&
    X.coverageRankCanonical source datum.value datum.code

theorem chartedDatumValid_iff (X : Atlas) (source : X.Element)
    (datum : CachedCellData X source.val.cell) : chartedDatumValid X source datum = true ↔ datum.Valid source := by
  simp only [chartedDatumValid, Bool.and_eq_true]
  constructor
  · exact fun valid => valid.2
  · exact fun valid => ⟨CachedCellData.accepted valid, valid⟩

-- ALIGN: CHARTER-MEMBERSHIP-NORMALIZATION.
theorem chartedDatumValid_normalize (X : Atlas) (source : X.Element)
    (datum : CachedCellData X source.val.cell) :
    chartedDatumValid X source.normalize datum = chartedDatumValid X source datum := by
  unfold chartedDatumValid
  rw [← (X.coverageRankNormalized source datum.value datum.code).1,
    ← (X.coverageRankNormalized source datum.value datum.code).2]

/-- Normalization changes the membership index and leaves the runtime record intact. -/
def normalizeCachedDatum {X : Atlas} {source : X.Element}
    (datum : CertifiedCachedCellData X source) : CertifiedCachedCellData X source.normalize :=
  ⟨datum.val, by
    unfold CachedCellData.Valid
    rw [← (X.coverageRankNormalized source datum.val.value datum.val.code).2]
    exact datum.property⟩

def chartedCellCoverage {X : Atlas} (source : X.Element) (datum : CachedCellData X source.val.cell)
    (accepted : X.coverageRankCandidate source datum.value datum.code = true) : X.CoverageWitness :=
  (X.coverageRankWitness source datum.value datum.code).get
    (X.coverageRankWitness_spec source datum.value datum.code accepted).1

-- ALIGN: CHARTER-CELL-COVERAGE-CACHE.
theorem chartedCellCoverage_spec {X : Atlas} (source : X.Element) (datum : CachedCellData X source.val.cell)
    (accepted : X.coverageRankCandidate source datum.value datum.code = true) :
    X.coverageWitnessCovers source datum.value (chartedCellCoverage source datum accepted) = true :=
  (X.coverageRankWitness_spec source datum.value datum.code accepted).2 _ (Option.some_get _).symm

def CachedCellData.covered {X : Atlas} {source : X.Element} {datum : CachedCellData X source.val.cell}
    (valid : datum.Valid source) : X.Covered source datum.value :=
  Atlas.coveredPageElementAt_sound ((X.coverageRankCandidate_iff source datum.value datum.code).mp (CachedCellData.accepted valid))

/-- The cache has no effect on the covered carrier's mathematical equality. -/
def cachedCellEquiv (X : Atlas) (source : X.Element) :
    CertifiedCachedCellData X source ≃ CertifiedCellData X source where
  toFun datum := ⟨⟨datum.val.value⟩, CachedCellData.covered datum.property⟩
  invFun datum :=
    let witness := X.findAtlasCoverage source datum.val.value datum.property
    let checked := X.findAtlasCoverage_spec source datum.val.value datum.property
    chartCellData source datum.val.value ⟨witness, checked.1⟩ checked.2
  left_inv datum := by
    apply Subtype.ext
    apply CachedCellData.ext
    · exact (chartCellData source datum.val.value _ _).property
    · exact datum.property
    · rfl
  right_inv datum := by
    apply Subtype.ext
    apply CellData.ext
    rfl

theorem CachedCellData.rank_spec {X : Atlas} {source : X.Element}
    {datum : CachedCellData X source.val.cell} (valid : datum.Valid source) :
    datum.code = X.findAtlasCoverageRank source datum.value (CachedCellData.covered valid) := by
  apply Atlas.atlasCoverageRankWithin_eq_find
  simpa only [CachedCellData.Valid, Atlas.coverageRankCanonical, beq_iff_eq] using valid

/-- Finite decoding canonicalizes the successful input code before storing it. -/
def cachedUnrank (X : Atlas) (source : X.Element) (candidate : Nat) :
    Option (CertifiedCachedCellData X source) :=
  match found : X.coverageAt source candidate with
  | none => none
  | some (datum, witness) =>
    some (chartCellData source datum ⟨witness, (Atlas.coverageAt_sound found).1⟩
      (Atlas.coverageAt_sound found).2)

theorem cachedUnrank_eq (X : Atlas) (source : X.Element) (candidate : Nat) :
    cachedUnrank X source candidate =
      (chartedUnrank X source candidate).map (cachedCellEquiv X source).symm := by
  unfold cachedUnrank
  split
  · rename_i found
    have decoded : X.coveredPageElementAt source candidate = none :=
      congrArg (Option.map Prod.fst) found
    unfold chartedUnrank
    rw [Option.attach_eq_none_iff.mpr decoded]
    rfl
  · rename_i datum witness found
    have decoded : X.coveredPageElementAt source candidate = some datum := by
      simp [Atlas.coveredPageElementAt, found]
    unfold chartedUnrank
    rw [Option.attach_eq_some _ ⟨datum, decoded⟩]
    simp only [Option.map_some]
    congr 1
    apply Subtype.ext
    apply CachedCellData.ext
    · exact (chartCellData source datum _ _).property
    · exact ((cachedCellEquiv X source).symm _).property
    · rfl

/-- The executable rank reads the retained code; unranking uses finite decoding. -/
def cachedDominion (X : Atlas) (source : X.Element) : Dominion (CertifiedCachedCellData X source) where
  rank datum := datum.val.code
  unrank := cachedUnrank X source
  coherence datum := by
    rw [cachedUnrank_eq, CachedCellData.rank_spec datum.property]
    change ((chartedDominion X source).unrank
      ((chartedDominion X source).rank (cachedCellEquiv X source datum))).map _ = _
    rw [Dominion.coherence, Option.map_some, Equiv.symm_apply_apply]

-- ALIGN: CHARTER-DOMINION-FUNCTIONS.
theorem cachedDominion_functions (X : Atlas) (source : X.Element) :
    (cachedDominion X source).rank = (fun datum => datum.val.code) ∧
      (cachedDominion X source).unrank = cachedUnrank X source := ⟨rfl, rfl⟩

-- ALIGN: CHARTER-DOMINION-ROUNDTRIP.
theorem cachedDominion_roundtrip (X : Atlas) (source : X.Element)
    (datum : CertifiedCachedCellData X source) :
    (cachedDominion X source).unrank ((cachedDominion X source).rank datum) = some datum :=
  (cachedDominion X source).coherence datum

theorem cachedDominion_rank (X : Atlas) (source : X.Element)
    (datum : CertifiedCachedCellData X source) :
    (cachedDominion X source).rank datum =
      (chartedDominion X source).rank (cachedCellEquiv X source datum) :=
  CachedCellData.rank_spec datum.property

/-- An Atlas data arrow preserves the canonical code together with the datum. -/
-- ALIGN: CHARTER-CELL-CACHE-TRANSPORT.
def cachedDataMap {X : Atlas} {source target : X.Element} (arrow : source ⟶ target)
    (datum : CertifiedCachedCellData X source) : CertifiedCachedCellData X target :=
  ⟨⟨(X.data.action.normalizedMap arrow).map datum.val.value, datum.val.code⟩, by
    change X.coverageRankCanonical target _ _ = true
    rw [← (X.coverageRankAlongArrow arrow datum.val.value datum.val.code).2]
    exact datum.property⟩

-- ALIGN: CHARTER-DATA-MAP-NORMALIZATION.
theorem cachedDataMap_normalizeArrow {X : Atlas} {source target : X.Element}
    (arrow : source ⟶ target) (datum : CertifiedCachedCellData X source) :
    (cachedDataMap (FolioData.ValidElement.normalizeArrow arrow) (normalizeCachedDatum datum)).val =
      (cachedDataMap arrow datum).val := by
  change CachedCellData.mk _ _ = CachedCellData.mk _ _
  rw [AtlasAction.normalizedMap_normalizeArrow]
  rfl

-- ALIGN: CHARTER-DATA-IDENTITY.
theorem cachedDataMap_identity {X : Atlas} (source : X.Element)
    (datum : CertifiedCachedCellData X source) : cachedDataMap (𝟙 source) datum = datum := by
  apply Subtype.ext
  change CachedCellData.mk _ _ = datum.val
  cases datum with
  | mk datum valid =>
    cases datum with
    | mk value code =>
      simp only [X.data.identity]

-- ALIGN: CHARTER-DATA-COMPOSITION.
theorem cachedDataMap_composition {X : Atlas} {source middle target : X.Element}
    (second : middle ⟶ target) (first : source ⟶ middle)
    (datum : CertifiedCachedCellData X source) :
    cachedDataMap (first ≫ second) datum = cachedDataMap second (cachedDataMap first datum) := by
  apply Subtype.ext
  change CachedCellData.mk _ _ = CachedCellData.mk _ _
  rw [X.data.composition]
  rfl

-- ALIGN: CHARTER-DATA-COHERENCE.
theorem cachedDataMap_coherence {X : Atlas} (source : X.Element)
    (arrow : source ⟶ source.normalize) (datum : CertifiedCachedCellData X source) :
    (cachedDataMap arrow datum).val = datum.val := by
  change CachedCellData.mk _ _ = datum.val
  rw [X.coherenceWitness source arrow]

-- ALIGN: CHARTER-DATA-DISJOINT.
theorem cachedDataMap_disjoint {X : Atlas} {left right origin : X.Element}
    (samePage : left.val.page = right.val.page)
    (distinct : left.val.position ≠ right.val.position)
    (atOrigin : origin.val.page = 0)
    (leftArrow : left ⟶ origin) (rightArrow : right ⟶ origin)
    (leftDatum : CertifiedCachedCellData X left) (rightDatum : CertifiedCachedCellData X right) :
    cachedDataMap leftArrow leftDatum ≠ cachedDataMap rightArrow rightDatum := by
  intro same
  exact X.disjointWitness samePage distinct atOrigin leftArrow rightArrow
    leftDatum.val.value rightDatum.val.value (congrArg (fun datum => datum.val.value) same)

def cachedDataPreimage {X : Atlas} {source target : X.Element} (arrow : source ⟶ target)
    (datum : CertifiedCachedCellData X target) : Option (CertifiedCachedCellData X source) :=
  let original := X.data.action.normalizedMap arrow
  match original.preimage datum.val.value with
  | none => none
  | some candidate =>
    if same : (X.dataAt target).rank (original.map candidate) =
        (X.dataAt target).rank datum.val.value then
      some ⟨⟨candidate, datum.val.code⟩, by
        change X.coverageRankCanonical source candidate datum.val.code = true
        rw [(X.coverageRankAlongArrow arrow candidate datum.val.code).2,
          (X.dataAt target).rank_injective same]
        exact datum.property⟩
    else none

-- ALIGN: CHARTER-DATA-INSERTION.
def cachedDataInsertion {X : Atlas} {source target : X.Element} (arrow : source ⟶ target) :
    DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData X target) where
  map := cachedDataMap arrow
  preimage := cachedDataPreimage arrow
  leftInverse datum := by
    simp only [cachedDataPreimage, cachedDataMap, DomanialInsertion.leftInverse, dite_true]

-- ALIGN: CHARTER-NORMALIZED-INSERTION-MAP.
theorem cachedNormalizedInsertion_map {X : Atlas} {source target : X.Element}
    (arrow : source ⟶ target) (datum : CertifiedCachedCellData X source) :
    ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow arrow)).map
      (normalizeCachedDatum datum)).val = (cachedDataMap arrow datum).val :=
  cachedDataMap_normalizeArrow arrow datum

-- ALIGN: CHARTER-NORMALIZED-IDENTITY.
theorem cachedNormalizedIdentity {X : Atlas} (source : X.Element)
    (datum : CertifiedCachedCellData X source.normalize) :
    ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow (𝟙 source))).map datum).val = datum.val := by
  rw [Subsingleton.elim (FolioData.ValidElement.normalizeArrow (𝟙 source)) (𝟙 source.normalize)]
  exact congrArg Subtype.val (cachedDataMap_identity source.normalize datum)

-- ALIGN: CHARTER-NORMALIZED-COMPOSITION.
theorem cachedNormalizedComposition {X : Atlas} {source middle target : X.Element}
    (second : middle ⟶ target) (first : source ⟶ middle)
    (datum : CertifiedCachedCellData X source.normalize) :
    ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow (first ≫ second))).map datum).val =
      ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow second)).map
        ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow first)).map datum)).val := by
  rw [Subsingleton.elim (FolioData.ValidElement.normalizeArrow (first ≫ second))
    (FolioData.ValidElement.normalizeArrow first ≫ FolioData.ValidElement.normalizeArrow second)]
  exact congrArg Subtype.val (cachedDataMap_composition _ _ datum)

-- ALIGN: CHARTER-NORMALIZED-COHERENCE.
theorem cachedNormalizedCoherence {X : Atlas} (source : X.Element)
    (arrow : source ⟶ source.normalize) (datum : CertifiedCachedCellData X source.normalize) :
    ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow arrow)).map datum).val = datum.val :=
  cachedDataMap_coherence source.normalize (FolioData.ValidElement.normalizeArrow arrow) datum

-- ALIGN: CHARTER-NORMALIZED-DISJOINT.
theorem cachedNormalizedDisjoint {X : Atlas} {left right origin : X.Element}
    (samePage : left.val.page = right.val.page)
    (distinct : left.val.position ≠ right.val.position) (atOrigin : origin.val.page = 0)
    (leftArrow : left ⟶ origin) (rightArrow : right ⟶ origin)
    (leftDatum : CertifiedCachedCellData X left.normalize)
    (rightDatum : CertifiedCachedCellData X right.normalize) :
    ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow leftArrow)).map leftDatum).val ≠
      ((cachedDataInsertion (FolioData.ValidElement.normalizeArrow rightArrow)).map rightDatum).val := by
  intro equal
  exact cachedDataMap_disjoint (left := left.normalize) (right := right.normalize) (origin := origin.normalize)
    (congrArg (fun n => min n (X.pages.depth - 1)) samePage) distinct
    (by change min origin.val.page (X.pages.depth - 1) = 0; simp [atOrigin])
    (FolioData.ValidElement.normalizeArrow leftArrow) (FolioData.ValidElement.normalizeArrow rightArrow)
    leftDatum rightDatum (Subtype.ext equal)

/-- A canonical cache depends only on the genuine cell, including its padded presentations. -/
theorem CachedCellData.valid_normalize {X : Atlas} (source : X.Element)
    (datum : CachedCellData X source.val.cell) : datum.Valid source.normalize ↔ datum.Valid source := by
  unfold CachedCellData.Valid
  rw [← (X.coverageRankNormalized source datum.value datum.code).2]

theorem CachedCellData.valid_cast_iff {X : Atlas} {source target : X.Element}
    (sameCell : source.val.cell = target.val.cell) (datum : CachedCellData X source.val.cell) :
    (cast (congrArg (CachedCellData X) sameCell) datum).Valid target ↔ datum.Valid source := by
  have transfer (a b : X.Element) (h : a = b) (value : CachedCellData X a.val.cell) :
      (cast (congrArg (fun x : X.Element => CachedCellData X x.val.cell) h) value).Valid b ↔
        value.Valid a := by
    cases h
    rfl
  rw [← CachedCellData.valid_normalize target, ← CachedCellData.valid_normalize source]
  exact transfer source.normalize target.normalize
    ((FolioData.ValidElement.cell_eq_iff_normalize_eq source target).mp sameCell) datum

def CachedCellData.Canonical {X : Atlas} {cell : PageElementCell} (datum : CachedCellData X cell) : Prop :=
  ∃ (source : X.Element) (sameCell : cell = source.val.cell),
    (cast (congrArg (CachedCellData X) sameCell) datum).Valid source

theorem CachedCellData.canonical_iff_valid {X : Atlas} (source : X.Element)
    (datum : CachedCellData X source.val.cell) : datum.Canonical ↔ datum.Valid source := by
  constructor
  · rintro ⟨target, sameCell, valid⟩
    exact (CachedCellData.valid_cast_iff sameCell datum).mp valid
  · intro valid
    exact ⟨source, rfl, valid⟩

abbrev IndexedCachedCellData (X : Atlas) (cell : PageElementCell) :=
  {datum : CachedCellData X cell // datum.Canonical}

def indexedCachedCellEquiv (X : Atlas) (source : X.Element) :
    IndexedCachedCellData X source.val.cell ≃ CertifiedCachedCellData X source where
  toFun datum := ⟨datum.val, (CachedCellData.canonical_iff_valid source datum.val).mp datum.property⟩
  invFun datum := ⟨datum.val, (CachedCellData.canonical_iff_valid source datum.val).mpr datum.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- ALIGN: CHARTER-DATA-ACTION.
def cachedAction (X : Atlas) : AtlasAction X.pages (IndexedCachedCellData X) where
  dataAt source := (cachedDominion X source).reindex (indexedCachedCellEquiv X source).symm
  mapData {source target} arrow := (cachedDataInsertion arrow).reindex
    (indexedCachedCellEquiv X source).symm (indexedCachedCellEquiv X target).symm

theorem cachedAction_rank (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    ((cachedAction X).dataAt source).rank datum = datum.val.code := rfl

theorem cachedAction_unrank (X : Atlas) (source : X.Element) (code : Nat) :
    (((cachedAction X).dataAt source).unrank code).map Subtype.val =
      (cachedUnrank X source code).map Subtype.val := by
  simp only [cachedAction, Dominion.reindex, Option.map_map]
  rfl

theorem cachedAction_map {X : Atlas} {source target : X.Element}
    (arrow : source ⟶ target) (datum : IndexedCachedCellData X source.val.cell) :
    (((cachedAction X).mapData arrow).map datum).val =
      ((cachedDataInsertion arrow).map (indexedCachedCellEquiv X source datum)).val := rfl

theorem cachedAction_preimage {X : Atlas} {source target : X.Element}
    (arrow : source ⟶ target) (datum : IndexedCachedCellData X target.val.cell) :
    (((cachedAction X).mapData arrow).preimage datum).map Subtype.val =
      ((cachedDataInsertion arrow).preimage (indexedCachedCellEquiv X target datum)).map Subtype.val := by
  simp only [cachedAction, DomanialInsertion.reindex, Option.map_map]
  rfl

/-- The actual cached carrier and normalized callbacks form a complete Atlas. -/
-- ALIGN: CHARTER-PRESENTATION-INTERPRETATION.
def cachedAtlas (X : Atlas) : Atlas where
  pagination := X.pagination
  cellData := IndexedCachedCellData X
  data :=
    { action := cachedAction X
      identity := fun source datum => by
        apply Subtype.ext
        exact cachedNormalizedIdentity source (indexedCachedCellEquiv X source.normalize datum)
      composition := fun first second datum => by
        apply Subtype.ext
        exact cachedNormalizedComposition second first (indexedCachedCellEquiv X _ datum)
      coherence := fun source datum => by
        apply Subtype.ext
        exact cachedNormalizedCoherence source source.toNormalized (indexedCachedCellEquiv X source.normalize datum)
      disjoint := fun hp hv _ ho leftArrow rightArrow left right same => by
        have values := congrArg (fun datum => datum.val) same
        exact cachedNormalizedDisjoint hp hv ho leftArrow rightArrow
          (indexedCachedCellEquiv X _ left) (indexedCachedCellEquiv X _ right) values }

-- ALIGN: CHARTER-ALLOCATION-RANK.
theorem cachedAtlas_dataRank (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    ((cachedAtlas X).dataAt source).rank datum = datum.val.code := rfl

-- ALIGN: CHARTER-ALLOCATION-MAP.
theorem cachedAtlas_dataMap {X : Atlas} {source target : X.Element}
    (arrow : source ⟶ target) (datum : IndexedCachedCellData X source.val.cell) :
    (((cachedAtlas X).data.action.normalizedMap arrow).map datum).val =
      (cachedDataMap arrow (indexedCachedCellEquiv X source datum)).val :=
  cachedDataMap_normalizeArrow arrow (indexedCachedCellEquiv X source datum)

/-- The origin encoding of a cached datum is its canonical coverage code. -/
-- ALIGN: CHARTER-ALLOCATION-ORIGIN-RANK.
theorem cachedAtlas_originRank (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    (cachedAtlas X).originImageRank source datum = datum.val.code := rfl

/-- The allocated carrier accepts exactly the canonical cached data at the
original owning occurrence, including its normalized presentations. -/
-- ALIGN: CHARTER-ALLOCATION-MEMBERSHIP.
theorem cachedAtlas_membership (X : Atlas) (source : X.Element)
    (datum : CachedCellData X source.val.cell) :
    (∃ accepted : (cachedAtlas X).cellData source.val.cell, accepted.val = datum) ↔ datum.Valid source := by
  constructor
  · rintro ⟨⟨value, canonical⟩, rfl⟩
    exact (CachedCellData.canonical_iff_valid source value).mp canonical
  · intro valid
    exact ⟨⟨datum, (CachedCellData.canonical_iff_valid source datum).mpr valid⟩, rfl⟩

-- ALIGN: CHARTER-ALLOCATION-NORMALIZED-MEMBERSHIP.
theorem cachedAtlas_normalizedMembership (X : Atlas) (source : X.Element)
    (datum : CachedCellData X source.val.cell) :
    (∃ accepted : (cachedAtlas X).cellData source.val.cell, accepted.val = datum) ↔
      datum.Valid source.normalize :=
  cachedAtlas_membership X source.normalize datum

/-- Decode the retained code and lift that same final-region witness into the
cached Atlas. Canonicality makes both cached origin ranks agree. -/
-- ALIGN: CHARTER-COVERAGE-WITNESS.
def cachedCoverageWitness (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    {w : (cachedAtlas X).CoverageWitness // w.Valid ∧
      (cachedAtlas X).coverageWitnessCovers source datum w = true} := by
  let certified := indexedCachedCellEquiv X source datum
  let original := chartedCellCoverage source datum.val (CachedCellData.accepted certified.property)
  have covers := chartedCellCoverage_spec source datum.val (CachedCellData.accepted certified.property)
  have originalValid : original.Valid := Atlas.coverageWitnessCovers_valid covers
  have regionCovers : X.coverageWitnessCovers original.region original.datum original = true := by
    obtain ⟨region, same⟩ := originalValid
    rw [same, Atlas.CoverageRegion.witness_covers]
    exact beq_self_eq_true _
  let cachedRegion := chartCellData original.region original.datum ⟨original, originalValid⟩ regionCovers
  let chartedRegion := (indexedCachedCellEquiv X original.region).symm cachedRegion
  have sameOrigin : X.originImageRank source datum.val.value =
      X.originImageRank original.region original.datum :=
    (X.originImageRank_eq_iff _ _ _ _).mpr (originalValid.originImage_eq covers)
  have canonical : X.coverageRankCanonical original.region original.datum datum.val.code = true := by
    rw [← X.coverageRankCanonicalSameOrigin source original.region datum.val.value original.datum
      sameOrigin datum.val.code]
    exact certified.property
  have sameCode := X.coverageRankCanonicalUnique original.region original.datum
    datum.val.code cachedRegion.val.code canonical cachedRegion.property
  have conditions : original.region.normalize.val.page = (cachedAtlas X).coverageFinalPage ∧
      (cachedAtlas X).originImageRank source.normalize datum =
        (cachedAtlas X).originImageRank original.region.normalize chartedRegion :=
    ⟨originalValid.finalPage, sameCode⟩
  refine ⟨(cachedAtlas X).atlasCoverageWitness source original.region datum chartedRegion conditions, ?_⟩
  have checked := (cachedAtlas X).atlasCoverageWitness_spec source original.region datum chartedRegion conditions
  refine ⟨checked.1, ?_⟩
  simpa only [Atlas.coverageWitnessCovers, Atlas.originImageRank_normalize] using checked.2

-- ALIGN: CHARTER-ATLAS-COVERED.
def cachedAtlasMap (X : Atlas) : AtlasMap (cachedAtlas X) :=
  AtlasMap.atlasMap (cachedAtlas X)
    (cachedCoverageWitness X (FolioData.ValidElement.originElement X.pages))

-- ALIGN: CHARTER-UNIT-ALLOCATED-VALUE.
def cachedUnitValue {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) : IndexedCachedCellData X source.val.cell :=
  (indexedCachedCellEquiv X source).symm
    (chartCellData source datum
      ⟨value.coversDatum source datum, (value.coversDatum_spec source datum).1⟩
      (value.coversDatum_spec source datum).2)

-- ALIGN: CHARTER-UNIT-PROJECTION.
def cachedUnitPreimage {X : Atlas} (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) : Option (X.cellData source.val.cell) :=
  some datum.val.value

-- ALIGN: CHARTER-UNIT-ALLOCATED-COMPONENT.
def cachedUnitComponent {X : Atlas} (value : AtlasMap X) (source : X.Element) :
    DomanialInsertion (X.cellData source.val.cell) (IndexedCachedCellData X source.val.cell) where
  map := cachedUnitValue value source
  preimage := cachedUnitPreimage source
  leftInverse _ := rfl

/-- The identity-indexed assembly retains the complete component, including
its partial inverse. The executable identity object map reduces to this index. -/
-- ALIGN: CHARTER-UNIT-INDEXED-COMPONENT.
def cachedUnitComponents {X : Atlas} (value : AtlasMap X) (source : X.Element) :
    DomanialInsertion (X.cellData source.val.cell) (IndexedCachedCellData X source.val.cell) :=
  (cachedUnitComponent value source).comp (DomanialInsertion.identity _)

theorem cachedUnitComponents_eq {X : Atlas} (value : AtlasMap X) (source : X.Element) :
    cachedUnitComponents value source = cachedUnitComponent value source :=
  DomanialInsertion.comp_identity _

-- ALIGN: CHARTER-UNIT-CACHE-ROUNDTRIP.
theorem cachedUnitRoundTrip {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    cachedUnitValue value source datum.val.value = datum := by
  apply Subtype.ext
  apply CachedCellData.ext
  · exact (indexedCachedCellEquiv X source (cachedUnitValue value source datum.val.value)).property
  · exact (indexedCachedCellEquiv X source datum).property
  · rfl

-- ALIGN: CHARTER-UNIT-CACHE-NORMALIZATION.
theorem cachedUnitValue_normalize {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    cachedUnitValue value source.normalize datum = cachedUnitValue value source datum := by
  apply Subtype.ext
  apply CachedCellData.ext (source := source)
  · exact (indexedCachedCellEquiv X source (cachedUnitValue value source.normalize datum)).property
  · exact (indexedCachedCellEquiv X source (cachedUnitValue value source datum)).property
  · rfl

-- ALIGN: CHARTER-UNIT-CACHE-NATURALITY.
theorem cachedUnitValue_naturality {X : Atlas} (value : AtlasMap X)
    {source target : X.Element} (arrow : source ⟶ target) (datum : X.cellData source.val.cell) :
    (cachedUnitValue value target ((X.data.action.normalizedMap arrow).map datum)).val =
      (cachedDataMap arrow (indexedCachedCellEquiv X source (cachedUnitValue value source datum))).val := by
  apply CachedCellData.ext (source := target)
  · exact (indexedCachedCellEquiv X target
      (cachedUnitValue value target ((X.data.action.normalizedMap arrow).map datum))).property
  · exact (cachedDataMap arrow (indexedCachedCellEquiv X source (cachedUnitValue value source datum))).property
  · rfl

/-- The canonical cached-data family fixes Charter's object construction. -/
def dataConstruction : AtlasDataConstruction where
  object := cachedAtlas
  pagination _ := rfl

theorem constructAtlasData_eq (X : Atlas) :
    dataConstruction.constructAtlasData X = cachedAtlas X := rfl

/-- Canonical caches give the same indexed carrier as covered values. -/
def cachedIndexedCellEquiv (X : Atlas) (source : X.Element) :
    IndexedCachedCellData X source.val.cell ≃ IndexedCellData X source.val.cell :=
  (indexedCachedCellEquiv X source).trans
    ((cachedCellEquiv X source).trans (indexedCellEquiv X source).symm)

/-- Forgetting the canonical cache identifies the complete cached data functor
with the covered-carrier data functor, including all normalized arrows. -/
def cachedAtlasFunctorIso (X : Atlas) :
    (cachedAtlas X).data.toFunctor ≅ (chartAtlas X).data.toFunctor :=
  NatIso.ofComponents (fun source =>
    { hom := (cachedIndexedCellEquiv X source).toEmbedding
      inv := (cachedIndexedCellEquiv X source).symm.toEmbedding
      hom_inv_id := by
        apply Function.Embedding.ext
        intro datum
        exact (cachedIndexedCellEquiv X source).symm_apply_apply datum
      inv_hom_id := by
        apply Function.Embedding.ext
        intro datum
        exact (cachedIndexedCellEquiv X source).apply_symm_apply datum })
    (by
      intro source target arrow
      apply Function.Embedding.ext
      intro datum
      rfl)

noncomputable def cachedAtlasHom (X : Atlas) :
    (cachedAtlas X).toSemantics ⟶ (chartAtlas X).toSemantics where
  Pa := 𝟭 _
  Da :=
    { app := fun source => (cachedIndexedCellEquiv X
        ((FolioData.ValidElement.fromFinite X.pages).obj source)).toEmbedding
      naturality := fun _ _ arrow => (cachedAtlasFunctorIso X).hom.naturality
        ((FolioData.ValidElement.fromFinite X.pages).map arrow) }

noncomputable def cachedAtlasInv (X : Atlas) :
    (chartAtlas X).toSemantics ⟶ (cachedAtlas X).toSemantics where
  Pa := 𝟭 _
  Da :=
    { app := fun source => (cachedIndexedCellEquiv X
        ((FolioData.ValidElement.fromFinite X.pages).obj source)).symm.toEmbedding
      naturality := fun _ _ arrow => (cachedAtlasFunctorIso X).inv.naturality
        ((FolioData.ValidElement.fromFinite X.pages).map arrow) }

/-- Forgetting and reconstructing canonical caches preserve the whole Atlas. -/
noncomputable def cachedAtlasIso (X : Atlas) :
    (cachedAtlas X).toSemantics ≅ (chartAtlas X).toSemantics where
  hom := cachedAtlasHom X
  inv := cachedAtlasInv X
  hom_inv_id := by
    refine Datra.Semantics.AtlHom.ext _ (𝟙 (cachedAtlas X).toSemantics) ?_ ?_
    · rfl
    apply heq_of_eq
    ext source datum
    exact (cachedIndexedCellEquiv X
      ((FolioData.ValidElement.fromFinite X.pages).obj source)).symm_apply_apply datum
  inv_hom_id := by
    refine Datra.Semantics.AtlHom.ext _ (𝟙 (chartAtlas X).toSemantics) ?_ ?_
    · rfl
    apply heq_of_eq
    ext source datum
    exact (cachedIndexedCellEquiv X
      ((FolioData.ValidElement.fromFinite X.pages).obj source)).apply_symm_apply datum

/-- Forgetting the cache commutes with both directions of the data insertion. -/
theorem cachedDataMap_interpretation {X : Atlas} {source target : X.Element} (arrow : source ⟶ target)
    (datum : CertifiedCachedCellData X source) :
    cachedCellEquiv X target (cachedDataMap arrow datum) =
      (chartedInsertion arrow).map (cachedCellEquiv X source datum) := rfl

theorem cachedDataPreimage_interpretation {X : Atlas} {source target : X.Element}
    (arrow : source ⟶ target) (datum : CertifiedCachedCellData X target) :
    (cachedDataPreimage arrow datum).map (cachedCellEquiv X source) =
      chartedPreimage arrow (cachedCellEquiv X target datum) := by
  simp only [cachedDataPreimage, chartedPreimage, cachedCellEquiv, Equiv.coe_fn_mk]
  split
  · rfl
  · split <;> rfl

-- ALIGN: CHARTER-DATA-INVERSE-SOUND.
theorem cachedDataPreimage_sound {X : Atlas} {source target : X.Element} (arrow : source ⟶ target)
    (datum : CertifiedCachedCellData X target) (candidate : CertifiedCachedCellData X source)
    (found : cachedDataPreimage arrow datum = some candidate) :
    (cachedDataInsertion arrow).map candidate = datum := by
  have interpreted : chartedPreimage arrow (cachedCellEquiv X target datum) =
      some (cachedCellEquiv X source candidate) := by
    rw [← cachedDataPreimage_interpretation, found]
    rfl
  apply (cachedCellEquiv X target).injective
  change cachedCellEquiv X target (cachedDataMap arrow candidate) = _
  rw [cachedDataMap_interpretation]
  exact chartedPreimage_sound arrow _ _ interpreted

/-- A total partial inverse is supplied explicitly; uncovered data need not
be searched for a final-region witness. -/
def counitInsertion {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (CertifiedCellData X source) (X.cellData source.val.cell) where
  map datum := datum.val.value
  preimage := backward
  leftInverse := leftInverse

/-- Restrict a complete transversal component. Unlike an Atlas data arrow,
it need not reflect coverage, so its candidate passes through the explicit
inverse of the source's covered-subtype inclusion. -/
def chartMapInsertion {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (preserves : ∀ datum, X.Covered source datum → Y.Covered target (original.map datum))
    (backward : X.cellData source.val.cell → Option (CertifiedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (CertifiedCellData X source) (CertifiedCellData Y target) where
  map datum := ⟨⟨original.map datum.val.value⟩, preserves datum.val.value datum.property⟩
  preimage datum := (original.preimage datum.val.value).bind backward
  leftInverse datum := by simp only [original.leftInverse, Option.bind_some, leftInverse]

/-- Inverse contracts quantify over canonical cached data, not arbitrary
pairs whose projection could never be injective. -/
-- ALIGN: CHARTER-COUNIT-INSERTION.
def cachedCounitInsertion {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (CertifiedCachedCellData X source) (X.cellData source.val.cell) where
  map datum := datum.val.value
  preimage := backward
  leftInverse := leftInverse

-- ALIGN: CHARTER-COUNIT-ALLOCATED-VALUE.
def cachedCounitValue (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) : X.cellData source.val.cell :=
  datum.val.value

def cachedCounitCoverage (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) : X.CoverageWitness :=
  chartedCellCoverage source datum.val
    (CachedCellData.accepted (indexedCachedCellEquiv X source datum).property)

-- ALIGN: CHARTER-COUNIT-PROJECTED-COVERAGE.
theorem cachedCounitCoverage_spec (X : Atlas) (source : X.Element)
    (datum : IndexedCachedCellData X source.val.cell) :
    cachedCounitCoverage X source datum = chartedCellCoverage source datum.val
        (CachedCellData.accepted (indexedCachedCellEquiv X source datum).property) ∧
      X.coverageWitnessCovers source (cachedCounitValue X source datum)
        (cachedCounitCoverage X source datum) = true ∧
      X.coverageWitnessCovers source.normalize (cachedCounitValue X source datum)
        (cachedCounitCoverage X source datum) = true := by
  have covers := chartedCellCoverage_spec source datum.val
    (CachedCellData.accepted (indexedCachedCellEquiv X source datum).property)
  exact ⟨rfl, covers, (X.coverageWitnessNormalized source _ _).symm.trans covers⟩

-- ALIGN: CHARTER-COUNIT-ALLOCATED-COMPONENT.
def cachedCounitComponent (X : Atlas) (source : X.Element)
    (backward : X.cellData source.val.cell → Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (IndexedCachedCellData X source.val.cell) (X.cellData source.val.cell) where
  map := cachedCounitValue X source
  preimage := backward
  leftInverse := leftInverse

-- ALIGN: CHARTER-COUNIT-INDEXED-COMPONENT.
def cachedCounitComponents (X : Atlas) (source : X.Element)
    (backward : X.cellData source.val.cell → Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (IndexedCachedCellData X source.val.cell) (X.cellData source.val.cell) :=
  (cachedCounitComponent X source backward leftInverse).comp
    ((PrimitiveAtlasMorphism.identity X).component source)

def cachedCounitComponentImage (X : Atlas) (source : X.Element)
    (backward : X.cellData source.val.cell → Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : IndexedCachedCellData X source.val.cell) : X.DataElement :=
  ⟨(PrimitiveAtlasMorphism.identity X).object source,
    (cachedCounitComponents X source backward leftInverse).map datum⟩

-- ALIGN: CHARTER-COUNIT-COMPONENT-IMAGE.
theorem cachedCounitComponentImage_value (X : Atlas) (source : X.Element)
    (backward : X.cellData source.val.cell → Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : IndexedCachedCellData X source.val.cell) :
    cachedCounitComponentImage X source backward leftInverse datum = ⟨source, datum.val.value⟩ := rfl

-- ALIGN: CHARTER-COUNIT-ALLOCATED-ACTION.
def cachedCounitMorphism (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    PrimitiveAtlasMorphism (cachedAtlas X) X where
  object := id
  component source := cachedCounitComponents X source (backward source) (leftInverse source)
  arrow := fun arrow => FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)
  naturality := by
    intro source target arrow datum
    change (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow arrow)).map datum.val.value =
      (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
        (FolioData.ValidElement.normalizeArrow arrow))).map datum.val.value
    simp only [AtlasAction.normalizedMap_normalizeArrow]

-- ALIGN: CHARTER-COUNIT-ALLOCATED-ELEMENTS.
theorem cachedCounitMorphism_elements (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    normalizedObject (cachedCounitMorphism X backward leftInverse).object source =
      source.normalize := by
  exact FolioData.ValidElement.normalize_idempotent source

/-- Public data evaluation normalizes the occurrence and forgets the cache. -/
-- ALIGN: CHARTER-COUNIT-NORMALIZED-IMAGE.
theorem cachedCounitMorphism_data (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) (datum : IndexedCachedCellData X source.val.cell) :
    Atlas.Morphism.mapData (.primitive (cachedCounitMorphism X backward leftInverse))
      ⟨source, datum⟩ = ⟨source.normalize, datum.val.value⟩ := by
  apply Sigma.ext
  · exact cachedCounitMorphism_elements X backward leftInverse source
  · rfl

/-- The cached witness covers the result of the executable counit evaluator. -/
-- ALIGN: CHARTER-COUNIT-NORMALIZED-COVERAGE.
theorem cachedCounitMorphism_coverage (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) (datum : IndexedCachedCellData X source.val.cell) :
    let image := Atlas.Morphism.mapData (.primitive (cachedCounitMorphism X backward leftInverse))
      ⟨source, datum⟩
    Atlas.transversalImageWitnessCovers X image (cachedCounitCoverage X source datum) = true := by
  dsimp only [Atlas.transversalImageWitnessCovers]
  rw [cachedCounitMorphism_data]
  exact (cachedCounitCoverage_spec X source datum).2.2

-- ALIGN: CHARTER-COUNIT-OBJECT-PREIMAGE.
noncomputable def cachedCounitPreimage (X : Atlas) (target : Atlas.TransposalElementData X) :
    Option (Atlas.TransposalElementData (cachedAtlas X)) := by
  classical
  exact if Atlas.TransposalElementData.valid X target then
    some (Atlas.TransposalElementData.ofSource (cachedAtlas X) target.source)
  else none

theorem cachedCounitPreimage_retains (X : Atlas) (target : Atlas.TransposalElementData X) :
    (cachedCounitPreimage X target = none ↔ ¬ Atlas.TransposalElementData.valid X target) ∧
    ∀ source, cachedCounitPreimage X target = some source →
      Atlas.TransposalElementData.valid (cachedAtlas X) source ∧ source.source = target.source := by
  classical
  unfold cachedCounitPreimage
  split
  · rename_i accepted
    constructor
    · simp [accepted]
    · intro source found
      cases Option.some.inj found
      exact ⟨(Atlas.TransposalElementData.at_valid (cachedAtlas X) target.source accepted.1).1,
        accepted.2⟩
  · rename_i rejected
    simp [rejected]

-- ALIGN: CHARTER-COUNIT-OBJECT-SOURCE.
theorem cachedCounitObjectSource (X : Atlas)
    (source : Atlas.TransposalElementData (cachedAtlas X))
    (accepted : Atlas.TransposalElementData.valid (cachedAtlas X) source) :
    (Atlas.mapTransposalMorphismElement (X := cachedAtlas X) (Y := X) id source).source =
      source.source := by
  change (source.source.normalize (X.pages.depth - 1) X.pages.depth).normalize
    (X.pages.depth - 1) X.pages.depth = source.source
  have normalized : source.source.normalize (X.pages.depth - 1) X.pages.depth = source.source := accepted.2
  rw [normalized, normalized]

-- ALIGN: CHARTER-COUNIT-OBJECT-ORDER.
theorem cachedCounitPreservesOrder (X : Atlas)
    (left right : Atlas.TransposalElementData (cachedAtlas X))
    (leftValid : Atlas.TransposalElementData.valid (cachedAtlas X) left)
    (rightValid : Atlas.TransposalElementData.valid (cachedAtlas X) right) :
    PageElement.elementLT left.source right.source = PageElement.elementLT
      (Atlas.mapTransposalMorphismElement (X := cachedAtlas X) (Y := X) id left).source
      (Atlas.mapTransposalMorphismElement (X := cachedAtlas X) (Y := X) id right).source :=
  Atlas.TransposalElement.order_occurrences _ _ _ _
    (cachedCounitObjectSource X left leftValid) (cachedCounitObjectSource X right rightValid)

-- ALIGN: CHARTER-COUNIT-OBJECT-LEFT-INVERSE.
theorem cachedCounitObjectLeftInverse (X : Atlas)
    (source : Atlas.TransposalElementData (cachedAtlas X))
    (accepted : Atlas.TransposalElementData.valid (cachedAtlas X) source) :
    cachedCounitPreimage X
      (Atlas.mapTransposalMorphismElement (X := cachedAtlas X) (Y := X) id source) = some source := by
  have normalized := accepted.2
  change source.source.normalize (X.pages.depth - 1) X.pages.depth = source.source at normalized
  have mapped : Atlas.mapTransposalMorphismElement (X := cachedAtlas X) (Y := X) id source =
      ⟨source.source⟩ := by
    apply Atlas.TransposalElementData.source_injective
    exact cachedCounitObjectSource X source accepted
  rw [mapped]
  have targetValid : Atlas.TransposalElementData.valid X ⟨source.source⟩ := accepted
  simp only [cachedCounitPreimage, if_pos targetValid]
  congr 1
  exact Atlas.TransposalElementData.source_injective _ _ normalized

noncomputable def cachedCounitTransposalAction (X : Atlas) :
    Atlas.TransposalAction (cachedAtlas X) X :=
  Atlas.TransposalAction.fromMorphism id (fun _ accepted => accepted)
    (cachedCounitPreimage X)
    (fun target source _ found => ((cachedCounitPreimage_retains X target).2 source found).1)
    (cachedCounitObjectLeftInverse X)

noncomputable def cachedCounitTransposal (X : Atlas) :
    Atlas.OwnedTransposalSyntax.Syntax (cachedAtlas X) X :=
  .primitive (cachedCounitTransposalAction X)

theorem cachedCounitTransposal_agrees (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedCounitTransposalAction X).Agrees
      (.primitive (.primitive (cachedCounitMorphism X backward leftInverse))) := by
  exact Atlas.TransposalAction.fromMorphism_agrees (cachedCounitMorphism X backward leftInverse)
    id (fun _ => rfl) (fun _ accepted => accepted) (cachedCounitPreimage X)
    (fun target source _ found => ((cachedCounitPreimage_retains X target).2 source found).1)
    (cachedCounitObjectLeftInverse X)

-- ALIGN: CHARTER-COUNIT-ORDERED-ACTION.
noncomputable def cachedCounitOrderedAction (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.OrderedMorphismAction (cachedAtlas X) X where
  morphism := cachedCounitMorphism X backward leftInverse
  object := id
  objectMatches _ := rfl
  preservesTrace _ accepted := accepted
  backward := cachedCounitPreimage X
  backwardValid target source _ found := ((cachedCounitPreimage_retains X target).2 source found).1
  leftInverse := cachedCounitObjectLeftInverse X
  preservesOrder left right leftValid rightValid ordered :=
    (cachedCounitPreservesOrder X left right leftValid rightValid).symm.trans ordered

def cachedCounitNativeTransposal (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Transposal (cachedAtlas X) X where
  hom := .primitive (.primitive (cachedCounitMorphism X backward leftInverse))
  objectInsertion := DomanialInsertion.identity _
  object_eq source := Subtype.ext ((source.val.normalize_idempotent.trans source.property).symm)

-- ALIGN: CHARTER-COUNIT-ORDERED-ASSEMBLY.
def cachedCounitOrdered (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.OrderedTransposal (cachedAtlas X) X :=
  .primitive (cachedCounitNativeTransposal X backward leftInverse) (fun _ _ ordered => ordered)

-- ALIGN: CHARTER-COUNIT-ORDERED-DATA.
theorem cachedCounitOrdered_data (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.Element) :
    (cachedCounitOrdered X backward leftInverse).underlying.hom.materialize.image source =
      Atlas.Morphism.image (.primitive (cachedCounitMorphism X backward leftInverse).normalized) source := by
  exact (Atlas.Morphism.normalized_action_image (cachedCounitMorphism X backward leftInverse) source).symm

/-- Witnesses retain the complete owner. Changing a witness with that owner
does not change the ordered primitive's data evaluator. -/
-- ALIGN: CHARTER-COUNIT-ORDERED-DATA-OWNER.
theorem cachedCounitOrdered_data_owner (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (witness : AtlasWitness)
    (owns : atlasWitnessOwner witness = atlasOwner (cachedAtlas X)) (source : X.Element)
    (observe : AtlasWitness → Atlas.Morphism.Image (cachedAtlas X) X source)
    (canonical : observe (atlasWitness (cachedAtlas X)) =
      (cachedCounitOrdered X backward leftInverse).underlying.hom.materialize.image source) :
    observe witness =
      Atlas.Morphism.image (.primitive (cachedCounitMorphism X backward leftInverse).normalized) source := by
  rw [AtlasWitness.owner_injective witness (atlasWitness (cachedAtlas X)) owns]
  exact canonical.trans (cachedCounitOrdered_data X backward leftInverse source)

/-- The ordered evaluator and the primitive application retain the whole
dependent image, including the produced datum. Proof recipe: apply the public
application equation to the retained primitive, then identify both indices. -/
-- ALIGN: CHARTER-COUNIT-COVERED-IMAGE.
theorem cachedCounitCoveredImageAgrees (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : (cachedAtlas X).CertifiedCoveredElement) :
    Atlas.transversalImage (cachedCounitOrdered X backward leftInverse) input =
      Atlas.applicationImage (Atlas.coveredMorphismApplication
        (cachedCounitMorphism X backward leftInverse) input) := by
  exact Atlas.orderedApplicationImageAgrees
    (Atlas.coveredMorphismApplication (cachedCounitMorphism X backward leftInverse) input)
    (cachedCounitOrdered X backward leftInverse) (fun _ => rfl)

-- ALIGN: CHARTER-COUNIT-CACHED-WITNESS.
def cachedCounitCachedWitness (X : Atlas) (input : (cachedAtlas X).CertifiedCoveredElement) :
    X.CoverageWitness := cachedCounitCoverage X input.data.1 input.data.2

/-- Reuse the cached source witness for the exact ordered image. -/
-- ALIGN: CHARTER-COUNIT-COVERED-COVERAGE.
def cachedCounitCoveredCoverage (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (input : (cachedAtlas X).CertifiedCoveredElement) :
    {w : X.CoverageWitness // w.Valid ∧
      Atlas.transversalImageCovered (cachedCounitOrdered X backward leftInverse) input w = true} := by
  refine ⟨cachedCounitCachedWitness X input, ?_, ?_⟩
  · exact Atlas.coverageWitnessCovers_valid (cachedCounitCoverage_spec X input.data.1 input.data.2).2.1
  · unfold Atlas.transversalImageCovered
    rw [cachedCounitCoveredImageAgrees]
    exact cachedCounitMorphism_coverage X backward leftInverse input.data.1 input.data.2

-- ALIGN: CHARTER-COUNIT-CACHED-TRANSVERSAL.
def cachedCounit (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Transversal (cachedAtlas X) X :=
  Atlas.atlasTransversal (cachedCounitOrdered X backward leftInverse)
    (cachedCounitCoveredCoverage X backward leftInverse)

/-- Lower through the actual cached counit, preserving the whole composite
syntax and therefore its stored partial inverses and coverage action. -/
-- ALIGN: CHARTER-LOWER-ASSEMBLY.
def cachedLower {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) : Atlas.Transversal X Y :=
  Atlas.Transversal.comp (cachedCounit Y backward leftInverse) arrow.transversal

-- ALIGN: CHARTER-COUNIT-ORDERED-INTERPRETATION.
theorem cachedCounitOrderedAction_interpretation (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedCounitOrderedAction X backward leftInverse).toSemantics =
      (cachedCounitOrdered X backward leftInverse).toSemantics := by
  apply Subtype.ext
  rfl

-- ALIGN: CHARTER-MAP-INSERTION.
def cachedMapInsertion {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (forward : CertifiedCachedCellData X source → CertifiedCachedCellData Y target)
    (forwardValue : ∀ datum, (forward datum).val.value = original.map datum.val.value)
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (CertifiedCachedCellData X source) (CertifiedCachedCellData Y target) where
  map := forward
  preimage datum := (original.preimage datum.val.value).bind backward
  leftInverse datum := by rw [forwardValue, original.leftInverse, Option.bind_some, leftInverse]

-- ALIGN: CHARTER-MAP-INSERTION-FUNCTIONS.
theorem cachedMapInsertion_functions {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (forward : CertifiedCachedCellData X source → CertifiedCachedCellData Y target)
    (forwardValue : ∀ datum, (forward datum).val.value = original.map datum.val.value)
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    (cachedMapInsertion original forward forwardValue backward leftInverse).map = forward ∧
      (cachedMapInsertion original forward forwardValue backward leftInverse).preimage =
        (fun datum => (original.preimage datum.val.value).bind backward) := ⟨rfl, rfl⟩

-- ALIGN: CHARTER-MAP-INVERSE.
theorem cachedMapInsertion_preimage {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (forward : CertifiedCachedCellData X source → CertifiedCachedCellData Y target)
    (forwardValue : ∀ datum, (forward datum).val.value = original.map datum.val.value)
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : CertifiedCachedCellData Y target) :
    (cachedMapInsertion original forward forwardValue backward leftInverse).preimage datum =
      (original.preimage datum.val.value).bind backward := rfl

def forgetCachedInverse {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (datum : X.cellData source.val.cell) : Option (CertifiedCellData X source) :=
  (backward datum).map (cachedCellEquiv X source)

theorem forgetCachedInverse_leftInverse {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : CertifiedCellData X source) : forgetCachedInverse backward datum.val.value = some datum := by
  have law := congrArg (Option.map (cachedCellEquiv X source))
    (leftInverse ((cachedCellEquiv X source).symm datum))
  simpa only [Option.map_some, Equiv.apply_symm_apply] using law

theorem cachedCounitInsertion_reindex {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    (cachedCounitInsertion backward leftInverse).reindex (cachedCellEquiv X source) (Equiv.refl _) =
      counitInsertion (forgetCachedInverse backward) (forgetCachedInverse_leftInverse backward leftInverse) := by
  apply DomanialInsertion.ext <;> rfl

theorem cachedMapInsertion_map_interpretation {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (forward : CertifiedCachedCellData X source → CertifiedCachedCellData Y target)
    (forwardValue : ∀ datum, (forward datum).val.value = original.map datum.val.value)
    (preserves : ∀ datum, X.Covered source datum → Y.Covered target (original.map datum))
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : CertifiedCachedCellData X source) :
    cachedCellEquiv Y target ((cachedMapInsertion original forward forwardValue backward leftInverse).map datum) =
      (chartMapInsertion original preserves (forgetCachedInverse backward)
        (forgetCachedInverse_leftInverse backward leftInverse)).map (cachedCellEquiv X source datum) := by
  apply Subtype.ext
  apply CellData.ext
  exact forwardValue datum

theorem cachedMapInsertion_preimage_interpretation {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (forward : CertifiedCachedCellData X source → CertifiedCachedCellData Y target)
    (forwardValue : ∀ datum, (forward datum).val.value = original.map datum.val.value)
    (preserves : ∀ datum, X.Covered source datum → Y.Covered target (original.map datum))
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : CertifiedCachedCellData Y target) :
    ((cachedMapInsertion original forward forwardValue backward leftInverse).preimage datum).map
        (cachedCellEquiv X source) =
      (chartMapInsertion original preserves (forgetCachedInverse backward)
        (forgetCachedInverse_leftInverse backward leftInverse)).preimage (cachedCellEquiv Y target datum) := by
  simp only [cachedMapInsertion, chartMapInsertion, Option.map_bind]
  rfl

/-- Changing to the covered carrier preserves the entire mapping insertion,
including failed and off-image lookups through the supplied partial inverse. -/
-- ALIGN: CHARTER-MAP-INSERTION-REINDEX.
theorem cachedMapInsertion_reindex {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (forward : CertifiedCachedCellData X source → CertifiedCachedCellData Y target)
    (forwardValue : ∀ datum, (forward datum).val.value = original.map datum.val.value)
    (preserves : ∀ datum, X.Covered source datum → Y.Covered target (original.map datum))
    (backward : X.cellData source.val.cell → Option (CertifiedCachedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    (cachedMapInsertion original forward forwardValue backward leftInverse).reindex
        (cachedCellEquiv X source) (cachedCellEquiv Y target) =
      chartMapInsertion original preserves (forgetCachedInverse backward)
        (forgetCachedInverse_leftInverse backward leftInverse) := by
  apply DomanialInsertion.ext
  · funext datum
    simpa only [DomanialInsertion.reindex, Equiv.apply_symm_apply] using
      cachedMapInsertion_map_interpretation original forward forwardValue preserves backward leftInverse
        ((cachedCellEquiv X source).symm datum)
  · funext datum
    simpa only [DomanialInsertion.reindex, Equiv.apply_symm_apply] using
      cachedMapInsertion_preimage_interpretation original forward forwardValue preserves backward leftInverse
        ((cachedCellEquiv Y target).symm datum)

def completeAction {X Y : Atlas} (f : Atlas.Transversal X Y) : PrimitiveAtlasMorphism X Y :=
  f.underlying.underlying.hom.materialize.action.normalized

theorem completeAction_preserves {X Y : Atlas} (f : Atlas.Transversal X Y) (source : X.Element)
    (datum : X.cellData source.val.cell) (covered : X.Covered source datum) :
    Y.Covered ((completeAction f).object source) ((completeAction f).component source |>.map datum) := by
  have result := f.preservesData ⟨source, datum⟩ covered
  have image := congrArg (fun image : Atlas.Morphism.Image X Y source =>
    (⟨image.1, image.2.map datum⟩ : Y.DataElement))
      (f.underlying.underlying.hom.materialize.action_image source)
  change (Atlas.Hom.mapData f.underlying.underlying.hom ⟨source, datum⟩).Covered at result
  change (⟨(completeAction f).object source, ((completeAction f).component source).map datum⟩ : Y.DataElement) =
    f.underlying.underlying.hom.mapData ⟨source, datum⟩ at image
  rw [← image] at result
  exact result

def indexedMapInsertion {X Y : Atlas} {source : X.Element} {target : Y.Element}
    (original : DomanialInsertion (X.cellData source.val.cell) (Y.cellData target.val.cell))
    (preserves : ∀ datum, X.Covered source datum → Y.Covered target (original.map datum))
    (backward : X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    DomanialInsertion (IndexedCellData X source.val.cell) (IndexedCellData Y target.val.cell) :=
  let certified := chartMapInsertion original preserves
    (fun datum => (backward datum).map (indexedCellEquiv X source))
    (by
      intro datum
      change (backward ((indexedCellEquiv X source).symm datum).val.value).map
        (indexedCellEquiv X source) = some datum
      rw [leftInverse ((indexedCellEquiv X source).symm datum)]
      rfl)
  { map datum := (indexedCellEquiv Y target).symm (certified.map (indexedCellEquiv X source datum))
    preimage datum := (certified.preimage (indexedCellEquiv Y target datum)).map (indexedCellEquiv X source).symm
    leftInverse datum := by
      simp only [Equiv.apply_symm_apply, DomanialInsertion.leftInverse, Option.map_some,
        Equiv.symm_apply_apply] }

def chartMorphism {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    PrimitiveAtlasMorphism (chartAtlas X) (chartAtlas Y) where
  object := (completeAction f).object
  component source := indexedMapInsertion ((completeAction f).component source)
    (completeAction_preserves f source) (backward source) (leftInverse source)
  arrow := (completeAction f).arrow
  naturality := by
    intro source target arrow datum
    apply Subtype.ext
    apply CellData.ext
    change ((completeAction f).component target.normalize).map
        ((X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow arrow)).map datum.val.value) =
      (Y.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow ((completeAction f).arrow arrow))).map
        (((completeAction f).component source.normalize).map datum.val.value)
    rw [AtlasAction.normalizedMap_normalizeArrow, AtlasAction.normalizedMap_normalizeArrow]
    exact (completeAction f).naturality arrow datum.val.value

def chartHom {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Hom (chartAtlas X) (chartAtlas Y) := .primitive (.primitive (chartMorphism f backward leftInverse))

theorem chartHom_object {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) (source : X.Element) :
    (chartHom f backward leftInverse).mapObject source = f.underlying.underlying.hom.mapObject source :=
  congrArg Sigma.fst ((Atlas.Morphism.normalized_action_image
    f.underlying.underlying.hom.materialize.action source).trans
      (f.underlying.underlying.hom.materialize.action_image source))

def chartTransposal {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Transposal (chartAtlas X) (chartAtlas Y) where
  hom := chartHom f backward leftInverse
  objectInsertion := f.underlying.underlying.objectInsertion
  object_eq source := by
    rw [f.underlying.underlying.object_eq]
    apply Subtype.ext
    exact (chartHom_object f backward leftInverse source.val).symm

def chartOrdered {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.OrderedTransposal (chartAtlas X) (chartAtlas Y) :=
  .primitive (chartTransposal f backward leftInverse) (fun source target h =>
    f.underlying.preservesOrder source target h)

def chartTransversal {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Transversal (chartAtlas X) (chartAtlas Y) :=
  Atlas.atlasTransversal (chartOrdered f backward leftInverse) (fun covered =>
    let image := (chartHom f backward leftInverse).mapData covered.data
    chartCoverageWitness Y image.1 image.2)

/-- The public arrow keeps the full-subcategory wrapper used by Haskell. -/
def chartMap {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    AtlasTransversalMap (chartAtlas X) (chartAtlas Y) :=
  ⟨chartTransversal f backward leftInverse⟩

def forgetData {X : Atlas} (datum : (chartAtlas X).DataElement) : X.DataElement :=
  ⟨datum.1, datum.2.val.value⟩

theorem forgetData_injective (X : Atlas) : Function.Injective (@forgetData X) := by
  rintro ⟨source, datum⟩ ⟨target, other⟩ same
  have cells := congrArg Sigma.fst same
  change source = target at cells
  subst target
  have values := eq_of_heq (Sigma.mk.inj same).2
  have dataEqual : datum = other := Subtype.ext (CellData.ext values)
  subst other
  rfl

def forgetCachedData {X : Atlas} (datum : (cachedAtlas X).DataElement) : X.DataElement :=
  ⟨datum.1, datum.2.val.value⟩

theorem forgetCachedData_injective (X : Atlas) : Function.Injective (@forgetCachedData X) := by
  rintro ⟨source, datum⟩ ⟨target, other⟩ same
  have cells := congrArg Sigma.fst same
  change source = target at cells
  subst target
  have values := eq_of_heq (Sigma.mk.inj same).2
  have dataEqual : datum = other := Subtype.ext (CachedCellData.ext
    (indexedCachedCellEquiv X source datum).property
    (indexedCachedCellEquiv X source other).property values)
  subst other
  rfl

theorem chartHom_mapData {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : (chartAtlas X).DataElement) :
    forgetData ((chartHom f backward leftInverse).mapData source) =
      f.underlying.underlying.hom.mapData (forgetData source) :=
  congrArg (fun image : Atlas.Morphism.Image X Y source.1 =>
    (⟨image.1, image.2.map source.2.val.value⟩ : Y.DataElement))
      ((Atlas.Morphism.normalized_action_image f.underlying.underlying.hom.materialize.action source.1).trans
        (f.underlying.underlying.hom.materialize.action_image source.1))

theorem chartHom_page {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.toSemantics.El) :
    (chartHom f backward leftInverse).finiteSemantics.Pa.obj source =
      f.underlying.underlying.hom.finiteSemantics.Pa.obj source := by
  have charted := (chartTransposal f backward leftInverse).mapObject_interpretation
    (Atlas.TransposalElement.fromSemantics (chartAtlas X) source)
  have original := f.underlying.underlying.mapObject_interpretation
    (Atlas.TransposalElement.fromSemantics X source)
  simp only [Atlas.TransposalElement.toSemantics_fromSemantics] at charted original
  exact charted.symm.trans original

def counitMorphism (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    PrimitiveAtlasMorphism (chartAtlas X) X where
  object := id
  component source := ⟨fun datum => datum.val.value, backward source, leftInverse source⟩
  arrow := fun arrow => FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)
  naturality := by
    intro source target arrow datum
    change (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow arrow)).map datum.val.value =
      (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
        (FolioData.ValidElement.normalizeArrow arrow))).map datum.val.value
    simp only [AtlasAction.normalizedMap_normalizeArrow]

def counitHom (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Hom (chartAtlas X) X := .primitive (.primitive (counitMorphism X backward leftInverse))

def counitTransposal (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Transposal (chartAtlas X) X where
  hom := counitHom X backward leftInverse
  objectInsertion := DomanialInsertion.identity _
  object_eq source := Subtype.ext ((source.val.normalize_idempotent.trans source.property).symm)

def counitOrdered (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.OrderedTransposal (chartAtlas X) X :=
  .primitive (counitTransposal X backward leftInverse) (fun _ _ h => h)

def chartCounit (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Atlas.Transversal (chartAtlas X) X :=
  Atlas.atlasTransversal (counitOrdered X backward leftInverse) (fun covered =>
    let image := (counitHom X backward leftInverse).mapData covered.data
    let valid : X.Covered image.1 image.2 := by
      change X.Covered covered.val.source.normalize.normalize covered.val.datum.val.value
      rw [X.covered_normalize_iff, X.covered_normalize_iff]
      exact (CellData.covered_iff_valid (X := X) covered.val.source covered.val.datum.val).mp covered.val.datum.property
    ⟨X.findAtlasCoverage image.1 image.2 valid, X.findAtlasCoverage_spec image.1 image.2 valid⟩)

theorem counitHom_page (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.toSemantics.El) : (counitHom X backward leftInverse).finiteSemantics.Pa.obj source = source := by
  have page := (counitTransposal X backward leftInverse).mapObject_interpretation
    (Atlas.TransposalElement.fromSemantics (chartAtlas X) source)
  change (Atlas.TransposalElement.fromSemantics X source).toSemantics =
    (counitHom X backward leftInverse).finiteSemantics.Pa.obj
      (Atlas.TransposalElement.fromSemantics (chartAtlas X) source).toSemantics at page
  simpa only [Atlas.TransposalElement.toSemantics_fromSemantics] using page.symm

def unitMorphism {X : Atlas} (value : AtlasMap X) : PrimitiveAtlasMorphism X (chartAtlas X) where
  object := id
  component source :=
    { map datum := ⟨⟨datum⟩, (CellData.covered_iff_valid source _).mpr (value.allCovered source datum)⟩
      preimage datum := some datum.val.value
      leftInverse _ := rfl }
  arrow := fun arrow => FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)
  naturality := by
    intro source target arrow datum
    apply Subtype.ext
    apply CellData.ext
    change (X.data.action.normalizedMap arrow).map datum =
      (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
        (FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)))).map datum
    simp only [AtlasAction.normalizedMap_normalizeArrow]

/-- Erasing the canonical cache identifies both directions of the actual
allocated unit component with the covered-carrier unit. -/
theorem cachedUnitComponent_reindex {X : Atlas} (value : AtlasMap X) (source : X.Element) :
    (cachedUnitComponent value source).reindex (Equiv.refl _) (cachedIndexedCellEquiv X source) =
      (unitMorphism value).component source := by
  apply DomanialInsertion.ext
  · funext datum
    apply Subtype.ext
    apply CellData.ext
    rfl
  · rfl

-- ALIGN: CHARTER-UNIT-ALLOCATED-ACTION.
def cachedUnitMorphism {X : Atlas} (value : AtlasMap X) :
    PrimitiveAtlasMorphism X (cachedAtlas X) where
  object := id
  component := cachedUnitComponents value
  arrow := fun arrow => FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)
  naturality := by
    intro source target arrow datum
    apply Subtype.ext
    apply CachedCellData.ext (source := target.normalize)
    · exact (indexedCachedCellEquiv X target.normalize
        ((cachedUnitComponent value target.normalize).map
          ((X.data.action.normalizedMap arrow).map datum))).property
    · exact (indexedCachedCellEquiv X target.normalize
        (((cachedAtlas X).data.action.normalizedMap
          (FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow))).map
            ((cachedUnitComponent value source.normalize).map datum))).property
    · change (X.data.action.normalizedMap arrow).map datum =
        (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
          (FolioData.ValidElement.normalizeArrow (FolioData.ValidElement.normalizeArrow arrow)))).map datum
      simp only [AtlasAction.normalizedMap_normalizeArrow]

def cachedUnitComponentImage {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) : (cachedAtlas X).DataElement :=
  ⟨source, (cachedUnitComponents value source).map datum⟩

-- ALIGN: CHARTER-UNIT-COMPONENT-IMAGE.
theorem cachedUnitComponentImage_value {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    cachedUnitComponentImage value source datum = ⟨source, cachedUnitValue value source datum⟩ := rfl

-- ALIGN: CHARTER-UNIT-NORMALIZED-IMAGE.
theorem cachedUnitMorphism_data {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    Atlas.Morphism.mapData (.primitive (cachedUnitMorphism value)) ⟨source, datum⟩ =
      ⟨source.normalize, cachedUnitValue value source datum⟩ := by
  change (⟨source.normalize.normalize, cachedUnitValue value source.normalize datum⟩ :
    (cachedAtlas X).DataElement) = _
  apply Sigma.ext
  · exact source.normalize_idempotent
  · exact heq_of_eq (cachedUnitValue_normalize value source datum)

-- ALIGN: CHARTER-UNIT-NORMALIZED-COVERAGE.
def cachedUnitImageCoverage {X : Atlas} (value : AtlasMap X) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    {w : (cachedAtlas X).CoverageWitness // w.Valid ∧
      Atlas.transversalImageWitnessCovers (cachedAtlas X)
        (Atlas.Morphism.mapData (.primitive (cachedUnitMorphism value)) ⟨source, datum⟩) w = true} := by
  let witness := cachedCoverageWitness X source.normalize (cachedUnitValue value source datum)
  refine ⟨witness.val, witness.property.1, ?_⟩
  rw [cachedUnitMorphism_data]
  exact witness.property.2

-- ALIGN: CHARTER-UNIT-ALLOCATED-ELEMENTS.
theorem cachedUnitElements (X : Atlas) (source : PageElement X.pages) :
    (Atlas.mapTransposalMorphismElement (X := X) (Y := cachedAtlas X) id ⟨source⟩).source =
      Atlas.normalizeElement (cachedAtlas X) source :=
  PageElement.normalize_idempotent _ _ source

-- ALIGN: CHARTER-UNIT-OBJECT-MAP.
theorem cachedUnitObjectMap (X : Atlas) (source : Atlas.TransposalElementData X) :
    Atlas.mapTransposalMorphismElement (X := X) (Y := cachedAtlas X) id source =
      Atlas.TransposalElementData.relabel (X := X) (Y := cachedAtlas X) rfl source := by
  apply Atlas.TransposalElementData.source_injective
  exact cachedUnitElements X source.source

-- ALIGN: CHARTER-UNIT-OBJECT-PREIMAGE.
def cachedUnitObjectPreimage (X : Atlas) (target : Atlas.TransposalElementData (cachedAtlas X)) :
    Option (Atlas.TransposalElementData X) :=
  some (Atlas.TransposalElementData.relabel (X := cachedAtlas X) (Y := X) rfl target)

theorem cachedUnitObjectPreimage_valid (X : Atlas)
    (target : Atlas.TransposalElementData (cachedAtlas X)) (source : Atlas.TransposalElementData X)
    (accepted : Atlas.TransposalElementData.valid (cachedAtlas X) target)
    (found : cachedUnitObjectPreimage X target = some source) :
    Atlas.TransposalElementData.valid X source ∧ source.source = target.source := by
  cases Option.some.inj found
  exact Atlas.TransposalElementData.relabel_valid (X := cachedAtlas X) (Y := X) rfl target accepted

/-- On certified elements the raw inverse is exactly the identity insertion's
lookup, while the raw definition also retains off-domain normalization. -/
theorem cachedUnitObjectPreimage_ofElement (X : Atlas) (target : (cachedAtlas X).TransposalElement) :
    cachedUnitObjectPreimage X (Atlas.TransposalElementData.ofElement target) =
      some (Atlas.TransposalElementData.ofElement (X := X) target) := by
  apply congrArg some
  apply Atlas.TransposalElementData.source_injective
  exact congrArg Subtype.val target.property

-- ALIGN: CHARTER-UNIT-OBJECT-LEFT-INVERSE.
theorem cachedUnitObjectLeftInverse (X : Atlas) (source : Atlas.TransposalElementData X)
    (accepted : Atlas.TransposalElementData.valid X source) :
    cachedUnitObjectPreimage X
      (Atlas.mapTransposalMorphismElement (X := X) (Y := cachedAtlas X) id source) = some source := by
  rw [cachedUnitObjectMap]
  apply congrArg some
  exact Atlas.TransposalElementData.relabel_roundTrip (X := X) (Y := cachedAtlas X) rfl source accepted

-- ALIGN: CHARTER-UNIT-OBJECT-ORDER.
theorem cachedUnitPreservesOrder (X : Atlas) (left right : Atlas.TransposalElementData X)
    (leftValid : Atlas.TransposalElementData.valid X left)
    (rightValid : Atlas.TransposalElementData.valid X right) :
    PageElement.elementLT left.source right.source =
      PageElement.elementLT
        (Atlas.mapTransposalMorphismElement (X := X) (Y := cachedAtlas X) id left).source
        (Atlas.mapTransposalMorphismElement (X := X) (Y := cachedAtlas X) id right).source := by
  rw [cachedUnitObjectMap, cachedUnitObjectMap]
  rw [(Atlas.TransposalElementData.relabel_valid (X := X) (Y := cachedAtlas X) rfl left leftValid).2,
      (Atlas.TransposalElementData.relabel_valid (X := X) (Y := cachedAtlas X) rfl right rightValid).2]
  rfl

-- ALIGN: CHARTER-UNIT-ORDERED-ACTION.
def cachedUnitOrderedAction {X : Atlas} (value : AtlasMap X) : Atlas.OrderedMorphismAction X (cachedAtlas X) where
  morphism := cachedUnitMorphism value
  object := id
  objectMatches _ := rfl
  preservesTrace _ accepted := accepted
  backward := cachedUnitObjectPreimage X
  backwardValid target source accepted found := (cachedUnitObjectPreimage_valid X target source accepted found).1
  leftInverse := cachedUnitObjectLeftInverse X
  preservesOrder left right leftValid rightValid ordered :=
    (cachedUnitPreservesOrder X left right leftValid rightValid).symm.trans ordered

def cachedUnitHom {X : Atlas} (value : AtlasMap X) : Atlas.Hom X (cachedAtlas X) :=
  .primitive (.primitive (cachedUnitMorphism value))

def cachedUnitTransposal {X : Atlas} (value : AtlasMap X) : Atlas.Transposal X (cachedAtlas X) where
  hom := cachedUnitHom value
  objectInsertion := DomanialInsertion.identity _
  object_eq source := Subtype.ext ((source.val.normalize_idempotent.trans source.property).symm)

def cachedUnitOrdered {X : Atlas} (value : AtlasMap X) : Atlas.OrderedTransposal X (cachedAtlas X) :=
  .primitive (cachedUnitTransposal value) (fun _ _ h => h)

-- ALIGN: CHARTER-UNIT-ORDERED-ASSEMBLY.
def cachedUnitNative {X : Atlas} (value : AtlasMap X) :
    Atlas.OwnedTransposalSyntax.Syntax X (cachedAtlas X) :=
  (cachedUnitOrderedAction value).native

theorem cachedUnitNative_retains {X : Atlas} (value : AtlasMap X) :
    Atlas.OwnedTransposalSyntax.sourceOwner (cachedUnitNative value) = some (atlasOwner X) ∧
      Atlas.OwnedTransposalSyntax.targetOwner (cachedUnitNative value) = some (atlasOwner (cachedAtlas X)) ∧
      Atlas.OwnedTransposalSyntax.mapObject (cachedUnitNative value) =
        Atlas.mapTransposalMorphismElement (X := X) (Y := cachedAtlas X) id ∧
      TransposalPath.preimage (fun raw => raw.preimage) (cachedUnitNative value) =
        cachedUnitObjectPreimage X :=
  (cachedUnitOrderedAction value).native_retains

theorem cachedUnitOrderedAction_agrees {X : Atlas} (value : AtlasMap X) :
    (cachedUnitOrderedAction value).raw.Agrees (cachedUnitOrdered value).underlying.hom :=
  (cachedUnitOrderedAction value).raw_agrees

theorem cachedUnitOrdered_data {X : Atlas} (value : AtlasMap X) (source : X.Element) :
    (cachedUnitOrdered value).underlying.hom.materialize.image source =
      Atlas.Morphism.image (.primitive (cachedUnitMorphism value).normalized) source :=
  (Atlas.Morphism.normalized_action_image (cachedUnitMorphism value) source).symm

-- ALIGN: CHARTER-UNIT-ORDERED-DATA-OWNER.
theorem cachedUnitOrdered_data_owner {X : Atlas} (value : AtlasMap X) (witness : AtlasWitness)
    (owns : atlasWitnessOwner witness = atlasOwner X) (source : X.Element)
    (observe : AtlasWitness → Atlas.Morphism.Image X (cachedAtlas X) source)
    (canonical : observe (atlasWitness X) = (cachedUnitOrdered value).underlying.hom.materialize.image source) :
    observe witness = Atlas.Morphism.image (.primitive (cachedUnitMorphism value).normalized) source := by
  rw [AtlasWitness.owner_injective witness (atlasWitness X) owns]
  exact canonical.trans (cachedUnitOrdered_data value source)

-- ALIGN: CHARTER-UNIT-COVERED-IMAGE.
theorem cachedUnitCoveredImageAgrees {X : Atlas} (value : AtlasMap X)
    (input : X.CertifiedCoveredElement) :
    Atlas.transversalImage (cachedUnitOrdered value) input =
      Atlas.applicationImage (Atlas.coveredMorphismApplication (cachedUnitMorphism value) input) :=
  Atlas.orderedApplicationImageAgrees
    (Atlas.coveredMorphismApplication (cachedUnitMorphism value) input)
    (cachedUnitOrdered value) (fun _ => rfl)

-- ALIGN: CHARTER-UNIT-COVERED-WITNESS.
def cachedUnitCoveredWitness {X : Atlas} (value : AtlasMap X) (input : X.CertifiedCoveredElement) :
    (cachedAtlas X).CoverageWitness :=
  (cachedUnitImageCoverage value input.data.1 input.data.2).val

-- ALIGN: CHARTER-UNIT-COVERED-COVERAGE.
def cachedUnitCoveredCoverage {X : Atlas} (value : AtlasMap X) (input : X.CertifiedCoveredElement) :
    {w : (cachedAtlas X).CoverageWitness // w.Valid ∧
      Atlas.transversalImageCovered (cachedUnitOrdered value) input w = true} := by
  refine ⟨cachedUnitCoveredWitness value input, ?_, ?_⟩
  · exact (cachedUnitImageCoverage value input.data.1 input.data.2).property.1
  · unfold Atlas.transversalImageCovered
    rw [cachedUnitCoveredImageAgrees]
    exact (cachedUnitImageCoverage value input.data.1 input.data.2).property.2

-- ALIGN: CHARTER-UNIT-CACHED-TRANSVERSAL.
def cachedUnit {X : Atlas} (value : AtlasMap X) : Atlas.Transversal X (cachedAtlas X) :=
  Atlas.atlasTransversal (cachedUnitOrdered value) (cachedUnitCoveredCoverage value)

theorem cachedUnit_owners {X : Atlas} (value : AtlasMap X) :
    (cachedUnit value).coverageSourceOwner = some (atlasOwner X) ∧
      (cachedUnit value).coverageTargetOwner = some (atlasOwner (cachedAtlas X)) := ⟨rfl, rfl⟩

-- ALIGN: CHARTER-UNIT-OWNER-ELIMINATION.
def cachedUnitAt (value : RawAtlasMap) (owner : RawAtlasOwner) (same : value.owner = owner) :
    Atlas.Transversal owner.toAtlas (cachedAtlas owner.toAtlas) := by
  cases same
  exact cachedUnit value.value

theorem cachedUnitAt_retains (value : RawAtlasMap) :
    cachedUnitAt value value.owner rfl = cachedUnit value.value := rfl

def unitHom {X : Atlas} (value : AtlasMap X) : Atlas.Hom X (chartAtlas X) :=
  .primitive (.primitive (unitMorphism value))

def unitTransposal {X : Atlas} (value : AtlasMap X) : Atlas.Transposal X (chartAtlas X) where
  hom := unitHom value
  objectInsertion := DomanialInsertion.identity _
  object_eq source := Subtype.ext ((source.val.normalize_idempotent.trans source.property).symm)

def unitOrdered {X : Atlas} (value : AtlasMap X) : Atlas.OrderedTransposal X (chartAtlas X) :=
  .primitive (unitTransposal value) (fun _ _ h => h)

def chartUnit {X : Atlas} (value : AtlasMap X) : Atlas.Transversal X (chartAtlas X) :=
  Atlas.atlasTransversal (unitOrdered value) (fun covered =>
    let image := (unitHom value).mapData covered.data
    chartCoverageWitness X image.1 image.2)

def liftTransversal {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    Atlas.Transversal X (chartAtlas Y) :=
  Atlas.Transversal.comp
    (chartTransversal f (fun source datum => some ((unitMorphism value).component source |>.map datum))
      (fun _ _ => rfl))
    (chartUnit value)

def lowerTransversal {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : Atlas.Transversal X (chartAtlas Y)) : Atlas.Transversal X Y :=
  Atlas.Transversal.comp (chartCounit Y backward leftInverse) f

def chartLift {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    AtlasTransversalMap X (chartAtlas Y) :=
  ⟨liftTransversal value f⟩

def chartLower {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : AtlasTransversalMap X (chartAtlas Y)) : Atlas.Transversal X Y :=
  lowerTransversal backward leftInverse f.transversal

theorem unitHom_page {X : Atlas} (value : AtlasMap X) (source : X.toSemantics.El) :
    (unitHom value).finiteSemantics.Pa.obj source = source := by
  have page := (unitTransposal value).mapObject_interpretation
    (Atlas.TransposalElement.fromSemantics X source)
  change (Atlas.TransposalElement.fromSemantics (chartAtlas X) source).toSemantics =
    (unitHom value).finiteSemantics.Pa.obj (Atlas.TransposalElement.fromSemantics X source).toSemantics at page
  simpa only [Atlas.TransposalElement.toSemantics_fromSemantics] using page.symm

theorem cachedUnitHom_page {X : Atlas} (value : AtlasMap X) (source : X.toSemantics.El) :
    (cachedUnitHom value).finiteSemantics.Pa.obj source = source := by
  have page := (cachedUnitTransposal value).mapObject_interpretation
    (Atlas.TransposalElement.fromSemantics X source)
  change (Atlas.TransposalElement.fromSemantics (cachedAtlas X) source).toSemantics =
    (cachedUnitHom value).finiteSemantics.Pa.obj (Atlas.TransposalElement.fromSemantics X source).toSemantics at page
  simpa only [Atlas.TransposalElement.toSemantics_fromSemantics] using page.symm

theorem counitInsertion_value {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : CertifiedCellData X source) :
    (counitInsertion backward leftInverse).map datum = datum.val.value := rfl

theorem counitInsertion_preimage {X : Atlas} {source : X.Element}
    (backward : X.cellData source.val.cell → Option (CertifiedCellData X source))
    (leftInverse : ∀ datum, backward datum.val.value = some datum)
    (datum : X.cellData source.val.cell) :
    (counitInsertion backward leftInverse).preimage datum = backward datum := rfl

def mapCellData {X Y : Atlas} {source target : PageElementCell}
    (f : X.cellData source → Y.cellData target) (code : Y.cellData target → Nat)
    (datum : CachedCellData X source) : CachedCellData Y target :=
  ⟨f datum.value, code (f datum.value)⟩

-- ALIGN: CHARTER-FUNCTOR-IDENTITY.
theorem mapCellData_identity {X : Atlas} {cell : PageElementCell}
    (code : X.cellData cell → Nat) (datum : CachedCellData X cell) (canonical : code datum.value = datum.code) :
    mapCellData id code datum = datum := by
  cases datum
  simp_all [mapCellData]

-- ALIGN: CHARTER-FUNCTOR-COMPOSITION.
theorem mapCellData_composition {X Y Z : Atlas} {source middle target : PageElementCell}
    (first : X.cellData source → Y.cellData middle) (second : Y.cellData middle → Z.cellData target)
    (middleCode : Y.cellData middle → Nat) (targetCode : Z.cellData target → Nat)
    (datum : CachedCellData X source) :
    mapCellData second targetCode (mapCellData first middleCode datum) =
      mapCellData (second ∘ first) targetCode datum := rfl

def homToValue {A : Type} {X : Atlas} {cell : PageElementCell}
    (f : A → X.cellData cell) (code : X.cellData cell → Nat) (value : A) : CachedCellData X cell :=
  ⟨f value, code (f value)⟩

def homFromValue {A : Type} {X : Atlas} {cell : PageElementCell}
    (f : A → CachedCellData X cell) (value : A) : X.cellData cell := (f value).value

-- ALIGN: CHARTER-HOM-LEFT-INVERSE.
theorem homLeftInverse {A : Type} {X : Atlas} {cell : PageElementCell}
    (f : A → X.cellData cell) (code : X.cellData cell → Nat) (value : A) :
    homFromValue (homToValue f code) value = f value := rfl

-- ALIGN: CHARTER-HOM-RIGHT-INVERSE.
theorem homRightInverse {A : Type} {X : Atlas} {cell : PageElementCell}
    (f : A → CachedCellData X cell) (code : X.cellData cell → Nat)
    (canonical : ∀ value, code (f value).value = (f value).code) (value : A) :
    homToValue (homFromValue f) code value = f value := by
  simp only [homToValue, homFromValue, canonical]

-- ALIGN: CHARTER-HOM-NATURALITY-LEFT.
theorem homNaturalityLeft {A B : Type} {X : Atlas} {cell : PageElementCell}
    (before : A → B) (f : B → X.cellData cell) (code : X.cellData cell → Nat) (value : A) :
    homToValue (f ∘ before) code value = homToValue f code (before value) := rfl

-- ALIGN: CHARTER-HOM-NATURALITY-RIGHT.
theorem homNaturalityRight {A : Type} {X Y : Atlas} {source target : PageElementCell}
    (f : A → X.cellData source) (after : X.cellData source → Y.cellData target)
    (middleCode : X.cellData source → Nat) (targetCode : Y.cellData target → Nat) (value : A) :
    homToValue (after ∘ f) targetCode value = mapCellData after targetCode (homToValue f middleCode value) := rfl

/-- At a genuine cell the runtime wrapper and its invariant are exactly the
covered subtype used by the written Charter definition. -/
noncomputable def cellSemanticsEquiv (X : Atlas) (source : X.toSemantics.El) :
    CertifiedCellData X ((FolioData.ValidElement.fromFinite X.pages).obj source) ≃
      Datra.Semantics.coveredDom X.toSemantics source where
  toFun datum := ⟨datum.val.value, (X.covered_interpretation source datum.val.value).mp datum.property⟩
  invFun datum := ⟨⟨datum.val⟩, (X.covered_interpretation source datum.val).mpr datum.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def chartCellSemanticsEquiv (X : Atlas) (source : X.toSemantics.El) :
    (chartAtlas X).toSemantics.Da.obj source ≃ Datra.Semantics.coveredDom X.toSemantics source :=
  (indexedCellEquiv X ((FolioData.ValidElement.fromFinite X.pages).obj source)).trans
    (cellSemanticsEquiv X source)

noncomputable def interpretationHom (X : Atlas) :
    (chartAtlas X).toSemantics ⟶ Datra.Semantics.chartAtlas X.toSemantics where
  Pa := 𝟭 _
  Da :=
    { app := fun source => (chartCellSemanticsEquiv X source).toEmbedding
      naturality := by
        intro source target arrow
        apply Function.Embedding.ext
        intro datum
        apply Subtype.ext
        change (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
          ((FolioData.ValidElement.fromFinite X.pages).map arrow))).map datum.val.value =
          (X.data.action.normalizedMap ((FolioData.ValidElement.fromFinite X.pages).map arrow)).map
            datum.val.value
        rw [AtlasAction.normalizedMap_normalizeArrow] }

noncomputable def interpretationInv (X : Atlas) :
    Datra.Semantics.chartAtlas X.toSemantics ⟶ (chartAtlas X).toSemantics where
  Pa := 𝟭 _
  Da :=
    { app := fun source => (chartCellSemanticsEquiv X source).symm.toEmbedding
      naturality := by
        intro source target arrow
        apply Function.Embedding.ext
        intro datum
        apply Subtype.ext
        apply CellData.ext
        change (X.data.action.normalizedMap ((FolioData.ValidElement.fromFinite X.pages).map arrow)).map
            datum.val =
          (X.data.action.normalizedMap (FolioData.ValidElement.normalizeArrow
            ((FolioData.ValidElement.fromFinite X.pages).map arrow))).map datum.val
        rw [AtlasAction.normalizedMap_normalizeArrow] }

noncomputable def interpretationIso (X : Atlas) :
    (chartAtlas X).toSemantics ≅ Datra.Semantics.chartAtlas X.toSemantics where
  hom := interpretationHom X
  inv := interpretationInv X
  hom_inv_id := by
    apply Datra.Semantics.AtlHom.ext _ _ rfl
    rfl
  inv_hom_id := by
    apply Datra.Semantics.AtlHom.ext _ _ rfl
    rfl

/-- The executable cached Atlas realizes the written covered-subtype Atlas. -/
-- ALIGN: CHARTER-ATLAS-INTERPRETATION.
noncomputable def cachedInterpretationIso (X : Atlas) :
    (dataConstruction.constructAtlasData X).toSemantics ≅ Datra.Semantics.chartAtlas X.toSemantics :=
  (cachedAtlasIso X).trans (interpretationIso X)

theorem cachedCounitMorphism_page (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (source : X.toSemantics.El) :
    (cachedCounitMorphism X backward leftInverse).toSemantics.Pa.obj source = source := by
  apply FolioData.ValidElement.fromFinite_injective X.pages
  change (FolioData.ValidElement.fromFinite X.pages).obj
    (X.pages.toSemantics.collapseElements.obj
      ((FolioData.ValidElement.elementsEquivalence X.pages).functor.obj
        (((FolioData.ValidElement.fromFinite X.pages).obj source).normalize.normalize))) = _
  simp only [FolioData.ValidElement.fromFinite_collapse,
    FolioData.ValidElement.normalize_fromFinite]

/-- Forgetting the cached carrier in the assembled action is exactly the
written counit, after the proved cached-carrier interpretation. -/
-- ALIGN: CHARTER-COUNIT-ALLOCATED-INTERPRETATION.
theorem cachedCounitMorphism_interpretation (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedCounitMorphism X backward leftInverse).toSemantics =
      (cachedInterpretationIso X).hom ≫ Datra.Semantics.chartCounit X.toSemantics := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (cachedCounitMorphism_page X backward leftInverse)
  · intro source
    apply Atlas.fromSemanticData_injective X
    change Atlas.fromSemanticData X
      (Atlas.mapSemanticData (Atlas.Morphism.finiteSemantics
        (.primitive (cachedCounitMorphism X backward leftInverse))) source) = _
    rw [Atlas.Morphism.mapData_interpretation]
    change (⟨((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize.normalize,
      source.2.val.value⟩ : X.DataElement) =
      ⟨(FolioData.ValidElement.fromFinite X.pages).obj source.1, source.2.val.value⟩
    apply Sigma.ext
    · exact ((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize_idempotent.trans
        (FolioData.ValidElement.normalize_fromFinite X.pages source.1)
    · rfl

-- ALIGN: CHARTER-COUNIT-ARROW.
theorem cachedCounit_interpretation (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell →
      Option (IndexedCachedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (cachedCounit X backward leftInverse).toSemantics.val =
      (cachedInterpretationIso X).hom ≫ Datra.Semantics.chartCounit X.toSemantics := by
  change (cachedCounitOrdered X backward leftInverse).underlying.hom.finiteSemantics = _
  rw [Atlas.Hom.finiteSemantics_materialize]
  exact cachedCounitMorphism_interpretation X backward leftInverse

-- ALIGN: CHARTER-LOWER-INTERPRETATION.
theorem cachedLower_interpretation {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) :
    (cachedLower backward leftInverse arrow).toSemantics.val =
      arrow.transversal.toSemantics.val ≫ (cachedInterpretationIso Y).hom ≫
        Datra.Semantics.chartCounit Y.toSemantics := by
  rw [cachedLower, Atlas.Transversal.toSemantics_comp]
  change arrow.transversal.toSemantics.val ≫ (cachedCounit Y backward leftInverse).toSemantics.val = _
  rw [cachedCounit_interpretation]

/-- Carry the cached allocation identification into the transversal category. -/
noncomputable def cachedInterpretationTransversalIso (X : Atlas) :
    (WideSubcategory.mk (cachedAtlas X).toSemantics : Datra.Semantics.AtlTrav) ≅
      WideSubcategory.mk (Datra.Semantics.chartAtlas X.toSemantics) where
  hom := ⟨(cachedInterpretationIso X).hom, ⟨⟨Function.injective_id, fun _ _ h => h⟩,
    fun _ => Datra.Semantics.chart_all_covered X.toSemantics _ _⟩⟩
  inv := ⟨(cachedInterpretationIso X).inv, ⟨⟨Function.injective_id, fun _ _ h => h⟩,
    fun _ => Datra.Semantics.atlasMap_all_covered (cachedAtlasMap X).isAtlasMap _ _⟩⟩
  hom_inv_id := Subtype.ext (cachedInterpretationIso X).hom_inv_id
  inv_hom_id := Subtype.ext (cachedInterpretationIso X).inv_hom_id

/-- The written hom equivalence transported to the actual allocated cached
object, rather than only its uncached covered-subtype model. -/
noncomputable def cachedCartographyHomEquiv {X : Atlas} (value : AtlasMap X) (Y : Atlas) :
    ((WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶ WideSubcategory.mk Y.toSemantics) ≃
      ((WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶ WideSubcategory.mk (cachedAtlas Y).toSemantics) :=
  let original := Datra.Semantics.chartHomEquiv value.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
  original.trans ((Iso.refl _).homCongr (cachedInterpretationTransversalIso Y).symm)

-- ALIGN: CHARTER-HOM-EQUIV-FROM.
theorem cachedCartographyHomEquiv_from {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) :
    (cachedCartographyHomEquiv value Y).symm arrow.transversal.toSemantics =
      (cachedLower backward leftInverse arrow).toSemantics := by
  apply Subtype.ext
  rw [cachedLower_interpretation]
  change (𝟙 _ ≫ arrow.transversal.toSemantics.val ≫ (cachedInterpretationIso Y).hom) ≫
    Datra.Semantics.chartCounit Y.toSemantics = _
  simp only [Category.id_comp, Category.assoc]

-- ALIGN: CHARTER-LOWER-FULL-SUBCATEGORY.
theorem cachedLower_subcategory {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell →
      Option (IndexedCachedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (arrow : AtlasTransversalMap X (cachedAtlas Y)) :
    (cachedLower backward leftInverse arrow).toSemantics =
      (cachedCartographyHomEquiv value Y).symm
        (Datra.Semantics.AtlTravMapInc.map (arrow.toSemantics value (cachedAtlasMap Y))) :=
  (cachedCartographyHomEquiv_from value backward leftInverse arrow).symm

noncomputable def interpretationTransversalIso (X : Atlas) :
    (WideSubcategory.mk (chartAtlas X).toSemantics : Datra.Semantics.AtlTrav) ≅
      WideSubcategory.mk (Datra.Semantics.chartAtlas X.toSemantics) where
  hom := ⟨interpretationHom X, ⟨⟨Function.injective_id, fun _ _ h => h⟩,
    fun _ => Datra.Semantics.chart_all_covered X.toSemantics _ _⟩⟩
  inv := ⟨interpretationInv X, ⟨⟨Function.injective_id, fun _ _ h => h⟩,
    fun _ => Datra.Semantics.atlasMap_all_covered (chartAtlasMap X).isAtlasMap _ _⟩⟩
  hom_inv_id := Subtype.ext (interpretationIso X).hom_inv_id
  inv_hom_id := Subtype.ext (interpretationIso X).inv_hom_id

-- ALIGN: CHARTER-MAP-INTERPRETATION.
theorem chartMap_interpretation {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (chartTransversal f backward leftInverse).toSemantics.val =
      interpretationHom X ≫ Datra.Semantics.chartMap f.toSemantics ≫ interpretationInv Y := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (chartHom_page f backward leftInverse)
  · intro source
    apply Atlas.fromSemanticData_injective (chartAtlas Y)
    apply forgetData_injective Y
    change forgetData (Atlas.fromSemanticData (chartAtlas Y)
      (Atlas.mapSemanticData (chartHom f backward leftInverse).finiteSemantics source)) = _
    rw [Atlas.Hom.mapData_interpretation, chartHom_mapData]
    change f.underlying.underlying.hom.mapData
        (Atlas.fromSemanticData X ⟨source.1, source.2.val.value⟩) =
      Atlas.fromSemanticData Y
        (Atlas.mapSemanticData f.underlying.underlying.hom.finiteSemantics ⟨source.1, source.2.val.value⟩)
    exact (f.underlying.underlying.hom.mapData_interpretation _).symm

theorem chartCounit_interpretation (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (chartCounit X backward leftInverse).toSemantics.val =
      interpretationHom X ≫ Datra.Semantics.chartCounit X.toSemantics := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (counitHom_page X backward leftInverse)
  · intro source
    apply Atlas.fromSemanticData_injective X
    change Atlas.fromSemanticData X
      (Atlas.mapSemanticData (counitHom X backward leftInverse).finiteSemantics source) = _
    rw [Atlas.Hom.mapData_interpretation]
    change (⟨((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize.normalize,
      source.2.val.value⟩ : X.DataElement) =
      ⟨(FolioData.ValidElement.fromFinite X.pages).obj source.1, source.2.val.value⟩
    apply Sigma.ext
    · exact ((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize_idempotent.trans
        (FolioData.ValidElement.normalize_fromFinite X.pages source.1)
    · rfl

theorem chartUnit_interpretation {X : Atlas} (value : AtlasMap X) :
    (chartUnit value).toSemantics.val =
      (Datra.Semantics.chartLift (A := value.toTransversalSemantics) (𝟙 _)).val ≫ interpretationInv X := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (unitHom_page value)
  · intro source
    apply Atlas.fromSemanticData_injective (chartAtlas X)
    apply forgetData_injective X
    change forgetData (Atlas.fromSemanticData (chartAtlas X)
      (Atlas.mapSemanticData (unitHom value).finiteSemantics source)) = _
    rw [Atlas.Hom.mapData_interpretation]
    change (⟨((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize.normalize,
      source.2⟩ : X.DataElement) = ⟨(FolioData.ValidElement.fromFinite X.pages).obj source.1, source.2⟩
    apply Sigma.ext
    · exact ((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize_idempotent.trans
        (FolioData.ValidElement.normalize_fromFinite X.pages source.1)
    · rfl

-- ALIGN: CHARTER-UNIT-INTERPRETATION.
theorem cachedUnit_interpretation {X : Atlas} (value : AtlasMap X) :
    (cachedUnit value).toSemantics.val =
      (Datra.Semantics.chartLift (A := value.toTransversalSemantics) (𝟙 _)).val ≫
        (cachedInterpretationIso X).inv := by
  apply Atlas.semanticHom_ext
  · exact CategoryTheory.Functor.ext (cachedUnitHom_page value)
  · intro source
    apply Atlas.fromSemanticData_injective (cachedAtlas X)
    apply forgetCachedData_injective X
    change forgetCachedData (Atlas.fromSemanticData (cachedAtlas X)
      (Atlas.mapSemanticData (cachedUnitHom value).finiteSemantics source)) = _
    rw [Atlas.Hom.mapData_interpretation]
    change (⟨((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize.normalize,
      source.2⟩ : X.DataElement) = ⟨(FolioData.ValidElement.fromFinite X.pages).obj source.1, source.2⟩
    apply Sigma.ext
    · exact ((FolioData.ValidElement.fromFinite X.pages).obj source.1).normalize_idempotent.trans
        (FolioData.ValidElement.normalize_fromFinite X.pages source.1)
    · rfl

theorem semanticLift_factor {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    (Datra.Semantics.chartLift (A := value.toTransversalSemantics) (𝟙 _)).val ≫
        Datra.Semantics.chartMap f.toSemantics =
      (Datra.Semantics.chartLift (A := value.toTransversalSemantics) f.toSemantics).val := by
  apply Datra.Semantics.AtlHom.ext _ _ rfl
  rfl

-- ALIGN: CHARTER-LIFT-INTERPRETATION.
theorem chartLift_interpretation {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    (liftTransversal value f).toSemantics.val =
      (Datra.Semantics.chartLift (A := value.toTransversalSemantics) f.toSemantics).val ≫ interpretationInv Y := by
  rw [liftTransversal, Atlas.Transversal.toSemantics_comp]
  change (chartUnit value).toSemantics.val ≫ (chartTransversal f _ _).toSemantics.val = _
  rw [chartUnit_interpretation, chartMap_interpretation]
  have cancel : interpretationInv X ≫ interpretationHom X = 𝟙 _ := (interpretationIso X).inv_hom_id
  simp only [Category.assoc]
  rw [← Category.assoc (interpretationInv X) (interpretationHom X), cancel, Category.id_comp]
  rw [← Category.assoc, semanticLift_factor]

theorem chartLower_interpretation {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : Atlas.Transversal X (chartAtlas Y)) :
    (lowerTransversal backward leftInverse f).toSemantics.val =
      f.toSemantics.val ≫ interpretationHom Y ≫ Datra.Semantics.chartCounit Y.toSemantics := by
  rw [lowerTransversal, Atlas.Transversal.toSemantics_comp]
  change f.toSemantics.val ≫ (chartCounit Y backward leftInverse).toSemantics.val = _
  rw [chartCounit_interpretation]

theorem chartLift_semantics {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    (liftTransversal value f).toSemantics =
      Datra.Semantics.AtlTravMapInc.map
        (Datra.Semantics.chartHomEquiv value.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
          f.toSemantics) ≫ (interpretationTransversalIso Y).inv :=
  Subtype.ext (chartLift_interpretation value f)

theorem chartMap_semantics {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (chartTransversal f backward leftInverse).toSemantics =
      (interpretationTransversalIso X).hom ≫ Datra.Semantics.AtlTravMapInc.map
        (Datra.Semantics.Chr.map f.toSemantics) ≫ (interpretationTransversalIso Y).inv :=
  Subtype.ext (chartMap_interpretation f backward leftInverse)

-- ALIGN: CHARTER-ARROW-IDENTITY.
theorem chartMap_identity (X : Atlas)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (chartTransversal (.identity : Atlas.Transversal X X) backward leftInverse).toSemantics =
      𝟙 (WideSubcategory.mk (chartAtlas X).toSemantics : Datra.Semantics.AtlTrav) := by
  rw [chartMap_semantics, Atlas.Transversal.toSemantics_identity,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  change (interpretationTransversalIso X).hom ≫ 𝟙 _ ≫ (interpretationTransversalIso X).inv = _
  simp only [Category.id_comp]
  exact (interpretationTransversalIso X).hom_inv_id

-- ALIGN: CHARTER-ARROW-COMPOSITION.
theorem chartMap_composition {X Y Z : Atlas} (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (backwardX : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverseX : ∀ source datum, backwardX source datum.val.value = some datum)
    (backwardY : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverseY : ∀ source datum, backwardY source datum.val.value = some datum) :
    (chartTransversal (Atlas.Transversal.comp second first) backwardX leftInverseX).toSemantics =
      (chartTransversal first backwardX leftInverseX).toSemantics ≫
        (chartTransversal second backwardY leftInverseY).toSemantics := by
  rw [chartMap_semantics, Atlas.Transversal.toSemantics_comp, Functor.map_comp, Functor.map_comp,
    chartMap_semantics, chartMap_semantics]
  simp only [Category.assoc]
  rw [← Category.assoc (interpretationTransversalIso Y).inv (interpretationTransversalIso Y).hom,
    (interpretationTransversalIso Y).inv_hom_id, Category.id_comp]

theorem chartLower_semantics {X Y : Atlas}
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : Atlas.Transversal X (chartAtlas Y)) :
    (lowerTransversal backward leftInverse f).toSemantics =
      f.toSemantics ≫ (interpretationTransversalIso Y).hom ≫
        Datra.Semantics.chartCounitTrav (WideSubcategory.mk Y.toSemantics) :=
  Subtype.ext (chartLower_interpretation backward leftInverse f)

/-- The hom correspondence is an equivalence after interpretation. Its laws
do not identify arbitrary off-image behavior of executable partial inverses. -/
-- ALIGN: CHARTER-HOM-LEFT-INVERSE-FULL.
theorem chartLower_chartLift {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y)
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (lowerTransversal backward leftInverse (liftTransversal value f)).toSemantics = f.toSemantics := by
  rw [chartLower_semantics, chartLift_semantics]
  simp only [Category.assoc]
  rw [← Category.assoc (interpretationTransversalIso Y).inv (interpretationTransversalIso Y).hom,
    (interpretationTransversalIso Y).inv_hom_id, Category.id_comp]
  exact (Datra.Semantics.chartHomEquiv value.toTransversalSemantics
    (WideSubcategory.mk Y.toSemantics)).left_inv f.toSemantics

-- ALIGN: CHARTER-HOM-RIGHT-INVERSE-FULL.
theorem chartLift_chartLower {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : Atlas.Transversal X (chartAtlas Y)) :
    (liftTransversal value (lowerTransversal backward leftInverse f)).toSemantics = f.toSemantics := by
  rw [chartLift_semantics, chartLower_semantics]
  let g : value.toTransversalSemantics ⟶ Datra.Semantics.Chr.obj (WideSubcategory.mk Y.toSemantics) :=
    (f.toSemantics ≫ (interpretationTransversalIso Y).hom :
      (WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶
        WideSubcategory.mk (Datra.Semantics.chartAtlas Y.toSemantics))
  have inverse := (Datra.Semantics.chartHomEquiv value.toTransversalSemantics
    (WideSubcategory.mk Y.toSemantics)).right_inv g
  change Datra.Semantics.chartHomEquiv value.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
    (g ≫ Datra.Semantics.chartCounitTrav _) = g at inverse
  rw [← Category.assoc f.toSemantics (interpretationTransversalIso Y).hom, inverse]
  change (f.toSemantics ≫ (interpretationTransversalIso Y).hom) ≫ (interpretationTransversalIso Y).inv = _
  rw [Category.assoc, (interpretationTransversalIso Y).hom_inv_id, Category.comp_id]

-- ALIGN: CHARTER-HOM-NATURALITY-LEFT-FULL.
theorem chartLift_naturality_left {A X Y : Atlas} (sourceMap : AtlasMap A) (middleMap : AtlasMap X)
    (before : Atlas.Transversal A X) (f : Atlas.Transversal X Y) :
    (liftTransversal sourceMap (Atlas.Transversal.comp f before)).toSemantics =
      before.toSemantics ≫ (liftTransversal middleMap f).toSemantics := by
  rw [chartLift_semantics, Atlas.Transversal.toSemantics_comp, chartLift_semantics]
  let beforeMap : sourceMap.toTransversalSemantics ⟶ middleMap.toTransversalSemantics := before.toSemantics
  have natural := congrArg (fun arrow => Datra.Semantics.AtlTravMapInc.map arrow)
    (Datra.Semantics.chartHomEquiv_naturality_left beforeMap f.toSemantics)
  change Datra.Semantics.AtlTravMapInc.map
      (Datra.Semantics.chartHomEquiv sourceMap.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
        (before.toSemantics ≫ f.toSemantics)) =
    before.toSemantics ≫ Datra.Semantics.AtlTravMapInc.map
      (Datra.Semantics.chartHomEquiv middleMap.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
        f.toSemantics) at natural
  rw [natural, Category.assoc]

-- ALIGN: CHARTER-HOM-NATURALITY-RIGHT-FULL.
theorem chartLift_naturality_right {X Y Z : Atlas} (sourceMap : AtlasMap X)
    (first : Atlas.Transversal X Y) (second : Atlas.Transversal Y Z)
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    (liftTransversal sourceMap (Atlas.Transversal.comp second first)).toSemantics =
      (liftTransversal sourceMap first).toSemantics ≫ (chartTransversal second backward leftInverse).toSemantics := by
  rw [chartLift_semantics, Atlas.Transversal.toSemantics_comp, chartLift_semantics, chartMap_semantics,
    Datra.Semantics.chartHomEquiv_naturality_right, Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (interpretationTransversalIso Y).inv (interpretationTransversalIso Y).hom,
    (interpretationTransversalIso Y).inv_hom_id, Category.id_comp]

/-- The written hom equivalence, transported to the executable Charter object.
The following equations identify its two operations with executable lift and
lower whenever the required inverse evidence is supplied. -/
noncomputable def cartographyHomEquiv {X : Atlas} (value : AtlasMap X) (Y : Atlas) :
    ((WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶ WideSubcategory.mk Y.toSemantics) ≃
      ((WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶ WideSubcategory.mk (chartAtlas Y).toSemantics) :=
  let original :
      ((WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶ WideSubcategory.mk Y.toSemantics) ≃
        ((WideSubcategory.mk X.toSemantics : Datra.Semantics.AtlTrav) ⟶
          WideSubcategory.mk (Datra.Semantics.chartAtlas Y.toSemantics)) :=
    Datra.Semantics.chartHomEquiv value.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
  original.trans ((Iso.refl _).homCongr (interpretationTransversalIso Y).symm)

-- ALIGN: CHARTER-HOM-EQUIV-TO.
theorem cartographyHomEquiv_to {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    cartographyHomEquiv value Y f.toSemantics = (liftTransversal value f).toSemantics := by
  rw [chartLift_semantics]
  change 𝟙 _ ≫ Datra.Semantics.AtlTravMapInc.map
      (Datra.Semantics.chartHomEquiv value.toTransversalSemantics (WideSubcategory.mk Y.toSemantics)
        f.toSemantics) ≫ (interpretationTransversalIso Y).inv = _
  rw [Category.id_comp]

theorem cartographyHomEquiv_from {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : Atlas.Transversal X (chartAtlas Y)) :
    (cartographyHomEquiv value Y).symm f.toSemantics = (lowerTransversal backward leftInverse f).toSemantics := by
  rw [chartLower_semantics]
  change (𝟙 _ ≫ f.toSemantics ≫ (interpretationTransversalIso Y).hom) ≫
    Datra.Semantics.chartCounitTrav _ = _
  rw [Category.id_comp, Category.assoc]
  rfl

/-- Forgetting only the full-subcategory wrapper recovers the proved arrow
interpretation; the wrapper does not discard the stored executable inverse. -/
-- ALIGN: CHARTER-MAP-FULL-SUBCATEGORY.
theorem chartMap_subcategory {X Y : Atlas} (f : Atlas.Transversal X Y)
    (backward : (source : X.Element) → X.cellData source.val.cell → Option (IndexedCellData X source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum) :
    Datra.Semantics.AtlTravMapInc.map
        ((chartMap f backward leftInverse).toSemantics (chartAtlasMap X) (chartAtlasMap Y)) =
      (interpretationTransversalIso X).hom ≫
        Datra.Semantics.AtlTravMapInc.map (Datra.Semantics.Chr.map f.toSemantics) ≫
          (interpretationTransversalIso Y).inv :=
  chartMap_semantics f backward leftInverse

-- ALIGN: CHARTER-LIFT-FULL-SUBCATEGORY.
theorem chartLift_subcategory {X Y : Atlas} (value : AtlasMap X) (f : Atlas.Transversal X Y) :
    Datra.Semantics.AtlTravMapInc.map ((chartLift value f).toSemantics value (chartAtlasMap Y)) =
      cartographyHomEquiv value Y f.toSemantics :=
  (cartographyHomEquiv_to value f).symm

theorem chartLower_subcategory {X Y : Atlas} (value : AtlasMap X)
    (backward : (source : Y.Element) → Y.cellData source.val.cell → Option (IndexedCellData Y source.val.cell))
    (leftInverse : ∀ source datum, backward source datum.val.value = some datum)
    (f : AtlasTransversalMap X (chartAtlas Y)) :
    (chartLower backward leftInverse f).toSemantics =
      (cartographyHomEquiv value Y).symm
        (Datra.Semantics.AtlTravMapInc.map (f.toSemantics value (chartAtlasMap Y))) :=
  (cartographyHomEquiv_from value backward leftInverse f.transversal).symm

-- ALIGN: CHARTER-COUNIT-INTERPRETATION.
theorem cachedCounitInsertion_interpretation (X : Atlas) (source : X.toSemantics.El)
    (backward : X.toSemantics.Da.obj source →
      Option (CertifiedCachedCellData X ((FolioData.ValidElement.fromFinite X.pages).obj source)))
    (leftInverse : ∀ datum, backward datum.val.value = some datum) :
    (cachedCounitInsertion backward leftInverse).toSemantics =
      (cachedCellEquiv X ((FolioData.ValidElement.fromFinite X.pages).obj source)).toEmbedding.trans
        ((cellSemanticsEquiv X source).toEmbedding.trans
          ((Datra.Semantics.chartCounit X.toSemantics).Da.app source)) := by
  apply Function.Embedding.ext
  intro datum
  rfl

end Datra.Executable.Charter
