import Executable.Atlas.Merge.TraceChain

namespace Datra.Executable.AtlasMerge
open CategoryTheory

inductive Side where
  | left
  | right
  deriving DecidableEq

/-- The runtime tags retain the member's origin rank and the phantom merge
cell. Membership is an additional invariant, not a property of arbitrary tags. -/
inductive Datum (_cell : PageElementCell) where
  | left (valueRank : Nat)
  | right (valueRank : Nat)
  deriving DecidableEq

-- ALIGN: MERGE-DATUM-SIDE.
def datumSide {cell : PageElementCell} : Datum cell → Side
  | .left _ => .left
  | .right _ => .right

-- ALIGN: MERGE-DATUM-RANK.
def datumRank {cell : PageElementCell} : Datum cell → Nat
  | .left n => 2 * n
  | .right n => 2 * n + 1

def retag {source target : PageElementCell} : Datum source → Datum target
  | .left n => .left n
  | .right n => .right n

def decode (cell : PageElementCell) (n : Nat) : Datum cell :=
  if n % 2 = 0 then .left (n / 2) else .right (n / 2)

-- ALIGN: MERGE-DATUM-DECODE.
@[simp] theorem decode_rank {cell : PageElementCell} (datum : Datum cell) :
    decode cell (datumRank datum) = datum := by
  cases datum <;> simp [decode, datumRank, Nat.add_div]

-- ALIGN: MERGE-DATUM-ENCODE.
@[simp] theorem rank_decode (cell : PageElementCell) (n : Nat) :
    datumRank (decode cell n) = n := by
  unfold decode
  split <;> simp only [datumRank] <;> omega

theorem datumRank_injective (cell : PageElementCell) : Function.Injective (@datumRank cell) := by
  intro a b same
  have := congrArg (decode cell) same
  simpa using this

-- ALIGN: MERGE-DATUM-RETAG-RANK.
@[simp] theorem retag_rank {source target : PageElementCell} (datum : Datum source) :
    datumRank (retag (target := target) datum) = datumRank datum := by cases datum <;> rfl

@[simp] theorem retag_retag {a b c : PageElementCell} (datum : Datum a) :
    retag (source := b) (target := c) (retag datum) = retag datum := by cases datum <;> rfl

@[simp] theorem retag_self {cell : PageElementCell} (datum : Datum cell) : retag datum = datum := by
  cases datum <;> rfl

-- ALIGN: MERGE-DATUM-RETAG-ROUNDTRIP.
theorem retag_roundtrip {source middle : PageElementCell} (datum : Datum source) :
    retag (retag (target := middle) datum) = datum := by
  rw [retag_retag, retag_self]

/-- The three successful branches of the runtime merge cell resolver. The
folio bridge must establish which branch a valid merge occurrence selects. -/
inductive SourceCell (X Y : Atlas) where
  | origin
  | left (source : X.Element)
  | right (source : Y.Element)

-- ALIGN: MERGE-SOURCE-CELL-MEMBERSHIP.
def contains {X Y : Atlas} (source : SourceCell X Y) {cell : PageElementCell} : Datum cell → Bool :=
  match source with
  | .origin => fun
      | .left n => X.extentContainsRank n
      | .right n => Y.extentContainsRank n
  | .left x => fun
      | .left n => X.cellContainsRank x n
      | .right _ => false
  | .right y => fun
      | .left _ => false
      | .right n => Y.cellContainsRank y n

-- ALIGN: MERGE-SOURCE-CELL-MEMBERSHIP-RETAG.
@[simp] theorem contains_retag {X Y : Atlas} (source : SourceCell X Y) {a b : PageElementCell}
    (datum : Datum a) : contains source (retag (target := b) datum) = contains source datum := by
  cases source <;> cases datum <;> rfl

/-- Decode the parity rank and retain it exactly when the supplied cell
membership predicate accepts it. -/
-- ALIGN: MERGE-DATUM-LOOKUP.
def lookupDatum {cell : PageElementCell} (accepts : Datum cell → Bool) (n : Nat) : Option (Datum cell) :=
  if accepts (decode cell n) then some (decode cell n) else none

-- ALIGN: MERGE-DATUM-LOOKUP-ROUNDTRIP.
theorem lookupDatum_roundtrip {cell : PageElementCell} (accepts : Datum cell → Bool)
    (datum : Datum cell) (valid : accepts datum = true) :
    lookupDatum accepts (datumRank datum) = some datum := by
  simp [lookupDatum, valid]

-- ALIGN: MERGE-UNRANK-SOUND.
-- ALIGN: MERGE-DATUM-LOOKUP-SOUND.
theorem lookupDatum_sound {cell : PageElementCell} (accepts : Datum cell → Bool)
    (n : Nat) (datum : Datum cell) (found : lookupDatum accepts n = some datum) :
    accepts datum = true ∧ datumRank datum = n := by
  unfold lookupDatum at found
  split at found
  · rename_i valid
    cases Option.some.inj found
    exact ⟨valid, rank_decode cell n⟩
  · contradiction

/-- The erased Haskell refinement is the subtype of datums accepted by the
selected cell predicate. -/
abbrev AcceptedDatum {cell : PageElementCell} (accepts : Datum cell → Bool) :=
  {datum : Datum cell // accepts datum = true}

-- ALIGN: MERGE-DOMINION-ROUNDTRIP.
-- ALIGN: MERGE-ACCEPTED-DOMINION.
def lookupDominion {cell : PageElementCell} (accepts : Datum cell → Bool) :
    Dominion (AcceptedDatum accepts) where
  rank datum := datumRank datum.val
  unrank n := (lookupDatum accepts n).attach.map
    (fun datum => ⟨datum.val, (lookupDatum_sound accepts n datum.val datum.property).1⟩)
  coherence datum := by
    rw [Option.attach_eq_some _ ⟨datum.val, lookupDatum_roundtrip accepts datum.val datum.property⟩]
    rfl

theorem lookupDominion_unrank {cell : PageElementCell} (accepts : Datum cell → Bool)
    (n : Nat) : ((lookupDominion accepts).unrank n).map Subtype.val = lookupDatum accepts n := by
  simp [lookupDominion, Option.map_map]

-- ALIGN: MERGE-DATA-PREIMAGE.
def preimageDatum {source target : PageElementCell} (accepts : Datum source → Bool)
    (datum : Datum target) : Option (Datum source) :=
  if accepts (retag datum) then some (retag datum) else none

-- ALIGN: MERGE-DATA-PREIMAGE-ROUNDTRIP.
theorem preimageDatum_roundtrip {source target : PageElementCell} (accepts : Datum source → Bool)
    (datum : Datum source) (valid : accepts datum = true) :
    preimageDatum accepts (retag (target := target) datum) = some datum := by
  simp [preimageDatum, valid]

-- ALIGN: MERGE-DATA-MEMBERSHIP-MAP.
def mapDatum {source target : PageElementCell}
    (sourceContains : Datum source → Bool) (targetContains : Datum target → Bool)
    (preserves : ∀ datum, sourceContains datum = true → targetContains (retag datum) = true)
    (datum : AcceptedDatum sourceContains) : AcceptedDatum targetContains :=
  ⟨retag datum.val, preserves datum.val datum.property⟩

-- ALIGN: MERGE-ACCEPTED-INSERTION.
def acceptedInsertion {source target : PageElementCell}
    (sourceContains : Datum source → Bool) (targetContains : Datum target → Bool)
    (preserves : ∀ datum, sourceContains datum = true → targetContains (retag datum) = true) :
    DomanialInsertion (AcceptedDatum sourceContains) (AcceptedDatum targetContains) where
  map := mapDatum sourceContains targetContains preserves
  preimage datum :=
    if valid : sourceContains (retag (target := source) datum.val) = true then
      some ⟨retag datum.val, valid⟩
    else none
  leftInverse datum := by simp [mapDatum, datum.property]

-- ALIGN: MERGE-ACCEPTED-INSERTION-PREIMAGE.
theorem acceptedInsertion_preimage {source target : PageElementCell}
    (sourceContains : Datum source → Bool) (targetContains : Datum target → Bool)
    (preserves : ∀ datum, sourceContains datum = true → targetContains (retag datum) = true)
    (datum : AcceptedDatum targetContains) :
    ((acceptedInsertion sourceContains targetContains preserves).preimage datum).map Subtype.val =
      preimageDatum sourceContains datum.val := by
  unfold acceptedInsertion preimageDatum
  split <;> simp_all

abbrev CertifiedDatum {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :=
  AcceptedDatum (contains source : Datum cell → Bool)

def dominionAt {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :
    Dominion (CertifiedDatum source cell) := lookupDominion (contains source)

/-- Component arrows either remain in that component or enter the fresh
origin. This relation records the data action's required transport evidence. -/
inductive Transport {X Y : Atlas} : SourceCell X Y → SourceCell X Y → Prop
  | origin : Transport .origin .origin
  | leftOrigin (source : X.Element) : Transport (.left source) .origin
  | rightOrigin (source : Y.Element) : Transport (.right source) .origin
  | left {source target : X.Element} (arrow : source ⟶ target) : Transport (.left source) (.left target)
  | right {source target : Y.Element} (arrow : source ⟶ target) : Transport (.right source) (.right target)

-- ALIGN: MERGE-SOURCE-CELL-TRANSPORT.
def sourceTransport {X Y : Atlas} : SourceCell X Y → SourceCell X Y → Prop
  | _, .origin => True
  | .left source, .left target => source.val.precedes target.val ∧ source.val.transported target.val
  | .right source, .right target => source.val.precedes target.val ∧ source.val.transported target.val
  | _, _ => False

theorem sourceTransport_iff {X Y : Atlas} (source target : SourceCell X Y) :
    sourceTransport source target ↔ Transport source target := by
  cases source <;> cases target <;> simp only [sourceTransport]
  · exact ⟨fun _ => .origin, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => by cases h⟩
  · exact ⟨False.elim, fun h => by cases h⟩
  · exact ⟨fun _ => .leftOrigin _, fun _ => trivial⟩
  · exact ⟨fun h => .left ⟨h.1, h.2⟩, fun h => by cases h with | left arrow => exact ⟨arrow.precedes, arrow.transported⟩⟩
  · exact ⟨False.elim, fun h => by cases h⟩
  · exact ⟨fun _ => .rightOrigin _, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => by cases h⟩
  · exact ⟨fun h => .right ⟨h.1, h.2⟩, fun h => by cases h with | right arrow => exact ⟨arrow.precedes, arrow.transported⟩⟩

theorem contains_transport {X Y : Atlas} {source target : SourceCell X Y}
    (arrow : Transport source target) {cell : PageElementCell} (datum : Datum cell)
    (valid : contains source datum = true) : contains target datum = true := by
  cases arrow with
  | origin => exact valid
  | leftOrigin x =>
    cases datum with
    | left n => exact X.cellContainsRank_inExtent x n valid
    | right n => contradiction
  | rightOrigin y =>
    cases datum with
    | left n => contradiction
    | right n => exact Y.cellContainsRank_inExtent y n valid
  | left f =>
    cases datum with
    | left n => exact X.cellContainsRank_preserved f n valid
    | right n => contradiction
  | right f =>
    cases datum with
    | left n => contradiction
    | right n => exact Y.cellContainsRank_preserved f n valid

-- ALIGN: MERGE-SOURCE-CELL-MEMBERSHIP-PRESERVED.
theorem contains_transport_retag {X Y : Atlas} {source target : SourceCell X Y}
    (arrow : Transport source target) {a b : PageElementCell} (datum : Datum a)
    (valid : contains source datum = true) : contains target (retag (target := b) datum) = true := by
  rw [contains_retag]
  exact contains_transport arrow datum valid

-- ALIGN: MERGE-DATA-INSERTION.
def dataMap {X Y : Atlas} {source target : SourceCell X Y} (arrow : Transport source target)
    (sourceCell targetCell : PageElementCell) :
    DomanialInsertion (CertifiedDatum source sourceCell) (CertifiedDatum target targetCell) :=
  acceptedInsertion (contains source) (contains target)
    (fun datum valid => contains_transport_retag arrow datum valid)


abbrev ExtentData (X : Atlas) := X.cellData (FolioData.ValidElement.originElement X.pages).val.cell

def extentDominion (X : Atlas) : Dominion (ExtentData X) :=
  X.dataAt (FolioData.ValidElement.originElement X.pages)

def rootDomain (X Y : Atlas) : Datra.Semantics.DomIns :=
  Datra.Semantics.domSum ⟨(extentDominion X).toSemantics⟩ ⟨(extentDominion Y).toSemantics⟩

def sourceDomain {X Y : Atlas} : SourceCell X Y → Datra.Semantics.DomIns
  | .origin => rootDomain X Y
  | .left x => ⟨(X.dataAt x).toSemantics⟩
  | .right y => ⟨(Y.dataAt y).toSemantics⟩

/-- The three root maps in the written merge construction: identity at the
fresh origin, or transport into a tagged component of its extent. -/
def rootMap {X Y : Atlas} (source : SourceCell X Y) : sourceDomain source ⟶ rootDomain X Y :=
  match source with
  | .origin => Function.Embedding.refl _
  | .left x =>
      { toFun := fun value => Sum.inl (X.originImage x value)
        inj' := fun _ _ same => (X.data.action.normalizedMap x.toOrigin).injective (Sum.inl.inj same) }
  | .right y =>
      { toFun := fun value => Sum.inr (Y.originImage y value)
        inj' := fun _ _ same => (Y.data.action.normalizedMap y.toOrigin).injective (Sum.inr.inj same) }

def rootEncode {X Y : Atlas} (cell : PageElementCell) : rootDomain X Y → Datum cell
  | .inl value => .left ((extentDominion X).rank value)
  | .inr value => .right ((extentDominion Y).rank value)

theorem rootEncode_injective (X Y : Atlas) (cell : PageElementCell) :
    Function.Injective (@rootEncode X Y cell) := by
  intro a b same
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl ((extentDominion X).rank_injective (Datum.left.inj same))
    | inr b => contradiction
  | inr a =>
    cases b with
    | inl b => contradiction
    | inr b => exact congrArg Sum.inr ((extentDominion Y).rank_injective (Datum.right.inj same))

theorem rootEncode_rank {X Y : Atlas} (cell : PageElementCell) (value : rootDomain X Y) :
    datumRank (rootEncode cell value) = (rootDomain X Y).toDom.rank value := by cases value <;> rfl

/-- Membership of a tagged rank is precisely membership in the root map's
image. This uses the checked rank test, not mere success of a partial inverse. -/
theorem contains_iff_root_image {X Y : Atlas} (source : SourceCell X Y) {cell : PageElementCell}
    (datum : Datum cell) :
    contains source datum = true ↔ ∃ value : sourceDomain source, rootEncode cell (rootMap source value) = datum := by
  cases source <;> cases datum <;>
    simp [contains, sourceDomain, rootMap, rootDomain, rootEncode, extentDominion,
      Datra.Semantics.domSum, Atlas.extentContainsRank_iff, Atlas.cellContainsRank_iff,
      Atlas.originImageRank] <;> rfl

def imageToDatum {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :
    Datra.Semantics.imageDom (rootMap source) → CertifiedDatum source cell := fun value =>
  ⟨rootEncode cell value.val, (contains_iff_root_image source _).mpr (by
    obtain ⟨datum, same⟩ := value.property
    exact ⟨datum, congrArg (rootEncode cell) same⟩)⟩

theorem imageToDatum_bijective {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :
    Function.Bijective (imageToDatum source cell) := by
  constructor
  · intro a b same
    apply Subtype.ext
    exact rootEncode_injective X Y cell (congrArg Subtype.val same)
  · intro datum
    obtain ⟨value, same⟩ := (contains_iff_root_image source datum.val).mp datum.property
    exact ⟨⟨rootMap source value, ⟨value, rfl⟩⟩, Subtype.ext same⟩

noncomputable def encodingEquiv {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :
    Datra.Semantics.imageDom (rootMap source) ≃ CertifiedDatum source cell :=
  Equiv.ofBijective (imageToDatum source cell) (imageToDatum_bijective source cell)

/-- The proof-only semantic equivalence forgets the raw phantom tag and
identifies the accepted ranks with the image Dominion in the written merge. -/
-- ALIGN: MERGE-DOMINION-INTERPRETATION.
noncomputable def interpretationEquiv {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :
    CertifiedDatum source cell ≃ Datra.Semantics.imageDom (rootMap source) :=
  (encodingEquiv source cell).symm

theorem interpretation_encode {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell)
    (datum : CertifiedDatum source cell) :
    rootEncode cell (interpretationEquiv source cell datum).val = datum.val :=
  congrArg Subtype.val ((encodingEquiv source cell).apply_symm_apply datum)

-- ALIGN: MERGE-DOMINION-RANK.
theorem interpretation_rank {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell)
    (datum : CertifiedDatum source cell) :
    (Datra.Semantics.imageDom (rootMap source)).toDom.rank (interpretationEquiv source cell datum) =
      (dominionAt source cell).rank datum := by
  change (rootDomain X Y).toDom.rank (interpretationEquiv source cell datum).val = datumRank datum.val
  rw [← rootEncode_rank cell, interpretation_encode]

theorem rootRange_mono {X Y : Atlas} {source target : SourceCell X Y}
    (arrow : Transport source target) : Set.range (rootMap source) ⊆ Set.range (rootMap target) := by
  intro value found
  let cell := (FolioData.ValidElement.originElement X.pages).val.cell
  have valid := (imageToDatum source cell ⟨value, found⟩).property
  have mapped := contains_transport arrow (rootEncode cell value) valid
  obtain ⟨datum, same⟩ := (contains_iff_root_image target _).mp mapped
  exact ⟨datum, rootEncode_injective X Y cell same⟩

def semanticMap {X Y : Atlas} {source target : SourceCell X Y} (arrow : Transport source target) :
    Datra.Semantics.imageDom (rootMap source) ⟶ Datra.Semantics.imageDom (rootMap target) :=
  Datra.Semantics.imageDom.map _ _ (rootRange_mono arrow)

-- ALIGN: MERGE-DATA-INTERPRETATION.
theorem dataMap_interpretation {X Y : Atlas} {source target : SourceCell X Y}
    (arrow : Transport source target) (sourceCell targetCell : PageElementCell)
    (datum : CertifiedDatum source sourceCell) :
    interpretationEquiv target targetCell ((dataMap arrow sourceCell targetCell).map datum) =
      semanticMap arrow (interpretationEquiv source sourceCell datum) := by
  apply Subtype.ext
  apply (rootDomain X Y).toDom.rank.injective
  change (Datra.Semantics.imageDom (rootMap target)).toDom.rank
      (interpretationEquiv target targetCell ((dataMap arrow sourceCell targetCell).map datum)) =
    (Datra.Semantics.imageDom (rootMap source)).toDom.rank
      (interpretationEquiv source sourceCell datum)
  rw [interpretation_rank, interpretation_rank]
  exact retag_rank datum.val


def Transport.identity {X Y : Atlas} (source : SourceCell X Y) : Transport source source :=
  match source with
  | .origin => .origin
  | .left x => .left (𝟙 x)
  | .right y => .right (𝟙 y)

def Transport.comp {X Y : Atlas} {source middle target : SourceCell X Y}
    (first : Transport source middle) (second : Transport middle target) : Transport source target := by
  cases first with
  | origin => exact second
  | leftOrigin source => cases second; exact .leftOrigin source
  | rightOrigin source => cases second; exact .rightOrigin source
  | left first =>
    cases second with
    | leftOrigin => exact .leftOrigin _
    | left second => exact .left (first ≫ second)
  | right first =>
    cases second with
    | rightOrigin => exact .rightOrigin _
    | right second => exact .right (first ≫ second)

-- ALIGN: MERGE-DATA-IDENTITY.
theorem dataMap_identity {X Y : Atlas} (source : SourceCell X Y) (cell : PageElementCell) :
    dataMap (Transport.identity source) cell cell = DomanialInsertion.identity _ := by
  apply DomanialInsertion.ext
  · funext datum; apply Subtype.ext; exact retag_self datum.val
  · funext datum
    simp [dataMap, acceptedInsertion, DomanialInsertion.identity, datum.property]

-- ALIGN: MERGE-DATA-COMPOSITION.
theorem dataMap_comp {X Y : Atlas} {source middle target : SourceCell X Y}
    (first : Transport source middle) (second : Transport middle target) (a b c : PageElementCell) :
    dataMap (first.comp second) a c = DomanialInsertion.comp (dataMap first a b) (dataMap second b c) := by
  apply DomanialInsertion.ext
  · funext datum; apply Subtype.ext; exact (retag_retag datum.val).symm
  · funext datum
    by_cases hs : contains source datum.val = true
    · have hm := contains_transport first datum.val hs
      simp [dataMap, acceptedInsertion, DomanialInsertion.comp, hs, hm]
    · by_cases hm : contains middle datum.val = true <;>
        simp [dataMap, acceptedInsertion, DomanialInsertion.comp, hs, hm]

-- ALIGN: MERGE-INCLUSION-TAG.
def rankTag {cell : PageElementCell} : Side → Nat → Datum cell
  | .left => .left
  | .right => .right

-- ALIGN: MERGE-INCLUSION-LOOKUP.
def rankLookup {cell : PageElementCell} : Side → Datum cell → Option Nat
  | .left, .left n | .right, .right n => some n
  | _, _ => none

-- ALIGN: MERGE-INCLUSION-RANK-LEFT-INVERSE.
theorem rankLookup_tag (side : Side) (cell : PageElementCell) (n : Nat) :
    rankLookup side (rankTag (cell := cell) side n) = some n := by
  cases side <;> rfl

-- ALIGN: MERGE-INCLUSION-RANK-INSERTION.
def rankInsertion (side : Side) (cell : PageElementCell) :
    DomanialInsertion Nat (Datum cell) where
  map := rankTag side
  preimage := rankLookup side
  leftInverse := rankLookup_tag side cell

/-- The complete input to the inverse is a tagged rank, with no membership
assumption. The chosen cell decoder runs only on the matching branch. -/
def rawComponent (side : Side) (X : Atlas) (source : X.Element) (cell : PageElementCell) :
    DomanialInsertion (X.cellData source.val.cell) (Datum cell) :=
  (X.cellOriginRankInsertion source).comp (rankInsertion side cell)

-- ALIGN: MERGE-INCLUSION-RAW-COMPONENT.
theorem rawComponent_operations (side : Side) (X : Atlas) (source : X.Element)
    (cell : PageElementCell) :
    (rawComponent side X source cell).map = (fun a => rankTag side (X.originImageRank source a)) ∧
      (rawComponent side X source cell).preimage = (fun datum =>
        (rankLookup side datum).bind (X.cellOriginRankInsertion source).preimage) :=
  ⟨rfl, rfl⟩

-- ALIGN: MERGE-LEFT-COMPONENT-IMAGE.
theorem leftComponent_image (X Y : Atlas) (source : X.Element) (cell : PageElementCell)
    (a : X.cellData source.val.cell) :
    let image := (rawComponent .left X source cell).map a
    contains (SourceCell.left (Y := Y) source) image = true ∧ image = .left (X.originImageRank source a) :=
  ⟨(X.cellContainsRank_iff _ _).mpr ⟨a, rfl⟩, rfl⟩

-- ALIGN: MERGE-RIGHT-COMPONENT-IMAGE.
theorem rightComponent_image (X Y : Atlas) (source : Y.Element) (cell : PageElementCell)
    (a : Y.cellData source.val.cell) :
    let image := (rawComponent .right Y source cell).map a
    contains (SourceCell.right (X := X) source) image = true ∧ image = .right (Y.originImageRank source a) :=
  ⟨(Y.cellContainsRank_iff _ _).mpr ⟨a, rfl⟩, rfl⟩

-- ALIGN: MERGE-LEFT-COMPONENT.
def leftComponent (X Y : Atlas) (source : X.Element) (cell : PageElementCell) :
    DomanialInsertion (X.cellData source.val.cell) (CertifiedDatum (SourceCell.left (Y := Y) source) cell) where
  map value := ⟨(rawComponent .left X source cell).map value, (leftComponent_image X Y source cell value).1⟩
  preimage datum := (rawComponent .left X source cell).preimage datum.val
  leftInverse := (rawComponent .left X source cell).leftInverse

-- ALIGN: MERGE-RIGHT-COMPONENT.
def rightComponent (X Y : Atlas) (source : Y.Element) (cell : PageElementCell) :
    DomanialInsertion (Y.cellData source.val.cell) (CertifiedDatum (SourceCell.right (X := X) source) cell) where
  map value := ⟨(rawComponent .right Y source cell).map value, (rightComponent_image X Y source cell value).1⟩
  preimage datum := (rawComponent .right Y source cell).preimage datum.val
  leftInverse := (rawComponent .right Y source cell).leftInverse

-- ALIGN: MERGE-LEFT-NATURALITY.
theorem leftComponent_naturality (X Y : Atlas) {source target : X.Element} (arrow : source ⟶ target)
    (a b : PageElementCell) (value : X.cellData source.val.cell) :
    (dataMap (Transport.left (Y := Y) arrow) a b).map ((leftComponent X Y source a).map value) =
      (leftComponent X Y target b).map ((X.data.action.normalizedMap arrow).map value) := by
  apply Subtype.ext
  apply congrArg Datum.left
  exact (congrArg (extentDominion X).rank (X.originImage_map arrow value)).symm

-- ALIGN: MERGE-RIGHT-NATURALITY.
theorem rightComponent_naturality (X Y : Atlas) {source target : Y.Element} (arrow : source ⟶ target)
    (a b : PageElementCell) (value : Y.cellData source.val.cell) :
    (dataMap (Transport.right (X := X) arrow) a b).map ((rightComponent X Y source a).map value) =
      (rightComponent X Y target b).map ((Y.data.action.normalizedMap arrow).map value) := by
  apply Subtype.ext
  apply congrArg Datum.right
  exact (congrArg (extentDominion Y).rank (Y.originImage_map arrow value)).symm

theorem rootDomain_interpretation (X Y : Atlas) :
    rootDomain X Y = Datra.Semantics.domSum (Datra.Semantics.extent X.toSemantics)
      (Datra.Semantics.extent Y.toSemantics) := by
  change Datra.Semantics.domSum X.extent.toSemantics Y.extent.toSemantics = _
  rw [X.extent_interpretation, Y.extent_interpretation]

end Datra.Executable.AtlasMerge
