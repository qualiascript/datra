import Executable.Atlas.OwnedTransposalElement

namespace Datra.Executable.DomanialInclusion

/-- Normalize the original owning cell. The one-page premise identifies that
complete occurrence with its owner's origin. -/
-- ALIGN: DOMINC-OWNED-SINGLETON-ORIGIN-AT.
def singletonOriginElementAt (X : Atlas) (_onePage : X.pages.length = 1)
    (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    Atlas.OwnedTransposalElement X :=
  Atlas.OwnedTransposalElement.ofOwned X source belongs

theorem singletonOriginElementAt_retains (X : Atlas) (onePage : X.pages.length = 1)
    (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    (singletonOriginElementAt X onePage source belongs).source.domain =
        PageElementDomain.ofFolio X.pages X.pagination.folio ∧
      (singletonOriginElementAt X onePage source belongs).source.domain.finalPage = 0 ∧
      (singletonOriginElementAt X onePage source belongs).raw.source =
        (FolioData.ValidElement.originElement X.pages).val ∧
      Atlas.TransposalElementData.valid X (singletonOriginElementAt X onePage source belongs).raw := by
  have domain := (singletonOriginElementAt X onePage source belongs).belongs
  have last : (singletonOriginElementAt X onePage source belongs).source.domain.finalPage = 0 := by
    rw [domain]
    change X.pages.depth - 1 = 0
    rw [← X.pages.length_eq_depth X.pagination.folio.valid, onePage]
  have origin := (singletonOriginElementAt X onePage source belongs).singleton last
  rw [domain] at origin
  exact ⟨domain, last, origin, (singletonOriginElementAt X onePage source belongs).raw_valid⟩

/-- Open the owner's original origin and normalize that same owning cell. -/
-- ALIGN: DOMINC-OWNED-SINGLETON-ORIGIN.
def singletonOriginElement (X : Atlas) (onePage : X.pages.length = 1) :
    Atlas.OwnedTransposalElement X :=
  singletonOriginElementAt X onePage (OwnedPageElement.ofOrigin X.pages X.pagination.folio) rfl

theorem singletonOriginElement_retains (X : Atlas) (onePage : X.pages.length = 1) :
    (singletonOriginElement X onePage).source.domain =
        PageElementDomain.ofFolio X.pages X.pagination.folio ∧
      (singletonOriginElement X onePage).source.domain.finalPage = 0 ∧
      (singletonOriginElement X onePage).raw.source =
        (FolioData.ValidElement.originElement X.pages).val ∧
      Atlas.TransposalElementData.valid X (singletonOriginElement X onePage).raw :=
  singletonOriginElementAt_retains X onePage _ rfl

/-- Runtime object equality observes page and position, independently of the
raw occurrence's trace, payload and validity. -/
-- ALIGN: DOMINC-OBJECT-POSITION.
def sameObjectPosition {X : Atlas} (first second : Atlas.TransposalElementData X) : Bool :=
  first.source.page == second.source.page && first.source.position == second.source.position

theorem sameObjectPosition_iff {X : Atlas} (first second : Atlas.TransposalElementData X) :
    sameObjectPosition first second = true ↔
      first.source.page = second.source.page ∧ first.source.position = second.source.position := by
  simp [sameObjectPosition]

/-- Retain the complete selected source on every matching raw target, without
restricting the partial inverse to valid target occurrences. -/
-- ALIGN: DOMINC-OBJECT-PREIMAGE.
def constantObjectPreimage {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) : Option (Atlas.TransposalElementData X) :=
  if sameObjectPosition target image then some source else none

-- ALIGN: DOMINC-OBJECT-PREIMAGE-AT.
theorem constantObjectPreimage_at {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) (same : sameObjectPosition target image = true) :
    constantObjectPreimage source image target = some source := by
  simp [constantObjectPreimage, same]

/-- Retain the owning source on exactly the targets accepted by the raw lookup. -/
-- ALIGN: DOMINC-OWNED-OBJECT-PREIMAGE.
def constantOwnedObjectPreimage {X Y : Atlas} (source : Atlas.OwnedTransposalElement X)
    (image target : Atlas.TransposalElementData Y) : Option (Atlas.OwnedTransposalElement X) :=
  (constantObjectPreimage source.raw image target).map (fun _ => source)

theorem constantOwnedObjectPreimage_raw {X Y : Atlas} (source : Atlas.OwnedTransposalElement X)
    (image target : Atlas.TransposalElementData Y) :
    (constantOwnedObjectPreimage source image target).map Atlas.OwnedTransposalElement.raw =
      constantObjectPreimage source.raw image target := by
  unfold constantOwnedObjectPreimage constantObjectPreimage
  split <;> rfl

/-- The constructor-controlled source supplies complete one-page uniqueness.
Every matching raw target is retained, including off-domain targets. -/
-- ALIGN: DOMINC-OBJECT-PREIMAGE-OWNING-INVERSE.
theorem constantObjectPreimage_owned_leftInverse {X Y : Atlas}
    (source : Atlas.OwnedTransposalElement X) (onePage : source.source.domain.finalPage = 0)
    (origin : Atlas.TransposalElementData X)
    (originSource : origin.source = source.source.domain.originElement)
    (image target : Atlas.TransposalElementData Y) (same : sameObjectPosition target image = true) :
    constantObjectPreimage origin image target = some source.raw := by
  have rawEqual : origin = source.raw := by
    apply Atlas.TransposalElementData.source_injective
    exact originSource.trans (source.singleton onePage).symm
  exact (constantObjectPreimage_at origin image target same).trans (congrArg some rawEqual)

/-- On a one-page source, the chosen owning preimage recovers every original
owning value for every matching raw target. -/
theorem constantOwnedObjectPreimage_leftInverse {X Y : Atlas}
    (source origin : Atlas.OwnedTransposalElement X) (onePage : source.source.domain.finalPage = 0)
    (originSource : origin.raw.source = source.source.domain.originElement)
    (image target : Atlas.TransposalElementData Y) (same : sameObjectPosition target image = true) :
    constantOwnedObjectPreimage origin image target = some source := by
  apply Option.map_injective Atlas.OwnedTransposalElement.raw_injective
  rw [constantOwnedObjectPreimage_raw]
  exact constantObjectPreimage_owned_leftInverse source onePage origin.raw originSource image target same

theorem constantObjectPreimage_miss {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) (different : sameObjectPosition target image = false) :
    constantObjectPreimage source image target = none := by
  simp [constantObjectPreimage, different]

theorem constantObjectPreimage_retains {X Y : Atlas} (source : Atlas.TransposalElementData X)
    (image target : Atlas.TransposalElementData Y) (result : Atlas.TransposalElementData X)
    (found : constantObjectPreimage source image target = some result) : result = source := by
  unfold constantObjectPreimage at found
  split at found
  · exact (Option.some.inj found).symm
  · cases found

/-- Embed a genuine normalized element by retaining its entire occurrence. -/
def rawObject {X : Atlas} (element : X.TransposalElement) : Atlas.TransposalElementData X :=
  ⟨element.val.val⟩

theorem sameObjectPosition_raw {X : Atlas} (first second : X.TransposalElement) :
    sameObjectPosition (rawObject first) (rawObject second) =
      Atlas.TransposalElement.equal first second := rfl

/-- The raw lookup agrees with the owning-element inverse on genuine inputs.
Its separately retained raw behavior also covers inputs outside this embedding. -/
theorem constantObjectPreimage_interpretation {X Y : Atlas} (source : X.TransposalElement)
    (image target : Y.TransposalElement) :
    constantObjectPreimage (rawObject source) (rawObject image) (rawObject target) =
      (if Atlas.TransposalElement.equal target image then some source else none).map rawObject := by
  unfold constantObjectPreimage
  rw [sameObjectPosition_raw]
  split <;> rfl

end Datra.Executable.DomanialInclusion
