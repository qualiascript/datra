import Executable.Atlas.Merge.Inclusion

namespace Datra.Executable.AtlasMerge

-- ALIGN: MERGE-OWNER-ACCEPTS.
theorem mergeAtlasAccepts (X Y : Atlas) (owner : Type)
    (value : PageElement (pagination X Y).pages) (datum : Datum value.cell) :
    ((rawPresentation X Y).allocateStored (Owner := owner)).acceptsDatum value datum =
      resolvedContains X Y (value.normalize ((pagination X Y).pages.depth - 1)
        (pagination X Y).pages.depth) datum := rfl

-- ALIGN: MERGE-LEFT-ACCEPTED-IMAGE.
theorem leftAccepted (X Y : Atlas) (owner : Type) (source : X.Element)
    (datum : X.cellData source.val.cell) :
    let target := leftElement X Y source
    ((rawPresentation X Y).allocateStored (Owner := owner)).acceptsDatum target.val
      ((rawComponent .left X source target.val.cell).map datum) = true := by
  intro target
  let image := (leftIndexedComponent X Y source).map datum
  exact (resolvedContains_normalized X Y target image.val).trans
    ((Datum.valid_iff X Y target image.val).mp image.property)

-- ALIGN: MERGE-LEFT-OWNER-INSERTION.
def leftAtOwner (X Y : Atlas) (owner : Type) (source : X.Element) :
    DomanialInsertion (X.cellData source.val.cell)
      (((rawPresentation X Y).allocateStored (Owner := owner)).AcceptedDatum
        (leftElement X Y source).val) where
  map datum := ⟨(rawComponent .left X source _).map datum, leftAccepted X Y owner source datum⟩
  preimage image := (rawComponent .left X source _).preimage image.val
  leftInverse := (rawComponent .left X source _).leftInverse

-- ALIGN: MERGE-LEFT-OWNER-APPLY.
theorem leftAtOwner_apply (X Y : Atlas) (owner : Type) (source : X.Element) :
    let actual := leftAtOwner X Y owner source
    let raw := rawComponent .left X source (leftElement X Y source).val.cell
    (∀ datum, (actual.map datum).val = raw.map datum) ∧
      (∀ image, actual.preimage image = raw.preimage image.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

-- ALIGN: MERGE-RIGHT-ACCEPTED-IMAGE.
theorem rightAccepted (X Y : Atlas) (owner : Type) (source : Y.Element)
    (datum : Y.cellData source.val.cell) :
    let target := rightElement X Y source
    ((rawPresentation X Y).allocateStored (Owner := owner)).acceptsDatum target.val
      ((rawComponent .right Y source target.val.cell).map datum) = true := by
  intro target
  let image := (rightIndexedComponent X Y source).map datum
  exact (resolvedContains_normalized X Y target image.val).trans
    ((Datum.valid_iff X Y target image.val).mp image.property)

-- ALIGN: MERGE-RIGHT-OWNER-INSERTION.
def rightAtOwner (X Y : Atlas) (owner : Type) (source : Y.Element) :
    DomanialInsertion (Y.cellData source.val.cell)
      (((rawPresentation X Y).allocateStored (Owner := owner)).AcceptedDatum
        (rightElement X Y source).val) where
  map datum := ⟨(rawComponent .right Y source _).map datum, rightAccepted X Y owner source datum⟩
  preimage image := (rawComponent .right Y source _).preimage image.val
  leftInverse := (rawComponent .right Y source _).leftInverse

-- ALIGN: MERGE-RIGHT-OWNER-APPLY.
theorem rightAtOwner_apply (X Y : Atlas) (owner : Type) (source : Y.Element) :
    let actual := rightAtOwner X Y owner source
    let raw := rawComponent .right Y source (rightElement X Y source).val.cell
    (∀ datum, (actual.map datum).val = raw.map datum) ∧
      (∀ image, actual.preimage image = raw.preimage image.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end Datra.Executable.AtlasMerge
