import Executable.Atlas.Merge.Component

namespace Datra.Executable.AtlasMerge
open CategoryTheory

-- ALIGN: MERGE-OWNER-MAP.
theorem mergeAtlasMap (X Y : Atlas) (owner : Type)
    {x y : (pagination X Y).Element} (arrow : x ⟶ y)
    (datum : (rawAction X Y).membership.Carrier x.normalize.val) :
    ((((rawPresentation X Y).allocateStored (Owner := owner)).mapData arrow).map datum).val =
      retag (target := y.val.cell) datum.val := rfl

-- ALIGN: MERGE-COMPONENT-RAW-NATURALITY.
theorem rawComponent_naturality (side : Side) (A : Atlas) {x y : A.Element}
    (arrow : x ⟶ y) (a b : PageElementCell) (datum : A.cellData x.val.cell) :
    retag ((rawComponent side A x a).map datum) =
      (rawComponent side A y b).map ((A.data.action.normalizedMap arrow).map datum) := by
  cases side with
  | left => exact congrArg Datum.left (A.cellOriginRankInsertion_map_arrow arrow datum).symm
  | right => exact congrArg Datum.right (A.cellOriginRankInsertion_map_arrow arrow datum).symm

/-- The accepted image can carry a different dependent cell token from
the source. Only its tagged rank is transported through the merge. -/
-- ALIGN: MERGE-COMPONENT-NORMALIZED-SQUARE.
theorem mergeComponentSquare (X Y : Atlas) (owner : Type) (side : Side)
    (A : Atlas) {x y : A.Element} (arrow : x ⟶ y)
    {p q : (pagination X Y).Element} (lifted : p ⟶ q)
    (datum : A.cellData x.val.cell) (image : (rawAction X Y).membership.Carrier p.normalize.val)
    (same : image.val = (rawComponent side A x.normalize p.val.cell).map datum) :
    (rawComponent side A y.normalize q.val.cell).map ((A.data.action.normalizedMap arrow).map datum) =
      ((((rawPresentation X Y).allocateStored (Owner := owner)).mapData lifted).map image).val := by
  rw [mergeAtlasMap, same]
  change rankTag (cell := q.val.cell) side (A.originImageRank y.normalize ((A.data.action.normalizedMap arrow).map datum)) =
    retag (rankTag side (A.originImageRank x.normalize datum) : Datum p.val.cell)
  rw [Atlas.originImageRank_normalize, Atlas.originImageRank_normalize]
  exact (rawComponent_naturality side A arrow p.val.cell q.val.cell datum).symm

end Datra.Executable.AtlasMerge
