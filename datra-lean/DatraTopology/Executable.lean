import DatraTopology.Arguments
import Executable.Atlas.TotalMap

namespace Datra.Topology

open CategoryTheory Datra.Semantics Signature

/-- An existing executable total-map certificate supplies descent. -/
theorem executableTotal_descent {X : Datra.Executable.Atlas}
    (a : Datra.Executable.TotalAtlasMap X) :
    Presieve.IsSheaf (omissionTopology (slots (TerritoryIndex a.underlying.toSemantics.obj))
      (defaults ∅)) (regionalAssignments a.underlying.toSemantics) :=
  (total_iff_omission_descent _).mp a.isTotalAtlasMap

end Datra.Topology
