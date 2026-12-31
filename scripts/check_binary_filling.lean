import DatraTopology.BinaryWork
open Datra.Topology.Exchange Datra.Topology.Exchange.DFS Datra.Topology.Exchange.Binary
def allV (n : ℕ) : ListsAll (List.finRange n) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

def checkSCC (mask : Nat) : Bool := Id.run do
  let xs := List.finRange 3
  let arcs := (xs.product xs).filter (fun e => mask.testBit (e.1.val * 3 + e.2.val))
  let path := fun i j => i == j || arcs.contains (i,j) ||
    xs.any (fun k => arcs.contains (i,k) && arcs.contains (k,j))
  let blocks := decompose xs arcs
  let rank := label blocks 0
  return (xs.product xs).all fun (i,j) =>
    (!path i j || rank i ≤ rank j) && ((rank i == rank j) == (path i j && path j i))

def checkCall (a b : List (Fin 3)) (edges : List (Fin 2 × Fin 2)) : Bool :=
  let valid := (a.product b).filter (fun (x,y) => x != y &&
    edges.all (fun (i,j) => (if i == 0 then x else y) < (if j == 0 then x else y)))
  let expected := match valid.eraseDups.length with
    | 0 => Answer.zero
    | 1 => Answer.one
    | _ => Answer.many
  classify (allV 2) (List.finRange 3) edges (fun i => if i == 0 then a else b) == expected

def main : IO Unit := do
  let xs := List.finRange 3
  let lists := [[]] ++ xs.map (fun x => [x]) ++ (xs.product xs).map (fun (x,y) => [x,y])
  let orders : List (List (Fin 2 × Fin 2)) := [[],[(0,1)],[(1,0)],[(0,1),(0,1)]]
  let fails := (List.range 512).filter (fun m => !(checkSCC m))
  IO.println s!"SCC failures on all 512 graphs: {fails.length}"
  let cases := (lists.product lists).product orders
  let wrong := cases.filter fun ((a,b),es) => !(checkCall a b es)
  IO.println s!"Classifier failures: {wrong.length} / {cases.length}"
  unless fails.isEmpty && wrong.isEmpty do throw (IO.userError "failed")
