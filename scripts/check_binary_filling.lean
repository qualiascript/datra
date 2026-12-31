import DatraTopology.AddressedCost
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
  let check := fun M =>
    let out := Addressed.components M (Addressed.direct 3) xs arcs
    out.2 ≤ 16 * xs.length + 8 * arcs.length && xs.all (fun i => out.1.get i == rank i)
  return check Addressed.arrays && check Addressed.trees && (xs.product xs).all fun (i,j) =>
    (!path i j || rank i ≤ rank j) && ((rank i == rank j) == (path i j && path j i))

def checkCall (a b : List (Fin 3)) (edges : List (Fin 2 × Fin 2)) : Bool :=
  let valid := (a.product b).filter (fun (x,y) => x != y &&
    edges.all (fun (i,j) => (if i == 0 then x else y) < (if j == 0 then x else y)))
  let expected := match valid.eraseDups.length with
    | 0 => Answer.zero
    | 1 => Answer.one
    | _ => Answer.many
  let rows : Vector (List (Fin 3)) 2 := ⟨#[a,b],rfl⟩
  let stream : List (Fin 2 × List (Fin 3)) := [(1,b),(0,a)]
  let tree := Addressed.countedTree 2 stream edges
  let array := Addressed.counted Addressed.arrays (fun _ => 1) (m := 2) (n := 3) ⟨rows⟩ edges
  tree.1 == expected && array.1 == expected &&
    tree.2 ≤ (18 + 278*2 + 5*3 + 132*edges.length + stream.length) * Addressed.depth 12 &&
    array.2 ≤ 17 + 277*2 + 5*3 + 132*edges.length &&
    Addressed.arrayDecision rows edges == expected &&
    Addressed.treeDecision 2 stream edges == expected &&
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
  let ops : List (Addressed.Op 5 Nat) :=
    [.read 4, .write 4 7, .write 0 2, .read 4, .write 4 3, .read 4, .read 0]
  let trace := Addressed.runTree (Addressed.Tree.blank 0 _) ops
  unless trace.2.1 == [0,7,3,2] && trace.2.2 == 28 do
    throw (IO.userError "read/write stream failed")
  let empty : Vector (List (Fin 0)) 0 := ⟨#[],rfl⟩
  let missing : Vector (List (Fin 0)) 1 := ⟨#[[]],rfl⟩
  unless Addressed.arrayDecision empty [] == .one &&
      Addressed.treeDecision (n := 0) 0 [] [] == .one &&
      Addressed.arrayDecision missing [] == .zero &&
      Addressed.treeDecision (n := 0) 1 [(0,[])] [] == .zero do
    throw (IO.userError "empty input or empty row failed")
  unless fails.isEmpty && wrong.isEmpty do throw (IO.userError "failed")
