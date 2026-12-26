import LFExactCover
import Std.Data.HashSet

/- A sparse matching proposal for alternatives reading at most one
   resource. The dispatcher validates either result against the original
   ports. This code does not decide feasibility on its own. -/
namespace No.LFRelative.ExactCover.Match
open Std (HashSet)
set_option autoImplicit false

def single (ps : List (List (List Nat))) : Bool :=
  ps.all fun p => p.all fun
    | [] | [_] => true
    | _ => false

theorem single_iff {ps : List (List (List Nat))} :
    single ps ↔ ∀ p ∈ ps, ∀ rs ∈ p, rs.length ≤ 1 := by
  simp only [single,List.all_eq_true]
  apply forall_congr'
  intro port
  apply forall_congr'
  intro _
  apply forall_congr'
  intro rs
  cases rs with
  | nil => simp
  | cons _ rs => cases rs <;> simp

-- Intersect in the order of the first alternative. As in relative
-- support checking, an intermediate list is never longer than the
-- previous input row. Duplicate reads stay on the general solver.
private def fixed : List (List Nat) → Option (List Nat)
  | [] => some []
  | x::xs => do
    guard ((HashSet.ofList x).size = x.length)
    let mut common := x
    for ys in xs do
      let set := HashSet.ofList ys
      guard (set.size = ys.length)
      common := common.filter set.contains
    return common

-- Once every choice has paid the common part, it may use at most one
-- further address. The empty remainder is still an optional choice.
def eligible (ps : List (List (List Nat))) : Bool :=
  ps.all fun port => (fixed port).any fun common =>
    let width := common.length + 1
    port.all fun xs => decide (xs.length ≤ width)

-- Keep every caller port and every original ordinal in place. Append
-- one mandatory singleton per common read, so the returned obstruction
-- can be checked against the original, unsplit incidence counts.
private def factor (ps : List (List (List Nat))) : Option (List (List (List Nat))) := do
  let mut ports := #[]
  let mut mandatory := #[]
  for p in ps do
    let common ← fixed p
    let seen := HashSet.ofList common
    let reduced := p.map fun xs => xs.filter (fun i => !seen.contains i)
    guard (single [reduced])
    ports := ports.push reduced
    for i in common do
      mandatory := mandatory.push [[i]]
  return ports.toList ++ mandatory.toList

inductive Proposal where
  | assignment (js : List Nat)
  | obstruction (seen : HashSet Nat)

-- Keep the first actual choice ordinal for each port/resource pair.
-- An empty read list makes a port optional in the matching.
private abbrev Edge := Nat × Nat
private abbrev Graph := Array (List Edge)
private abbrev Owners := Array (Option Edge)
private abbrev Path := List (Nat × Edge)

private structure Network where
  forward : Graph
  backward : Graph
  fallback : Array (Option Nat)

private def network (n : Nat) (ps : List (List (List Nat))) : Network := Id.run do
  let mut forward := #[]
  let mut backward : Graph := Array.replicate n []
  let mut fallback := #[]
  for port in ps do
    let mut seen : HashSet Nat := ∅
    let mut empty := none
    let mut edges : List Edge := []
    let mut j := 0
    for reads in port do
      match reads with
      | [] => if empty.isNone then empty := some j
      | [i] =>
        if !seen.contains i then
          seen := seen.insert i
          edges := (i,j)::edges
          backward := backward.modify i ((forward.size,j)::·)
      | _ => pure ()
      j := j + 1
    forward := forward.push edges.reverse
    fallback := fallback.push empty
  return ⟨forward,backward.map List.reverse,fallback⟩

-- Each newly reached right vertex has at most one matched predecessor.
-- Its queued updates share the path back to the unmatched start.
private inductive Attempt where
  | updated (owners : Owners)
  | blocked (resources : HashSet Nat)

private def augment (adj : Graph) (owners : Owners) (start : Nat)
    (reverse : Bool) {cap : Nat} (scanned : Fin (cap+1)) : Option (Attempt × Fin (cap+1)) := do
  let mut queue : Array (Nat × Path) := #[(start,[])]
  let mut seen : HashSet Nat := ∅
  let mut visits := scanned
  for k in [:adj.size] do
    let some (i,path) := queue[k]? | break
    for (j,choice) in adj[i]?.getD [] do
      if room : visits.val < cap then
        visits := ⟨visits.val+1,Nat.succ_lt_succ room⟩
      else failure
      if !seen.contains j then
        seen := seen.insert j
        let updates := (j,(i,choice))::path
        match ← owners[j]? with
        | some (prior,_) => queue := queue.push (prior,updates)
        | none =>
          let result := updates.foldl (fun m e => m.setIfInBounds e.1 (some e.2)) owners
          return (.updated result,visits)
  if reverse then
    return (.blocked (queue.foldl (fun s v => s.insert v.1) ∅),visits)
  return (.blocked seen,visits)

-- First occupy every mandatory port, even when other ports could
-- consume the same resource. Then reverse this matching. Each new
-- augmenting path preserves all occupied ports and reaches a free
-- optional port. Failed searches report reached resource indices
-- from the appropriate side of the graph.
private def attempt (n original : Nat) (ps : List (List (List Nat))) (cap : Nat) : Option (Proposal × Fin (cap+1)) := do
  let ports := ps.length
  let mut visits : Fin (cap+1) := ⟨0,Nat.zero_lt_succ _⟩
  let g := network n ps
  let mut byResource : Owners := Array.replicate n none
  for i in [:ports] do
    if (← g.fallback[i]?).isNone then
      let (result,k) ← augment g.forward byResource i false visits
      visits := k
      match result with
      | .updated m => byResource := m
      | .blocked seen => return (.obstruction seen,visits)
  let mut byPort : Owners := Array.replicate ports none
  for i in [:n] do
    if let some (p,j) := ← byResource[i]? then
      byPort := byPort.setIfInBounds p (some (i,j))
  for i in [:n] do
    if (← byResource[i]?).isNone then
      let (result,k) ← augment g.backward byPort i true visits
      visits := k
      match result with
      | .updated m => byPort := m
      | .blocked seen => return (.obstruction seen,visits)
  let mut js := #[]
  for i in [:original] do
    let j ← match ← byPort[i]? with
      | some (_,choice) => some choice
      | none => (← g.fallback[i]?)
    js := js.push j
  return (.assignment js.toList,visits)

-- The initial charge covers the two incidence scans, transposition,
-- owner arrays, root visits and final readout. Charge six units per
-- scanned edge for visiting, queueing and installing path updates.
def setupCost (n : Nat) (ps : List (List (List Nat))) :=
  let base := 1 + 6*n + 10*ps.length + 10*ps.foldl (fun k p => k+p.length) 0
  -- The expanded network adds at most one port and one edge per
  -- original read. Include finding and removing common incidences.
  if single ps then base
  else base + ps.foldl (fun k p => p.foldl (fun s xs => s + 6 + 30*xs.length) k) 0

def propose (n : Nat) (ps : List (List (List Nat))) (fuel : Nat) : Option (Proposal × Nat) := do
  let setup := setupCost n ps
  guard (setup ≤ fuel)
  let ports ← (if single ps then some ps else factor ps)
  let (p,visits) ← attempt n ps.length ports ((fuel-setup)/6)
  return (p,fuel-setup-6*visits.val)

theorem propose_cost {n ps fuel p left} (hit : propose n ps fuel = some (p,left)) :
    ∃ visits, fuel = left + setupCost n ps + 6*visits := by
  unfold propose at hit
  obtain ⟨_,enough,tail⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_,v⟩,_,done⟩ := Option.bind_eq_some_iff.mp tail
  simp [guard] at enough
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
  exact ⟨v.val, by omega⟩

theorem propose_le {n ps fuel p left} (hit : propose n ps fuel = some (p,left)) :
    left ≤ fuel := by
  obtain ⟨_,eq⟩ := propose_cost hit
  omega

-- Both directions can require a reassignment. An empty choice
-- preserves its ordinal but consumes no resource.
#guard !single [[[],[0,1]]]
#guard match propose 2 [[[0],[0],[1]],[[0]]] 1000 with
  | some (.assignment js,_) => js == [2,0]
  | _ => false
#guard match propose 2 [[[0],[1]],[[],[0],[0]]] 1000 with
  | some (.assignment js,_) => js == [1,1]
  | _ => false
#guard match propose 1 [[[],[]],[[0]]] 1000 with
  | some (.assignment js,_) => js == [0,0]
  | _ => false
#guard match propose 2 [[[0]],[[0]]] 1000 with
  | some (.obstruction seen,_) => seen.contains 0 && !seen.contains 1
  | _ => false
#guard match propose 2 [[[],[0],[1]]] 1000 with
  | some (.obstruction seen,_) => seen.contains 0 && seen.contains 1
  | _ => false
#guard (propose 1 [[[0]]] (setupCost 1 [[[0]]] + 5)).isNone

-- A common function and a varying argument, including the same
-- multiset in different orders. A second varying address is general.
#guard eligible [[[2,0],[1,2]],[[3,4],[4,3]]]
#guard !eligible [[[2,0],[1,3]]]
#guard (propose 4 [[[2,0],[1,3]]] 1000).isNone
#guard !eligible [[[1,1]]]
#guard match propose 3 [[[2,0],[1,2]],[[0]]] 1000 with
  | some (.assignment js,_) => js == [1,0]
  | _ => false
#guard match propose 2 [[[0,1],[0]],[[1]]] 1000 with
  | some (.assignment js,_) => js == [1,0]
  | _ => false

#print axioms eligible
#print axioms single
#print axioms single_iff
#print axioms propose
#print axioms propose_cost
#print axioms propose_le
end No.LFRelative.ExactCover.Match
