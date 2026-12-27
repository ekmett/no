import ChoiceResolvedGuard
import ChoiceSearch

namespace No.ChoiceRelation.PropagationTests
set_option autoImplicit false

private def edge (i j : Nat) (a b : List Nat) : Observation := ⟨⟨i,a⟩,⟨j,b⟩⟩
private def same (i j : Nat) := edge i j [0,1] [0,1]
private def flip (i j : Nat) := edge i j [0,1] [1,0]

variable {ns : List Nat} {ts : List Observation}

private def picks : Outcome ns ts → Option (List Nat)
  | .found js _ => some js
  | _ => none

-- Recheck the actual solution without prescribing an order among ties.
private def checked : Outcome ns ts → Bool
  | .found js _ => inRange ns js && ts.all (agrees js.toArray)
  | _ => false

private def impossible : Outcome ns ts → Bool
  | .impossible _ => true
  | _ => false

-- Only the proof-carrying negative result excludes all public records.
theorem no_record {p : Tape} (built : build ns ts = some p)
    {result : Outcome ns ts} (refuted : impossible result) :
    ¬ ∃ words, Record.check p.plan words := by
  intro accepted
  obtain ⟨js,ok⟩ := (satisfiable_iff built).mp accepted
  cases result with
  | impossible no => exact no js ok
  | _ => contradiction

private def unsupported : Outcome ns ts → Bool
  | .unsupported => true
  | _ => false

private def exhausted : Outcome ns ts → Bool
  | .exhausted => true
  | _ => false

#guard picks (solve [] []) == some []
#guard checked (solve [3,1,2] [])
#guard checked (solve [3,2] [edge 0 1 [4,5,6] [6,4]])
#guard picks (solve [2,2] [edge 0 1 [3,2^200] [2^200,4]]) == some [1,0]

-- A repeated constant pins its neighbor, leaving its own row free.
#guard picks (solve [2,2,1] [edge 0 1 [7,7] [4,7],edge 0 2 [1,2] [2]]) == some [1,1,0]
#guard impossible (solve [2,1] [edge 0 1 [7,7] [8]])
#guard impossible (solve [2,1,1] [edge 0 1 [3,4] [3],edge 0 2 [3,4] [4]])

#guard impossible (solve [2] [flip 0 0])
#guard picks (solve [3] [edge 0 0 [7,8,9] [8,7,9]]) == some [2]
#guard impossible (solve [2,2,2] [same 0 1,same 1 2,flip 2 0])
#guard checked (solve [2,2,2] [flip 0 1,same 1 2,flip 2 0])

-- Independent edges and a late contradiction with 2^64 isolated choices.
#guard checked (solve [2,2,3,2,2] [flip 0 3,flip 1 4])
#guard impossible (solve (List.replicate 65 2) [flip 64 64])

-- A pin retains every matching occurrence. A second pin distinguishes
-- two alternatives carrying the same label in the first observation.
#guard picks (solve [3,1] [edge 0 1 [9,9,8] [9],edge 1 0 [9] [8,9,8]]) == some [1,0]
#guard impossible (solve [3,1] [edge 0 1 [9,9,8] [7]])

-- A satisfiable ground partition belongs to the wider public relation.
#guard unsupported (solve [3,2] [edge 0 1 [0,0,1] [0,1]])
#guard unsupported (solve [2] [same 0 1])
-- Repeated wide references exceed preflight even with few rows.
#guard unsupported (solve [64,64] (List.replicate 1024
  (edge 0 1 (List.range 64) (List.range 64))))

-- The same contradiction needs enough work before it can be certified.
#guard exhausted (solve [2] [flip 0 0] 1)
#guard exhausted (solve [2,2] (List.replicate 100 (same 0 1)) 100)
#guard checked (solve [2,2] (List.replicate 100 (same 0 1)))

-- Two ordinals agree on the first observation, but the later one
-- alone satisfies the second. No allocation depends on the label size.
#guard picks (search [3,2,1]
  [edge 0 1 [2^200,2^200,4] [4,2^200],edge 2 0 [7] [8,7,8]]) == some [1,1,0]

-- Only positions with no possible matching label disappear from the
-- initial board. Equal surviving labels retain both original ordinals.
#guard
  let ts := [edge 0 1 [9,5,5,11] [7,5]]
  let (n,ps) := Cover.matrix [4,2] ts
  let b := Cover.supported n ps ts
  b.rows.map (fun r => (r.port,r.choice)) == [(0,1),(0,2),(1,1)]

-- A pin removes two positions in the middle row. The last position
-- still supports label 7 on the next edge, while label 8 disappears.
#guard
  let ts := [edge 0 1 [1] [0,0,1], edge 1 2 [7,8,7] [8,7,7]]
  let (n,ps) := Cover.matrix [1,3,3] ts
  let b := Cover.supported n ps ts
  b.rows.map (fun r => (r.port,r.choice)) == [(0,0),(1,2),(2,1),(2,2)]

-- An equality on a different endpoint requires the later duplicate.
#guard picks (search [4,2,1] [edge 0 1 [9,5,5,11] [7,5],
  edge 0 2 [8,8,6,8] [6]]) == some [2,1,0]

-- A mismatch on one self row can double a column or leave it empty.
#guard picks (search [4] [edge 0 0 [0,1,1,2] [1,0,1,0]]) == some [2]
#guard checked (search [3,3,4] [edge 0 1 [0,1,0] [1,1,0],
  edge 1 2 [0,0,1] [1,1,0,1],edge 0 2 [1,2,1] [1,2,1,2]])
#guard unsupported (search [3] [edge 0 1 [0,0,1] [0,1]])
#guard exhausted (search [3,2] [edge 0 1 [0,0,1] [0,1]] 1)
#guard match search [3] [edge 0 0 [0,0,1] [1,1,0]] with
  | .failed => true
  | _ => false

-- Pick a later ordinal from a reversed observation using only the
-- preparation reserve. Its first position has the wrong label.
#guard
  let ns := [3,2]
  let ts := [edge 1 0 [4,9] [9,9,4]]
  checked (Cover.fallback ns ts (Cover.preparation ns ts))

-- The second observation pins the later row after the earlier row
-- was scanned. Its earliest surviving choice leads to a dead end.
-- The full search must still reach the unique consistent assignment.
#guard
  let ns := [3,2]
  let ts := [edge 0 1 [9,9,4] [9,4], edge 1 0 [0,1] [1,1,1]]
  (Cover.forward ns ts (Cover.blocked ts)).isNone &&
    picks (search ns ts) == some [2,1]

-- Test the replay hook itself. Equal incidence sets must retain both
-- original ordinals and each terminal check needs its own allowance.
open LFRelative.ExactCover (walk initial recover Replay)
#guard [0,1].all fun j =>
  let r : Replay := ⟨100,fun xs => recover xs == [j]⟩
  let todo := [LFRelative.ExactCover.Task.split (initial 0 [[[],[]]])]
  (walk 0 r.cost r.cost todo (some r)).isNone &&
    match walk 0 1000 1000 todo (some r) with
    | some (some xs,_) => recover xs == [j]
    | _ => false

-- The same predicate sees a direct number, an unresolved name and an
-- earlier alias. A bypass can select any of them. Check the original
-- positions through the full encoded record, including repeated keys.
private def guardedTest (alias : Bool) : Bool := Id.run do
  let base := 2^256 + 7
  let values := if alias then [base,3,3,base-1,0] else [2,3,3,base-1,0]
  let data := fun xs : List Nat => (⟨xs,List.replicate xs.length []⟩ : Resolved.Data)
  let rows := [data [2,3],data values,data [0,0]]
  let test : Resolved.GuardCheck := ⟨2,0,1,.above 1⟩
  let some p := Resolved.guardedLower base rows [test] | return false
  let some t := build p.sizes p.tests | return false
  for i in [:2] do
    for j in [:values.length] do
      for k in [:2] do
        let js := [i,j,k]
        let pass := k == 1 || j == 1 || j == 2 || (alias && j == 0 && i == 1)
        let digits := p.lift js
        match t.encode digits with
        | none => if pass then return false
        | some words =>
          let some cells := Record.prepare t.plan words | return false
          unless pass && Record.check t.plan words &&
            (t.decode (Record.values cells)).take rows.length == js do return false
  return true

#guard guardedTest false
#guard guardedTest true

#print axioms no_record
end No.ChoiceRelation.PropagationTests
