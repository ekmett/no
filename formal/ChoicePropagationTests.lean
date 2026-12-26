import ChoicePropagation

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

#print axioms no_record
end No.ChoiceRelation.PropagationTests
