import PermutationSharedSound

/- Exercise the shared record and its source-order inverse independently
   of any proposal algorithm. -/
namespace No.PermutationRelation.Shared
set_option autoImplicit false

private def same (i j : Nat) : Observation := ⟨⟨i,[9,3,7]⟩,⟨j,[9,3,7]⟩⟩
private def turn (i j : Nat) : Observation := ⟨⟨i,[9,3,7]⟩,⟨j,[7,9,3]⟩⟩

private def flat : Row Nat := ⟨[2,2,2],[2,2,2],none⟩
private def left : Row Nat := ⟨[5,5,9],[5,9,5],some [1,2,0]⟩
private def right : Row Nat := ⟨[9,5,5],[5,9,5],none⟩

private def read (p : Tape) (js : List (List Nat)) : Option (List Nat) := do
  let ws ← p.encode js
  let xs ← Record.prepare p.plan ws
  guard (Record.check p.plan ws && p.decode (Record.values xs) == js)
  return ws

-- Two interleaved components. Fixing the first one leaves the second
-- free. A crossed choice in either component is rejected.
#guard Id.run do
  let some p := compact [left,flat,right,flat] [turn 0 2,turn 1 3] | return false
  let some a := read p [[1,2,0],[0,1,2],[2,0,1],[1,2,0]] | return false
  let some b := read p [[1,2,0],[1,0,2],[2,0,1],[2,1,0]] | return false
  return a != b && (p.encode [[1,2,0],[0,1,2],[2,0,1],[2,1,0]]).isNone &&
    (p.encode [[0,2,1],[0,1,2],[1,0,2],[1,2,0]]).isNone

-- No artificial secret survives a pin fixing every column.
#guard Id.run do
  let some p := compact [left,right] [turn 0 1] | return false
  let some q := compact [flat] [same 0 0] | return false
  return p.plan.slots.isEmpty && read p [[1,2,0],[2,0,1]] == some [] &&
    (read q [[2,1,0]]).isSome

-- The two rows have valid individual orders but no joint order.
-- Retain their original comparison so even locally valid words fail.
#guard Id.run do
  let a : Row Nat := ⟨[1,2,3],[1,2,3],none⟩
  let b : Row Nat := ⟨[1,2,3],[2,3,1],none⟩
  let some separate := PermutationRelation.build [a,b] [] | return false
  let some ws := read separate [[0,1,2],[1,2,0]] | return false
  let tests := [same 0 1]
  let some kept := build [a,b] tests | return false
  return (compact [a,b] tests).isNone && !Record.check kept.plan ws

#print axioms compact_exists
end No.PermutationRelation.Shared
