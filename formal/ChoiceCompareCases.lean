import ChoiceResolvedPairSound
import ChoiceCompareSound

/- Endpoints can repeat labels or share the same underlying row.
   The selector positions must still be recovered exactly. -/
namespace No.ChoiceRelation.Ordered
set_option autoImplicit false
open Partial (Reduction)

private def record (p : Reduction) (raw : List Nat) : Option (List Nat) := do
  let tape ← build p.sizes p.tests
  let full := p.lift raw
  let ws ← tape.encode full
  let cells ← Record.prepare tape.plan ws
  guard (Record.check tape.plan ws && tape.decode (Record.values cells) == full)
  return ws

-- One encodes the natural zero. Zero itself and keys above the
-- numeric interval are not numbers, even if their ranks coincide.
#guard Id.run do
  let keys := [0,1,2^256,1,2^256+1]
  let p : Reduction := ⟨[2,keys.length,keys.length],[],id⟩
  let lt : Rule := ⟨0,0,⟨1,keys⟩,⟨2,keys⟩,true⟩
  let some q := lower p [lt] | return false
  let some a := record q [0,1,2] | return false
  let some b := record q [0,3,2] | return false
  return a != b && (record q [0,2,1]).isNone && (record q [0,1,3]).isNone &&
    (record q [0,0,2]).isNone && (record q [0,1,4]).isNone && (record q [1,0,4]).isSome

-- Dissatisfied comparisons constrain only their own candidate.
-- A selected self-disequality is impossible but still compiles.
#guard Id.run do
  let x : Endpoint := ⟨1,[1,2]⟩
  let y : Endpoint := ⟨2,[1,2]⟩
  let p : Reduction := ⟨[2,2,2],[],id⟩
  let some q := lower p [⟨0,0,x,x,false⟩,⟨0,1,x,y,false⟩] | return false
  return (record q [1,0,1]).isSome && (record q [1,1,0]).isSome &&
    (record q [1,1,1]).isNone && (record q [0,0,1]).isNone

-- The third row can refer back through the second. Different paths
-- to the same number keep distinct openings. A guarded branch also
-- has to meet its unary comparison, while the other branch is free.
#guard Id.run do
  let base := 2^256+5
  let row := fun xs : List Nat => (⟨xs,List.replicate xs.length []⟩ : Resolved.Data)
  let rows := [row [1,2], row [base,2], row [base+1,2,3,base-1,0], row [0,0]]
  let some q := Resolved.pairLower base rows [⟨3,0,0,.below 1⟩] [⟨3,0,0,2,.lt⟩] | return false
  let some a := record q [0,1,0,0] | return false
  let some b := record q [0,1,1,0] | return false
  return a != b && (record q [0,0,0,0]).isNone && (record q [1,1,2,0]).isNone &&
    (record q [0,1,3,0]).isNone && (record q [0,1,4,0]).isNone &&
    (record q [1,1,3,1]).isSome && (record q [1,1,4,1]).isSome

#print axioms lower_exact
end No.ChoiceRelation.Ordered
