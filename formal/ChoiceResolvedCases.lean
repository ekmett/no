import ChoiceResolvedSound
import ChoiceExact

/- Test the actual arithmetic opening without invoking search. -/
namespace No.ChoiceRelation.Resolved.Cases
set_option autoImplicit false

private def row (xs : List Nat) : Data := ⟨xs,xs.map fun _ => []⟩

private def record (base : Nat) (rs : List Data) (js : List Nat) : Option (List Nat) := do
  let q ← lower base rs
  let p ← build q.sizes q.tests
  let ws ← p.encode (q.lift js)
  let cells ← Record.prepare p.plan ws
  guard (Record.check p.plan ws && p.decode (Record.values cells) == q.lift js)
  return ws

-- Equal resolved values preserve distinct direct and indirect choices.
-- The same requested slot must agree with two different names.
#guard Id.run do
  let rs := [row [3,4],row [4,3,10],⟨[6],[[(1,10),(1,4)]]⟩]
  let some x := record 10 rs [1,2,0] | return false
  let some y := record 10 rs [1,0,0] | return false
  return x != y && (record 10 rs [0,0,0]).isNone && (record 10 rs [0,1,0]).isNone

-- A non-atom stops at its own name. A reference to that name can
-- agree, while a second unrelated non-atom cannot use the same key.
#guard Id.run do
  let rs := [row [0],row [0,10],⟨[6],[[(1,10)]]⟩]
  return (record 10 rs [0,0,0]).isNone && (record 10 rs [0,1,0]).isSome

-- A single terminal key may have a very large address. A missing key
-- still permits a statement but no matching opening.
#guard Id.run do
  let k := 2^200
  let rs : Nat → List Data := fun v => [row [k],row [k+1],⟨[k],[[(1,v)]]⟩]
  let some q := lower (k+1) (rs 3) | return false
  return (build q.sizes q.tests).isSome && (record (k+1) (rs 3) [0,0,0]).isNone &&
    (record (k+1) (rs k) [0,0,0]).isSome

#print axioms lower_exact
end No.ChoiceRelation.Resolved.Cases
