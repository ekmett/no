import LFSequenceOpen

/- Check a lambda or application at its instantiated domain. A completed
   mismatch leaves the search its remaining allowance. An exhausted
   traversal has no continuation. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry arrayPrefix attemptAt inScope)

-- No primitive names, literal products or arithmetic in these terms.
def pureTerm : Raw → Bool
  | .atom (_+3) | .var _ => true
  | .lam body => pureTerm body
  | .app f x => pureTerm f && pureTerm x
  | _ => false

-- Names and numerals retain their own operand rules.
def callbackForm : Raw → Bool
  | .lam _ | .app .. => true
  | _ => false

-- Reserve pays for the syntax test. Each reference can be copied
-- once per ancestor in refs. A linear read can scan the binder stack
-- twice (lookup and update). Also pay for refs, its final list scan,
-- up to two flow nodes per constructor, and the outer grade.
def callbackCheck (ds : Array Entry) (stop : Nat) (q : Kernel.Grade)
    (a x : Raw) (fuel : Nat) : Option (Bool × Nat) := do
  let n ← LFRelative.Meter.reserve x fuel
  unless callbackForm x && pureTerm x do return (false,n.val)
  let nodes := (fuel-n.val)/2
  let cost := nodes * (3 * min nodes 256 + 5)
  guard (cost ≤ n.val)
  let k := n.val-cost
  unless inScope stop x do return (false,k)
  let (out,left) ← attemptAt (arrayPrefix ds stop) a x k
  let some u := out | return (false,left)
  return (decide (Usage.run (Quantitative.arg q u) [] = some []),left)

#print axioms callbackCheck
end No.LFSequencePlan
