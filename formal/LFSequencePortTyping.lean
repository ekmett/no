import LFSequenceTemplate

/- A group of operands shares a continuation precisely when every
   checked push gives the same residual type, name and literal requests.
   Check each alternative at its own declaration address and carry
   only the first result to the next group. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)

namespace Ports

-- Stop at the first difference. Inspect one pair per paid step.
def sameNeeds : Requests → Requests → Nat → Option (Bool × Nat)
  | [],[],n => some (true,n)
  | x::xs,y::ys,n+1 => if x = y then sameNeeds xs ys n else some (false,n)
  | _::_,_::_,0 => none
  | _,_,n => some (false,n)

def verify (ds : Array Entry) (start stop : Nat) (s rep : Spine) :
    List Nat → Nat → Option (Bool × Nat)
  | [],n => some (true,n)
  | j::js,n => do
    let (choice,m) ← s.pushOperand ds start stop (.atom j) n
    let some a := choice | return (false,m)
    let k ← LFRelative.Meter.reserve a.ty m
    if a.ty ≠ rep.ty then return (false,k.val)
    let (names,n) ← sameNeeds a.needs rep.needs k.val
    if names then
      let (numbers,left) ← sameNeeds a.literals rep.literals n
      if numbers then verify ds start stop s rep js left else return (false,left)
    else return (false,n)

end Ports

-- Outer failure is exhaustion. The inner option distinguishes a
-- checked group from an incompatible one at the remaining allowance.
def validateGroup (ds : Array Entry) (start stop : Nat) (s : Spine)
    (ids : List Nat) (fuel : Nat) : Option (Option Spine × Nat) := do
  let f+1 := fuel | failure
  let j::js := ids | return (none,f)
  let (first,n) ← s.pushOperand ds start stop (.atom j) f
  let some rep := first | return (none,n)
  let (same,left) ← Ports.verify ds start stop s rep js n
  return (if same then some rep else none,left)

def Ports.advance (ds : Array Entry) (start stop : Nat) :
    List (List Nat) → Spine → Nat → Option (Spine × Nat)
  | [],s,n => some (s,n)
  | ids::rest,s,n => do
    let (some next,left) ← validateGroup ds start stop s ids n | failure
    advance ds start stop rest next left

def validTemplate (ds : Array Entry) (start stop : Nat) (t : Template) (fuel : Nat) :
    Option (Spine × Nat) := do
  let (s,n) ← inferSpine ds start stop t.head fuel
  Ports.advance ds start stop t.args s n

#print axioms validateGroup
#print axioms validTemplate
end No.LFSequencePlan
