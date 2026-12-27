import LFSequenceTemplate

/- A group of operands shares a continuation precisely when every
   checked push gives the same residual type, name and literal requests.
   Only names may vary. Every other operand occupies a singleton
   position, with the same syntax in all applications of the group. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)

namespace Ports

-- Stop at the first difference. Inspect one pair per paid step.
def sameNeeds : Requests → Requests → Nat → Option (Bool × Nat)
  | [],[],n => some (true,n)
  | x::xs,y::ys,n+1 => if x = y then sameNeeds xs ys n else some (false,n)
  | _::_,_::_,0 => none
  | _,_,n => some (false,n)

def verify (ds : Array Entry) (start stop : Nat) (s rep : Spine) :
    List Raw → Nat → Option (Bool × Nat)
  | [],n => some (true,n)
  | .atom j::js,n => do
    let (choice,m) ← s.pushOperand ds start stop (.atom j) n
    let some a := choice | return (false,m)
    let k ← LFRelative.Meter.reserve a.ty m
    if a.ty ≠ rep.ty then return (false,k.val)
    let (names,n) ← sameNeeds a.needs rep.needs k.val
    if names then
      let (numbers,left) ← sameNeeds a.literals rep.literals n
      if numbers then verify ds start stop s rep js left else return (false,left)
    else return (false,n)
  | _::_,n+1 => some (false,n)
  | _::_,0 => none

-- Only names can vary. The first operand still passes the full
-- domain, scope and usage checks in pushOperand.
def admissible : Raw → List Raw → Bool
  | .atom _,_ => true
  | .num _,[] | .lam _,[] | .decide,[] | .app ..,[] => true
  | _,_ => false

end Ports

-- Outer failure is exhaustion. The inner option distinguishes a
-- checked group from an incompatible one at the remaining allowance.
def validateGroup (ds : Array Entry) (start stop : Nat) (s : Spine)
    (ids : List Raw) (fuel : Nat) : Option (Option Spine × Nat) := do
  let f+1 := fuel | failure
  let j::js := ids | return (none,f)
  unless Ports.admissible j js do return (none,f)
  let (first,n) ← s.pushOperand ds start stop j f
  let some rep := first | return (none,n)
  let (same,left) ← Ports.verify ds start stop s rep js n
  return (if same then some rep else none,left)

def Ports.advance (ds : Array Entry) (start stop : Nat) :
    List (List Raw) → Spine → Nat → Option (Spine × Nat)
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
