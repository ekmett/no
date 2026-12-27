import ChoicePayload
import LFRelativeSequence

/- Compare only the two written natural positions. Named evidence
   retains its proof address and need not assert a true comparison. -/
namespace No.LFSequencePlan.Payload
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)
open ChoiceRelation.Payload (Arg Test)

def operand (ds : Array Entry) (start count stop : Nat) : Raw → Option Arg
  | .num n => if n < 2^256 then some (.lit n) else none
  | .atom (i+3) => do
    guard (start ≤ i ∧ i < start+count ∧ i < stop ∧ ds[i]?.map Entry.ty = some .nat)
    return .cell (i-start)
  | _ => none

def comparison (ds : Array Entry) (start count stop : Nat) : Raw → Option Test
  | .app (.app .lt x) y => do
    return .lt (← operand ds start count stop x) (← operand ds start count stop y)
  | .app (.app .ne x) y => do
    return .ne (← operand ds start count stop x) (← operand ds start count stop y)
  | _ => none

def equalities (x y : Arg) : List Test :=
  if x = y then [] else [.eq x y]

def agreement : Test → Test → Option (List Test)
  | .lt a b,.lt x y | .ne a b,.ne x y => some (equalities a x ++ equalities b y)
  | _,_ => none

def condition (ds : Array Entry) (start count stop : Nat) (goal term : Raw) :
    Option (List Test) := do
  let wanted ← comparison ds start count stop goal
  match term with
  | .decide => return [wanted]
  | .atom (i+3) =>
    guard (i < stop)
    let d ← ds[i]?
    let stated ← comparison ds start count i d.ty
    agreement stated wanted
  | _ => failure

#print axioms comparison
#print axioms agreement
#print axioms condition
end No.LFSequencePlan.Payload
