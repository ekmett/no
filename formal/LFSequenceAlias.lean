import LFSequenceOpen

/- A flat declaration may give a repeated query variable distinct
   names. Keep its original operands and collect only the equalities
   that can be checked from the chosen earlier binding window. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)
open LFRelative.Sequence (Query)
open LFRelative.Sequence.Capture (Bank)

namespace Alias
abbrev Needs := List (Nat × Nat)

-- A trailing opaque name can match itself, but it cannot appear in
-- a request. The operand on the left of a request must be live.
def compare (base count i j : Nat) (xs : Needs) : Option Needs := do
  if i = j then return xs
  guard (3 ≤ i ∧ i < base+count ∧ 3 ≤ j ∧ j < base+count)
  if base ≤ i then return (i-base,j)::xs
  guard (base ≤ j)
  return (j-base,i)::xs

-- Names and literals can have the same numeric representation. They
-- use separate selector labels and preserve their original syntax.
structure Claims where
  names : Needs := []
  literals : Needs := []
  deriving DecidableEq

def agree (base count : Nat) (dom : Raw) (xs : Claims) : Raw → Raw → Option Claims
  | .atom i,.atom j => do return {xs with names := ← compare base count i j xs.names}
  | .num i,.num j => if i = j then some xs else none
  | .atom i,.num n | .num n,.atom i => do
    guard (dom = .nat ∧ base ≤ i ∧ i < base+count ∧ n < 2^256)
    return {xs with literals := (i-base,n)::xs.literals}
  | _,_ => none

def field (base count : Nat) (dom value : Raw) (b : Bank) (xs : Claims) :
    Raw → Option (Bank × Claims)
  | .var h => do
    match ← b[h]? with
    | none => return (b.setIfInBounds h (some (dom,value)),xs)
    | some (d,prev) =>
      guard (d = dom)
      return (b,← agree base count dom xs prev value)
  | fixed => if fixed = value then some (b,xs) else none

def spine (ds : Array Entry) (base count : Nat) (b : Bank) :
    Raw → Raw → Option (Raw × Bank × Claims)
  | .atom (i+3),.atom (j+3) => do
    guard (i = j)
    return (← Schema.prior ds ds.size (i+3),b,{})
  | .app f x,.app g (.atom (i+3)) => do
    let (.pi _ dom body,c,xs) ← spine ds base count b f g | failure
    guard (Schema.namedField ds ds.size dom (i+3))
    let (d,ys) ← field base count dom (.atom (i+3)) c xs x
    return (body,d,ys)
  | .app f x,.app g (.num i) => do
    let (.pi _ .nat body,c,xs) ← spine ds base count b f g | failure
    guard (i < 2^256)
    let (d,ys) ← field base count .nat (.num i) c xs x
    return (body,d,ys)
  | _,_ => none

def width : Raw → Nat
  | .app f _ => width f + 1
  | _ => 0
end Alias

def aliasNeeds (ds : Array Entry) (start count : Nat) (q : Query)
    (actual : Raw) : Option Alias.Claims := do
  guard (q.arity ≠ 0 ∧ q.arity ≤ Alias.width q.goal ∧ start+count ≤ ds.size)
  guard (Schema.formed ds ds.size actual)
  let (.universe,b,xs) ← Alias.spine ds (start+3) count
    (Array.replicate q.arity none) q.goal actual | failure
  guard (b.size = q.arity ∧ b.all Option.isSome)
  return xs

#print axioms aliasNeeds
end No.LFSequencePlan
