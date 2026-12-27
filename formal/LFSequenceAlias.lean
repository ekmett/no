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

def field (base count k i : Nat) (b : Bank) (xs : Needs) : Raw → Option (Bank × Needs)
  | .atom j => if i = j then some (b,xs) else none
  | .var h => do
    match ← b[h]? with
    | none => return (b.setIfInBounds h (some (.atom k,.atom i)),xs)
    | some (.atom d,.atom j) =>
      guard (d = k)
      return (b,← compare base count j i xs)
    | _ => failure
  | _ => none

-- Literals introduce no selector equations. Repeated captures require
-- the same value in the same natural domain as the first occurrence.
def literal (i : Nat) (b : Bank) : Raw → Option Bank
  | .num j => if i = j then some b else none
  | .var h => do
    match ← b[h]? with
    | none => return b.setIfInBounds h (some (.nat,.num i))
    | some (.nat,.num j) => if i = j then some b else none
    | _ => failure
  | _ => none

def spine (ds : Array Entry) (base count : Nat) (b : Bank) :
    Raw → Raw → Option (Raw × Bank × Needs)
  | .atom (i+3),.atom (j+3) => do
    guard (i = j)
    return (← Schema.prior ds ds.size (i+3),b,[])
  | .app f x,.app g (.atom (i+3)) => do
    let (.pi _ (.atom k) body,c,xs) ← spine ds base count b f g | failure
    guard (Schema.prior ds ds.size (i+3) = some (.atom k))
    let (d,ys) ← field base count k (i+3) c xs x
    return (body,d,ys)
  | .app f x,.app g (.num i) => do
    let (.pi _ .nat body,c,xs) ← spine ds base count b f g | failure
    guard (i < 2^256)
    return (body,← literal i c x,xs)
  | _,_ => none

def width : Raw → Nat
  | .app f _ => width f + 1
  | _ => 0
end Alias

def aliasNeeds (ds : Array Entry) (start count : Nat) (q : Query)
    (actual : Raw) : Option (List (Nat × Nat)) := do
  guard (q.arity ≠ 0 ∧ q.arity ≤ Alias.width q.goal ∧ start+count ≤ ds.size)
  guard (Schema.formed ds ds.size actual)
  let (.universe,b,xs) ← Alias.spine ds (start+3) count
    (Array.replicate q.arity none) q.goal actual | failure
  guard (b.size = q.arity ∧ b.all Option.isSome)
  return xs

#print axioms aliasNeeds
end No.LFSequencePlan
