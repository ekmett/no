import LFSequenceNumeral

/- A query can suggest a natural input from the exact literal in a
   declared proof's type. Each inverse step stays in the same width.
   The selected proof still has to establish the whole query. -/
namespace No.LFSequencePlan.Preimage
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)

def undo (op : Raw) (c y : Nat) : Option Nat := do
  guard (c < 2^256 ∧ y < 2^256)
  match op with
  | .add => guard (c ≤ y); return y-c
  | .mul => guard (0 < c ∧ y % c = 0); return y/c
  | _ => failure

-- Return the original row ordinal, never a declaration address, and
-- the literal that this proof needs from the selected assignment.
def inverse (ds : Array Entry) (start count : Nat) : Raw → Nat → Option (Nat × Nat)
  | .atom (i+3),v => do
    guard (start ≤ i ∧ i < start+count ∧ v < 2^256)
    guard (ds[i]?.any (·.ty == .nat))
    return (i-start,v)
  | .app (.app op (.num c)) x,y => do inverse ds start count x (← undo op c y)
  | .app (.app op x) (.num c),y => do inverse ds start count x (← undo op c y)
  | _,_ => none

-- Keep ordinary fields exactly as written. Every computed field must
-- match a bounded numeral at that position on the same declared head.
def fields (ds : Array Entry) (start count : Nat) : Raw → Raw → Option Requests
  | .atom (i+3),.atom (j+3) => do guard (i = j); return []
  | .app f (.app h x),.app g (.num n) => do
    let p ← inverse ds start count (.app h x) n
    return p :: (← fields ds start count f g)
  | .app f (.atom (a+3)),.app g (.atom (b+3)) => do guard (a = b); fields ds start count f g
  | .app f (.num a),.app g (.num b) => do guard (a = b ∧ a < 2^256); fields ds start count f g
  | _,_ => none

-- Only a fact visible at the query position may supply a preimage.
-- No assignment or graph is read while calculating these requests.
def claim (ds : Array Entry) (start count : Nat) (goal actual term : Raw) :
    Option Alias.Claims := do
  let .atom (i+3) := term | failure
  let d ← ds[i]?
  guard (d.ty = actual)
  guard (Schema.formed ds ds.size actual)
  let ls ← fields ds start count goal actual
  guard (!ls.isEmpty)
  return {literals := ls}

#print axioms claim
#print axioms inverse
#print axioms fields
end No.LFSequencePlan.Preimage
