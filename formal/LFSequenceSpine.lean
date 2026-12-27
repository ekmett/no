import LFSequenceSchema
import LFRelativeVisibility

/- Progress along a declared head using explicitly supplied names.
   A pending product keeps its original grade and domain. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)

abbrev Requests := List (Nat × Nat)

-- Keep distinct earlier names, even when their bodies agree. Only
-- operand positions may need conversion. Family heads remain fixed.
def matchSpines (start stop : Nat) (nested : Bool) : Raw → Raw → Option Requests
  | .atom i,.atom j => if i = j then some [] else none
  | .app f (.atom i),.app g (.atom j) => do
    let xs ← matchSpines start stop nested f g
    if i = j then return xs
    else
      guard (i < stop+3 ∧ j < stop+3 ∧ 3 ≤ i ∧ 3 ≤ j)
      if start+3 ≤ i then return (i-(start+3),j)::xs
      else
        guard (start+3 ≤ j)
        return (j-(start+3),i)::xs
  | .app f (.app h x),.app g (.app k y) => do
    guard nested
    let xs ← matchSpines start stop nested f g
    let ys ← matchSpines start stop nested (.app h x) (.app k y)
    return ys ++ xs
  | .app f (.num i),.app g (.num j) => do
    guard (i = j ∧ i < 2^256)
    matchSpines start stop nested f g
  | .pi q a b,.pi r x y => do
    guard (q = r)
    return (← matchSpines start stop nested a x) ++ (← matchSpines start stop nested b y)
  | .nat,.nat => some []
  | _,_ => none

-- Generated applications require nominal domains and codomains.
-- Keep their preflight and head scans on the original flat grammar.
abbrev matchType (start stop : Nat) := matchSpines start stop false

structure Spine where
  term : Raw
  ty : Raw
  needs : Requests
  binders : List String
  depth : Nat

def beginAt (ds : Array Entry) (stop i : Nat) : Option Spine := do
  let ty ← Schema.prior ds stop i
  let decl ← ds[i-3]?
  return ⟨.atom i,ty,[],decl.binders,1⟩

-- Even a hidden slot consumes a named operand (rendered in braces).
-- A domain can itself contain products. Consume their tags before
-- looking for the next parameter. Substituting an atom adds no tags.
def Spine.argument (ds : Array Entry) (start stop : Nat) (tags : List String)
    (a : Raw) (j : Nat) : Option (List String × Requests) := do
  let tag::tail := tags | failure
  guard (tag ∈ ["arrow","pi","implicit"])
  let (_,rest) ← LFRelative.Readback.split a tail
  let actual ← Schema.prior ds stop j
  return (rest,← matchType start stop a actual)

-- Outer failure spends the optional extension's budget. An ordinary
-- mismatch still returns the remaining allowance. The domain scan pays
-- for tag splitting, then a quadratic allowance covers structural
-- comparison and request concatenation even for product domains.
def Spine.push (ds : Array Entry) (start stop : Nat) (s : Spine)
    (j fuel : Nat) : Option (Option Spine × Nat) := do
  let f+1 := fuel | failure
  let .pi _ a body := s.ty | return (none,f)
  let m ← LFRelative.Meter.reserve a f
  let nodes := (f-m.val) / 2
  let cost := nodes*(nodes+1)
  guard (cost ≤ m.val)
  let left := m.val-cost
  let some (tags,asks) := argument ds start stop s.binders a j | return (none,left)
  guard (s.depth < 256)
  let (ty,r) ← (LFRelative.Meter.subst [.atom j] body left).map Subtype.val
  return (some ⟨.app s.term (.atom j),ty,asks ++ s.needs,tags,s.depth+1⟩,r)

def Spine.replay (ds : Array Entry) (start stop : Nat) :
    Raw → Nat → Option (Spine × Nat)
  | .atom i,fuel => do return (← beginAt ds stop i,fuel)
  | .app f (.atom j),fuel => do
    let (s,n) ← Spine.replay ds start stop f fuel
    let (some next,left) ← s.push ds start stop j n | failure
    return (next,left)
  | _,_ => none

def inferSpine (ds : Array Entry) (start stop : Nat) (t : Raw) (fuel : Nat) :
    Option (Spine × Nat) := do
  let n ← LFRelative.Meter.reserve t fuel
  Spine.replay ds start stop t n.val

#print axioms Spine.push
#print axioms inferSpine
end No.LFSequencePlan
