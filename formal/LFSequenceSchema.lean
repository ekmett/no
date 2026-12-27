import LFRelativeChain

/- Test a type against the declarations before its source position.
   Previous answers have fixed declared types. No answer needs to be
   selected to check formation in this fragment. -/
namespace No.LFSequencePlan.Schema
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry arrayPrefix inScope)

-- The first three global keys are primitives, outside this grammar.
def prior (rows : Array Entry) (stop i : Nat) : Option Raw :=
  if i < 3 then none else (arrayPrefix rows stop).globals i

-- Consume one domain for each operand. Only a nominal domain can be
-- consumed and its operand must be a global of exactly that type.
def residual (rows : Array Entry) (stop : Nat) : Raw → Option Raw
  | .atom i => prior rows stop i
  | .app f (.atom i) => do
    let .pi _ (.atom k) body ← residual rows stop f | failure
    guard (prior rows stop k = some .universe)
    guard (prior rows stop i = some (.atom k))
    return body
  | _ => none

def object (rows : Array Entry) (stop : Nat) : Raw → Bool
  | .pi _ a b => object rows stop a && object rows stop b
  | t => decide (residual rows stop t = some .universe)

def formed (rows : Array Entry) (stop : Nat) (ty : Raw) : Bool :=
  inScope stop ty && object rows stop ty

#print axioms formed

open Eliminators (Spine Telescope)
open LFRelative.Meter (reserve subst)

-- Keep the original pending arguments of each product. Measure both
-- substitutions before comparing an operand's type with its domain.
-- Literal agreement does not rely on any future choice of bodies.
def strict (rows : Array Entry) (stop : Nat) (ls : Telescope) :
    Raw → Nat → Option (Spine × Nat)
  | .atom i,fuel => do return (⟨← prior rows stop i,[],.skip⟩,fuel)
  | .var i,fuel => do
    let work := 6 * ls.length
    guard (work ≤ fuel)
    let (_,a) ← ls[i]?
    let n ← reserve a (fuel-work)
    return (⟨Eliminators.lift (i+1) 0 a,[],Quantitative.lookup (ls.map Prod.fst) i⟩,n.val)
  | .app f x,fuel => do
    let (h,n) ← strict rows stop ls f fuel
    let .pi q a b := h.rest | failure
    let (arg,m) ← strict rows stop ls x n
    let (dom,l) ← (subst h.args a m).map Subtype.val
    let (ty,r) ← (subst arg.args arg.rest l).map Subtype.val
    guard (ty = dom)
    return (⟨b,x::h.args,.seq h.flow (Quantitative.arg q arg.flow)⟩,r)
  | _,_ => none

-- A binder's domain is relative to the preceding telescope. Formation
-- does not consume a resource, but a large domain still needs grade zero.
def sortOf (rows : Array Entry) (stop : Nat) (ls : Telescope) :
    Raw → Nat → Option (Kernel.Class × Nat)
  | .universe,fuel => some (.kind,fuel)
  | .pi q a b,fuel => do
    let (c,n) ← sortOf rows stop ls a fuel
    guard (c = .object ∨ q = .zero)
    sortOf rows stop ((q,a)::ls) b n
  | t,fuel => do
    let (h,n) ← strict rows stop ls t fuel
    let (ty,m) ← (subst h.args h.rest n).map Subtype.val
    guard (ty = .universe)
    return (.object,m)

def classify (rows : Array Entry) (stop : Nat) (ty : Raw) (fuel : Nat) :
    Option (Kernel.Class × Nat) := do
  let left ← reserve ty fuel
  guard (inScope stop ty)
  sortOf rows stop [] ty left.val

#print axioms classify
end No.LFSequencePlan.Schema
