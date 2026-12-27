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

-- A named operand keeps its declaration address. Its field can
-- be natural or a declared nominal sort, with no coercion.
def indexSort (rows : Array Entry) (stop : Nat) : Raw → Bool
  | .nat => true
  | .atom k => decide (prior rows stop k = some .universe)
  | _ => false

def namedField (rows : Array Entry) (stop : Nat) (dom : Raw) (i : Nat) :=
  indexSort rows stop dom && decide (prior rows stop i = some dom)

-- Numerals remain a separate case and have no declaration address.
def residualWith (rows : Array Entry) (stop : Nat) (comparisons : Bool) : Raw → Option Raw
  | .nat => some .universe
  -- Both domains are exactly nat, so the same named-field and
  -- bounded-literal checks below apply to either operand.
  | .lt | .ne => if comparisons then some Eliminators.comparisonType else none
  | .atom i => prior rows stop i
  | .app f (.num n) => do
    let .pi _ .nat body ← residualWith rows stop comparisons f | failure
    guard (n < 2^256)
    return body
  | .app f (.atom i) => do
    let .pi _ dom body ← residualWith rows stop comparisons f | failure
    guard (namedField rows stop dom i)
    return body
  | _ => none

def objectWith (rows : Array Entry) (stop : Nat) (comparisons : Bool) : Raw → Bool
  | .pi _ a b => objectWith rows stop comparisons a && objectWith rows stop comparisons b
  | t => decide (residualWith rows stop comparisons t = some .universe)

-- Keep the original flat grammar for direct application generation.
-- Only declaration checking also admits comparison propositions.
abbrev residual (rows : Array Entry) (stop : Nat) := residualWith rows stop false
abbrev object (rows : Array Entry) (stop : Nat) := objectWith rows stop false

def formed (rows : Array Entry) (stop : Nat) (ty : Raw) : Bool :=
  inScope stop ty && objectWith rows stop true ty

#print axioms formed

open Eliminators (Spine Telescope)
open LFRelative.Meter (reserve subst)

-- Query formation can require an immediate definition, even when
-- the eventual proof uses a longer conversion. One cell per earlier
-- synthesis slot records the required opaque name, when there is one.
abbrev Pins := Array (Option Nat)

def pin (start i j : Nat) (p : Pins) : Option Pins := do
  guard (start+3 ≤ i ∧ 3 ≤ j ∧ j < start+3)
  let k := i-(start+3)
  if h : k < p.size then
    guard (p[k] = none ∨ p[k] = some j)
    return p.set k (some j)
  failure

-- The two types have already passed the substitution size checks.
-- Keep exact heads. Only differing global arguments create obligations.
def compareArgs (start : Nat) : Raw → Raw → Pins → Option Pins
  | .app f (.atom i),.app g (.atom j),p => do
    let s ← compareArgs start f g p
    if i = j then pure s
    else if i < j then pin start j i s else pin start i j s
  | .app f (.num i),.app g (.num j),p =>
    if i = j ∧ i < 2^256 then compareArgs start f g p else none
  | a,b,p => if a = b then some p else none

-- Keep the original pending arguments of each product. Measure both
-- substitutions before comparing an operand's type with its domain.
def strict (rows : Array Entry) (start stop : Nat) (ls : Telescope) :
    Raw → Nat → Pins → Option (Spine × Nat × Pins)
  | .nat,fuel,p => some (⟨.universe,[],.skip⟩,fuel,p)
  -- Recheck comparison domains through the same paid applications
  -- and substitutions as every other trailing declaration.
  | .lt,fuel,p | .ne,fuel,p => some (⟨Eliminators.comparisonType,[],.skip⟩,fuel,p)
  | .num n,fuel,p =>
    if n < 2^256 then some (⟨.nat,[],.skip⟩,fuel,p) else none
  | .atom i,fuel,p => do return (⟨← prior rows stop i,[],.skip⟩,fuel,p)
  | .var i,fuel,p => do
    let work := 6 * ls.length
    guard (work ≤ fuel)
    let (_,a) ← ls[i]?
    let n ← reserve a (fuel-work)
    return (⟨Eliminators.lift (i+1) 0 a,[],Quantitative.lookup (ls.map Prod.fst) i⟩,n.val,p)
  | .app f x,fuel,p => do
    let (h,n,p) ← strict rows start stop ls f fuel p
    let .pi q a b := h.rest | failure
    let (arg,m,p) ← strict rows start stop ls x n p
    let (dom,l) ← (subst h.args a m).map Subtype.val
    let (ty,r) ← (subst arg.args arg.rest l).map Subtype.val
    let p ← compareArgs start ty dom p
    return (⟨b,x::h.args,.seq h.flow (Quantitative.arg q arg.flow)⟩,r,p)
  | _,_,_ => none

-- A binder's domain is relative to the preceding telescope. Formation
-- does not consume a resource, but a large domain still needs grade zero.
def sortOf (rows : Array Entry) (start stop : Nat) (ls : Telescope) :
    Raw → Nat → Pins → Option (Kernel.Class × Nat × Pins)
  | .universe,fuel,p => some (.kind,fuel,p)
  | .pi q a b,fuel,p => do
    let (c,n,p) ← sortOf rows start stop ls a fuel p
    guard (c = .object ∨ q = .zero)
    sortOf rows start stop ((q,a)::ls) b n p
  | t,fuel,p => do
    let (h,n,p) ← strict rows start stop ls t fuel p
    let (ty,m) ← (subst h.args h.rest n).map Subtype.val
    guard (ty = .universe)
    return (.object,m,p)

def classifyWith (rows : Array Entry) (start stop : Nat) (ty : Raw) (fuel : Nat)
    (p : Pins) : Option (Kernel.Class × Nat × Pins) := do
  let left ← reserve ty fuel
  guard (inScope stop ty)
  sortOf rows start stop [] ty left.val p

-- With no binding window, formation must hold for every history.
def classify (rows : Array Entry) (stop : Nat) (ty : Raw) (fuel : Nat) :
    Option (Kernel.Class × Nat) := do
  let (c,left,_) ← classifyWith rows 0 stop ty fuel #[]
  return (c,left)

#print axioms classifyWith
#print axioms classify
end No.LFSequencePlan.Schema
