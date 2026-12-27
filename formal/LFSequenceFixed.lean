import LFRelativeChain
import LFSequenceSchema
import ChoicePartial
import ChoiceRelation

namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open LFRelative.Sequence (Check History Schedule fixedAt)
open Explicit (Raw)

-- Only real declaration slots enter history. Prefix and trailing
-- opaque declarations have no installed body.
def history (start : Nat) (ts : List Raw) (i endPos : Nat) : History :=
  (List.replicate start none ++ (ts.take i).map some ++
    List.replicate (endPos-(start+i)) none).toArray

namespace Fixed

inductive Test where
  | above (lo : Nat)
  | below (hi : Nat)
  | equal (value : Nat)

-- Only a direct strict comparison by decide, or a proof with the
-- matching unary family and a fixed natural index, can propose a value.
def test (ds : Array Entry) (slot : Nat) (c : Check) : Option Test := do
  guard (slot < c.stop ∧ c.stop ≤ ds.size ∧ ds[slot]?.map Entry.ty = some .nat)
  match c.term,c.goal with
  | .decide,.app (.app .lt (.num lo)) (.atom i) =>
    guard (i = slot+3 ∧ lo < 2^256)
    return .above lo
  | .decide,.app (.app .lt (.atom i)) (.num hi) =>
    guard (i = slot+3 ∧ hi < 2^256)
    return .below hi
  | .atom (j+3),.app (.atom (f+3)) (.atom i) =>
    guard (i = slot+3 ∧ j < c.stop ∧ f < j)
    let .pi _ .nat .universe ← ds[f]?.map Entry.ty | failure
    let .app (.atom k) (.num h) ← ds[j]?.map Entry.ty | failure
    guard (k = f+3 ∧ h < 2^256)
    return .equal h
  | _,_ => failure

-- The least solution of an individual check is a proposal only.
-- In particular a lone lower bound does not authorize enumeration.
def Test.first : Test → Option Nat
  | .above lo => if lo+1 < 2^256 then some (lo+1) else none
  | .below hi => if 0 < hi then some 0 else none
  | .equal h => some h

-- Locate a possible operand before consulting its checked declaration.
-- The spelling, primitive and type still have to pass test.
def address (c : Check) : Option Nat :=
  match c.goal with
  | .app (.app .lt (.atom (i+3))) (.num _) | .app _ (.atom (i+3)) => some i
  | _ => none

def offers (ds : Array Entry) (checks : List Check) :=
  checks.filterMap fun c => do
    let i ← address c
    return (i,← (← test ds i c).first)

def Test.holds (n : Nat) : Test → Bool
  | .above lo => decide (lo < n)
  | .below hi => decide (n < hi)
  | .equal h => decide (n = h)

def refuted (ds : Array Entry) (start : Nat) (c : Check) (terms : List Raw) : Bool :=
  match address c with
  | some slot =>
    decide (start ≤ slot ∧ slot < c.stop) &&
      match terms[slot-start]? with
      | some (.num n) => decide (n < 2^256) && (test ds slot c).any fun t => !t.holds n
      | _ => false
  | none => false

def visible (start count : Nat) (c : Check) := min count (c.stop-start)

-- Only the prefix seen by at least one check participates in replay.
def span (s : Schedule) (start : Nat) :=
  s.checks.foldr (fun c k => max (visible start s.targets.length c) k) 0

-- Keep the exact source order. An unsupported proof or exhausted
-- grant remains unknown, independently of any other assignment.
def run (ds : Array Entry) (start count : Nat) (terms : List Raw) :
    List Check → Nat → Option Bool
  | [],_ => some true
  | c::cs,fuel => do
    guard (start < c.stop ∧ c.stop ≤ ds.size ∧ c.stop+2 ≤ fuel)
    if refuted ds start c terms then return false
    let past := history start terms (visible start count c) c.stop
    let left ← (fixedAt ds past c (fuel-(c.stop+2))).toOption
    run ds start count terms cs left

-- The wider fallback has no negative verdict. Successful checks
-- in a history with one body survive every completion of that slot.
-- An earlier assertion sees the unchanged, shorter declaration prefix.
def runOne (ds : Array Entry) (start slot : Nat) (term : Raw) :
    List Check → Nat → Option Nat
  | [],fuel => some fuel
  | c::cs,fuel => do
    guard (start < c.stop ∧ c.stop ≤ ds.size ∧ c.stop+2 ≤ fuel)
    guard (c.term matches .atom _ | .decide)
    let (.object,after) ← Schema.classify ds c.stop c.goal (fuel-(c.stop+2)) | failure
    let past := (Array.replicate c.stop none).setIfInBounds slot (some term)
    let left ← (fixedAt ds past c after).toOption
    runOne ds start slot term cs left

#print axioms runOne

-- Keep unknown outcomes distinct from checked mismatches. Every
-- ordinal receives the same share it had before any exclusions.
inductive Coverage where
  | full
  | incomplete
  | stalled
  deriving DecidableEq

structure Report where
  bits : List Bool := []
  unknown : Bool := false
  live : Bool := false

def Report.push (outcome : Option Bool) (r : Report) : Report :=
  match outcome with
  | some true => {r with bits := true::r.bits, live := true}
  | some false => {r with bits := false::r.bits}
  | none => {r with bits := false::r.bits, unknown := true}

def Report.coverage (r : Report) :=
  if r.unknown then (if r.live then Coverage.incomplete else .stalled) else .full

abbrev Columns := List (Array Raw)

def read : Columns → List Nat → Option (List Raw)
  | [],[] => some []
  | xs::more,j::js => do return (← xs[j]?) :: (← read more js)
  | _,_ => none

def inspect (attempt : Nat → Option Bool) (indices : List Nat) : Report :=
  indices.foldr (fun i => Report.push (attempt i)) {}

def attempt (s : Schedule) (start fuel : Nat) (cols : Columns) (sizes : List Nat) :=
  let ds := s.decls.toArray
  let grant := fuel / ChoiceTape.count sizes
  let count := s.targets.length
  fun rank => do
    let terms ← read cols (ChoiceTape.unpack sizes rank)
    run ds start count terms s.checks grant

def audit (s : Schedule) (start fuel : Nat) (cols : Columns) (sizes : List Nat) :=
  inspect (attempt s start fuel cols sizes) (List.range (ChoiceTape.count sizes))

def Accepted (mask : List Bool) (js : List Nat) :=
  ∃ j, js[0]? = some j ∧ mask[j]? = some true

-- Compare each original position to the constant label 1 on the same
-- row. This adds no auxiliary choice and preserves all earlier ordinals.
def observation (mask : List Bool) : ChoiceRelation.Observation :=
  ⟨⟨0,mask.map Bool.toNat⟩,⟨0,List.replicate mask.length 1⟩⟩

def attach (p : ChoiceRelation.Partial.Reduction) (mask : List Bool) :
    Option ChoiceRelation.Partial.Reduction := do
  guard (p.sizes[0]? = some mask.length ∧ 0 < mask.length ∧ mask.length ≤ 4095)
  let q := {p with tests := observation mask :: p.tests}
  guard (ChoiceRelation.preflight q.sizes q.tests)
  return q

#print axioms test
#print axioms run
#print axioms attach
end Fixed
end No.LFSequencePlan
