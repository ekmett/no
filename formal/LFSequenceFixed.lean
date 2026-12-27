import LFRelativeChain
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

def offers (ds : Array Entry) (slot : Nat) (checks : List Check) :=
  checks.filterMap fun c => (test ds slot c).bind Test.first

def Test.holds (n : Nat) : Test → Bool
  | .above lo => decide (lo < n)
  | .below hi => decide (n < hi)
  | .equal h => decide (n = h)

def refuted (ds : Array Entry) (slot : Nat) (c : Check) : Raw → Bool
  | .num n => decide (n < 2^256) && (test ds slot c).any fun t => !t.holds n
  | _ => false

-- Do not classify an unsupported check or a spent allowance as a
-- false condition. Only a concrete numeric mismatch can return false.
def run (ds : Array Entry) (start : Nat) (term : Raw) :
    List Check → Nat → Option Bool
  | [],_ => some true
  | c::cs,fuel => do
    guard (start < c.stop ∧ c.stop ≤ ds.size ∧ c.stop+2 ≤ fuel)
    if refuted ds start c term then return false
    let left ← (fixedAt ds (history start [term] 1 c.stop) c (fuel-(c.stop+2))).toOption
    run ds start term cs left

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

def inspect (s : Schedule) (start grant : Nat) (terms : List Raw) : Report :=
  let ds := s.decls.toArray
  terms.foldr (fun t => Report.push (run ds start t s.checks grant)) {}

def audit (s : Schedule) (start fuel : Nat) (terms : List Raw) :=
  inspect s start (fuel / terms.length) terms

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
