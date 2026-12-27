import ChoiceGuard
import ChoiceResolvedLower

/- Each guard belongs to one candidate. An inactive candidate makes
   no demand on the earlier row. Labels never replace the ordinals
   of that row, including when several names denote the same value. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Partial (Link Reduction)

def GuardCheck.demand (c : GuardCheck) (ns : Array Nat) (row : Nat) (keys : List Nat) : Link :=
  ⟨c.site,(List.range (ns[c.site]?.getD 0)).map fun j =>
    if j = c.ordinal then some 1 else none,
    ⟨row,keys.map fun k => (c.guard.allows k).toNat⟩⟩

-- Charge both endpoints before allocating either list of labels.
def guardCost (ns targets : Array Nat) (cs : List GuardCheck) :=
  cs.foldl (fun n c => n + ns[c.site]?.getD 0 + targets[c.guard.row]?.getD 0) 0

def guardFits (rows : List Data) (cs : List GuardCheck) :=
  let ns := (widths rows).toArray
  let count := rows.length
  cs.all fun c => decide (c.guard.row < c.site ∧ c.site < count ∧
    c.ordinal < ns[c.site]?.getD 0)

def guardDirect (base : Nat) (rows : List Data) (cs : List GuardCheck) :=
  let plain := (rows.map fun r => r.values.all (fun v => decide (v < base))).toArray
  cs.all fun c => plain[c.guard.row]?.getD false

def directChecks (base : Nat) (rows : List Data) (cs : List GuardCheck) :=
  let ns := (widths rows).toArray
  let table := rows.toArray
  cs.map fun c =>
    let x := c.guard.row
    c.demand ns x (((table[x]?).map Data.values).getD [] |>.map (result base [] x))

def coupledChecks (base : Nat) (rows : List Data) (cs : List GuardCheck) :=
  let ns := (widths rows).toArray
  let vs := vocabulary base rows
  let shift := rows.length
  cs.map fun c => c.demand ns (shift+c.guard.row) vs

-- A tested row with aliases needs the actual resolved rank, even if
-- all of the ordinary name requirements could use the direct route.
def guardedCoupled (base : Nat) (rows : List Data) (cs : List GuardCheck) : Option Reduction := do
  let vs := vocabulary base rows
  let m := vs.length
  let n := rows.length
  guard ((widths rows).sum + n*m ≤ 4095)
  let es := assignments rows ++ requests rows
  let work := (widths rows).sum + n*m + guardCost (widths rows).toArray (slots base rows).toArray cs
  let work := (requests rows).foldl (fun z e => z + if e.v < base then e.n + m else 0) work
  guard (es.foldl (fun z e => z + if e.v < base then 0 else e.n + 5*m + 3) work ≤ 3 * 16384)
  let p ← Switch.lower (widths rows ++ slots base rows)
    (links base rows vs ++ coupledChecks base rows cs) (copies base n m es)
  return ⟨p.sizes,p.tests,fun js => p.lift (numbered base rows js)⟩

def guardedLower (base : Nat) (rows : List Data) (cs : List GuardCheck) : Option Reduction := do
  guard (2^256+1 ≤ base ∧ rows.length ≤ 4095 ∧ (widths rows).sum ≤ 4095)
  guard ((rows.map fun r => r.needs.length).sum ≤ 4095)
  guard ((rows.map fun r => (r.needs.map List.length).sum).sum + cs.length ≤ 16384)
  guard (sane base rows && guardFits rows cs)
  match directLinks base rows with
  | some grouped =>
    if guardDirect base rows cs then
      let ns := widths rows
      guard (Partial.references ns grouped + guardCost ns.toArray ns.toArray cs ≤ 3 * 16384)
      Partial.lower ns (grouped ++ directChecks base rows cs)
    else guardedCoupled base rows cs
  | none => guardedCoupled base rows cs

#print axioms guardedLower
end No.ChoiceRelation.Resolved
