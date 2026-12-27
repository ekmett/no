import ChoiceView
import ChoiceViewEquality

/- Compare two earlier resolved labels only when the owning ordinal
   is selected. Direct observations read original positions. Otherwise
   read the relevant earlier values through checked local rows. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Partial (Reduction)

def endpoints (base : Nat) (rows : List Data) :=
  rows.zipIdx.map fun (r,i) => (⟨i,r.values.map (result base [] i)⟩ : Endpoint)

def PairCheck.rule (c : PairCheck) (atRow : Nat → Endpoint) : Ordered.Rule :=
  ⟨c.site,c.ordinal,atRow c.guard.x,atRow c.guard.y,decide (c.guard.test = .lt)⟩

def pairDirect (base : Nat) (rows : List Data) (ps : List PairCheck) :=
  let plain := (rows.map fun r => r.values.all (fun v => decide (v < base))).toArray
  ps.all fun c => plain[c.guard.x]?.getD false && plain[c.guard.y]?.getD false

def pairFits (rows : List Data) (ps : List PairCheck) :=
  let n := rows.length
  let ns := (widths rows).toArray
  ps.all fun c => decide (c.guard.x < c.site ∧ c.guard.y < c.site ∧ c.site < n ∧
    c.ordinal < ns[c.site]?.getD 0)

def pairRules (base : Nat) (rows : List Data) (ps : List PairCheck) (direct : Bool) :=
  if direct then
    let table := (endpoints base rows).toArray
    ps.map fun c => c.rule fun i => table[i]?.getD ⟨i,[]⟩
  else
    let shift := rows.length
    let vs := vocabulary base rows
    ps.map fun c => c.rule fun i => ⟨shift+i,vs⟩

namespace Local

def roots (base : Nat) (rows : List Data) (cs : List GuardCheck) (ps : List PairCheck) :=
  (cs.map fun c => c.guard.row) ++ (ps.flatMap fun c => [c.guard.x,c.guard.y]) ++
    (rows.flatMap fun r => r.needs.flatMap (List.flatMap fun (x,v) => if base ≤ v then [x,v-base] else [x]))

def wrap (base : Nat) (rows : List Data) (p : Plan) (core : Reduction) : Reduction :=
  ⟨core.sizes,core.tests,fun js => core.lift (js ++ p.draw js (computed base rows js))⟩

-- Resolve only the keys read by a guard or name link. All owners
-- and activation tests still refer to the original row numbers.
def lower (base : Nat) (rows : List Data) (cs : List GuardCheck) (ps : List PairCheck) :
    Option Reduction := do
  let p ← build base rows (roots base rows cs ps)
  let (names,eqs) ← splitLinks base rows p.views
  let unary ← guardLinks (widths rows) p.views cs
  let core ← Partial.lower (widths rows ++ p.sizes) (p.links ++ names ++ unary)
  let joined ← constrain core eqs
  let rules ← Local.pairRules p.views ps
  Ordered.lower (wrap base rows p joined) rules

end Local

-- The no-pair path performs no rank or endpoint preparation.
def pairLower (base : Nat) (rows : List Data) (cs : List GuardCheck)
    (ps : List PairCheck) (room : Reduction → Bool := fun _ => true) : Option Reduction :=
  if ps.isEmpty then (guardedLower base rows cs).filter room
  else do
    guard (2^256+1 ≤ base ∧ rows.length ≤ 4095 ∧ (widths rows).sum + 13*ps.length ≤ 4095)
    guard ((rows.map fun r => r.needs.length).sum ≤ 4095)
    guard ((rows.map fun r => (r.needs.map List.length).sum).sum + cs.length ≤ 16384)
    guard (sane base rows && guardFits rows cs && pairFits rows ps)
    if pairDirect base rows ps then
      let p ← guardedLower base rows cs
      (Ordered.lower p (pairRules base rows ps true)).filter room
    else
      -- Price the complete public layout before committing to either
      -- representation, including any caller-supplied frame and ports.
      (Local.lower base rows cs ps).filter room <|> do
        let p ← guardedCoupled base rows cs
        (Ordered.lower p (pairRules base rows ps false)).filter room

theorem pairLower_nil (base : Nat) (rows : List Data) (cs : List GuardCheck) :
    pairLower base rows cs [] = guardedLower base rows cs := by
  simp [pairLower]
  cases guardedLower base rows cs <;> rfl

#print axioms pairLower
#print axioms pairLower_nil
end No.ChoiceRelation.Resolved
