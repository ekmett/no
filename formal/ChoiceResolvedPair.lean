import ChoicePair
import ChoiceResolvedGuard
import ChoiceCompare

/- Compare two earlier resolved labels only when the owning ordinal
   is selected. Direct observations read original positions. Otherwise
   they share the existing canonical row of keys for each operand. -/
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

-- The no-pair path performs no rank or endpoint preparation.
def pairLower (base : Nat) (rows : List Data) (cs : List GuardCheck)
    (ps : List PairCheck) : Option Reduction :=
  if ps.isEmpty then guardedLower base rows cs
  else do
    guard (2^256+1 ≤ base ∧ rows.length ≤ 4095 ∧ (widths rows).sum + 13*ps.length ≤ 4095)
    guard ((rows.map fun r => r.needs.length).sum ≤ 4095)
    guard ((rows.map fun r => (r.needs.map List.length).sum).sum + cs.length ≤ 16384)
    guard (sane base rows && guardFits rows cs && pairFits rows ps)
    let direct := pairDirect base rows ps
    let p ← if direct then guardedLower base rows cs else guardedCoupled base rows cs
    Ordered.lower p (pairRules base rows ps direct)

theorem pairLower_nil (base : Nat) (rows : List Data) (cs : List GuardCheck) :
    pairLower base rows cs [] = guardedLower base rows cs := rfl

#print axioms pairLower
#print axioms pairLower_nil
end No.ChoiceRelation.Resolved
