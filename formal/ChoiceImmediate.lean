import ChoiceResolvedDirect

/- Preserve the original immediate-name comparison. An earlier
   binding can be selected by its own name even when that binding
   has a body. Group requests by target row before counting links. -/
namespace No.ChoiceRelation.Immediate
set_option autoImplicit false
open Resolved (Data Requests widths sane axes grouped)
open Partial (Reduction)

-- Look up each requested index once per candidate. Even when an
-- index occurs repeatedly, the number of distinct indices is bounded
-- by the number of earlier rows.
def consistent (xs : Requests) : Bool :=
  (xs.map Prod.fst).eraseDups.all fun i =>
    let seen := xs.lookup i
    xs.all fun (j,v) => i != j || seen == some v

def Valid (base : Nat) (rows : List Data) (js : List Nat) :=
  sane base rows ∧ (rows.all fun r => r.needs.all consistent) ∧
    Partial.Valid (widths rows) (grouped rows) js

-- The same row and reference budgets as the original grouped plan.
-- The work charge precedes grouping. No limit on the raw number of
-- occurrences replaces the check on the emitted endpoints.
def fits (rows : List Data) : Bool := Id.run do
  let sizes := (widths rows).toArray
  let mut rem := Eliminators.Signature.revealLimit
  let mut refs := 3 * 16384
  let mut links := 16384
  for row in rows do
    let n := row.values.length
    let work := row.needs.foldl (fun k xs => k + xs.length) n
    let cost := work * min work sizes.size
    if rem < cost then return false
    rem := rem - cost
    for j in axes row do
      let width := n + sizes[j]?.getD 0
      if refs < width || links == 0 then return false
      refs := refs - width
      links := links - 1
  return true

def lower (base : Nat) (rows : List Data) : Option Reduction := do
  guard (sane base rows)
  guard (fits rows)
  guard (rows.all fun r => r.needs.all consistent)
  Partial.lower (widths rows) (grouped rows)

#print axioms Valid
#print axioms lower
end No.ChoiceRelation.Immediate
