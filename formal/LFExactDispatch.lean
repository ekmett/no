import LFExactSearch
import LFExactMatch
import LFExactHall

/- Dispatch each source branch separately. Matching proposes original
   choice ordinals or a set of linear slots. Validate both on the
   original ports before using the result or skipping a branch. -/
namespace No.LFRelative.ExactCover.Dispatch
set_option autoImplicit false

def assign (n : Nat) (ps : Ports) (js : List Nat) : Option (List Row) := do
  let rs ← Select.selected ps js
  let used := rs.flatten
  guard (used.length = n)
  let seen := Std.HashSet.ofList used
  guard ((List.range n).all seen.contains)
  return pack js rs

-- One pass over the ports, alternatives and resource incidences.
def scan (ps : Ports) :=
  ps.foldl (fun sum p => p.foldl (fun k r => k+1+r.length) (sum+1)) 1

-- Cover the assignment lookup, flattening, range and set traversals,
-- and packing in port order. The negative test traverses the range
-- and the original incidence lists. A failed certificate falls back
-- to exact cover with the remaining fuel.
def validate (n : Nat) (ps : Ports) (work : Nat) (p : Match.Proposal) (fuel : Nat) : Report :=
  let cost := match p with
    | .assignment _ => 5*work + 4*n
    | .obstruction _ => work + 2*n
  if cost ≤ fuel then
    let left := fuel-cost
    match p with
    | .assignment js =>
      match assign n ps js with
      | some rows => some (some rows,left)
      | none => ExactCover.tryBranch n ps left
    | .obstruction seen =>
      if obstructed n ps seen then some (none,left)
      else ExactCover.tryBranch n ps left
  else none

def tryBranch (n : Nat) (ps : Ports) (fuel : Nat) : Report :=
  let work := scan ps
  -- Counting, the full-range test, and checking matching eligibility.
  if 3*work ≤ fuel then
    let left := fuel-3*work
    if overfull n ps then some (none,left)
    else
      -- Only larger rows need the common-read analysis. Keep the
      -- original ports for both validation and exact fallback.
      let simple := Match.single ps
      let extra := if simple then 0 else 6*work
      if extra ≤ left then
        let available := left-extra
        if simple || Match.eligible ps then
          (Match.propose n ps available).bind fun (p,rest) => validate n ps work p rest
        else ExactCover.tryBranch n ps available
      else none
  else none

def solve (n : Nat) (layout : Select.Layout) (fuel : Nat := allowance) : Result :=
  searchWith tryBranch n layout 0 fuel

#print axioms assign
#print axioms solve
end No.LFRelative.ExactCover.Dispatch
