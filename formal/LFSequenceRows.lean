import LFSequenceSchema
import ChoicePartial
import RawDistinct

/- One finite row per synthesized name. Positions refer to the original
   schedule. The right endpoint of an equation refers to an earlier
   row, even if several dependents mention the very same occurrence. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)
open ChoiceRelation.Partial (Link)
open LFRelative.Sequence (Schedule)

abbrev Requests := List (Nat × Nat)

-- The goal may unfold an earlier value to the exact operand at
-- the candidate's type. No rewriting at the head of a family.
def matchType (start stop : Nat) : Raw → Raw → Option Requests
  | .atom i,.atom j => if i = j then some [] else none
  | .app f (.atom i),.app g (.atom j) => do
    let xs ← matchType start stop f g
    if i = j then return xs
    guard (start+3 ≤ i ∧ i < stop+3 ∧ 3 ≤ j)
    return (i-(start+3),j)::xs
  | .pi q a b,.pi r x y => do
    guard (q = r)
    return (← matchType start stop a x) ++ (← matchType start stop b y)
  | _,_ => none

structure Candidate where
  term : Raw
  needs : Requests

def Candidate.label (c : Candidate) : Nat :=
  match c.term with
  | .atom k => k
  | _ => 0

abbrev Row := List Candidate

def terminal : Raw → Bool
  | .pi .. => false
  | _ => true

-- Infer an offered neutral at its own type. Applications fully
-- consume a single nondependent arrow with a declared input.
def result (rows : Array Entry) (stop : Nat) : Raw → Option Raw
  | .atom i => Schema.prior rows stop i
  | .app (.atom i) (.atom j) => do
    let .pi _ a b ← Schema.prior rows stop i | failure
    guard (terminal b && Schema.object rows stop a && Schema.object rows stop b)
    guard (Schema.prior rows stop j = some a)
    return b
  | .lam (.app (.atom i) (.var 0)) => do
    let .pi q a b ← Schema.prior rows stop i | failure
    guard (terminal b && Schema.object rows stop a && Schema.object rows stop b)
    return .pi q a b
  | _ => none

def offer (rows : Array Entry) (start stop : Nat) (goal t : Raw) : Option Candidate := do
  guard (LFRelative.inScope stop t)
  let ty ← result rows stop t
  let asks ← matchType start stop goal ty
  guard (asks.all fun (i,j) => asks.lookup i == some j)
  return ⟨t,asks⟩

-- Reserve comparisons before traversing the head or its arguments.
-- Every incoming declaration tree was already checked by formation.
def weight : Raw → Nat
  | .pi _ a b | .app a b => 1 + weight a + weight b
  | _ => 1

def price (t : Raw) : Nat := let n := weight t; n * (n+1)

-- Test shallow neutrals as they are formed. The argument scan is
-- paid for before it starts; there is no product of all answers.
def propose (rows : Array Entry) (start : Nat) (goals : List Entry) (fuel : Nat) :
    Option (List Row) := do
  let mut rem := fuel
  let mut used := 0
  let mut rev := []
  let mut stop := start
  for g in goals do
    let cost := price g.ty
    guard (cost ≤ rem)
    rem := rem - cost
    let mut row := []
    for i in [:stop] do
      let head := Raw.atom (i+3)
      let ty := (← rows[i]?).ty
      let cost := cost + weight ty
      guard (cost ≤ rem)
      rem := rem - cost
      if let some x := offer rows start stop g.ty head then
        used := used + 1
        guard (used ≤ 4095)
        row := x::row
      if let .pi _ _ b := ty then
        if terminal g.ty then
          if terminal b && (matchType start stop g.ty b).isSome then
            let charge := cost * stop
            guard (charge ≤ rem)
            rem := rem - charge
            for j in [:stop] do
              if let some x := offer rows start stop g.ty (.app head (.atom (j+3))) then
                used := used + 1
                guard (used ≤ 4095)
                row := x::row
        else
          if let some x := offer rows start stop g.ty (.lam (.app head (.var 0))) then
            used := used + 1
            guard (used ≤ 4095)
            row := x::row
    guard (!row.isEmpty)
    rev := row.reverse :: rev
    stop := stop+1
  return rev.reverse

deriving instance DecidableEq for Candidate

def axes (row : Row) : List Nat :=
  (row.flatMap fun c => c.needs.map Prod.fst).eraseDups

def link (rs : Array Row) (row : Row) (i j : Nat) : Link :=
  ⟨i,row.map (fun c => c.needs.lookup j),
    ⟨j,(rs[j]?.getD []).map Candidate.label⟩⟩

def conditions (rows : List Row) : List Link :=
  let rs := rows.toArray
  rows.zipIdx.flatMap fun (row,i) => (axes row).map (link rs row i)

-- Pay for repeated uses of a right row and for lookup work in
-- repeated or nonlinear conditions before constructing the labels.
def fits (rows : List Row) : Bool := Id.run do
  let sizes := (rows.map List.length).toArray
  let mut rem := LFRelative.allowance
  let mut refs := 3 * 16384
  let mut links := 16384
  for row in rows do
    let work := row.foldl (fun n c => n + c.needs.length) row.length
    let cost := work * min work sizes.size
    if rem < cost then return false
    rem := rem - cost
    for j in axes row do
      let n := row.length + sizes[j]?.getD 0
      if refs < n || links == 0 then return false
      refs := refs - n
      links := links - 1
  return true

def registered (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  rows.zipIdx.all fun (row,i) =>
    match ds[start+i]? with
    | none => false
    | some d => Schema.formed ds (start+i) d.ty &&
      RawDistinct.fresh (row.map Candidate.term) {} &&
      row.all (fun c => decide (offer ds start (start+i) d.ty c.term = some c))

structure Problem (s : Schedule) where
  start : Nat
  rows : List Row
  order : s.targets = List.range' start rows.length
  size : s.decls.length = start + rows.length
  formed : (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).isSome
  checked : registered s start rows
  reduced : ChoiceRelation.Partial.Reduction
  lowered : ChoiceRelation.Partial.lower (rows.map List.length) (conditions rows) = some reduced

def Problem.sizes {s : Schedule} (p : Problem s) := p.reduced.sizes
def Problem.tests {s : Schedule} (p : Problem s) := p.reduced.tests

def compile (s : Schedule) : Option (Problem s) := do
  let start ← s.targets.head?
  guard (s.targets = List.range' start (s.decls.length-start))
  let ⟨left,formed⟩ ← (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).attach
  let rs ← propose s.decls.toArray start (s.decls.drop start) left
  if h : s.targets = List.range' start rs.length ∧ s.decls.length = start + rs.length then
    if c : registered s start rs then
      guard (fits rs)
      let ⟨p,ok⟩ ← (ChoiceRelation.Partial.lower (rs.map List.length) (conditions rs)).attach
      return ⟨_,rs,h.1,h.2,Option.isSome_iff_exists.mpr ⟨_,formed⟩,c,p,ok⟩
  failure

def choose : List Row → List Nat → Option (List Raw)
  | [],[] => some []
  | r::rs,j::js => do return (← r[j]?).term :: (← choose rs js)
  | _,_ => none

def positions : List Row → List Raw → Option (List Nat)
  | [],[] => some []
  | r::rs,t::ts => do return (← (r.map Candidate.term).idxOf? t) :: (← positions rs ts)
  | _,_ => none

-- Prefixes contain all the opaque declarations followed by just
-- the earlier selected bodies at their actual declaration slots.
def history (start : Nat) (ts : List Raw) (i : Nat) : LFRelative.Sequence.History :=
  (List.replicate start none ++ (ts.take i).map some).toArray

#print axioms compile
#print axioms choose
#print axioms positions
end No.LFSequencePlan
