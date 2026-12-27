import LFSequenceSchema
import ChoiceResolvedLower
import RawDistinct
import ChoiceImmediate
import ChoiceLower

/- One finite row per synthesized name. Positions refer to the original
   schedule. The right endpoint of an equation refers to an earlier
   row, even if several dependents mention the very same occurrence. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)
open LFRelative.Sequence (Schedule)

abbrev Requests := List (Nat × Nat)

-- Keep distinct earlier names, even when their bodies agree. Only
-- operand positions may need conversion. Family heads remain fixed.
def matchType (start stop : Nat) : Raw → Raw → Option Requests
  | .atom i,.atom j => if i = j then some [] else none
  | .app f (.atom i),.app g (.atom j) => do
    let xs ← matchType start stop f g
    if i = j then return xs
    else
      guard (i < stop+3 ∧ j < stop+3 ∧ 3 ≤ i ∧ 3 ≤ j)
      if start+3 ≤ i then return (i-(start+3),j)::xs
      else
        guard (start+3 ≤ j)
        return (j-(start+3),i)::xs
  | .pi q a b,.pi r x y => do
    guard (q = r)
    return (← matchType start stop a x) ++ (← matchType start stop b y)
  | _,_ => none

structure Candidate where
  term : Raw
  needs : Requests
  direct : Bool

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
def result (rows : Array Entry) (start stop : Nat) : Raw → Option (Raw × Requests)
  | .atom i => return (← Schema.prior rows stop i,[])
  | .app (.atom i) (.atom j) => do
    let .pi _ a b ← Schema.prior rows stop i | failure
    guard (terminal b && Schema.object rows stop a && Schema.object rows stop b)
    let actual ← Schema.prior rows stop j
    return (b,← matchType start stop a actual)
  | .lam (.app (.atom i) (.var 0)) => do
    let .pi q a b ← Schema.prior rows stop i | failure
    guard (terminal b && Schema.object rows stop a && Schema.object rows stop b)
    return (.pi q a b,[])
  | _ => none

-- Direct matching only asks an earlier goal argument to unfold,
-- never an argument on the candidate side.
def forwardOnly (start : Nat) : Raw → Raw → Bool
  | .app f (.atom i),.app g (.atom j) =>
    (i == j || decide (start+3 ≤ i)) && forwardOnly start f g
  | .pi _ a b,.pi _ x y => forwardOnly start a x && forwardOnly start b y
  | _,_ => true

def offer (rows : Array Entry) (start stop : Nat) (goal t : Raw) : Option Candidate := do
  guard (LFRelative.inScope stop t)
  let (ty,domain) ← result rows start stop t
  let asks ← matchType start stop goal ty
  let direct := domain.isEmpty && forwardOnly start goal ty &&
    asks.all (fun (i,j) => asks.lookup i == some j)
  return ⟨t,domain ++ asks,direct⟩

-- Reserve comparisons before testing a head or scanning its arguments.
-- Every incoming declaration tree was already checked by formation.
def weight : Raw → Nat
  | .pi _ a b | .app a b => 1 + weight a + weight b
  | _ => 1

def price (t : Raw) : Nat := let n := weight t; n * (n+1)

-- Allow optional conversions only when the original head and
-- argument scans still fit. Reserve those scans first and account
-- separately for reverse matches and nonliteral domains.
def reserve (rows : Array Entry) (start : Nat) (goals : List Entry) (fuel : Nat) :
    Option Bool := do
  let mut rem := fuel
  let mut extra := 0
  let mut stop := start
  for g in goals do
    let cost := price g.ty
    guard (cost ≤ rem)
    rem := rem - cost
    for i in [:stop] do
      let ty := (← rows[i]?).ty
      let cost := cost + weight ty
      guard (cost ≤ rem)
      rem := rem - cost
      if let .pi _ a b := ty then
        if terminal g.ty && terminal b && (matchType start stop g.ty b).isSome then
          if forwardOnly start g.ty b then
            guard (cost * stop ≤ rem)
            rem := rem - cost * stop
          else
            extra := extra + cost * stop
          extra := extra + price a * stop
    stop := stop+1
  return decide (extra ≤ rem)

structure Batch where
  direct : Nat := 0
  count : Nat := 0
  current : Row := []
  earlier : List Row := []

-- Keep at most one extra table's worth of optional terms. Once
-- that table overflows, continue collecting all direct alternatives.
def Batch.add (b : Batch) (choice : Option Candidate) : Option Batch := do
  let some c := choice | return b
  if !c.direct && b.count > 4095 then return b
  let direct := b.direct + c.direct.toNat
  guard (direct ≤ 4095)
  return { b with direct, count := b.count + 1, current := c::b.current }

def propose (rows : Array Entry) (start : Nat) (goals : List Entry) (expanded : Bool) :
    Option (List Row) := do
  let mut acc := Batch.mk 0 0 [] []
  let mut stop := start
  for g in goals do
    for i in [:stop] do
      let head := Raw.atom (i+3)
      let ty := (← rows[i]?).ty
      acc ← acc.add (offer rows start stop g.ty head)
      if let .pi _ a b := ty then
        if terminal g.ty then
          if terminal b && (expanded || forwardOnly start g.ty b) &&
              (matchType start stop g.ty b).isSome then
            for j in [:stop] do
              if !expanded && (← rows[j]?).ty != a then continue
              acc ← acc.add (offer rows start stop g.ty (.app head (.atom (j+3))))
        else
          acc ← acc.add (offer rows start stop g.ty (.lam (.app head (.var 0))))
    guard (!acc.current.isEmpty)
    acc := {acc with current := [], earlier := acc.current.reverse :: acc.earlier}
    stop := stop+1
  return acc.earlier.reverse

deriving instance DecidableEq for Candidate

-- Keep lexical positions separate from their resolved index values.
-- Selecting an earlier definition and selecting its body are
-- different alternatives, even when both resolve alike.
def factors (rows : List Row) : List ChoiceRelation.Resolved.Data :=
  rows.map fun r => ⟨r.map Candidate.label,r.map Candidate.needs⟩

def registered (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  rows.zipIdx.all fun (row,i) =>
    match ds[start+i]? with
    | none => false
    | some d => Schema.formed ds (start+i) d.ty &&
      RawDistinct.fresh (row.map Candidate.term) {} &&
      row.all (fun c => decide (offer ds start (start+i) d.ty c.term = some c))

inductive Tier where
  | immediate
  | resolved

def Tier.lower : Tier → Nat → List ChoiceRelation.Resolved.Data →
    Option ChoiceRelation.Partial.Reduction
  | .immediate => ChoiceRelation.Immediate.lower
  | .resolved => ChoiceRelation.Resolved.lower

structure Layout (start : Nat) where
  tier : Tier
  rows : List Row
  reduced : ChoiceRelation.Partial.Reduction
  lowered : tier.lower (start+3) (factors rows) = some reduced

def Layout.room (frame : Nat) (p : ChoiceRelation.Partial.Reduction) : Bool :=
  ChoiceRelation.preflight p.sizes p.tests &&
    let cost := ChoiceRelation.price p.sizes (ChoiceRelation.clauses p.sizes p.tests)
    decide (cost.1 + frame ≤ 4096 ∧ cost.2 ≤ 16384)

def directRows (rs : List Row) : List Row := rs.map (List.filter Candidate.direct)

-- Placement depends only on public dimensions. Keep the complete
-- table if possible, otherwise retain the entire direct sublanguage.
-- No choice of inputs, proof search or graph replay enters here.
def place (frame start : Nat) (expanded : Bool) (rs : List Row) : Option (Layout start) := do
  if expanded then
    if let some ⟨p,h⟩ := (Tier.resolved.lower (start+3) (factors rs)).attach then
      if Layout.room frame p then return ⟨.resolved,rs,p,h⟩
  let direct := directRows rs
  let ⟨p,h⟩ ← (Tier.immediate.lower (start+3) (factors direct)).attach
  return ⟨.immediate,direct,p,h⟩

structure Problem (s : Schedule) where
  start : Nat
  rows : List Row
  order : s.targets = List.range' start rows.length
  size : s.decls.length = start + rows.length
  formed : (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).isSome
  checked : registered s start rows
  reduced : ChoiceRelation.Partial.Reduction
  tier : Tier
  lowered : tier.lower (start+3) (factors rows) = some reduced

def Problem.sizes {s : Schedule} (p : Problem s) := p.reduced.sizes
def Problem.tests {s : Schedule} (p : Problem s) := p.reduced.tests

def compile (s : Schedule) (frame : Nat) : Option (Problem s) := do
  guard s.queries.isEmpty
  let start ← s.targets.head?
  guard (s.targets = List.range' start (s.decls.length-start))
  let ⟨left,formed⟩ ← (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).attach
  let goals := s.decls.drop start
  let expanded ← reserve s.decls.toArray start goals left
  let all ← propose s.decls.toArray start goals expanded
  let ⟨tier,rs,p,ok⟩ ← place frame start expanded all
  if h : s.targets = List.range' start rs.length ∧ s.decls.length = start + rs.length then
    if c : registered s start rs then
      return ⟨_,rs,h.1,h.2,Option.isSome_iff_exists.mpr ⟨_,formed⟩,c,p,tier,ok⟩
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
