import LFSequenceSchema
import ChoiceResolvedLower
import RawDistinct
import ChoiceImmediate
import ChoiceLower

/- One finite row per synthesized name and terminal query. Positions follow
   the source schedule. The right endpoint of an equation refers to an earlier
   row, even if several dependents mention the very same occurrence. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)
open LFRelative.Sequence (Schedule Query)

abbrev Requests := List (Nat × Nat)

-- Keep distinct earlier names, even when their bodies agree. Only
-- operand positions may need conversion. Family heads remain fixed.
def matchSpines (start stop : Nat) (nested : Bool) : Raw → Raw → Option Requests
  | .atom i,.atom j => if i = j then some [] else none
  | .app f (.atom i),.app g (.atom j) => do
    let xs ← matchSpines start stop nested f g
    if i = j then return xs
    else
      guard (i < stop+3 ∧ j < stop+3 ∧ 3 ≤ i ∧ 3 ≤ j)
      if start+3 ≤ i then return (i-(start+3),j)::xs
      else
        guard (start+3 ≤ j)
        return (j-(start+3),i)::xs
  | .app f (.app h x),.app g (.app k y) => do
    guard nested
    let xs ← matchSpines start stop nested f g
    let ys ← matchSpines start stop nested (.app h x) (.app k y)
    return ys ++ xs
  | .pi q a b,.pi r x y => do
    guard (q = r)
    return (← matchSpines start stop nested a x) ++ (← matchSpines start stop nested b y)
  | _,_ => none

-- Generated applications require nominal domains and codomains.
-- Keep their preflight and head scans on the original flat grammar.
abbrev matchType (start stop : Nat) := matchSpines start stop false

structure Candidate where
  term : Raw
  needs : Requests
  direct : Bool
  binding : Bool

def Candidate.label (c : Candidate) : Nat :=
  if !c.binding then 0 else match c.term with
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
  | .app f (.app h x),.app g (.app k y) =>
    forwardOnly start (.app h x) (.app k y) && forwardOnly start f g
  | .pi _ a b,.pi _ x y => forwardOnly start a x && forwardOnly start b y
  | _,_ => true

def offer (rows : Array Entry) (start stop : Nat) (goal t : Raw) (binding : Bool) : Option Candidate := do
  guard (LFRelative.inScope stop t)
  let (ty,domain) ← result rows start stop t
  let asks ← matchSpines start stop (!binding) goal ty
  let direct := domain.isEmpty && forwardOnly start goal ty &&
    asks.all (fun (i,j) => asks.lookup i == some j)
  return ⟨t,domain ++ asks,direct,binding⟩

-- A proof position is not a new declaration. All queries have the
-- same visibility stop and none can be used as a premise.
structure Site where
  stop : Nat
  ty : Raw
  binding : Bool

def siteAt (ds : Array Entry) (qs : Array Query) (start count i : Nat) : Option Site :=
  if i < count then return ⟨start+i,(← ds[start+i]?).ty,true⟩
  else return ⟨ds.size,(← qs[i-count]?).goal,false⟩

-- Only the contiguous binding window provides conversion keys.
-- Later opaque names can still be heads or arguments at a query.
def admissible (start count : Nat) (g : Site) (c : Candidate) : Bool :=
  g.binding || c.needs.all fun (k,v) => decide (k < count ∧ v < start+3+count)

def Site.candidate (g : Site) (rows : Array Entry) (start count : Nat)
    (t : Raw) : Option Candidate := do
  let c ← offer rows start g.stop g.ty t g.binding
  guard (admissible start count g c)
  return c

-- Reserve comparisons before testing a head or scanning its arguments.
-- Every incoming declaration tree was already checked by formation.
def weight : Raw → Nat
  | .pi _ a b | .app a b => 1 + weight a + weight b
  | _ => 1

def price (t : Raw) : Nat := let n := weight t; n * (n+1)

-- Allow optional conversions only when the original head and
-- argument scans still fit. Reserve those scans first and account
-- separately for reverse matches and nonliteral domains.
def reserve (rows : Array Entry) (start : Nat) (goals : List Site) (fuel : Nat) :
    Option Bool := do
  let mut rem := fuel
  let mut extra := 0
  for g in goals do
    let stop := g.stop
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

def propose (rows : Array Entry) (start count : Nat) (goals : List Site) (expanded : Bool)
    (pins : Schema.Pins) :
    Option (List Row) := do
  let mut acc := Batch.mk 0 0 [] []
  for g in goals, i in [:goals.length] do
    if let some j := pins[i]?.join then
      acc ← acc.add (g.candidate rows start count (.atom j))
    else
      let stop := g.stop
      for i in [:stop] do
        let head := Raw.atom (i+3)
        let ty := (← rows[i]?).ty
        acc ← acc.add (g.candidate rows start count head)
        if let .pi _ a b := ty then
          if terminal g.ty then
            if terminal b && (expanded || forwardOnly start g.ty b) &&
                (matchType start stop g.ty b).isSome then
              for j in [:stop] do
                if !expanded && (← rows[j]?).ty != a then continue
                acc ← acc.add (g.candidate rows start count (.app head (.atom (j+3))))
          else
            acc ← acc.add (g.candidate rows start count (.lam (.app head (.var 0))))
    guard (!acc.current.isEmpty)
    acc := {acc with current := [], earlier := acc.current.reverse :: acc.earlier}
  return acc.earlier.reverse

deriving instance DecidableEq for Candidate

-- Keep lexical positions separate from their resolved index values.
-- Selecting an earlier definition and selecting its body are
-- different alternatives, even when both resolve alike.
def factors (rows : List Row) : List ChoiceRelation.Resolved.Data :=
  rows.map fun r => ⟨r.map Candidate.label,r.map Candidate.needs⟩

def registered (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  let qs := s.queries.toArray
  let count := s.targets.length
  rows.zipIdx.all fun (row,i) =>
    match siteAt ds qs start count i with
    | none => false
    | some g => (!g.binding || Schema.formed ds g.stop g.ty) &&
      RawDistinct.fresh (row.map Candidate.term) {} &&
      row.all (fun c => decide (g.candidate ds start count c.term = some c))

-- Trailing declarations and queries are formed in their actual
-- prefixes. The schema check works uniformly for all legal histories.
def remaining (s : Schedule) (finish : Nat) : List Site :=
  ((s.decls.drop finish).zipIdx finish).map (fun (d,i) => ⟨i,d.ty,true⟩) ++
    s.queries.map fun q => ⟨s.decls.length,q.goal,false⟩

-- Only query sites may add obligations. A trailing declaration
-- must still pass formation independently of all selected bodies.
def inspectSite (ds : Array Entry) (start : Nat) (g : Site) (fuel : Nat)
    (pins : Schema.Pins) : Option (Kernel.Class × Nat × Schema.Pins) := do
  if g.binding then
    let (c,left) ← Schema.classify ds g.stop g.ty fuel
    return (c,left,pins)
  Schema.classifyWith ds start g.stop g.ty fuel pins

def validate (ds : Array Entry) (start : Nat) :
    List Site → Nat → Schema.Pins → Option (Nat × Schema.Pins)
  | [],fuel,p => some (fuel,p)
  | g::gs,fuel,p => do
    let (k,left,next) ← inspectSite ds start g fuel p
    guard (g.binding ∨ k = .object)
    validate ds start gs left next

-- Check the final rows after either lowering, before publication.
def pinned (pins : Schema.Pins) (rows : List Row) : Bool :=
  rows.zipIdx.all fun (row,i) =>
    match pins[i]?.join with
    | none => true
    | some j => row.all fun c => decide (c.term = .atom j)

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
  order : s.targets = List.range' start s.targets.length
  bound : start + s.targets.length ≤ s.decls.length
  size : rows.length = s.targets.length + s.queries.length
  ready : ∃ fuel init rem pins,
    validate s.decls.toArray start (remaining s (start+s.targets.length)) fuel init = some (rem,pins) ∧
    pins.size ≤ s.targets.length ∧ pinned pins rows
  formed : (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).isSome
  checked : registered s start rows
  reduced : ChoiceRelation.Partial.Reduction
  tier : Tier
  lowered : tier.lower (start+3) (factors rows) = some reduced

def Problem.sizes {s : Schedule} (p : Problem s) := p.reduced.sizes
def Problem.tests {s : Schedule} (p : Problem s) := p.reduced.tests

def compile (s : Schedule) (frame : Nat) : Option (Problem s) := do
  guard (s.queries.all fun q => q.arity == 0)
  let start := s.targets.head?.getD s.decls.length
  let count := s.targets.length
  guard (count + s.queries.length ≤ 4095)
  let ds := s.decls.toArray
  if order : s.targets = List.range' start count ∧ start + count ≤ s.decls.length then
    let ⟨left,formed⟩ ← (LFRelative.formation ds s.decls 0 LFRelative.allowance).attach
    let cells := if s.queries.isEmpty then 0 else count
    guard (cells ≤ left)
    let ⟨(rem,pins),ready⟩ ←
      (validate ds start (remaining s (start+count)) (left-cells) (Array.replicate cells none)).attach
    let goals ← (List.range (count+s.queries.length)).mapM
      (siteAt ds s.queries.toArray start count)
    let expanded ← reserve ds start goals rem
    let all ← propose ds start count goals expanded pins
    let ⟨tier,rs,p,ok⟩ ← place frame start expanded all
    if h : rs.length = count + s.queries.length then
      if c : registered s start rs ∧ pins.size ≤ count ∧ pinned pins rs then
        return ⟨_,rs,order.1,order.2,h,⟨_,_,_,_,ready,c.2⟩,
          Option.isSome_iff_exists.mpr ⟨_,formed⟩,c.1,p,tier,ok⟩
    failure
  else failure

def choose : List Row → List Nat → Option (List Raw)
  | [],[] => some []
  | r::rs,j::js => do return (← r[j]?).term :: (← choose rs js)
  | _,_ => none

def positions : List Row → List Raw → Option (List Nat)
  | [],[] => some []
  | r::rs,t::ts => do return (← (r.map Candidate.term).idxOf? t) :: (← positions rs ts)
  | _,_ => none

-- Only real declaration slots enter history. Prefix and trailing
-- opaque declarations have no installed body.
def history (start : Nat) (ts : List Raw) (i endPos : Nat) :
    LFRelative.Sequence.History :=
  (List.replicate start none ++ (ts.take i).map some ++
    List.replicate (endPos-(start+i)) none).toArray

-- The source-only table does not stand in for a submitted
-- instantiation of a logical query variable.
theorem compile_ground {s : Schedule} {frame : Nat} {p : Problem s}
    (hit : compile s frame = some p) : ∀ q ∈ s.queries, q.arity = 0 := by
  unfold compile at hit
  obtain ⟨_,valid,_⟩ := Option.bind_eq_some_iff.mp hit
  simpa [guard,List.all_eq_true] using valid

#print axioms compile_ground
#print axioms compile
#print axioms choose
#print axioms positions
end No.LFSequencePlan
