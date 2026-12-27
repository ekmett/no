import LFSequenceAlias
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
  actual : Raw
  needs : Requests
  immediate : Bool
  binding : Bool
  captures : Option Requests

def Candidate.key (c : Candidate) := (c.actual,c.term)
def Candidate.direct (c : Candidate) := c.immediate && c.captures.isNone
def Candidate.requirements (c : Candidate) := c.needs ++ c.captures.getD []
def Candidate.base (c : Candidate) := {c with captures := none}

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
  return ⟨t,goal,domain ++ asks,direct,binding,none⟩

-- A proof position is not a new declaration. All queries have the
-- same visibility stop and none can be used as a premise.
structure Site where
  stop : Nat
  ty : Raw
  binding : Bool
  pattern : Option Query

def siteAt (ds : Array Entry) (qs : Array Query) (start count i : Nat) : Option Site :=
  if i < count then return ⟨start+i,(← ds[start+i]?).ty,true,none⟩
  else do
    let q ← qs[i-count]?
    return ⟨ds.size,q.goal,false,if q.arity = 0 then none else some q⟩

-- Only the contiguous binding window provides conversion keys.
-- Later opaque names can still be heads or arguments at a query.
def admissible (start count : Nat) (g : Site) (c : Candidate) : Bool :=
  g.binding || c.needs.all fun (k,v) => decide (k < count ∧ v < start+3+count)

def Site.candidate (g : Site) (rows : Array Entry) (start count : Nat)
    (t : Raw) : Option Candidate := do
  let c ← offer rows start g.stop g.ty t g.binding
  guard (admissible start count g c)
  return c

-- Keep the occurrence as written in the declaration and the
-- first occurrence of its variable. These are two simultaneous
-- readings of the full spine, never a product of substitutions.
private abbrev Captures := Array (Option Raw)

private def fill : Raw → Raw → Captures → Option (Raw × Raw × Captures)
  | .atom i, .atom _,b => some (.atom i,.atom i,b)
  | .app f x, .app g y,b => do
    let (head,left,b) ← fill f g b
    let (arg,right,b) ← fill x y b
    return (.app head arg,.app left right,b)
  | .var i,t,b => do
    guard (LFRelative.Sequence.named t)
    match ← b[i]? with
    | none => return (t,t,b.setIfInBounds i (some t))
    | some u => return (t,u,b)
  | _,_,_ => none

private def sameHead : Raw → Raw → Bool
  | .atom i,.atom j => i == j
  | .app f _,.app g _ => sameHead f g
  | _,_ => false

private def instanceOf (g : Site) (q : Query) (ty : Raw) : Option (Site × Site) := do
  guard (sameHead q.goal ty)
  let (a,b,_) ← fill q.goal ty (Array.replicate q.arity none)
  return ({g with ty := a},{g with ty := b})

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
    Option (Bool × Nat) := do
  let mut rem := fuel
  let mut extra := 0
  for g in goals do
    if let some q := g.pattern then guard (q.arity ≤ weight q.goal)
    let stop := g.stop
    let cost := price g.ty
    guard (cost ≤ rem)
    rem := rem - cost
    for i in [:stop] do
      let ty := (← rows[i]?).ty
      let cost := cost + weight ty
      guard (cost ≤ rem)
      rem := rem - cost
      if let some q := g.pattern then
        -- Each captured subtree comes from the corresponding position
        -- in this declaration. Unrelated heads pay only the scan cost.
        if sameHead q.goal ty then
          let n := weight q.goal + weight ty
          let fillCost := n*(n+1)
          guard (fillCost ≤ rem)
          rem := rem - fillCost
      else if let .pi _ a b := ty then
        if terminal g.ty && terminal b && (matchType start stop g.ty b).isSome then
          if forwardOnly start g.ty b then
            guard (cost * stop ≤ rem)
            rem := rem - cost * stop
          else
            extra := extra + cost * stop
          extra := extra + price a * stop
  return if extra ≤ rem then (true,rem-extra) else (false,rem)

structure Batch where
  direct : Nat := 0
  count : Nat := 0
  aliases : Nat := 0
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

-- Test the literal operands before walking the first-occurrence
-- form, which can refer to one captured subtree many times.
private def flat : Raw → Bool
  | .atom _ => true
  | .app f (.atom _) => flat f
  | _ => false

-- A different repeated spelling is eligible only with a checked
-- nominal schema. Reserve the direct table's entire capacity even
-- when optional terms arrive first. An overflowing wider table
-- carries one extra occurrence to force a public size refusal.
private def Batch.conditional (b : Batch) (rows : Array Entry) (start count : Nat)
    (q : Query) (g : Site) (head : Raw) : Option Batch := do
  if b.aliases > 4095 then return b
  let some c := g.candidate rows start count head | return b
  let some keys := aliasNeeds rows start count q c.actual | return b
  return {b with current := {c with captures := some keys}::b.current, aliases := b.aliases+1}

def propose (rows : Array Entry) (start count : Nat) (goals : List Site) (expanded : Bool)
    (pins : Schema.Pins) :
    Option (List Row) := do
  let mut acc := ({} : Batch)
  for g in goals, i in [:goals.length] do
    if let some j := pins[i]?.join then
      acc ← acc.add (g.candidate rows start count (.atom j))
    else
      let stop := g.stop
      for i in [:stop] do
        let head := Raw.atom (i+3)
        let ty := (← rows[i]?).ty
        if let some q := g.pattern then
          if let some (literal,first) := instanceOf g q ty then
            if literal.ty = first.ty then
              acc ← acc.add (literal.candidate rows start count head)
            else if expanded && flat literal.ty then
              acc ← acc.conditional rows start count q first head
              acc ← acc.conditional rows start count q literal head
          continue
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
  rows.map fun r => ⟨r.map Candidate.label,r.map Candidate.requirements⟩

-- Open goals are certified on the published rows. Every such candidate
-- checked by the general matcher gets a share of the remaining
-- allowance. The bounded flat comparison is covered by fillCost,
-- including its repeated check here. No failed replay drops a term.
def certifies (ds : Array Entry) (start count : Nat) (g : Site) (c : Candidate) (fuel : Nat) :=
  match g.pattern with
  | none => decide (c.actual = g.ty ∧ c.captures = none)
  | some q =>
    if c.captures.isNone then fitsQuery ds q c.actual fuel
    else decide (aliasNeeds ds start count q c.actual = c.captures)

def attempts (s : Schedule) (rows : List Row) :=
  let pairs := s.queries.zip (rows.drop s.targets.length)
  pairs.foldl (fun n p => if p.1.arity = 0 then n else n + p.2.countP (·.captures.isNone)) 0

def share (s : Schedule) (rows : List Row) (fuel : Nat) := fuel / attempts s rows

theorem shares_fit (s : Schedule) (rows : List Row) (fuel : Nat) :
    attempts s rows * share s rows fuel ≤ fuel :=
  Nat.mul_div_le fuel (attempts s rows)

def registered (s : Schedule) (start fuel : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  let qs := s.queries.toArray
  let count := s.targets.length
  rows.zipIdx.all fun (row,i) =>
    match siteAt ds qs start count i with
    | none => false
    | some g => (!g.binding || Schema.formed ds g.stop g.ty) &&
      RawDistinct.fresh (row.map Candidate.key) {} &&
      row.all (fun c => certifies ds start count g c fuel &&
        decide (({g with ty := c.actual} : Site).candidate ds start count c.term = some c.base))

-- Ground queries constrain the binding choices once, before any
-- candidate is offered. Open queries are checked per concrete goal.
def remaining (s : Schedule) (finish : Nat) : List Site :=
  ((s.decls.drop finish).zipIdx finish).map (fun (d,i) => ⟨i,d.ty,true,none⟩) ++
    (s.queries.filter (fun q => q.arity == 0)).map fun q => ⟨s.decls.length,q.goal,false,none⟩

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
private def wide (frame start : Nat) (rs : List Row) : Option (Layout start) := do
  let ⟨p,h⟩ ← (Tier.resolved.lower (start+3) (factors rs)).attach
  guard (Layout.room frame p)
  return ⟨.resolved,rs,p,h⟩

def place (frame start : Nat) (expanded : Bool) (all : List Row) : Option (Layout start) := do
  if expanded then
    if let some p := wide frame start all then return p
    if all.any (fun row => row.any (fun c => !c.captures.isNone)) then
      let exactRows := all.map (List.filter (·.captures.isNone))
      if let some p := wide frame start exactRows then return p
  let direct := directRows all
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
  checked : ∃ fuel, registered s start fuel rows
  reduced : ChoiceRelation.Partial.Reduction
  tier : Tier
  lowered : tier.lower (start+3) (factors rows) = some reduced

def Problem.sizes {s : Schedule} (p : Problem s) := p.reduced.sizes
def Problem.tests {s : Schedule} (p : Problem s) := p.reduced.tests

def compile (s : Schedule) (frame : Nat) : Option (Problem s) := do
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
    let (expanded,available) ← reserve ds start goals rem
    let all ← propose ds start count goals expanded pins
    let ⟨tier,rs,p,ok⟩ ← place frame start expanded all
    if h : rs.length = count + s.queries.length then
      if c : registered s start (share s rs available) rs ∧ pins.size ≤ count ∧ pinned pins rs then
        return ⟨_,rs,order.1,order.2,h,⟨_,_,_,_,ready,c.2⟩,
          Option.isSome_iff_exists.mpr ⟨_,formed⟩,⟨_,c.1⟩,p,tier,ok⟩
    failure
  else failure

def choose : List Row → List Nat → Option (List Raw)
  | [],[] => some []
  | r::rs,j::js => do return (← r[j]?).term :: (← choose rs js)
  | _,_ => none

def goals : List Row → List Nat → Option (List Raw)
  | [],[] => some []
  | r::rs,j::js => do return (← r[j]?).actual :: (← goals rs js)
  | _,_ => none

def positions : List Row → List Raw → List Raw → Option (List Nat)
  | [],[],[] => some []
  | r::rs,a::gs,t::ts => do
    return (← (r.map Candidate.key).idxOf? (a,t)) :: (← positions rs gs ts)
  | _,_,_ => none

-- Only real declaration slots enter history. Prefix and trailing
-- opaque declarations have no installed body.
def history (start : Nat) (ts : List Raw) (i endPos : Nat) :
    LFRelative.Sequence.History :=
  (List.replicate start none ++ (ts.take i).map some ++
    List.replicate (endPos-(start+i)) none).toArray

#print axioms shares_fit
#print axioms compile
#print axioms choose
#print axioms positions
end No.LFSequencePlan
