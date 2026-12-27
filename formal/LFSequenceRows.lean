import FreshFrontier
import LFSequencePortTyping
import LFSequenceCallbacks
import LFRelativeConversion
import LFSequenceTable
import LFSequenceAlias
import LFSequenceSpine
import LFSequenceEta
import LFSequenceNumeral
import LFSequenceBounds
import LFSequenceWindow
import LFSequenceFixed
import ChoiceResolvedLower
import ChoiceResolvedPair
import RawDistinct
import ChoiceImmediate
import ChoiceLower
import ChoiceObserve
import LFSequenceObserve

/- One finite row per synthesized name and terminal query. Positions follow
   the source schedule. The right endpoint of an equation refers to an earlier
   row, even if several dependents mention the very same occurrence. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open ChoiceRelation.Resolved (GuardCheck PairCheck)
open Explicit (Raw)
open LFRelative.Sequence (Schedule Query)

structure Candidate where
  term : Raw
  actual : Raw
  needs : Requests
  immediate : Bool
  binding : Bool
  captures : Option Alias.Claims
  -- None retains the original derivation. Some reserves a spine replay.
  spineFuel : Option Nat
  template : Option Template := none
  templateFuel : Nat := 0
  literals : Requests := []
  guards : List Condition := []
  samples : List Sample := []

def Candidate.key (c : Candidate) := (c.actual,c.term)
def Candidate.direct (c : Candidate) := c.immediate && c.captures.isNone && c.guards.isEmpty && c.samples.isEmpty
def Candidate.requirements (c : Candidate) := c.needs ++ (c.captures.getD {}).names
def Candidate.numbers (c : Candidate) := c.literals ++ (c.captures.getD {}).literals
def Candidate.base (c : Candidate) :=
  {c with captures := none, template := none, templateFuel := 0}

def Candidate.form (c : Candidate) := c.template.getD (Template.fixed c.term)

-- These labels are selector keys only. No interval is enumerated and
-- no label becomes a tape word. Zero marks the row's own stopping key.
-- The bounded numeral block precedes every global, so moving the base
-- by the same offset preserves lexical row indices and order.
namespace Label
def offset := 2^256 + 1
def number (n : Nat) := n + 1
def name (i : Nat) := offset + i
def base (start : Nat) := name (start+3)
end Label

def Candidate.label (c : Candidate) : Nat :=
  if !c.binding then 0 else match c.term with
  | .atom k => Label.name k
  | .num n => Label.number n
  | _ => 0

def Candidate.links (c : Candidate) :=
  c.requirements.map (fun (k,v) => (k,Label.name v)) ++
  c.numbers.map (fun (k,n) => (k,Label.number n))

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
  | .app f (.num _),.app g (.num _) => forwardOnly start f g
  | .pi _ a b,.pi _ x y => forwardOnly start a x && forwardOnly start b y
  | _,_ => true

-- Ordinary rows use the original one-step calculation. A generated
-- spine reserves its exact replay cost, including the term traversal.
def inferred (rows : Array Entry) (start stop : Nat) (t : Raw) (spineFuel : Option Nat) :
    Option (Raw × Requests × Requests × List Condition) :=
  match t,spineFuel with
  | .app ..,some fuel => do
    let (s,_) ← inferSpine rows start stop t fuel
    return (s.ty,s.needs,s.literals,s.guards)
  | .lam _,some fuel => do
    let (n,u) ← Eta.peel t
    let (s,_) ← inferSpine rows start stop u fuel
    guard (Eta.supported u && Schema.objectWith rows stop true s.ty &&
      decide (n ≤ (Eliminators.telescope s.ty).1.length))
    return (s.ty,s.needs,s.literals,s.guards)
  | _,_ => (result rows start stop t).map fun (ty,xs) => (ty,xs,[],[])

-- Preserve ordinary matches first. A metered application can require
-- extra numeral equalities in its result as well as in its domains.
def matchResult (start stop : Nat) (nested mixed : Bool) (goal ty : Raw) :
    Option (Requests × Requests) :=
  match matchSpines start stop nested goal ty with
  | some xs => some (xs,[])
  | none =>
    if LFRelative.comparison goal && goal == ty then some ([],[])
    else if mixed then numeralMatch start stop goal ty else none

namespace Numerals
def everyLiteral (accept : Nat → Bool) : Raw → Bool
  | .num n => accept n
  | .lam b => everyLiteral accept b
  | .app f x | .pi _ f x => everyLiteral accept f && everyLiteral accept x
  | _ => true

-- Traverse each concrete application once, including its head. A
-- numeral is visited at its original position in the argument list.
def allowTerm (stop : Nat) (test : Nat → Bool) : Raw → Bool
  | .app f x => allowTerm stop test f && allowTerm stop test x
  | .atom i => decide (i < stop+3)
  | .num n => test n
  | t => LFRelative.inScope stop t && everyLiteral test t

theorem allowTerm_eq (stop : Nat) (test : Nat → Bool) (t : Raw) :
    allowTerm stop test t = (LFRelative.inScope stop t && everyLiteral test t) := by
  induction t using allowTerm.induct with
  | case1 f x l r =>
    simp only [allowTerm,l,r,LFRelative.inScope,Eliminators.refs,List.all_append,everyLiteral]
    ac_rfl
  | case2 | case3 => simp [allowTerm,LFRelative.inScope,Eliminators.refs,everyLiteral]
  | case4 t no atom num => rw [allowTerm.eq_4 _ _ _ no atom num]

@[simp] theorem unrestricted (stop : Nat) (t : Raw) :
    allowTerm stop (fun _ => true) t = LFRelative.inScope stop t := by
  have plain : everyLiteral (fun _ => true) t = true := by induction t <;> simp_all [everyLiteral]
  simp [allowTerm_eq,plain]
end Numerals

def assemble (start stop : Nat) (goal t : Raw) (binding : Bool)
    (ty : Raw) (domain : Requests) (spineFuel : Option Nat)
    (literals : Requests := []) (mixed : Bool := false)
    (test : Nat → Bool := fun _ => true) (guards : List Condition := []) : Option Candidate := do
  guard (Numerals.allowTerm stop test t)
  let (asks,nums) ← matchResult start stop (!binding) mixed goal ty
  let direct := spineFuel.isNone && domain.isEmpty && forwardOnly start goal ty &&
    asks.all (fun (i,j) => asks.lookup i == some j)
  return ⟨t,goal,domain ++ asks,direct,binding,none,spineFuel,none,0,literals ++ nums,guards,[]⟩

def offer (rows : Array Entry) (start stop : Nat) (goal t : Raw) (binding : Bool)
    (spineFuel : Option Nat) (test : Nat → Bool := fun _ => true) : Option Candidate := do
  let (ty,domain,nums,gs) ← inferred rows start stop t spineFuel
  assemble start stop goal t binding ty domain spineFuel nums spineFuel.isSome test gs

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

-- Every referenced operand must be an earlier binding. Trailing
-- opaque declarations never acquire numeric selector addresses.
def Condition.visible (start count stop : Nat) (t : Condition) : Bool :=
  let earlier := fun k => decide (k < count ∧ start+k < stop)
  match t with
  | .unary g => earlier g.row
  | .binary g => earlier g.x && earlier g.y

-- Only the contiguous binding window provides conversion keys.
-- Later opaque names can still be heads or arguments at a query.
def admissible (start count : Nat) (g : Site) (c : Candidate) : Bool :=
  (g.binding || ((c.needs.all fun (k,v) => decide (k < count ∧ v < start+3+count)) &&
    c.literals.all fun (k,_) => decide (k < count))) &&
    c.guards.all (Condition.visible start count g.stop)

def Site.candidate (g : Site) (rows : Array Entry) (start count : Nat)
    (t : Raw) (spineFuel : Option Nat := none) (test : Nat → Bool := fun _ => true) : Option Candidate := do
  let c ← offer rows start g.stop g.ty t g.binding spineFuel test
  guard (admissible start count g c)
  return c

-- A whole decision requires a fixed goal. A ground query reuses the
-- completed prefix without installing a body. Only bindings can offer
-- a numeral as the entire term.
def Site.numeral (g : Site) (rows : Array Entry) (start count : Nat) : Raw → Option Candidate
  | .decide => do
    guard g.pattern.isNone
    let gs ← decisionGuards rows start g.stop g.ty
    let c : Candidate := ⟨.decide,g.ty,[],false,g.binding,none,none,none,0,[],gs,[]⟩
    guard (admissible start count g c)
    return c
  | .num n => do
    guard (g.binding ∧ g.ty = .nat ∧ n < 2^256)
    return ⟨.num n,.nat,[],false,true,none,none,none,0,[],[],[]⟩
  | .atom j => do
    guard (LFRelative.inScope g.stop (.atom j))
    let ty ← Schema.prior rows g.stop j
    let (xs,ls) ← numeralMatch start g.stop g.ty ty
    guard (!ls.isEmpty)
    guard (xs.all fun (k,v) => decide (k < count ∧ v < start+3+count))
    guard (ls.all fun (k,_) => decide (k < count))
    return ⟨.atom j,g.ty,xs,false,g.binding,none,none,none,0,ls,[],[]⟩
  | _ => none

-- A whole scalar function and a named proof using one of its
-- observations are separate offers. Neither introduces a new LF name.
def Site.sampled (g : Site) (rows : Array Entry) (start count : Nat) : Raw → Option Candidate
  | .lam b => do
    guard (g.binding && Scalar.accepts g.ty (.lam b) && LFRelative.inScope g.stop (.lam b))
    return ⟨.lam b,g.ty,[],false,true,none,none,none,0,[],[],[]⟩
  | .atom j => do
    guard (!g.binding && g.pattern.isNone && LFRelative.inScope g.stop (.atom j))
    let ty ← Schema.prior rows g.stop j
    let xs ← observe start count g.ty ty
    guard (!xs.isEmpty)
    return ⟨.atom j,g.ty,[],false,false,none,none,none,0,[],[],xs⟩
  | _ => none

def Site.registeredCandidate (g : Site) (rows : Array Entry) (start count : Nat)
    (t : Raw) (spineFuel : Option Nat) : Option Candidate :=
  g.candidate rows start count t spineFuel <|> g.numeral rows start count t <|>
    g.sampled rows start count t

-- Keep the occurrence as written in the declaration and the
-- first occurrence of its variable. These are two simultaneous
-- readings of the full spine, never a product of substitutions.
private abbrev Captures := Array (Option Raw)

private def fill (mixed : Bool) : Raw → Raw → Captures → Option (Raw × Raw × Captures)
  | .atom i, .atom _,b => some (.atom i,.atom i,b)
  | .atom i,.num _,b => if mixed then some (.atom i,.atom i,b) else none
  | .num i,.atom _,b => if mixed then some (.num i,.num i,b) else none
  | .num i, .num j,b =>
    if i = j ∧ i < 2^256 then some (.num i,.num i,b) else none
  | .app f x, .app g y,b => do
    let (head,left,b) ← fill mixed f g b
    let (arg,right,b) ← fill mixed x y b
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

private def instanceOf (g : Site) (q : Query) (ty : Raw) (mixed := false) : Option (Site × Site) := do
  guard (sameHead q.goal ty)
  let (a,b,_) ← fill mixed q.goal ty (Array.replicate q.arity none)
  return ({g with ty := a},{g with ty := b})

-- Reserve comparisons before testing a head or scanning its arguments.
-- Every incoming declaration tree was already checked by formation.
def weight : Raw → Nat
  | .pi _ a b | .app a b => 1 + weight a + weight b
  | _ => 1

def price (t : Raw) : Nat := let n := weight t; n * (n+1)

namespace Applications

-- Exact type matches and potential aliases. A mismatch can request a
-- conversion only through one of the live earlier declaration slots.
def variableIn (start count : Nat) : Raw → Bool
  | .atom i => decide (start+3 ≤ i ∧ i < start+3+count)
  | .app a b | .pi _ a b => variableIn start count a || variableIn start count b
  | _ => false

def keyable : Raw → Bool
  | .atom _ | .nat => true
  | .app f (.atom _) | .app f (.num _) => keyable f
  | .pi _ a b => keyable a && keyable b
  | _ => false

def family : Raw → Nat
  | .atom i => i+1
  | .app f _ => family f
  | _ => 0

-- A family declaration by itself is not a source of applications.
def consumesNat : Raw → Bool
  | .pi _ .nat b => (Eliminators.telescope b).2 != .universe
  | .pi _ _ b => consumesNat b
  | _ => false

structure Index where
  natural : Bool := false
  fixed : Std.HashMap Raw (List Nat) := {}
  varying : Std.HashMap Nat (List Nat) := {}
  all : Std.HashMap Nat (List Nat) := {}

abbrev Work := StateT Nat Option

def pay (n : Nat) : Work Unit := do
  let fuel ← get
  guard (n ≤ fuel)
  set (fuel-n)

def index (ds : Array Entry) (start count : Nat) : Work Index := do
  let mut m : Index := {}
  for j in [:ds.size] do
    let i := ds.size-1-j
    let some d := ds[i]? | failure
    pay (1 + 4*weight d.ty)
    if !m.natural && consumesNat d.ty then m := {m with natural := true}
    unless keyable d.ty do continue
    let k := family d.ty
    let push := fun is : Option (List Nat) => some ((i+3)::is.getD [])
    m := {m with all := m.all.alter k push}
    if variableIn start count d.ty then
      m := {m with varying := m.varying.alter k push}
    else
      m := {m with fixed := m.fixed.alter d.ty push}
  return m

-- Borrow the buckets and charge each pair before visiting the next one.
-- Keep every original ID even when two terms share an exact type.
def options (m : Index) (start count : Nat) (dom : Raw) : List (List Nat) :=
  let k := family dom
  if variableIn start count dom then [m.all.getD k []]
  else [m.fixed.getD dom [], m.varying.getD k []]

-- Rigid and varying buckets are disjoint and individually ordered.
-- Merge their visible prefixes to recover declaration order exactly.
def arguments (m : Index) (start count stop : Nat) (dom : Raw) : List Nat :=
  (options m start count dom).foldr (fun ids rest =>
    (ids.takeWhile (· < stop+3)).merge rest) []

end Applications

-- A closed arrow with a matching result can offer a named operand.
-- More general spines check each substitution below.
private def unary (ds : Array Entry) (start : Nat) (g : Site) (dom cod : Raw) : Bool :=
  terminal g.ty && terminal cod && (matchType start g.stop g.ty cod).isSome &&
    Schema.object ds g.stop dom && Schema.object ds g.stop cod

-- Build the shared index on the first eligible call. A later
-- optional expansion cannot consume a mandatory row's allowance.
private def catalog (rows : Array Entry) (start count : Nat) (cached : Option Applications.Index) :
    Applications.Work Applications.Index :=
  match cached with
  | some m => pure m
  | none => Applications.index rows start count

-- Charge only visible operands in the relevant type buckets. Always
-- fund forward matches before deciding whether to allow conversions.
def reserve (rows : Array Entry) (start count : Nat) (goals : List Site) (pins : Schema.Pins) :
    Applications.Work (Option Applications.Index × Bool) := do
  let mut idx := none
  let mut extra := 0
  for g in goals, pos in [:goals.length] do
    if let some q := g.pattern then guard (q.arity ≤ weight q.goal)
    let stop := g.stop
    let cost := price g.ty
    Applications.pay cost
    if let some j := pins[pos]?.join then
      let some a := Schema.prior rows stop j | failure
      Applications.pay (weight a)
      continue
    for i in [:stop] do
      let some d := rows[i]? | failure
      let ty := d.ty
      let cost := cost + weight ty
      Applications.pay cost
      if let some q := g.pattern then
        if sameHead q.goal ty then
          let n := weight q.goal + weight ty
          Applications.pay (n*(n+1))
      else if let .pi _ a b := ty then
        unless unary rows start g a b do continue
        let m ← catalog rows start count idx
        idx := some m
        let direct := forwardOnly start g.ty b
        -- Visiting a reverse match costs one now. Only its remaining
        -- work can be deferred until the expanded table is affordable.
        let additional := price a + if direct then 0 else cost-1
        for bucket in Applications.options m start count a do
          for j in bucket do
            if j ≥ stop+3 || (!direct && extra > (← get)) then break
            Applications.pay (if direct then cost else 1)
            extra := extra + additional
  let expanded := decide (extra ≤ (← get))
  if expanded then Applications.pay extra
  return (idx,expanded)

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
  | .app f (.atom _) | .app f (.num _) => flat f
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
  unless keys.literals.isEmpty do return b
  return {b with current := {c with captures := some keys}::b.current, aliases := b.aliases+1}

def propose (rows : Array Entry) (start count : Nat) (idx : Option Applications.Index)
    (goals : List Site) (expanded : Bool) (pins : Schema.Pins) :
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
          if !terminal g.ty then
            acc ← acc.add (g.candidate rows start count (.lam (.app head (.var 0))))
          else if unary rows start g a b && (expanded || forwardOnly start g.ty b) then
            let some idx := idx | failure
            for j in Applications.arguments idx start count stop a do
              if !expanded && Schema.prior rows stop j != some a then continue
              acc ← acc.add (g.candidate rows start count (.app head (.atom j)))
    -- A later application step can supply a currently empty site.
    acc := {acc with current := [], earlier := acc.current.reverse :: acc.earlier}
  return acc.earlier.reverse

deriving instance DecidableEq for Template
deriving instance DecidableEq for Candidate

-- Keep lexical positions separate from their resolved index values.
-- Selecting an earlier definition and selecting its body are
-- different alternatives, even when both resolve alike.
def factors (rows : List Row) : List ChoiceRelation.Resolved.Data :=
  rows.map fun r => ⟨r.map Candidate.label,r.map Candidate.links⟩

-- Reserve the same per-goal allowance as the original table. Return
-- only work left by both formation and the successful pattern check.
def checkedQuery (ds : Array Entry) (q : Query) (a : Raw) (fuel : Nat) : Option Nat := do
  guard (q.arity ≠ 0)
  let (.object,left) ← Schema.classify ds ds.size a fuel | failure
  return (← LFRelative.Sequence.matchGoal (LFRelative.arrayPrefix ds ds.size) rfl q a left).val

-- The order and content of these general checks stay unchanged when
-- nominal application witnesses are appended to a row.
def probes (s : Schedule) (start : Nat) (rows : List Row) : List (Nat × Raw) :=
  let ds := s.decls.toArray
  let qs := s.queries.toArray
  let n := s.targets.length
  rows.zipIdx.flatMap fun (r,i) =>
    if ((siteAt ds qs start n i).bind Site.pattern).isSome then
      r.filterMap fun c => if c.captures.isNone then some (i,c.actual) else none
    else []

def replay (ds : Array Entry) (qs : Array Query) (start count grant : Nat) :
    List (Nat × Raw) → Nat → Option Nat
  | [],fuel => some fuel
  | (i,a)::rest,fuel => do
    guard (grant ≤ fuel)
    let q ← (← siteAt ds qs start count i).pattern
    let left ← checkedQuery ds q a grant
    replay ds qs start count grant rest (fuel-grant+left)

-- General open candidates already appear in the exact list replayed
-- above. Only nominal capture links and fixed goals remain to check.
def localCheck (ds : Array Entry) (start count : Nat) (g : Site) (c : Candidate) :=
  match g.pattern with
  | none => decide (c.actual = g.ty ∧ c.captures = none)
  | some q =>
    if c.captures.isNone then true
    else decide (aliasNeeds ds start count q c.actual = c.captures)

def registered (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  let qs := s.queries.toArray
  let count := s.targets.length
  rows.zipIdx.all fun (row,i) =>
    match siteAt ds qs start count i with
    | none => false
    | some g => (!g.binding || Schema.formed ds g.stop g.ty) &&
      RawDistinct.fresh (row.map Candidate.key) {} &&
      row.all (fun c => localCheck ds start count g c &&
        decide (({g with ty := c.actual} : Site).registeredCandidate ds start count c.term c.spineFuel = some c.base))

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

structure Demand where
  site : Nat
  ordinal : Nat
  test : Condition
  deriving DecidableEq

def Demand.single (d : Demand) : Option GuardCheck :=
  match d.test with
  | .unary g => some ⟨d.site,d.ordinal,g⟩
  | .binary _ => none

def Demand.pair (d : Demand) : Option PairCheck :=
  match d.test with
  | .unary _ => none
  | .binary g => some ⟨d.site,d.ordinal,g⟩

-- Each comparison belongs to a specific candidate. Using another
-- proof of the same goal imposes none of this candidate's tests.
def demands (rows : List Row) : List Demand :=
  rows.zipIdx.flatMap fun (row,i) =>
    row.zipIdx.flatMap fun (c,j) =>
      c.guards.map fun t => ⟨i,j,t⟩

-- Give each active field a separate link. The labels describe the
-- function at each original ordinal, even when several results agree.
def observations (rows : List Row) : List ChoiceRelation.Observe.Demand :=
  let all := rows.toArray
  rows.zipIdx.flatMap fun (row,i) =>
    row.zipIdx.flatMap fun (c,j) =>
      c.samples.map fun s =>
        ⟨i,j,s.row,s.expected+1,(all[s.row]?.getD []).map (fun a => observedKey a.term s.input)⟩

def Layout.room (frame : Nat) (p : ChoiceRelation.Partial.Reduction) : Bool :=
  ChoiceRelation.preflight p.sizes p.tests &&
    let cost := ChoiceRelation.price p.sizes (ChoiceRelation.clauses p.sizes p.tests)
    decide (cost.1 + frame ≤ 4096 ∧ cost.2 ≤ 16384)

-- Check port widths before building their tests. Both representations
-- of resolved keys face this same complete public layout test.
private def fits (frame : Nat) (slots : List ChoiceRelation.Port.Slot)
    (p : ChoiceRelation.Partial.Reduction) : Bool :=
  if slots.isEmpty then Layout.room frame p else
  let sizes := ChoiceRelation.Port.sizes slots
  decide (p.sizes.sum + sizes.sum ≤ 4095) &&
    Layout.room frame {p with sizes := p.sizes ++ sizes
                              tests := p.tests ++ ChoiceRelation.Port.tests p.sizes.length slots}

inductive Tier where
  | immediate
  | resolved
  | guarded (checks : List Demand) (frame : Nat) (slots : List ChoiceRelation.Port.Slot)
  | observed (checks : List Demand) (frame : Nat) (slots : List ChoiceRelation.Port.Slot)
      (ds : List ChoiceRelation.Observe.Demand)

  | checked (prior : Tier) (mask : List Bool)

def Tier.observers : Tier → List ChoiceRelation.Observe.Demand
  | .observed _ _ _ ds => ds
  | .checked prior _ => prior.observers
  | _ => []

def Tier.checks : Tier → List Demand
  | .guarded cs _ _ | .observed cs _ _ _ => cs
  | .checked prior _ => prior.checks
  | _ => []

def Tier.lower : Tier → Nat → List ChoiceRelation.Resolved.Data →
    Option ChoiceRelation.Partial.Reduction
  | .immediate => ChoiceRelation.Immediate.lower
  | .resolved => ChoiceRelation.Resolved.lower
  | .guarded cs frame slots => fun base data => ChoiceRelation.Resolved.pairLower base data
      (cs.filterMap Demand.single) (cs.filterMap Demand.pair) (fits frame slots)
  | .observed cs frame slots ds => fun base data => do
    let p ← ChoiceRelation.Resolved.pairLower base data
      (cs.filterMap Demand.single) (cs.filterMap Demand.pair) (fits frame slots)
    let q ← ChoiceRelation.Observe.lower p data.length ds
    guard (fits frame slots q)
    return q

  | .checked prior mask => fun base data => do
    guard (!data.isEmpty)
    Fixed.attach (← prior.lower base data) mask

structure Layout (start : Nat) where
  tier : Tier
  rows : List Row
  reduced : ChoiceRelation.Partial.Reduction
  lowered : tier.lower (Label.base start) (factors rows) = some reduced

def directRows (rs : List Row) : List Row := rs.map (List.filter Candidate.direct)

-- Placement depends only on public dimensions. Keep the complete
-- table if possible, otherwise retain the entire direct sublanguage.
-- No choice of inputs, proof search or graph replay enters here.
private def wide (frame start : Nat) (rs : List Row)
    (slots : List ChoiceRelation.Port.Slot := []) : Option (Layout start) := do
  match demands rs with
  | [] =>
    let ⟨p,h⟩ ← (Tier.resolved.lower (Label.base start) (factors rs)).attach
    guard (fits frame slots p)
    return ⟨.resolved,rs,p,h⟩
  | cs =>
    let tier := Tier.guarded cs frame slots
    let ⟨p,h⟩ ← (tier.lower (Label.base start) (factors rs)).attach
    return ⟨tier,rs,p,h⟩

def place (frame start : Nat) (expanded : Bool) (all : List Row) : Option (Layout start) := do
  if expanded then
    if let some p := wide frame start all then return p
    if all.any (fun row => row.any (fun c => !c.captures.isNone)) then
      let exactRows := all.map (List.filter (·.captures.isNone))
      if let some p := wide frame start exactRows then return p
  let direct := directRows all
  let ⟨p,h⟩ ← (Tier.immediate.lower (Label.base start) (factors direct)).attach
  return ⟨.immediate,direct,p,h⟩

namespace Applications

-- Build each concrete goal and its capture obligations once per
-- head. Both spellings of a repeated capture keep their own key.
private def extra (ds : Array Entry) (start count : Nat) (m : Index)
    (g : Site) (q : Query) (room : Nat) : Work Row := do
  let mut left := room
  let mut rev : Row := []
  let step := 1 + weight g.ty
  for d in ds, i in [:ds.size] do
    pay step
    let .pi _ a b := d.ty | continue
    if !sameHead g.ty b then continue
    pay (price a + price b + price g.ty)
    unless Schema.object ds g.stop a && Schema.object ds g.stop b do continue
    let some (literal,first) := instanceOf g q b | continue
    let choices := if literal.ty = first.ty then [literal] else [first,literal]
    let args := options m start count a
    for actual in choices do
      let some needs := aliasNeeds ds start count q actual.ty | continue
      unless needs.literals.isEmpty do continue
      -- Allow both construction and the final registration check.
      let cost := 2*(price a + price b + price actual.ty + 1)
      for bucket in args do
        for j in bucket do
          pay cost
          let term := Raw.app (.atom (i+3)) (.atom j)
          let some c := actual.candidate ds start count term | continue
          guard (left > 0)
          left := left-1
          rev := {c with captures := some needs} :: rev
  return rev.reverse

-- Keep each old row as the exact prefix of the enlarged row.
def append : List Row → List Row → List Row
  | [],_ => []
  | r::rs,xs => (r ++ xs.head?.getD []) :: append rs xs.tail

private def rows (ds : Array Entry) (start count : Nat) (m : Index) (sites : List Site)
    (old : List Row) : Work (Option (List Row)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut out := []
  for g in sites do
    match g.pattern with
    | none => out := []::out
    | some q =>
      let more ← extra ds start count m g q room
      room := room - more.length
      out := more::out
  if room = 4095 - used then return none
  return some (append old out.reverse)

-- Each frame owns a checked prefix, its instantiated residual type and
-- the cost of replaying its argument steps. Never rebuild the prefix
-- when advancing to its next domain.
-- Widen the same traversal only after funding earlier alternatives.
-- A later domain may mention earlier binders. Schedule the head
-- before substitution, but offer decide only on the actual domain.
private def decisionDomain : Raw → Bool
  | .app (.app .lt _) _ | .app (.app .ne _) _ => true
  | _ => false

private def paired : Raw → Bool
  | .app (.app .lt x) y | .app (.app .ne x) y =>
    (x matches .atom _ | .var _) && (y matches .atom _ | .var _)
  | _ => false

private structure Closed where
  pairs : Bool := false
  ranges : Option (Array (List Raw)) := none
  literals : Option (List Raw) := none
  types : List Nat := []
  hypotheses : Std.HashMap Raw (List Nat) := {}
  producers : Std.HashMap Raw Nat := {}

private def Closed.available (m : Closed) (stop : Nat) (a : Raw) : Bool :=
  m.producers[a]?.any (· < stop)

private inductive Supplies where
  | names
  | numbers (values : List Raw)
  | functions (types : List Nat)
  | closed (m : Closed) (compose : Bool)

private def Supplies.literals : Supplies → Option (List Raw)
  | .numbers ns => some ns
  | .closed m _ => m.literals
  | _ => none

private def Supplies.mixed (s : Supplies) := s.literals.isSome

private def Supplies.higher : Supplies → Bool
  | .functions _ | .closed .. => true
  | _ => false

private def Supplies.domain (supply : Supplies) (a : Raw) : Bool :=
  keyable a || (supply.higher && (a matches .pi .. | .universe)) ||
    ((supply matches .closed ..) && LFRelative.comparison a)

private def Supplies.buckets (supply : Supplies) (idx : Index) (start count : Nat) (a : Raw) :=
  match supply,a with
  | .functions types,.universe => [types]
  | .closed m _,.universe => [m.types]
  | .closed m _,_ => if LFRelative.comparison a then [m.hypotheses.getD a []]
    else options idx start count a
  | _,_ => options idx start count a

-- Keep the earlier menu exact. Each extension adds only the
-- applications that use one of its new operand forms.
private def higherTerm (ds : Array Entry) (stop : Nat) (s : Supplies) : Raw → Bool
  | .app h x =>
    let fresh := match s,x with
      | .functions _,.lam _ | .closed _ true,.app .. | .closed _ false,.decide => true
      | .functions _,.atom i => Schema.prior ds stop i == some .universe
      | .closed _ false,.atom i => (Schema.prior ds stop i).any LFRelative.comparison
      | _,_ => false
    fresh || higherTerm ds stop s h
  | _ => false

private def Supplies.dynamic (s : Supplies) (stop : Nat) (a : Raw) : Bool :=
  match s with
  | .closed m true => m.available stop a || !keyable a
  | .closed _ false => decisionDomain a
  | .functions _ => (a matches .pi .. | .universe)
  | _ => false

private abbrev Pending := List (Spine × Nat × Eliminators.Telescope × Supplies)

private def supplied : Raw → Bool
  | .app _ (.num _) => true
  | .app f _ => supplied f
  | _ => false

private def numeric (start count : Nat) : Raw → Bool
  | .pi _ .nat _ => true
  | .pi _ a b => numeric start count a || numeric start count b
  | .app f x => numeric start count f || numeric start count x
  | .num _ => count > 0
  | .atom i => decide (start+3 ≤ i ∧ i < start+3+count)
  | _ => false

private structure Menu where
  room : Nat
  rev : Row := []
  deferred : Pending := []
  -- A menu has one visible prefix. The same domain can have
  -- different proposals in erased and live positions. Recheck
  -- every proposal at the actual grade of the current binder.
  cache : Std.HashMap (Bool × Raw) (List Raw) := {}

private def generate (f : Nat → Option (List Raw × Nat)) : Work (List Raw) := do
  let fuel ← get
  let some (terms,left) := f fuel | failure
  guard (left < fuel)
  set left
  return terms

-- Only a later direct comparison on this particular binder can
-- tighten its interval. Its index counts intervening binders.
private def lower (inputs : Eliminators.Telescope) (slot : Nat) : Nat := Id.run do
  let mut first := 0
  for (_,a) in inputs, j in [:inputs.length] do
    if let .app (.app .lt (.num lo)) (.var i) := a then
      if j = slot+1+i then first := max first (lo+1)
  return first

-- Inspect just the applied prefix of this declaration. Reserve the
-- entire list before materializing any range, including the support
-- checks that avoid a second copy of an already available numeral.
private def intervals (inputs : Eliminators.Telescope) (old : List Raw) :
    Work (Option (Array (List Raw))) := do
  let n := inputs.length
  pay (1 + 6*n*(n+1))
  let mut bounds := #[]
  let mut extent := 0
  for i in [:n] do
    let (first,width) := match Numerals.upper inputs i with
      | none => (0,0)
      | some hi => let lo := lower inputs i; (lo,hi-lo)
    extent := extent + width
    bounds := bounds.push (first,width)
  if extent = 0 || extent > 4095 then return none
  pay (2*n + extent*(4 + old.length))
  let mut rows := #[]
  let mut fresh := false
  for (first,width) in bounds do
    let mut row := old
    for j in [:width] do
      let x := Raw.num (first+width-1-j)
      unless old.contains x do
        fresh := true
        row := x::row
    rows := rows.push row
  return if fresh then some rows else none


private def fixedOperands (ds : Array Entry) (stop : Nat) (supply : Supplies)
    (slot : Nat) (q : Kernel.Grade) (a : Raw) (m : Menu) : Work (List Raw × Menu) := do
  if let (.nat,.closed extra false) := (a,supply) then
    if let some rows := extra.ranges then return (rows[slot]?.getD [],m)
  let literals := if a == .nat then supply.literals.getD [] else []
  unless supply.higher do return (literals,m)
  let lambda := a matches .pi ..
  unless lambda || supply.dynamic stop a do return (literals,m)
  pay (weight a)
  let key := (decide (q = .zero),a)
  if let some terms := m.cache[key]? then return (terms,m)
  let mut terms := literals
  if lambda then terms ← generate (callbacks ds stop q a)
  if let .closed extra compose := supply then
    -- The ordinary operand check tests the decision. The comparison
    -- remains a domain for visible names even when that test fails.
    if LFRelative.comparison a && (extra.pairs || !paired a) then terms := .decide :: terms
    if compose && extra.available stop a then
      let more ← generate (nested ds stop q a)
      pay terms.length
      terms := terms ++ more
  return (terms,{m with cache := m.cache.insert key terms})

-- Measure the whole term when an operand can include binders.
private def traversal (s : Spine) (supply : Supplies) : Work Nat := do
  unless supply.higher do return 2*(2*s.depth-1)
  let fuel ← get
  let some paid := LFRelative.Meter.reserve s.term fuel | failure
  set paid.val
  return fuel-paid.val

private def Menu.emit (m : Menu) (g : Site) (s : Spine) (start count replayFuel : Nat)
    (captures : Option Alias.Claims) (mixed : Bool) : Work Menu := do
  -- Pay for assembling this candidate and replaying it at registration.
  pay (replayFuel + 2*(price g.ty + weight s.ty + s.needs.length + s.guards.length + s.depth))
  if mixed then pay (2*(price g.ty + s.literals.length + weight s.term*(1 + weight g.ty)))
  let some c := assemble start g.stop g.ty s.term g.binding s.ty s.needs (some replayFuel)
    s.literals mixed (guards := s.guards) | return m
  if mixed && c.literals.isEmpty && (captures.getD {}).literals.isEmpty &&
      !supplied s.term then return m
  unless admissible start count g c do return m
  guard (0 < m.room)
  return {m with room := m.room-1,rev := {c with captures} :: m.rev}

private def finish (ds : Array Entry) (start count : Nat) (g : Site)
    (s : Spine) (spent : Nat) (m : Menu) (supply : Supplies) : Work Menu := do
  let mixed := supply.mixed
  let charge ← traversal s supply
  if supply.higher then
    if let .closed extra _ := supply then
      if extra.ranges.isSome then
        -- Only genuinely new operands belong to this last widening.
        -- Reserve both potential captures' independent registration,
        -- including reinspection of the applied telescope per numeral.
        let old := extra.literals.getD []
        pay (charge*(1 + old.length))
        if Numerals.everyLiteral (fun n => old.contains (.num n)) s.term then return m
        pay (2*s.depth*(charge + 8*s.depth*s.depth))
      else if extra.pairs && !s.guards.any (· matches .binary _) then return m
    unless higherTerm ds g.stop supply s.term do return m
    -- Cover inspection of bound references at both boundaries.
    pay (charge * charge)
  let replayFuel := spent + charge
  pay (1 + weight s.ty + weight g.ty)
  if let .pi .. := g.ty then
    let some d := ds[g.stop]? | return m
    let some target := LFRelative.Readback.shape g.ty d.binders | return m
    unless LFRelative.Readback.shape s.ty s.binders == some target do return m
  let some q := g.pattern | return ← m.emit g s start count replayFuel none mixed
  unless flat s.ty do return m
  pay (price s.ty + price g.ty)
  let some (literal,first) := instanceOf g q s.ty mixed | return m
  let choices := if literal.ty = first.ty then [literal] else [first,literal]
  let mut out := m
  for actual in choices do
    let some needs := aliasNeeds ds start count q actual.ty | continue
    if !mixed && !needs.literals.isEmpty then continue
    out ← out.emit actual s start count replayFuel (some needs) mixed
  return out

-- Charge every edge, including a completed mismatch. Outer failure
-- suspends the entire optional extension without choosing a prefix.
private def advance (ds : Array Entry) (start stop : Nat) (s : Spine) (arg : Raw)
    (mixed : Bool) :
    Work (Option Spine × Nat) := do
  let fuel ← get
  let some (trial,left) := s.step ds start stop arg mixed fuel | failure
  guard (left < fuel)
  set left
  return (trial,fuel-left)

-- Check which of the next n binders still occur in the residual.
-- A referenced operand can change the residual on every choice.
-- The actual sharing test also compares the conversion requests.
private def referenced (ty : Raw) (n : Nat) : Work (Array Bool) := do
  let mut body := ty
  for _ in [:n] do
    let .pi _ _ b := body | failure
    body := b
  pay (n + price body)
  let mut used := Array.replicate n false
  for r in Eliminators.refs 0 body do
    if let .bound i := r then used := used.setIfInBounds i true
  return used

private def progress (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (delay : Bool) (supply : Supplies) : Nat → Spine → Nat → Menu → Work Menu
  | 0,s,spent,m => finish ds start count g s spent m supply
  | n+1,s,spent,m => do
    let .pi q a _ := s.ty | return m
    if delay && !g.binding && n > 0 then
      pay (1 + weight s.ty)
      let shared ← if keyable s.ty then pure true
        else (referenced s.ty 1).map (·.contains false)
      if shared then
        let inputs := (Eliminators.telescope s.ty).1
        return {m with deferred := (s,spent,inputs,supply)::m.deferred}
    pay (1 + 3*weight a)
    unless supply.domain a do return m
    let mut out := m
    for bucket in supply.buckets idx start count a do
      for j in bucket do
        pay 1
        if g.stop+3 ≤ j then break
        let (trial,cost) ← advance ds start g.stop s (.atom j) supply.mixed
        if let some next := trial then
          out ← progress ds start count idx g delay supply n next (spent+cost) out
    let (fixed,next) ← fixedOperands ds g.stop supply (s.depth-1) q a out
    out := next
    for x in fixed do
      let (trial,cost) ← advance ds start g.stop s x supply.mixed
      if let some next := trial then
        out ← progress ds start count idx g delay supply n next (spent+cost) out
    return out

-- A later dependent domain can restrict earlier choices. Keep
-- independent products pending until those indexed rows are safe.
private def independent (inputs : Eliminators.Telescope) : Work Bool := do
  for (_,a) in inputs do
    pay (1 + weight a)
    unless keyable a do return false
  return true

private def dimensions (idx : Index) (start count stop : Nat)
    (inputs : Eliminators.Telescope) (supply : Supplies) : Work (Option (Nat × Nat × List Nat)) := do
  if let .closed extra _ := supply then
    if extra.ranges.isSome then return none
  let mut widths := []
  let mut fan := 1
  let mut mass := 1
  for (_,a) in inputs do
    pay (1 + 3*weight a)
    -- A domain depending on a prior argument has no static count.
    if supply.dynamic stop a || (supply.higher && (a matches .pi .. | .universe)) then return none
    unless keyable a do return none
    let mut size := 0
    if let (some ns,.nat) := (supply.literals,a) then
      size := ns.length
      pay size
    for bucket in options idx start count a do
      for j in bucket do
        pay 1
        if stop+3 ≤ j then break
        size := size+1
    if size = 0 then return some (0,0,[])
    fan := min 4096 (fan * size)
    mass := mass + size
    widths := size::widths
  return some (fan,mass,widths)

-- The count list and the de Bruijn references both start at the
-- innermost binder. A referenced input can split a continuation.
-- An unused one adds a column. This estimate limits the menu only.
-- For a ground query, treat result arguments as already fixed.
-- The subsequent grouping and placement checks are authoritative.
private def smaller (openGoal : Bool) (ty : Raw) (fan mass : Nat) (widths : List Nat) : Work Bool := do
  if fan ≤ mass then return false
  if keyable ty then return true
  let used ← referenced ty widths.length
  let mut branches := 1
  let mut columns := 1
  for size in widths, split in used do
    if split then
      if openGoal then branches := min fan (branches * size)
    else columns := columns + size
  return columns > 1 && branches * columns < fan

-- Aim at the residual telescope of the actual goal, including a
-- possible product. The result head must already be rigid.
private def visit (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (room : Nat) (supply : Supplies) : Work (Row × Pending) := do
  pay (weight g.ty)
  let mut out := Menu.mk room [] [] {}
  if let .closed extra false := supply then
    if !supply.mixed && g.pattern.isNone && LFRelative.comparison g.ty && paired g.ty == extra.pairs then
      pay (2*price g.ty)
      if let some c := g.numeral ds start count .decide then
        guard (room > 0)
        out := {out with room := room-1,rev := [c]}
  let (target,goal) := Eliminators.telescope g.ty
  let scan := 1 + weight g.ty
  for i in [:g.stop] do
    pay scan
    let some s := beginAt ds g.stop (i+3) | continue
    let .pi _ dom cod := s.ty | continue
    let (args,res) := Eliminators.telescope s.ty
    pay args.length
    unless sameHead goal res || (goal == .nat && res == .nat) do continue
    let n := args.length - target.length
    if n == 0 || n ≥ 256 then continue
    -- The preceding pass already considered a terminal, nominal
    -- one-step application. Do not add a second copy of its key.
    if supply.higher then
      if supply matches .closed .. then pay (weight s.ty)
      let relevant := if supply.mixed then decisionDomain else supply.dynamic g.stop
      unless (args.take n).any (fun d => relevant d.2) do continue
    else if supply.mixed then
      pay (weight s.ty)
      unless numeric start count s.ty do continue
    else if n == 1 && terminal cod then
      pay (weight dom + weight cod)
      if Schema.object ds g.stop dom && Schema.object ds g.stop cod then continue
    let inputs := args.take n
    let mut supply := supply
    if let .closed extra false := supply then
      if extra.ranges.isSome then
        let some rows ← intervals inputs (extra.literals.getD []) | continue
        supply := .closed {extra with ranges := some rows} false
    if n > 1 && (← independent inputs) then
      out := {out with deferred := (s,0,inputs,supply)::out.deferred}
    else
      out ← progress ds start count idx g true supply n s 0 out
  return (out.rev.reverse,out.deferred.reverse)

-- A group is provisional until validateGroup replays every operand.
-- The key separates distinct obligations even at the same result type.
private def alternatives (ds : Array Entry) (start count : Nat) (idx : Index)
    (s : Spine) (q : Kernel.Grade) (a : Raw) (supply : Supplies) (m : Menu) :
    Work (List (List Raw) × Menu) := do
  let mut table : Std.HashMap (Raw × Requests × Requests) (List Raw) := {}
  let mut order := []
  for bucket in supply.buckets idx start count a do
    for j in bucket do
      pay 1
      let (trial,_) ← advance ds start ds.size s (.atom j) supply.mixed
      let some next := trial | continue
      let key := (next.ty,next.needs,next.literals)
      pay (2*(1 + weight next.ty + next.needs.length + next.literals.length))
      let old := table.getD key []
      if old.isEmpty then order := key::order
      table := table.insert key (.atom j::old)
  let names := order.reverse.map fun key => (table.getD key []).reverse
  let (fixed,m) ← fixedOperands ds ds.size supply (s.depth-1) q a m
  if fixed.isEmpty then return (names,m)
  pay (names.length + fixed.length)
  return (names ++ fixed.map fun t => [t],m)

-- Keep only a representative on the shared continuation, charging
-- every sibling now and reserving the same checks for registration.
private def factor (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (root : Spine) (headCost : Nat) (supply : Supplies) :
    Nat → Spine → Nat → List (List Raw) → Menu → Work Menu
  | 0,s,spent,rev,m => do
    if rev.isEmpty then return ← finish ds start count g s headCost m supply
    let t : Template := ⟨root.term,rev.reverse⟩
    let fuel := headCost + spent + (← traversal root supply)
    let found ← finish ds start count g s (headCost+spent) ⟨m.room,[],[],{}⟩ supply
    let mut out := m
    for c in found.rev.reverse do
      pay (fuel + t.args.length)
      let next := {c with template := some t, templateFuel := fuel}
      out := {out with rev := next::out.rev}
    return {out with room := found.room}
  | n+1,s,spent,rev,m => do
    let .pi q a _ := s.ty | return m
    pay (1 + 3*weight a)
    unless supply.domain a do return m
    let (choices,next) ← alternatives ds start count idx s q a supply m
    let mut out := next
    for ids in choices do
      let fuel ← get
      let some (trial,left) := validateGroup ds start ds.size s ids fuel | failure
      guard (left < fuel)
      set left
      let some rep := trial | continue
      -- Leading singletons stay in the fixed head.
      if rev.isEmpty && ids.tail.isEmpty then
        out ← factor ds start count idx g rep (headCost+(fuel-left)) supply n rep 0 [] out
      else
        out ← factor ds start count idx g root headCost supply n rep (spent+(fuel-left)) (ids::rev) out
    return out

private def consume (ds : Array Entry) (start count : Nat) (idx : Index)
    (g : Site) (jobs : Pending) (room : Nat) (pack : Bool) : Work Row := do
  let mut out := Menu.mk room [] [] {}
  for (s,spent,inputs,supply) in jobs do
    pay (1 + inputs.length)
    let estimate ← dimensions idx start count g.stop inputs supply
    -- A dependent domain has no static count. Share choices exactly
    -- when their checked residual types and requests agree.
    let mut group := pack && !g.binding
    if group then
      if let some (fan,mass,widths) := estimate then group ← smaller g.pattern.isSome s.ty fan mass widths
    if group then
      out ← factor ds start count idx g s spent supply inputs.length s 0 [] out
    else
      if let some (fan,_,_) := estimate then
        if fan == 0 || fan > 4095 then continue
        pay fan
      out ← progress ds start count idx g false supply inputs.length s spent out
  return out.rev.reverse

private def deeper (ds : Array Entry) (start count : Nat) (idx : Index)
    (sites : List Site) (pins : Schema.Pins) (old : List Row)
    (supply : Array Supplies := #[]) :
    Work (Option (List Row) × List (Site × Pending)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  let mut todo := []
  for g in sites, i in [:sites.length] do
    let (indexed,jobs) ← if pins[i]?.join.isSome then pure ([],[])
      else visit ds start count idx g room (supply[i]?.getD .names)
    room := room - indexed.length
    rev := indexed::rev
    todo := (g,jobs)::todo
  let rows := if room < 4095 - used then some (append old rev.reverse) else none
  return (rows,todo.reverse)

private def products (ds : Array Entry) (start count : Nat) (idx : Index)
    (todo : List (Site × Pending)) (initial old : List Row)
    (required pack : Bool) : Work (Option (List Row)) := do
  let used := old.foldl (fun n row => n + row.length) 0
  pay (todo.length + old.length + used)
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  for (g,jobs) in todo, row in initial do
    if row.isEmpty == required then
      let more ← consume ds start count idx g jobs room pack
      room := room - more.length
      rev := more::rev
    else
      rev := []::rev
  return if room < 4095 - used then some (append old rev.reverse) else none

end Applications

def table (rows : List Row) : Template.Table :=
  rows.map fun row => row.map fun c => (c.actual,c.form)

def dimensions (rows : List Row) := Template.tableShape (table rows)
def ports (rows : List Row) := ChoiceRelation.Port.layout (dimensions rows)

-- No binding can acquire an alternative body here. Only terminal
-- proof terms vary; their goal and their conversion requests are fixed.
def Candidate.confirm (ds : Array Entry) (start count i : Nat) (c : Candidate) : Bool :=
  match c.template with
  | none => true
  | some t => decide (count ≤ i) && c.spineFuel.isSome &&
    (validTemplate ds start ds.size t c.templateFuel).any fun (s,_) =>
      decide (s.term = c.term) && match c.term with
        | .app .. => true
        | _ => false

def confirmed (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  let count := s.targets.length
  rows.zipIdx.all fun (r,i) => r.all (Candidate.confirm ds start count i)

def compatible (rows : List Row) (p : ChoiceRelation.Partial.Reduction) : Bool :=
  ChoiceRelation.preflight p.sizes p.tests &&
    decide (rows.map List.length = p.sizes.take rows.length) &&
    decide (ChoiceRelation.Port.layoutCost (dimensions rows) ≤ 4095) &&
    decide (p.sizes.sum + (ChoiceRelation.Port.sizes (ports rows)).sum ≤ 4095) &&
    Template.clear (table rows)

-- Lambda bodies are part of the exact template key.
private def proofSize : Raw → Nat
  | .app f x => 1 + proofSize f + proofSize x
  | .lam b => 1 + proofSize b
  | _ => 1

-- Only a candidate with ports needs pairwise overlap checks.
private def checkCost (rows : List Row) : Nat := Id.run do
  let mut cost := 0
  for row in rows do
    let mut mass := 0
    let mut active := 0
    let mut partialMass := 0
    for c in row do
      let form := c.form
      let n := 1 + weight c.actual + proofSize c.term + form.args.length + form.sizes.sum
      mass := mass + n
      unless form.args.isEmpty do
        active := active + 1
        partialMass := partialMass + n
    cost := cost + 4*(mass + active*mass + row.length*partialMass)
  return cost

private def portWide (frame start : Nat) (rows : List Row) : Option (Layout start) := do
  let slots ← ChoiceRelation.Port.checkedLayout (dimensions rows)
  let p ← wide frame start rows slots
  guard (compatible rows p.reduced)
  return p

namespace Numerals
open Applications (Work pay)

-- Inspect only a complete application of visible names and natural
-- literals. An unsupported operand disqualifies this entire fact.
def operands : Raw → List Nat → Option (List Nat)
  | .atom (_+3),tail => some tail
  | .num n,tail => if n < 2^256 then some (n::tail) else none
  | .app f x,tail => do operands f (← operands x tail)
  | _,_ => none

def facts (ds : Array Entry) : List (Nat × Nat) :=
  ds.toList.zipIdx.flatMap fun (d,i) =>
    match d.ty with
    | .app .. => ((operands d.ty []).getD []).map (fun n => (n,i))
    | _ => []

def inventory (ds : Array Entry) := (FreshFrontier.collectWith ∅ (facts ds)).2

def before (stop : Nat) (entries : List (Nat × Nat)) :=
  entries.filterMap fun (n,i) => if i < stop then some n else none

-- Check the source of every installed numeral independently of the
-- candidate builder. A lookup retains the first declaration position.
def index (xs : List (Nat × Nat)) (m : Std.HashMap Nat Nat := {}) :=
  xs.foldl (fun table p => table.insertIfNew p.1 p.2) m

-- Only syntactically fixed arguments of this goal can contribute.
-- In particular a logical variable cannot donate its eventual value.
def scanGoal : Raw → List Nat → List Nat
  | .num n,acc => if n < 2^256 then n::acc else acc
  | .app f x,acc | .pi _ f x,acc => scanGoal f (scanGoal x acc)
  | _,acc => acc

def goalNumbers (t : Raw) := scanGoal t []

def available (seen : Std.HashMap Nat Nat) (stop : Nat) (goal : List Nat)
    (allowed : Nat → Bool) (n : Nat) : Bool :=
  decide (n < 2^256) && (seen[n]?.any (· < stop) || goal.contains n || allowed n)

-- Check literal provenance on the registered representative. Only
-- application operands can use this site's written goal. A whole
-- numeral can use an earlier fact or its own checked comparison window.
def wholeLiteral : Raw → Bool
  | .num _ => true
  | _ => false

def Verified (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  let qs := s.queries.toArray
  let hasNum := fun c : Candidate => !everyLiteral (fun _ => false) c.term
  let seen := if rows.any (·.any hasNum) then index (facts ds) else {}
  rows.zipIdx.all fun (row,i) =>
    let stop := if i < s.targets.length then start+i else ds.size
    let goal := if row.any hasNum then
      ((siteAt ds qs start s.targets.length i).map fun g => goalNumbers g.ty).getD []
      else []
    row.all fun c =>
      let whole := wholeLiteral c.term
      (!whole || decide (i < s.targets.length)) &&
        everyLiteral (available seen stop (if whole then [] else goal)
          (if whole then fun n => admitted (windows s.queries) (start+i) n ||
             (i == 0 && (Fixed.offers ds start s.checks).contains n)
           else guarded ds stop (Eta.core c.term))) c.term

private def checked (g : Site) (ds : Array Entry) (start count : Nat)
    (c : Candidate) (test : Nat → Bool) : Bool :=
  match c.term with
  | .app .. => decide (g.candidate ds start count c.term c.spineFuel test = some c.base)
  | _ => decide (g.registeredCandidate ds start count c.term c.spineFuel = some c.base) &&
    everyLiteral test c.term

private theorem checked_eq (g : Site) (ds : Array Entry) (start count : Nat)
    (c : Candidate) (test : Nat → Bool) :
    checked g ds start count c test =
      (decide (g.registeredCandidate ds start count c.term c.spineFuel = some c.base) &&
        everyLiteral test c.term) := by
  unfold checked
  split
  · rename_i f x hit
    simp only [Site.registeredCandidate,hit,Site.numeral,Site.sampled]
    by_cases h : everyLiteral test (.app f x)
    · have paid : allowTerm g.stop test (.app f x) = LFRelative.inScope g.stop (.app f x) := by
        rw [allowTerm_eq,h,Bool.and_true]
      simp [Site.candidate,offer,assemble,paid,h]
    · simp [Site.candidate,offer,assemble,allowTerm_eq,h,guard,Option.bind_eq_some_iff]
  · rfl

-- These two indices are shared and lazy. A schedule of purely named
-- applications forces neither the fact scan nor any goal index.
private def accepts (seen : Thunk (Std.HashMap Nat Nat)) (stop : Nat)
    (goal : Thunk (Std.HashSet Nat)) (whole : Bool) (allowed : Nat → Bool) (n : Nat) :=
  decide (n < 2^256) && (seen.get[n]?.any (· < stop) || (!whole && goal.get.contains n) || allowed n)

def fused (s : Schedule) (start : Nat) (rows : List Row) : Bool :=
  let ds := s.decls.toArray
  let qs := s.queries.toArray
  let count := s.targets.length
  let seen := Thunk.mk fun _ => index (facts ds)
  let bounds := Thunk.mk fun _ => windows s.queries
  let fixed := Thunk.mk fun _ => Std.HashSet.ofList (Fixed.offers ds start s.checks)
  rows.zipIdx.all fun (row,i) =>
    match siteAt ds qs start count i with
    | none => false
    | some g =>
      let stop := if i < count then start+i else ds.size
      let goal := Thunk.mk fun _ => Std.HashSet.ofList (goalNumbers g.ty)
      (!g.binding || Schema.formed ds g.stop g.ty) &&
        RawDistinct.fresh (row.map Candidate.key) {} &&
        row.all fun c =>
          let whole := wholeLiteral c.term
          localCheck ds start count g c && (!whole || decide (i < count)) &&
            checked {g with ty := c.actual} ds start count c (accepts seen stop goal whole
              (if whole then fun n => admitted bounds.get (start+i) n ||
                  (i == 0 && fixed.get.contains n)
               else guarded ds stop (Eta.core c.term)))

private theorem no_literals {t : Raw} (plain : everyLiteral (fun _ => false) t)
    (test : Nat → Bool) : everyLiteral test t := by
  induction t <;> simp_all [everyLiteral]

private theorem lazy_eq {rows : List Row} {row : Row} {c : Candidate}
    (mem : row ∈ rows) (chosen : c ∈ row) (seen : Std.HashMap Nat Nat) (stop : Nat)
    (ls : List Nat) (whole : Bool) (allowed : Nat → Bool) :
    let hasNum := fun x : Candidate => !everyLiteral (fun _ => false) x.term
    everyLiteral (accepts (Thunk.mk fun _ => seen) stop
      (Thunk.mk fun _ => Std.HashSet.ofList ls) whole allowed) c.term =
    everyLiteral (available (if rows.any (·.any hasNum) then seen else {}) stop
      (if whole then [] else if row.any hasNum then ls else []) allowed) c.term := by
  intro hasNum
  by_cases plain : everyLiteral (fun _ => false) c.term
  · rw [no_literals plain,no_literals plain]
  have used : row.any hasNum := List.any_eq_true.mpr ⟨c,chosen,by simp [hasNum,plain]⟩
  have needed : rows.any (·.any hasNum) := List.any_eq_true.mpr ⟨row,mem,used⟩
  rw [if_pos used,if_pos needed]
  congr 1
  funext n
  apply Bool.eq_iff_iff.mpr
  cases whole <;> simp [available,accepts,Thunk.get]

theorem fused_iff (s : Schedule) (start : Nat) (rows : List Row) :
    fused s start rows ↔ registered s start rows ∧ Verified s start rows := by
  unfold fused registered Verified
  simp only [List.all_eq_true,Prod.forall,← forall_and]
  apply forall_congr'
  intro row
  apply forall_congr'
  intro i
  apply forall_congr'
  intro member
  cases site : siteAt s.decls.toArray s.queries.toArray start s.targets.length i with
  | none => simp
  | some g =>
    simp only [Bool.and_eq_true,List.all_eq_true,checked_eq,Option.map_some,Option.getD_some]
    conv => rhs; rw [and_assoc]
    apply and_congr_right
    intro _
    simp only [← forall_and]
    apply forall_congr'
    intro c
    apply forall_congr'
    intro chosen
    have rowMem : row ∈ rows := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp member)
    have fixed_eq (n : Nat) : (Std.HashSet.ofList (Fixed.offers s.decls.toArray start s.checks)).contains n =
        (Fixed.offers s.decls.toArray start s.checks).contains n := by
      simp
    simp only [Thunk.get,fixed_eq]
    rw [lazy_eq rowMem chosen]
    exact ⟨fun ⟨⟨x,y⟩,z,w⟩ => ⟨⟨x,z⟩,y,w⟩,fun ⟨⟨x,z⟩,y,w⟩ => ⟨⟨x,y⟩,z,w⟩⟩

#print axioms fused_iff

private def scan (ds : Array Entry) : Work (List (Nat × Nat)) := do
  pay (2*ds.size)
  for d in ds do
    if d.ty matches .app .. then
      let some left := LFRelative.Meter.reserve d.ty (← get) | failure
      set left.val
      pay (5 * weight d.ty)
  return inventory ds

private def collect (ds : Array Entry) (start count : Nat) (sites : List Site)
    (pins : Schema.Pins) (old : List Row) (entries : List (Nat × Nat)) : Work (Option (List Row)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  for g in sites, i in [:sites.length] do
    let mut row := []
    if g.pattern.isNone && pins[i]?.join.isNone then
      if g.binding && g.ty == .nat then
        pay entries.length
        for n in before g.stop entries do
          pay 2
          let some c := g.numeral ds start count (.num n) | failure
          guard (0 < room)
          room := room-1
          row := c::row
      else if g.ty matches .app .. then
        let scanCost := 1 + weight g.ty
        for j in [:g.stop] do
          pay scanCost
          let some d := ds[j]? | failure
          unless sameHead g.ty d.ty do continue
          pay (2*(price g.ty + weight d.ty))
          let some c := g.numeral ds start count (.atom (j+3)) | continue
          guard (0 < room)
          room := room-1
          row := c::row
    rev := row.reverse::rev
  if room = 4095 - used then return none
  pay (2*(4095-room))
  return some (Applications.append old rev.reverse)

-- More variable occurrences than slots imply a repeat. It can link
-- an earlier name to a literal even when neither was fixed in the query.
private def demand (ds : Array Entry) (start count : Nat) : Nat → Raw → Bool
  | left,.app f (.atom i) =>
    (decide (start+3 ≤ i ∧ i < start+3+count) && Schema.prior ds ds.size i == some .nat) ||
      demand ds start count left f
  | _,.app _ (.num _) | 0,.app _ (.var _) => true
  | left+1,.app f (.var _) => demand ds start count left f
  | _,_ => false

private def patterns (ds : Array Entry) (start count : Nat) (sites : List Site)
    (old : List Row) : Work (Option (List Row)) := do
  pay (sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095 - used
  let mut rev := []
  for g in sites do
    let mut row := []
    if let some q := g.pattern then
      pay (weight q.goal)
      if demand ds start count q.arity q.goal then
        let scanCost := 1 + weight q.goal
        for d in ds, i in [:ds.size] do
          pay scanCost
          unless sameHead q.goal d.ty do continue
          let n := weight q.goal + weight d.ty
          pay (n*(n+1))
          let some (literal,first) := instanceOf g q d.ty true | continue
          unless flat literal.ty do continue
          let choices := if literal.ty = first.ty then [literal] else [first,literal]
          for a in choices do
            -- Pay for both local checks and their registration.
            pay (2*(price a.ty + weight d.ty))
            let some captures := aliasNeeds ds start count q a.ty | continue
            let term := Raw.atom (i+3)
            -- A mixed capture can also require an ordinary result check.
            unless captures.literals.isEmpty do pay (2*(price a.ty + weight d.ty))
            let some c := if captures.literals.isEmpty then a.numeral ds start count term
              else a.registeredCandidate ds start count term none | continue
            guard (room > 0)
            room := room - 1
            row := {c with captures := some captures} :: row
    rev := row.reverse::rev
  if room = 4095 - used then return none
  return some (Applications.append old rev.reverse)

-- Direct public comparison goals can suggest missing whole naturals.
-- The exact row index, never a resolved value or an alias, is the key.
-- This table only appends proposals. Every query still needs evidence.
private def comparisons (ds : Array Entry) (start count : Nat)
    (sites : List Site) (queries : List Query) (pins : Schema.Pins) (old : List Row) :
    Work (Option (List Row)) := do
  -- Index the ground endpoints once and reserve another scan for
  -- independent registration. Account for all old and new cells before
  -- enumerating any interval, including values already in the row.
  pay (2*(sites.length + old.length) + 12*queries.length)
  let ws := windows queries
  let mut used := 0
  let mut fresh := 0
  let mut extent := 0
  let mut slots := #[]
  for g in sites, row in old, i in [:sites.length] do
    used := used + row.length
    pay (3*row.length)
    if i ≥ count || !g.binding || g.ty != .nat || pins[i]?.join.isSome then continue
    let some w := ws[start+i]? | continue
    let some h := w.upper | continue
    let width := h-w.lower
    if width = 0 || width > 4095 then continue
    let known := Std.HashSet.ofList (row.filterMap fun c =>
      match c.term with
      | .num n => if w.accepts n then some n else none
      | _ => none)
    fresh := fresh + (width-known.size)
    extent := extent + width
    guard (used + fresh ≤ 4095)
    slots := slots.push (i,g,w.lower,width,known)
  if fresh = 0 then return none
  guard (used + fresh ≤ 4095)
  pay (3*extent + 4*fresh + used + 2*sites.length)
  let mut added := Array.replicate sites.length []
  for (i,g,lo,width,known) in slots do
    let mut row := []
    for j in [:width] do
      let n := lo+j
      unless known.contains n do
        let some c := g.numeral ds start count (.num n) | failure
        row := c :: row
    added := added.setIfInBounds i row.reverse
  return some (Applications.append old added.toList)

end Numerals

private def positioned (frame start : Nat) (rows : List Row) (fuel : Nat) :
    Option (Option (Layout start) × Nat) := do
  if rows.any (fun row => row.any (·.template.isSome)) then
    let fee := checkCost rows
    guard (fee ≤ fuel)
    return (portWide frame start rows,fuel-fee)
  return (wide frame start rows,fuel)

-- A still-empty row may need other source offers before a plan exists.
-- Once covered, it keeps its checked layout on any failed extension.
private structure Selection (start : Nat) where
  rows : List Row
  table : Option (Layout start)
  fuel : Nat

private def install (frame start : Nat) (prior : Selection start) (more : Option (List Row))
    (fuel : Nat) : Option (Selection start × Bool) := do
  let some rows := more | return ({prior with fuel},true)
  if rows.any List.isEmpty then return (⟨rows,none,fuel⟩,true)
  let (result,rest) ← positioned frame start rows fuel
  match result with
  | some p => return (⟨p.rows,some p,rest⟩,true)
  | none => return ({prior with fuel := rest},false)

private def extendRows (frame : Nat) (ds : Array Entry) (start count : Nat)
    (idx : Applications.Index) (todo : List (Site × Applications.Pending))
    (initial : List Row) (old : Selection start) (required : Bool) :
    Option (Selection start) := do
  let mut left := old.fuel
  for pack in [true,false] do
    let (attempt,remaining) ← (Applications.products ds start count idx todo initial old.rows
      required pack).run left
    let (next,admitted) ← install frame start old attempt remaining
    -- A failed packed layout may still have a smaller ordinary form.
    let some rows := attempt | return next
    if admitted then return next
    unless rows.any (fun row => row.any (·.template.isSome)) do return next
    left := next.fuel
  return {old with fuel := left}

-- Reuse the same prefix and operand index. Only the declaration
-- inventory and this site's written goal can supply literals.
private def numbers (ds : Array Entry) (sites : List Site) (entries : List (Nat × Nat))
    (make : List Raw → Applications.Supplies := .numbers) :
    Applications.Work (Array Applications.Supplies) := do
  let mut supply := #[]
  let extent := entries.length
  Applications.pay extent
  let all := entries.map fun p => Raw.num p.1
  for g in sites do
    Applications.pay (1 + 2*weight g.ty)
    let fixed := Numerals.goalNumbers g.ty
    if g.stop = ds.size && fixed.isEmpty then
      supply := supply.push (make all)
    else
      Applications.pay (4*(extent + fixed.length))
      let choices := Numerals.before g.stop entries ++ fixed
      let keys := (FreshFrontier.collectWith ∅ (choices.map (·,()))).2.map fun p => Raw.num p.1
      supply := supply.push (make keys)
  return supply

private def functions (ds : Array Entry) (sites : List Site) :
    Applications.Work (Array Applications.Supplies) := do
  Applications.pay (ds.size + sites.length)
  let mut types := []
  let mut relevant := false
  for d in ds, i in [:ds.size] do
    if d.ty == .universe then types := (i+3)::types
    else if !relevant && (d.ty matches .pi ..) then
      Applications.pay (weight d.ty)
      let (args,result) := Eliminators.telescope d.ty
      relevant := result != .universe && args.any (fun d => d.2 matches .pi .. | .universe)
  unless relevant do return #[]
  return Array.replicate sites.length (.functions types.reverse)

-- A closed comparison can have a named hypothesis independently
-- of its truth. Locate the first visible unary producer of each
-- domain so candidate generation only scans relevant prefixes.
private def closed (ds : Array Entry) : Applications.Work (Bool × Applications.Closed) := do
  Applications.pay ds.size
  let mut m : Applications.Closed := {}
  let mut relevant := false
  for j in [:ds.size] do
    let i := ds.size-1-j
    let some d := ds[i]? | failure
    if d.ty == .universe then
      m := {m with types := (i+3)::m.types}
    else if LFRelative.comparison d.ty then
      Applications.pay (weight d.ty)
      let push := fun xs : Option (List Nat) => some ((i+3)::xs.getD [])
      m := {m with
        hypotheses := m.hypotheses.alter d.ty push
        pairs := m.pairs || Applications.paired d.ty}
    else if let .pi _ _ b := d.ty then
      Applications.pay (2*weight d.ty)
      let (args,result) := Eliminators.telescope d.ty
      if result == .universe then continue
      if args.any (fun d => Applications.decisionDomain d.2) then relevant := true
      m := {m with
        producers := m.producers.insert b i
        pairs := m.pairs || args.any (fun d => Applications.paired d.2)}
  return (relevant,m)

private def moreCalls (frame : Nat) (ds : Array Entry) (start count : Nat)
    (sites : List Site) (pins : Schema.Pins) (idx : Applications.Index)
    (choices : Applications.Work (Array Applications.Supplies))
    (old : Selection start) : Option (Selection start) := do
  let (supply,left) ← choices.run old.fuel
  if supply.isEmpty then return {old with fuel := left}
  let ((indexed,todo),left) ← (Applications.deeper ds start count idx sites pins old.rows supply).run left
  let (current,_) ← install frame start old indexed left
  let initial := current.rows
  let next ← if current.table.isNone then
      extendRows frame ds start count idx todo initial current true
    else pure current
  return (extendRows frame ds start count idx todo initial next false).getD next

-- Widen only the binding rows of an already placed table. The short
-- application keeps its position and all conversion and guard requests.
-- Replay the very same spine at each distinct expansion depth.
private def expansions (ds : Array Entry) (start count : Nat)
    (sites : List Site) (old : List Row) : Applications.Work (Option (List Row)) := do
  let used := old.foldl (fun n row => n + row.length) 0
  Applications.pay (sites.length + old.length + used)
  let mut room := 4095 - used
  let mut rev := []
  for g in sites, row in old do
    let mut extra := []
    if g.binding && !terminal g.ty then
      Applications.pay (weight g.ty)
      let fields := (Eliminators.telescope g.ty).1.length
      for c in row do
        let .app .. := c.term | continue
        let some grant := c.spineFuel | continue
        let fuel ← get
        let some left := LFRelative.Meter.reserve c.term fuel | failure
        set left.val
        let dim := EventText.CoreReduct.dimensions c.term
        let size := dim.1
        Applications.pay size
        let provenance := if Numerals.everyLiteral (fun _ => false) c.term then 0
          else size*(size + 8*size*size)
        for i in [:fields] do
          guard (room > 0)
          let n := i+1
          let (nodes,height) := Eta.size dim n
          if nodes > 32768 || height > 256 then break
          -- Prepay construction, checking and final registration.
          -- Check depth as well as total size before adding the row.
          Applications.pay (provenance + 2*(grant + 2*price g.ty + nodes*(nodes+8)))
          let term := Eta.expand n c.term
          let offer := {c with term}
          if g.candidate ds start count term c.spineFuel == some offer then
            extra := offer::extra
            room := room-1
    rev := extra.reverse::rev
  if room = 4095-used then return none
  return some (Applications.append old rev.reverse)

-- Only a ground goal that applies an earlier function to a literal
-- can request this widening. A slot index is never a stored value.
private def applies (start count : Nat) : Raw → Bool
  | .app f (.app (.atom i) (.num _)) =>
    decide (start+3 ≤ i ∧ i < start+3+count) || applies start count f
  | .app f _ => applies start count f
  | _ => false

-- Collect the actual proof alternatives first. Unobserved bindings
-- gain no extra offers, even when their types are identical.
private def sampledRows (ds : Array Entry) (start count : Nat)
    (sites : List Site) (pins : Schema.Pins) (old : List Row) :
    Applications.Work (Option (List Row × Option (List Row))) := do
  Applications.pay (2*sites.length + old.length)
  let used := old.foldl (fun n row => n + row.length) 0
  guard (used < 4095)
  let mut room := 4095-used
  let mut active : Std.HashSet Nat := {}
  let mut added : Array Row := Array.replicate sites.length []
  for g in sites, i in [:sites.length] do
    if g.binding || g.pattern.isSome then continue
    Applications.pay (weight g.ty)
    unless applies start count g.ty do continue
    let mut rev := []
    for j in [:g.stop] do
      Applications.pay (1 + weight g.ty)
      let some d := ds[j]? | failure
      unless sameHead g.ty d.ty do continue
      Applications.pay (2*(price g.ty + price d.ty))
      let some c := g.sampled ds start count (.atom (j+3)) | continue
      guard (room > 0)
      room := room-1
      for s in c.samples do active := active.insert s.row
      rev := c::rev
    added := added.setIfInBounds i rev.reverse
  if active.isEmpty then return none
  let inventory ← Numerals.scan ds
  let mut repeated := #[]
  for g in sites, i in [:count] do
    unless active.contains i && pins[i]?.join.isNone do continue
    let .pi q .nat .nat := g.ty | continue
    Applications.pay inventory.length
    if q = .many then repeated := repeated.push (g,i)
    let ns := Numerals.before g.stop inventory
    -- A unary body uses at most six syntax nodes. Include both
    -- operand orders and the replay of each independent judgment.
    let width := match q with
      | .zero => ns.length
      | .one => 1 + 4*ns.length
      | .many => 1 + 5*ns.length
    guard (width ≤ room)
    Applications.pay (48*(1 + 5*ns.length))
    let mut rev := []
    for t in Scalar.terms q ns do
      let some c := g.sampled ds start count t | failure
      guard (room > 0)
      room := room-1
      rev := c::rev
    added := added.setIfInBounds i rev.reverse
  Applications.pay (2*(4095-room) + 3*sites.length)
  let rows := Applications.append old added.toList
  if rows.any List.isEmpty then return none
  let widths := (rows.map List.length).toArray
  let mut extra := 2*sites.length + (4095-room) + 2*48*repeated.size
  -- Prepay every application before materializing any labels, once
  -- for placement and again for registration against the source.
  for r in rows do
    for c in r do
      for s in c.samples do
        let some n := widths[s.row]? | failure
        Applications.pay (2*(1 + observedCost*n))
        extra := extra + 2*(1 + observedCost*(n+2))
  let packed := rows.any (fun row => row.any (·.template.isSome))
  if packed then Applications.pay (checkCost rows)
  -- Reuse the funded sites and inventory. A repeated input is
  -- available only at a reusable binder and adds no new literals.
  -- Reserve for both layouts so the shorter one is still available.
  let prior := some (rows,none)
  if repeated.isEmpty || 2*repeated.size > room || extra > (← get) then return prior
  Applications.pay extra
  let mut expanded := rows.toArray
  for (g,i) in repeated do
    let some row := expanded[i]? | return prior
    let some more := (Scalar.repeats .many).mapM (g.sampled ds start count) | return prior
    expanded := expanded.setIfInBounds i (row ++ more)
  let more := expanded.toList
  if packed then
    let fee := checkCost more
    if fee > (← get) then return prior
    Applications.pay fee
  return some (rows,some more)

private def sampledLayout (frame start : Nat) (rows : List Row) : Option (Layout start) := do
  let slots ← ChoiceRelation.Port.checkedLayout (dimensions rows)
  let tier := Tier.observed (demands rows) frame slots (observations rows)
  let ⟨p,h⟩ ← (tier.lower (Label.base start) (factors rows)).attach
  guard (compatible rows p)
  return ⟨tier,rows,p,h⟩

-- Earlier positions keep their candidate order. Only the first row
-- can acquire a whole number from a mandatory source operation.
private def addFixed (ds : Array Entry) (start : Nat)
    (checks : List LFRelative.Sequence.Check) (sites : List Site) (pins : Schema.Pins)
    (rows : List Row) : Applications.Work (Option (List Row)) := do
  let g::_ := sites | failure
  let first::more := rows | failure
  unless g.binding && g.ty == .nat && pins[0]?.join.isNone do return none
  Applications.pay (rows.length + 3*first.length + 12*checks.length)
  let mut known := Std.HashSet.ofList (first.filterMap fun c => match c.term with
    | .num n => some n
    | _ => none)
  let mut extra := []
  for n in Fixed.offers ds start checks do
    if known.contains n then continue
    let some c := g.numeral ds start 1 (.num n) | failure
    known := known.insert n
    extra := c::extra
  if extra.isEmpty then return none
  let used := rows.foldl (fun n row => n + row.length) 0
  guard (used + extra.length ≤ 4095)
  return some ((first ++ extra.reverse)::more)

def Tested (s : Schedule) (start : Nat) (rows : List Row) (tier : Tier)
    (status : Fixed.Coverage) : Prop :=
  (s.checks = [] ∧ status = .full) ∨ s.targets = [start] ∧ ∃ prior fuel, ∃ first : Row, ∃ rest,
    let results := Fixed.audit s start fuel (first.map Candidate.term)
    rows = first::rest ∧ tier = .checked prior results.bits ∧
      status = results.coverage

private def enforce (s : Schedule) (start fuel : Nat) (layout : Layout start) :
    Option {r : Layout start × Fixed.Coverage // Tested s start r.1.rows r.1.tier r.2} := do
  if clear : s.checks.isEmpty then
    return ⟨(layout,.full),.inl ⟨List.isEmpty_iff.mp clear,rfl⟩⟩
  if one : s.targets = [start] then
    match eq : layout.rows with
    | [] => failure
    | first::rest =>
      guard (first.length ≤ 4095 ∧ 3*first.length ≤ fuel)
      let left := fuel - 3*first.length
      let results := Fixed.audit s start left (first.map Candidate.term)
      let mask := results.bits
      let ⟨q,h⟩ ← (Fixed.attach layout.reduced mask).attach
      let tier := Tier.checked layout.tier mask
      have placed : tier.lower (Label.base start) (factors layout.rows) = some q := by
        have nonempty : (factors layout.rows).isEmpty = false := by simp [eq,factors]
        simp [tier,Tier.lower,nonempty,layout.lowered,guard,h]
      return ⟨(⟨tier,layout.rows,q,placed⟩,results.coverage),
        .inr ⟨one,layout.tier,left,first,rest,eq,rfl,rfl⟩⟩
  failure

private inductive Stage where
  | names
  | patterns
  | calls
  | callbacks
  | composed
  | done

-- Preserve the already covered sites first. Empty sites share the
-- next allowance before any optional products can spend it.
private def augment (frame : Nat) (ds : Array Entry) (queries : List Query)
    (checks : List LFRelative.Sequence.Check) (start count : Nat)
    (cached : Option Applications.Index) (sites : List Site) (pins : Schema.Pins) (old : List Row)
    (fuel : Nat) (previous : Option (Layout start)) : Option (Layout start) := do
  let (idx,fuel) ← (catalog ds start count cached).run fuel
  let (first,left) ← (Applications.rows ds start count idx sites old).run fuel
  let prior := (first.bind (wide frame start)) <|> previous
  let seed := (prior.map Layout.rows).getD (first.getD old)
  let some ((indexed,todo),rem) := (Applications.deeper ds start count idx sites pins seed).run left
    | prior
  let preferred := (indexed.bind (wide frame start)) <|> prior
  let initial := (preferred.map Layout.rows).getD (indexed.getD seed)
  let extend := extendRows frame ds start count idx todo initial
  let mut selected := Selection.mk initial preferred rem
  if preferred.isNone then selected ← extend selected true
  let mut wideTried := false
  let mut entries := none
  let binding := sites.any fun g => g.binding && g.ty == .nat
  for stage in [Stage.names,.patterns,.calls,.callbacks,.composed,.done] do
    if !wideTried && selected.table.isSome then
      let some next := extend selected false | return ← selected.table
      selected := next
      wideTried := true
    if let .done := stage then break
    if let .callbacks := stage then
      let some full := moreCalls frame ds start count sites pins idx (functions ds sites) selected
        | return ← selected.table
      selected := full
      continue
    if let .composed := stage then
      let some ((decisions,index),left) := (closed ds).run selected.fuel | return ← selected.table
      let decisions := decisions || sites.any (fun g => g.pattern.isNone && LFRelative.comparison g.ty)
      selected := {selected with fuel := left}
      -- Preserve the entire previously funded menu before adding
      -- callers that compare two names. In each case direct terms
      -- get a placement before optional nested applications.
      -- A query goal has no declaration of its own in the index.
      let paired := index.pairs || sites.any (fun g => g.pattern.isNone && Applications.paired g.ty)
      -- Fund named and nested calls before combining them with the
      -- same site-local literal choices used by ordinary applications.
      for mixed in (if idx.natural && decisions then [false,true] else [false]) do
        if mixed && !wideTried && selected.table.isSome then
          let some next := extend selected false | return ← selected.table
          selected := next
          wideTried := true
        for pairs in (if paired then [false,true] else [false]) do
          let index := {index with pairs}
          for compose in [false,true] do
            if (if compose then index.producers.isEmpty else !decisions) then continue
            let offers := if mixed then
                numbers ds sites (entries.getD []) fun ns => .closed {index with literals := some ns} compose
              else do
                Applications.pay sites.length
                pure (Array.replicate sites.length (.closed index compose : Applications.Supplies))
            let some full := moreCalls frame ds start count sites pins idx offers selected
              | return ← selected.table
            selected := full
      if idx.natural && decisions then
        -- Preserve every previously funded table before adding
        -- legal operands from strict guards on this head's inputs.
        if !wideTried && selected.table.isSome then
          let some next := extend selected false | return ← selected.table
          selected := next
          wideTried := true
        let offers := numbers ds sites (entries.getD []) fun ns =>
          .closed {index with pairs := true, literals := some ns, ranges := some #[]} false
        let some full := moreCalls frame ds start count sites pins idx offers selected
          | return ← selected.table
        selected := full
      continue
    if !binding && !idx.natural then continue
    if entries.isNone then
      let some (facts,left) := (Numerals.scan ds).run selected.fuel | return ← selected.table
      entries := some facts
      selected := {selected with fuel := left}
    let support := entries.getD []
    if let .calls := stage then
      let some full := moreCalls frame ds start count sites pins idx (numbers ds sites support) selected
        | return ← selected.table
      selected := full
    else if binding then
      let work := match stage with
        | .names => Numerals.collect ds start count sites pins selected.rows support
        | _ => Numerals.patterns ds start count sites selected.rows
      let some (more,rest) := work.run selected.fuel | return ← selected.table
      let some (next,_) := install frame start selected more rest | return ← selected.table
      selected := next
  if count = 0 then return ← selected.table
  -- Preserve any earlier lambda expansions before adding literals.
  -- If an empty row still needs a number, place it first instead.
  let ready := selected.table.isSome
  for expand in [ready,!ready] do
    if expand && selected.table.isNone then continue
    if !expand && (!binding || queries.isEmpty) then continue
    let work := if expand then expansions ds start count sites selected.rows
      else Numerals.comparisons ds start count sites queries pins selected.rows
    let some (more,left) := work.run selected.fuel | return ← selected.table
    let some (next,_) := install frame start selected more left | return ← selected.table
    selected := next
  if !checks.isEmpty then
    let some (more,left) := (addFixed ds start checks sites pins selected.rows).run selected.fuel
      | return ← selected.table
    let some (next,_) := install frame start selected more left | return ← selected.table
    selected := next
  if queries.isEmpty then return ← selected.table
  let some (some (rows,more),_) := (sampledRows ds start count sites pins selected.rows).run selected.fuel
    | return ← selected.table
  more.bind (sampledLayout frame start) <|> sampledLayout frame start rows <|> selected.table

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
  observed : Numerals.Verified s start rows
  templateCheck : confirmed s start rows
  matched : ∃ grant fuel, (replay s.decls.toArray s.queries.toArray start s.targets.length
    grant (probes s start rows) fuel).isSome
  reduced : ChoiceRelation.Partial.Reduction
  tier : Tier
  lowered : tier.lower (Label.base start) (factors rows) = some reduced
  shape : compatible rows reduced
  activation : tier.checks = demands rows
  watching : tier.observers = observations rows
  coverage : Fixed.Coverage
  testing : Tested s start rows tier coverage

def Problem.sizes {s : Schedule} (p : Problem s) :=
  p.reduced.sizes ++ ChoiceRelation.Port.sizes (ports p.rows)

def Problem.tests {s : Schedule} (p : Problem s) :=
  p.reduced.tests ++ ChoiceRelation.Port.tests p.reduced.sizes.length (ports p.rows)

def compile (s : Schedule) (frame : Nat) : Option (Problem s) := do
  let start := s.targets.head?.getD s.decls.length
  let count := s.targets.length
  guard (count + s.queries.length ≤ 4095)
  guard (s.checks.isEmpty || count == 1)
  let ds := s.decls.toArray
  if order : s.targets = List.range' start count ∧ start + count ≤ s.decls.length then
    let ⟨left,formed⟩ ← (LFRelative.formation ds s.decls 0 LFRelative.allowance).attach
    let cells := if s.queries.isEmpty then 0 else count
    guard (cells ≤ left)
    let ⟨(rem,pins),ready⟩ ←
      (validate ds start (remaining s (start+count)) (left-cells) (Array.replicate cells none)).attach
    let goals ← (List.range (count+s.queries.length)).mapM
      (siteAt ds s.queries.toArray start count)
    let ((idx,expanded),available) ← (reserve ds start count goals pins).run rem
    let all ← propose ds start count idx goals expanded pins
    -- Protect the existing alternatives and their validation grants.
    -- A formerly empty open row can use the application pass directly.
    let previous := place frame start expanded all
    let rs := (previous.map Layout.rows).getD all
    let tests := probes s start rs
    let grant := available / tests.length
    let ⟨left,validated⟩ ←
      (replay ds s.queries.toArray start count grant tests available).attach
    -- Share the remaining allowance between menu expansion and
    -- mandatory replay. Ordinary schedules keep the whole budget.
    let reserve := if s.checks.isEmpty then 0 else left/2
    let layout ← augment frame ds s.queries s.checks start count idx goals pins rs (left-reserve) previous <|> previous
    let ⟨⟨⟨tier,rs,p,ok⟩,status⟩,tested⟩ ← enforce s start reserve layout
    if h : rs.length = count + s.queries.length then
      if c : Numerals.fused s start rs ∧ pins.size ≤ count ∧ pinned pins rs then
        have ⟨registered,observed⟩ := (Numerals.fused_iff s start rs).mp c.1
        if extra : confirmed s start rs ∧ compatible rs p then
          if same : probes s start rs = tests ∧ tier.checks = demands rs ∧
            tier.observers = observations rs then
            return ⟨_,rs,order.1,order.2,h,⟨_,_,_,_,ready,c.2⟩,
              Option.isSome_iff_exists.mpr ⟨_,formed⟩,registered,observed,extra.1,
              ⟨grant,available,by rw [same.1]; exact Option.isSome_iff_exists.mpr ⟨_,validated⟩⟩,
              p,tier,ok,extra.2,same.2.1,same.2.2,status,tested⟩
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

#print axioms compile
#print axioms choose
#print axioms positions
end No.LFSequencePlan
