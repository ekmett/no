import FreshFrontier
import LFSequencePortTyping
import LFRelativeConversion
import LFSequenceTable
import LFSequenceAlias
import LFSequenceSpine
import LFSequenceEta
import LFSequenceNumeral
import LFSequenceBounds
import LFSequenceWindow
import LFSequencePropagation
import LFSequenceEndpoints
import LFSequenceQueryEndpoint
import LFSequencePreimage
import LFSequenceFixed
import LFSequenceUnion
import ChoiceJoint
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
  -- An indirect pinned binding must reach an earlier opaque name.
  redirect : Option (Nat × Nat) := none

def Candidate.key (c : Candidate) := (c.actual,c.term)
def Candidate.direct (c : Candidate) :=
  c.immediate && c.captures.isNone && c.guards.isEmpty && c.samples.isEmpty && c.redirect.isNone
def Candidate.requirements (c : Candidate) := c.needs ++ (c.captures.getD {}).names
def Candidate.numbers (c : Candidate) := c.literals ++ (c.captures.getD {}).literals
def Candidate.base (c : Candidate) :=
  {c with captures := none, template := none, templateFuel := 0, redirect := none}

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
  c.redirect.toList.map (fun (k,v) => (k,Label.name v)) ++
    (c.requirements.map (fun (k,v) => (k,Label.name v)) ++
     c.numbers.map (fun (k,n) => (k,Label.number n)))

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
  return ⟨t,goal,domain ++ asks,direct,binding,none,spineFuel,none,0,literals ++ nums,guards,[],none⟩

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
    return ⟨ds.size,q.goal,false,if q.arity = 0 ∧ q.arithmetic = false then none else some q⟩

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
    let c : Candidate := ⟨.decide,g.ty,[],false,g.binding,none,none,none,0,[],gs,[],none⟩
    guard (admissible start count g c)
    return c
  | .num n => do
    guard (g.binding ∧ g.ty = .nat ∧ n < 2^256)
    return ⟨.num n,.nat,[],false,true,none,none,none,0,[],[],[],none⟩
  | .atom j => do
    guard (LFRelative.inScope g.stop (.atom j))
    let ty ← Schema.prior rows g.stop j
    let (xs,ls) ← numeralMatch start g.stop g.ty ty
    guard (!ls.isEmpty)
    guard (xs.all fun (k,v) => decide (k < count ∧ v < start+3+count))
    guard (ls.all fun (k,_) => decide (k < count))
    return ⟨.atom j,g.ty,xs,false,g.binding,none,none,none,0,ls,[],[],none⟩
  | _ => none

-- A whole scalar function and a named proof using one of its
-- observations are separate offers. Neither introduces a new LF name.
def Site.sampled (g : Site) (rows : Array Entry) (start count : Nat) : Raw → Option Candidate
  | .lam b => do
    guard (g.binding && Scalar.accepts g.ty (.lam b) && LFRelative.inScope g.stop (.lam b))
    return ⟨.lam b,g.ty,[],false,true,none,none,none,0,[],[],[],none⟩
  | .atom j => do
    guard (!g.binding && g.pattern.isNone && LFRelative.inScope g.stop (.atom j))
    let ty ← Schema.prior rows g.stop j
    let xs ← observe start count g.ty ty
    guard (!xs.isEmpty)
    return ⟨.atom j,g.ty,[],false,false,none,none,none,0,[],[],xs,none⟩
  | _ => none

def Site.registeredCandidate (g : Site) (rows : Array Entry) (start count : Nat)
    (t : Raw) (spineFuel : Option Nat) : Option Candidate :=
  g.candidate rows start count t spineFuel <|> g.numeral rows start count t <|>
    g.sampled rows start count t

-- Reserve comparisons before testing a head or scanning its arguments.
-- Every incoming declaration tree was already checked by formation.
def weight : Raw → Nat
  | .pi _ a b | .app a b => 1 + weight a + weight b
  | _ => 1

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
    if q.arity = 0 then
      c.captures.isSome && decide (Preimage.claim ds start count q.goal c.actual c.term = c.captures)
    else if c.captures.isNone then true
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

-- A ground query without computations has one fixed goal. Open
-- and computed queries are checked at their concrete goals.
def remaining (s : Schedule) (finish : Nat) : List Site :=
  ((s.decls.drop finish).zipIdx finish).map (fun (d,i) => ⟨i,d.ty,true,none⟩) ++
    (s.queries.filter (fun q => q.arity == 0 && !q.arithmetic)).map fun q => ⟨s.decls.length,q.goal,false,none⟩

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

-- A pin denotes an opaque name. A candidate using an earlier
-- binding must itself carry a request for exactly that endpoint.
def redirects (start : Nat) (pins : Schema.Pins) (rows : List Row) : Bool :=
  rows.zipIdx.all fun (row,i) =>
    row.all fun c =>
      match pins[i]?.join,c.redirect with
      | none,none => true
      | some j,none => decide (c.term = .atom j)
      | some j,some (k,v) => decide (k < i ∧ c.term = .atom (start+3+k) ∧ v = j)
      | _,_ => false

def transportable (ds : Array Entry) (t : Raw) : Bool :=
  Schema.formed ds ds.size t || (LFRelative.Object.supported t &&
    match LFRelative.Object.head t with
    | some (i,n+1) => ds[i]?.any fun d =>
      decide ((Eliminators.telescope d.ty).1.length = n+1 ∧ (Eliminators.telescope d.ty).2 = .universe)
    | _ => false)

def checkedPins (s : Schedule) (start : Nat) (pins : Schema.Pins) (rows : List Row) :=
  -- One-step normalization works only for opaque pin targets.
  -- Otherwise use the checked chain of earlier bodies.
  ((s.definitions.isEmpty || pins.toList.all fun pin =>
    pin.all fun j => s.definitions[j-3]?.isNone) && pinned pins rows) || (redirects start pins rows &&
    let ds := s.decls.toArray
    s.queries.all fun q => q.arity != 0 || q.arithmetic || transportable ds q.goal)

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

private def Layout.room (frame : Nat) (p : ChoiceRelation.Partial.Reduction) : Bool :=
  ChoiceRelation.preflight p.sizes p.tests &&
    let cost := ChoiceRelation.price p.sizes (ChoiceRelation.clauses p.sizes p.tests)
    decide (cost.1 + frame ≤ 4096 ∧ cost.2 ≤ 16384)

-- Check port widths before building their tests. Both representations
-- of resolved keys face this same complete public layout test.
def Tier.fits (frame : Nat) (slots : List ChoiceRelation.Port.Slot)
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

  | joint (prior : Tier) (sizes : List Nat) (mask : List Bool)
  | unary (prior : Tier) (slot : Nat) (mask : List Bool)

def Tier.observers : Tier → List ChoiceRelation.Observe.Demand
  | .observed _ _ _ ds => ds
  | .joint prior _ _ | .unary prior _ _ => prior.observers
  | _ => []

def Tier.checks : Tier → List Demand
  | .guarded cs _ _ | .observed cs _ _ _ => cs
  | .joint prior _ _ | .unary prior _ _ => prior.checks
  | _ => []

def Tier.lower : Tier → Nat → List ChoiceRelation.Resolved.Data →
    Option ChoiceRelation.Partial.Reduction
  | .immediate => ChoiceRelation.Immediate.lower
  | .resolved => ChoiceRelation.Resolved.lower
  | .guarded cs frame slots => fun base data => ChoiceRelation.Resolved.pairLower base data
      (cs.filterMap Demand.single) (cs.filterMap Demand.pair) (Tier.fits frame slots)
  | .observed cs frame slots ds => fun base data => do
    let p ← ChoiceRelation.Resolved.pairLower base data
      (cs.filterMap Demand.single) (cs.filterMap Demand.pair) (Tier.fits frame slots)
    let q ← ChoiceRelation.Observe.lower p data.length ds
    guard (Tier.fits frame slots q)
    return q

  | .joint prior sizes mask => fun base data => do
    guard (sizes.length ≤ data.length)
    ChoiceRelation.Joint.lower (← prior.lower base data) sizes mask
  | .unary prior i mask => fun base data => do
    guard (i < data.length)
    ChoiceRelation.Joint.atRow (← prior.lower base data) i mask

def directRows (rs : List Row) : List Row := rs.map (List.filter Candidate.direct)

namespace Applications
-- Keep each old row as the exact prefix of the enlarged row.
def append : List Row → List Row → List Row
  | [],_ => []
  | r::rs,xs => (r ++ xs.head?.getD []) :: append rs xs.tail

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

namespace Numerals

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

-- A proposal may use a comparison of a registered query candidate.
-- The candidate still owns its proof obligation at the original site.
def queryTests (count : Nat) (rows : List Row) :=
  (rows.drop count).flatMap fun row => row.flatMap Candidate.guards

-- Collect only the literals required by registered arithmetic
-- candidates at the query position. A selected proof still owns
-- each of its requests independently of these proposals.
def preimages (count : Nat) (qs : List Query) (rows : List Row) : Requests :=
  let table := rows.toArray
  qs.zipIdx.flatMap fun (q,j) =>
    if q.arity = 0 ∧ q.arithmetic then
      (table[count+j]?.getD []).flatMap fun c => (c.captures.getD {}).literals
    else []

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
          (if whole then fun n => (preimages s.targets.length s.queries rows).contains (i,n) ||
             admitted (windows s.queries) (start+i) n ||
             (Fixed.offers ds s.checks).contains (start+i,n) ||
             admitted (propagate ds start s.targets.length s.queries) (start+i) n ||
             (Endpoints.offers ds start s.targets.length s.checks (index (facts ds))).contains (start+i,n) ||
             (Endpoints.queryOffers ds start s.targets.length s.queries
               (queryTests s.targets.length rows) (index (facts ds))).contains (start+i,n)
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
  let inputs := Thunk.mk fun _ => Std.HashSet.ofList (preimages count s.queries rows)
  let points := Thunk.mk fun _ => Std.HashSet.ofList (Endpoints.queryOffers ds start count
    s.queries (queryTests count rows) seen.get)
  let gaps := Thunk.mk fun _ => Std.HashSet.ofList (Endpoints.offers ds start count s.checks seen.get)
  let bounds := Thunk.mk fun _ => windows s.queries
  let paths := Thunk.mk fun _ => propagate ds start count s.queries
  let fixed := Thunk.mk fun _ => Std.HashSet.ofList (Fixed.offers ds s.checks)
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
              (if whole then fun n => inputs.get.contains (i,n) || admitted bounds.get (start+i) n ||
                  fixed.get.contains (start+i,n) || admitted paths.get (start+i) n ||
                  gaps.get.contains (start+i,n) || points.get.contains (start+i,n)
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
    have gap_eq (xs : List (Nat × Nat)) (n : Nat × Nat) :
        (Std.HashSet.ofList xs).contains n = xs.contains n := by simp
    simp only [Thunk.get,gap_eq]
    rw [lazy_eq rowMem chosen]
    exact ⟨fun ⟨⟨x,y⟩,z,w⟩ => ⟨⟨x,z⟩,y,w⟩,fun ⟨⟨x,z⟩,y,w⟩ => ⟨⟨x,y⟩,z,w⟩⟩

#print axioms fused_iff

end Numerals

def Fixed.columns (rows : List Row) (k : Nat) : Fixed.Columns :=
  (rows.take k).map (fun row => (row.map Candidate.term).toArray)

def Fixed.oneMask (ds : Array Entry) (checks : List LFRelative.Sequence.Check)
    (start i grant : Nat) (row : Row) :=
  row.map fun c => (Fixed.runOne ds start (start+i) c.term checks grant).isSome

def Tested (s : Schedule) (start : Nat) (rows : List Row) (tier : Tier)
    (status : Fixed.Coverage) : Prop :=
  (s.checks = [] ∧ status = .full) ∨ (∃ prior bits,
    let k := Fixed.span s start
    let sizes := (rows.take k).map List.length
    tier = .joint prior sizes bits ∧
      Fixed.Funded s start (Fixed.columns rows k) sizes bits status) ∨
    ∃ prior i row grant, i < s.targets.length ∧ rows[i]? = some row ∧
      tier = .unary prior i (Fixed.oneMask s.decls.toArray s.checks start i grant row) ∧
      status = .incomplete

-- The old header check suffices when no earlier name has a body.
-- Otherwise replay the whole source prefix without any graph roots.
def CheckedPrefix (s : Schedule) (start : Nat) : Prop :=
  s.definitions.isEmpty ∨
  ((∀ i t, s.definitions[i]? = some t → i < start) ∧
   ∃ fuel left, LFRelative.Sequence.loop s.definitions .extended s.decls.toArray []
     (s.decls.take start) [] #[] [] [] fuel = .ok ([],left))

structure Problem (s : Schedule) where
  start : Nat
  rows : List Row
  order : s.targets = List.range' start s.targets.length
  bound : start + s.targets.length ≤ s.decls.length
  size : rows.length = s.targets.length + s.queries.length
  ready : ∃ fuel init rem pins,
    validate s.decls.toArray start (remaining s (start+s.targets.length)) fuel init = some (rem,pins) ∧
    pins.size ≤ s.targets.length ∧ checkedPins s start pins rows
  formed : (LFRelative.formation s.decls.toArray s.decls 0 LFRelative.allowance).isSome
  source : CheckedPrefix s start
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

#print axioms choose
#print axioms positions
end No.LFSequencePlan
