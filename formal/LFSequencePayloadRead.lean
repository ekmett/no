import LFSequencePayload
import LFSequencePlan

/- The public schedule determines every goal and arm. A graph supplies
   literal values and exact body identities, including earlier aliases.
   Only a graph-free request consults the finite proposal menus. -/
namespace No.LFSequencePlan.Payload.Layout
set_option autoImplicit false
open Explicit (Raw)
open LFRelative.Sequence (Schedule Root)
open ChoiceRelation.Payload (Assignment)
variable {s : Schedule} (p : Layout s)

def goals (s : Schedule) :=
  List.replicate s.targets.length Raw.nat ++ s.queries.map (·.goal)

-- Pass the tables explicitly so the traversal shares their storage.
def body (start count : Nat) (vs js : Array Nat) (qs : Array (List Raw)) (i : Nat) :
    Option Raw := do
  let j ← js[i]?
  if i < count then
    let n ← vs[i]?
    match j with
    | 0 => return .num n
    | k+1 =>
      guard (k < i)
      return .atom (start+3+k)
  else
    let row ← qs[i-count]?
    row[j]?

def opening (a : Assignment) : Option (List Raw × List Raw) := do
  let ts ← (List.range (s.targets.length+s.queries.length)).mapM
    (body p.start s.targets.length a.values.toArray a.choices.toArray p.queries.toArray)
  return (goals s,ts)

-- Resolve an alias only to recover its value. Its position in the
-- binding menu is determined by the name, even if several values agree.
def collect (base : Nat) : List Raw → Array Nat → Option (Array Nat)
  | [],vs => some vs
  | .num n::ts,vs => do
    guard (n < 2^256)
    collect base ts (vs.push n)
  | .atom k::ts,vs => do
    guard (base ≤ k)
    let n ← vs[k-base]?
    collect base ts (vs.push n)
  | _,_ => none

def ordinal (start count queries : Nat) (terms : Array Raw) (qs : Array (List Raw)) (i : Nat) :
    Option Nat := do
  if i < count then
    match ← terms[i]? with
    | .num _ => return 0
    | .atom k => return k-(start+3)+1
    | _ => failure
  else if i < count+queries then
    let row ← qs[i-count]?
    row.idxOf? (← terms[i]?)
  else return 0

def index (gs ts : List Raw) : Option Assignment := do
  let vs ← collect (p.start+3) (ts.take s.targets.length) #[]
  let js ← (List.range p.spec.menus.length).mapM
    (ordinal p.start s.targets.length s.queries.length ts.toArray p.queries.toArray)
  let a : Assignment := ⟨vs.toList,js⟩
  guard (p.opening a = some (gs,ts))
  return a

def project (dag : String) : Option Assignment := do
  let roots ← authenticate s dag
  p.index (roots.map Root.actual) (roots.map Root.term)

-- Reserve a single additional traversal after the ordinary menus fail.
-- Each obligation has two endpoints. A strict edge enters and leaves
-- the queue once. A disequality forbids at most one value per end,
-- so unsuccessful gap probes are bounded by the total degree.
def directCost (entries count edges : Nat) :=
  let ends := 2*edges
  let input := entries + 2*edges
  let schedule := 3*entries + 2*count + 2*(edges+ends)
  let order := 2*count
  let tables := 3*entries + count
  let windows := 3*(edges+ends) + count
  let neighbors := edges + 2*ends
  let gaps := count + ends
  let check := count + edges + 2*ends
  input + schedule + order + tables + windows + neighbors + gaps + check

-- Try literals and decisions in dependency order. Update the
-- actual lower bound after skipping forbidden values, so an increase
-- reaches the later comparisons. This pass never removes an arm.
def direct : Option Assignment := do
  let n := s.targets.length
  let m := s.queries.length + s.checks.length
  guard (directCost s.decls.length n m ≤ LFRelative.allowance)
  let ds := s.decls.toArray
  let qs := s.queries ++ s.checks.filterMap fun c =>
    if c.term == .decide then some (⟨c.goal,"",0⟩ : LFRelative.Sequence.Query) else none
  let table := qs.toArray
  let (rank,ids) := Numerals.schedule ds p.start n table
  let mut order := Array.replicate n 0
  for i in [p.start:p.start+n] do
    let pos ← rank[i]?
    guard (pos < n)
    order := order.setIfInBounds pos i
  let mut out : Array (List Nat) := Array.replicate ds.size []
  for j in ids do
    let (i,_) ← Numerals.edge ds p.start n table j
    out := out.modify i (j::·)
  let mut ws := Numerals.windows qs
  let mut banned : Array (Std.HashSet Nat) := Array.replicate ds.size ∅
  let mut peers : Array (List Nat) := Array.replicate ds.size []
  for q in qs do
    if let some (i,v) := Endpoints.hole q then
      banned := banned.modify i (·.insert v)
    if let .app (.app .ne (.atom (i+3))) (.atom (j+3)) := q.goal then
      peers := peers.modify i (j::·)
      peers := peers.modify j (i::·)
  let mut vs := Array.replicate n 0
  for i in order do
    let w := ws[i]?.getD {}
    let forbidden ← banned[i]?
    let v ← Endpoints.first forbidden.contains w.lower (forbidden.size+1)
    guard (v < 2^256 && w.upper.all (v < ·))
    vs := vs.setIfInBounds (i-p.start) v
    ws := ws.insert i {w with lower := v}
    for j in out[i]?.getD [] do
      ws := Numerals.liftLower ds p.start n table rank ws j
    for j in peers[i]?.getD [] do
      banned := banned.modify j (·.insert v)
  let holds := fun row : List ChoiceRelation.Payload.Test => row.all (·.holds vs)
  guard (p.queryTests.all (·.head?.any holds) && p.assertions.all holds)
  return ⟨vs.toList,List.replicate (n+m) 0⟩

private def retry (reason : String) : Except String Assignment :=
  p.direct.elim (.error reason) .ok

-- Keep a successful ordinary proposal exactly. Neither a failed menu
-- search nor a failed direct attempt refutes the published relation.
def proposal (frame : Nat) : Except String Assignment := do
  let some old := compile s frame | return ← p.retry "no finite LF sequence proposal menu for this source"
  if old.coverage = .stalled then return ← p.retry incomplete
  match ChoiceRelation.search old.sizes old.tests with
  | .found js _ =>
    let some (gs,ts) := old.opening js | throw "invalid LF sequence opening"
    let some a := p.index gs ts | throw "LF sequence proposal outside the published comparison plan"
    return a
  | .unsupported => p.retry "search is unsupported for this LF sequence proposal menu"
  | .exhausted => p.retry "LF sequence search exceeded its work limit"
  | _ => p.retry "no assignment found in the finite LF sequence proposal menu"

#print axioms project
#print axioms proposal
end No.LFSequencePlan.Payload.Layout
