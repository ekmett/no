import InteriorDivisor
import InverseQueue

/- Execute the incidence queue from the original seed and literal
   slots. The visits, parked inversions, divisor requests and signed
   interval writes are outputs rather than a supplied schedule. -/
namespace No.DirectedBounds.InverseQueue
open Separator (Producer)
open QuadraticOrigin (Form)
open RankedRuns (Span)
open Divisor (Fields Cache)

structure Input where
  equations : Array Producer
  seeds : List Nat
  runs : Nat → List Span
  literals : Std.HashMap Nat Int
  fields : Fields
  limit : Nat

def Input.source (p : Input) (a : Nat) : Source := ⟨a,p.runs a,p.literals⟩

-- Turn search visits one midpoint at each split. The cut index
-- determines which side contains the first nonnegative derivative
-- (or the first nonpositive derivative for a concave expression).
private def descent (atRank n : Nat) : Nat :=
  if n = 0 then 0 else
    let mid := n/2
    1 + if atRank ≤ mid then descent atRank mid
      else descent (atRank-mid-1) (n-mid-1)
termination_by n
decreasing_by all_goals omega

def profile (f : Form) (runs : List Span) :=
  let pivot := QuadraticProfiles.turn runs f.raw
  let width := RankedRuns.size runs
  let turn := if f.coefficients.y = 0 then 0 else descent pivot width
  let sign := RunProfiles.atRank runs fun x => decide (f.read x < 0)
  let half := fun lo stop => if lo+1 < stop then
    2 + (RunProfiles.search sign lo (stop-1)).midpoints else 0
  turn + half 0 pivot + half pivot width

-- Physical owners are never merged by the queue. A grouped write
-- needs one common owner among its known, nonliteral operands.
abbrev Owners := Std.HashMap Nat Nat
abbrev Memo := Std.HashMap Nat Cache

def owner (p : Input) (assigned : Owners) (e : Producer) (target : Nat) : Option Nat := do
  if let [seed] := p.seeds then return seed
  let inputs := (ports e).filter fun i => i != target && !p.literals.contains i
  let roots ← inputs.mapM fun i => assigned[i]?
  let a ← roots.head?
  guard (roots.all (· == a))
  return a

def atOwner (memo : Memo) (a : Nat) := memo[a]?.getD ∅

def allows (p : Input) (ids : Owners) (i : Nat) :=
  if let some z := p.literals[i]? then z != 0 else
    ids[i]?.any fun a => (p.source a).nonzero i

structure State where
  queue : Queue
  ids : Owners
  bounds : Table
  memo : Memo
  work : Nat

structure Request where
  root : Nat
  slot : Nat
  deriving Repr, DecidableEq

structure Choice where
  effect : Action
  request : Option Request

def ready (p : Input) (s : State) (e : Producer) : Choice := Id.run do
  let knows := fun i => s.queue.known.contains i
  let skip : Choice := ⟨.skip,none⟩
  let direct := fun i => Choice.mk (.write i) none
  match knows e.x, knows e.y, knows e.z with
  | true,true,false => return direct e.z
  | false,false,true => return if e.x = e.y ∧ e.op = .add then direct e.x else skip
  | true,false,true | false,true,true =>
    let (factor,target) := if knows e.x then (e.x,e.y) else (e.y,e.x)
    if e.op != .mul || allows p s.ids factor then return direct target
    let some a := s.ids[factor]? | return skip
    if (Divisor.candidate (p.source a) p.fields factor).isNone then return skip
    return if s.queue.late then ⟨.write target,some ⟨a,factor⟩⟩ else ⟨.defer target,none⟩
  | _,_,_ => return skip

-- A hit has zero cost. If a fresh slot has a legal zero, retain
-- that result as well and leave the target unassigned.
private def checkCost (source : Source) (fields : Divisor.Fields) (before : Cache) (i : Nat) :=
  if before.contains i then some 0 else
    (Divisor.candidate source fields i).map fun f => profile f source.runs

def resolve (p : Input) (memo : Memo) (work : Nat) (c : Choice) :
    Option (Action × Memo × Nat) :=
  match c.request with
  | none => some (c.effect,memo,work)
  | some ⟨a,i⟩ => do
    let source := p.source a
    let before := atOwner memo a
    let charge ← checkCost source p.fields before i
    guard (charge ≤ work)
    let (after,left) ← Divisor.inspect source p.fields before i (work-charge)
    return (if Divisor.lower after i = 0 then .skip else c.effect,memo.insert a after,left)

structure Event where
  position : Nat
  effect : Action
  request : Option Request
  left : Nat
  deriving Repr

private def commit (p : Input) (s : State) (e : Producer) (memo : Memo) (effect : Action) :
    Option (Owners × Table) := do
  match effect with
  | .write target =>
    let a ← owner p s.ids e target
    let cache := atOwner memo a
    let (k,d) ← infer s.bounds (Divisor.enabled (p.source a) cache) e (Divisor.lower cache)
    guard (target = k ∧ fits p.limit d)
    return (s.ids.insert k a,s.bounds.insert k d)
  | _ => return (s.ids,s.bounds)

def step (p : Input) (s : State) (j : Nat) : Option (Event × State) := do
  guard (1 < s.work)
  let e ← p.equations[j]?
  let choice := ready p s e
  let (effect,memo,left) ← resolve p s.memo (s.work-1) choice
  let q ← act p.equations s.queue j effect
  let (ids,bounds) ← commit p s e memo effect
  return (⟨j,effect,choice.request,left⟩,⟨q,ids,bounds,memo,left⟩)

private def seedBounds (p : Input) : Option (Owners × Table) := do
  let mut bounds : Table := p.literals.map fun _ z => ⟨some z,some z,[]⟩
  let mut ids : Owners := ∅
  for i in p.seeds do
    guard (!bounds.contains i)
    let d ← window (p.runs i)
    guard (fits p.limit d)
    ids := ids.insert i i
    bounds := bounds.insert i d
  return (ids,bounds)

def setup (p : Input) (work : Nat) : Option State := do
  let cost := p.equations.size + p.seeds.length
  guard (cost < work)
  let (ids,bounds) ← seedBounds p
  let known := Std.HashSet.ofList bounds.keys
  return ⟨start p.equations known,ids,bounds,∅,work-cost⟩

structure Report where
  events : List Event
  state : State

def loop (p : Input) : Nat → State → Option Report
  | 0,s => some ⟨[],s⟩
  | n+1,s => do
    match take s.queue with
    | none => return ⟨[],s⟩
    | some (j,q) =>
      let (ev,next) ← step p {s with queue := q} j
      let report ← loop p n next
      return ⟨ev::report.events,report.state⟩

def discover (p : Input) (work : Nat) : Option Report := do
  let first ← setup p work
  loop p (5*p.equations.size) first


def Sound (p : Input) (memo : Memo) :=
  ∀ a, Divisor.Sound (p.source a) p.fields (atOwner memo a)

-- The endpoint count and the profile search are charged once, at
-- the first actual request for a physical multiplier.
def charge (p : Input) (memo : Memo) (requested : Option Request) : Nat :=
  match requested with
  | none => 0
  | some ⟨a,i⟩ =>
    if (atOwner memo a).contains i then 0 else
    match Divisor.candidate (p.source a) p.fields i with
    | none => 0
    | some f => profile f (p.runs a) + (QuadraticMinimum.positions f (p.runs a)).length

variable {p : Input} {s t : State} {ev : Event} {r : Report}
  {memo after : Memo} {action : Action} {c : Choice} {n k : Nat}

theorem resolved (normal : ∀ a, RankedRuns.Normal (p.runs a))
    (before : Sound p memo) (ok : resolve p memo n c = some (action,after,k)) :
    Sound p after ∧ n = charge p memo c.request + k := by
  unfold resolve at ok
  cases wanted : c.request with
  | none =>
    rw [wanted] at ok
    cases ok
    simp [before,charge]
  | some req =>
    obtain ⟨a,i⟩ := req
    rw [wanted] at ok
    obtain ⟨cost,price,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨save,left⟩,query,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨next,fee⟩ := Divisor.inspect_ok (normal a) (before a) query
    constructor
    · intro j
      by_cases same : a = j
      · subst j; simpa [atOwner] using next
      · simpa [atOwner,Std.HashMap.getElem?_insert,same] using before j
    · have budget : cost ≤ n := by simpa [guard] using paid
      rcases fee with ⟨present,_,same⟩ | ⟨absent,f,d,found,_,_,exactCost⟩
      · simp [checkCost,present] at price
        simp [charge,present]
        omega
      · simp [checkCost,absent,found] at price
        simp [charge,absent,found]
        simp only [Input.source] at price exactCost
        omega

inductive Meter (p : Input) : Memo → Nat → List Event → Memo → Nat → Prop where
  | nil {memo n} : Meter p memo n [] memo n
  | cons {first memo n m ev rest after k c} :
      resolve p first (n-1) c = some (ev.effect,memo,ev.left) →
      c.request = ev.request → n = 1 + charge p first ev.request + ev.left →
      ev.left = m → Sound p memo → Meter p memo m rest after k →
      Meter p first n (ev::rest) after k

theorem Meter.cost {events} (debits : Meter p memo n events after k) :
    events.length + k ≤ n := by
  induction debits with
  | nil => simp
  | cons => simp; omega

private theorem stepped (normal : ∀ a, RankedRuns.Normal (p.runs a))
    (before : Sound p s.memo) {j} (ok : step p s j = some (ev,t)) :
    act p.equations s.queue j ev.effect = some t.queue ∧ Sound p t.memo ∧
    s.work = 1 + charge p s.memo ev.request + ev.left ∧ ev.left = t.work ∧
    ∃ c, resolve p s.memo (s.work-1) c = some (ev.effect,t.memo,ev.left) ∧
      c.request = ev.request := by
  obtain ⟨_,paid,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨e,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨a,b,left⟩,result,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨q,next,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨sound,cost⟩ := resolved normal before result
  have enough : 1 < s.work := by simpa [guard] using paid
  exact ⟨next,sound,by simp only; omega,rfl,_,result,rfl⟩

private theorem loop_ok {fuel} (normal : ∀ a, RankedRuns.Normal (p.runs a))
    (sound : Sound p s.memo) (ok : loop p fuel s = some r) :
    Visits p.equations s.queue (r.events.map Event.effect) r.state.queue ∧
    (take r.state.queue = none ∨ r.events.length = fuel) ∧
    Sound p r.state.memo ∧ Meter p s.memo s.work r.events r.state.memo r.state.work := by
  induction fuel generalizing s r with
  | zero => cases ok; exact ⟨.nil,.inr rfl,sound,.nil⟩
  | succ fuel ih =>
    rw [loop] at ok
    split at ok
    · next stop => cases ok; exact ⟨.nil,.inl stop,sound,.nil⟩
    next j q pick =>
      obtain ⟨⟨event,u⟩,hit,more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨v,replay,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨act,after,price,paid,c,response,asked⟩ := stepped (s:={s with queue := q}) normal sound hit
      obtain ⟨steps,stop,final,meter⟩ := ih after replay
      exact ⟨.cons pick act steps,stop.imp_right (congrArg Nat.succ),final,
        .cons response asked price paid after meter⟩

-- Exhausting the structural fuel means the queue is already empty.
-- The accepted cache can be supplied to the interior safety law.
theorem discovered (normal : ∀ a, RankedRuns.Normal (p.runs a))
    (ok : discover p n = some r) :
    take r.state.queue = none ∧ r.events.length ≤ 5*p.equations.size ∧
    Sound p r.state.memo ∧
    Meter p ∅ (n - (p.equations.size+p.seeds.length)) r.events r.state.memo r.state.work := by
  obtain ⟨first,begin,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp begin
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have clean : Sound p ∅ := fun _ => by simpa [atOwner] using Divisor.empty _ _
  obtain ⟨steps,stop,final,meter⟩ := loop_ok normal clean run
  have bound := visits steps
  rw [List.length_map] at bound
  exact ⟨stop.elim id (fun full => drained steps (by simpa using full)),by omega,final,meter⟩

-- No external list of requested divisors is needed to justify
-- the bounds checked against the component's original equations.
theorem protectedWrites {a eqs t r' v} (normal : ∀ a, RankedRuns.Normal (p.runs a))
    (ok : discover p n = some r)
    (legal : (p.source a).Legal v)
    (retained : Exterior.retained (p.source a) (Divisor.cells p.fields) eqs = true)
    (cert : Exterior.Approval eqs (p.source a) p.limit
      (Exterior.interior (p.source a) (Divisor.cells p.fields))
      (Divisor.enabled (p.source a) (atOwner r.state.memo a)) t r'
      (Divisor.lower (atOwner r.state.memo a))) :
    Sections.Protected eqs v (fun i => known t i = true) p.limit :=
  Divisor.protectedWrites legal ((discovered normal ok).2.2.1 a) retained cert

-- A direct assignment which becomes ready on the initial pass
-- cancels the older inverse. Without it the inverse runs once.
#guard Id.run do
  let fields : Fields := fun i => if i = 1 then some (some 0,⟨⟨2,0,0⟩,0,0⟩) else none
  let es : Array Producer := #[⟨.add,0,0,1⟩,⟨.mul,0,0,2⟩,⟨.mul,2,2,3⟩,⟨.mul,1,4,3⟩]
  let run := fun eqs => discover ⟨eqs,[0],fun _ => [⟨-4,-4⟩,⟨4,4⟩],∅,fields,256⟩ 100
  let some live := run es | return false
  let some stale := run (#[⟨.add,0,0,4⟩] ++ es) | return false
  let deferred := fun r : Report => r.events.any fun ev => ev.effect == .defer 4
  return deferred live && deferred stale &&
    live.events.filterMap Event.request == [⟨0,1⟩] &&
    (stale.events.filterMap Event.request).isEmpty

#print axioms protectedWrites
#print axioms resolved
#print axioms discovered
end No.DirectedBounds.InverseQueue
