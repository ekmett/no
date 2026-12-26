import OpenLawPath
import OpenLawClosed

/- Observations of the service are equations on the original open
   arguments. The result tree is independent of the telescope's arity. -/
namespace No.OpenLaw
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (Signature Forward Scoped Telescope products telescope apps variables refs)
open EventText (closeLams Form)
open EventText.Subject
open Replay (Has wrap)

def declare (σ : Signature) (target : Raw) : Signature :=
  {σ with globals := fun i => if i = callerKey then some target else σ.globals i}

structure Service (q : Request) where
  signature : Signature
  exactSignature : signature = q.layout.signature
  expanded : Form
  binders : Telescope
  result : Raw
  remaining : Nat
  installed : ∀ a ∈ q.layout.aliases, Installed q.layout.header signature a
  exposed : Forward signature.env q.layout.header.target.dataRaw expanded.dataRaw
  shape : expanded.dataRaw = products binders result
  prior : signature.globals callerKey = none ∧ signature.env.body callerKey = none
  library : ∀ op, signature.globals (keys.key op) = some (Foundation.decl keys op).1.1

private theorem splitType (t : Raw) : t = products (telescope t).1 (telescope t).2 := by
  induction t with
  | pi q a b _ ih => exact congrArg (Raw.pi q a) ih
  | _ => rfl

def service (q : Request) : Option (Service q) := do
  let h := q.layout.header
  let σ := q.layout.signature
  let ⟨installed⟩ ← registered h σ q.layout.aliases
  let ⟨(f,left),step,_⟩ ← expand σ.env h.target.dataRaw 32768
  if ok : h.objects = [] ∧ σ.globals callerKey = none ∧ σ.env.body callerKey = none then
    let shape := telescope f.dataRaw
    return ⟨σ,rfl,f,shape.1,shape.2,left,installed,step,splitType f.dataRaw,ok.2,by
      have empty : q.layout.header.objects = [] := ok.1
      intro op
      cases op <;> simp [σ,Layout.signature,Foundation.symbols,empty,keys,
        Foundation.Keys.key,EventText.objectKey,Foundation.decl]⟩
  failure

variable {q : Request} (s : Service q)

def Service.context : Signature :=
  {s.signature with locals := s.binders.reverse ++ s.signature.locals}

def Service.after (body : Raw) :=
  install s.signature s.expanded.dataRaw (closeLams s.binders.length body)

def Service.call := apps (.atom callerKey) (variables s.binders.length 0)

-- Each branch must exhaust the service's live arguments, even though
-- the equation inspecting it is under an entirely erased telescope.
def Service.Branch (a t : Raw) :=
  Scoped s.binders.length t ∧
    ∃ u, Has s.context t a u ∧ Usage.run (wrap s.binders u) [] = some []

open ClassEvaluation (neutral)

private theorem bounded {n : Nat} {t : Raw} (ok : neutral n t) : Scoped n t := by
  induction t with
  | var i => simpa [Scoped,refs] using (of_decide_eq_true ok : i < n)
  | proj _ _ ih => exact ih ok
  | app _ _ l r =>
    obtain ⟨f,x⟩ := Bool.and_eq_true_iff.mp ok
    simpa [Scoped,refs,or_imp,forall_and] using And.intro (l f) (r x)
  | _ => contradiction

-- Check open observations and proposed leaf terms at the same
-- lexical positions. The entire caller telescope surrounds each leaf.
def Service.branch (a t : Raw) : Option (PLift (s.Branch a t)) := do
  if inside : neutral s.binders.length t then
    let ⟨u,typed⟩ ← (Replay.check s.context a t).attach
    if paid : Usage.run (wrap s.binders u) [] = some [] then
      return ⟨bounded inside,u,Replay.checked typed,paid⟩
  failure

private theorem Service.branch_neutral {a t out} (hit : s.branch a t = some out) :
    neutral s.binders.length t := by
  unfold Service.branch at hit
  split at hit <;> first | assumption | contradiction

private def path : Raw → Path → Path
  | .proj side x, acc => path x (side::acc)
  | _,acc => acc

def Claim.directions (a : Claim) := path a.lhs []

-- Only terminal result components may be pinned. A projection which
-- stops at an internal pair or continues past a leaf cannot match.
def component : Path → Raw → Option Raw
  | [],.both .. => none
  | [],a => some a
  | true::ps,.both a _ => component ps a
  | false::ps,.both _ b => component ps b
  | _,_ => none

def erase (bs : Telescope) : Telescope := bs.map fun b => (.zero,b.2)

structure Observation (s : Service q) (a : Claim) where
  directions : Path
  origin : directions = a.directions
  checked : Prepared (declare s.signature s.expanded.dataRaw) a
  same : checked.domains = erase s.binders
  called : a.lhs = observe directions s.call
  stated : a.rhs = a.witness
  carrier : component directions s.result = some a.carrier
  required : s.Branch a.carrier a.witness
  plain : neutral s.binders.length a.witness

def recognize (a : Claim) (budget : Budget) : Option (Observation s a × Budget) := do
  let h ← prepare (declare s.signature s.expanded.dataRaw) a budget.nodes
  let ps := a.directions
  -- Reserve one definition unfolding, the beta steps and all projections,
  -- followed by the endpoint test on each side. The semantic certificate
  -- below is independent of success of the bounded graph evaluator.
  let steps := s.binders.length + ps.length + 2
  guard (steps ≤ 256 ∧ steps+1 ≤ budget.steps)
  if ok : h.domains = erase s.binders ∧ a.lhs = observe ps s.call ∧
      a.rhs = a.witness ∧ component ps s.result = some a.carrier then
    let ⟨⟨term⟩,plain⟩ ← (s.branch a.carrier a.witness).attach
    return (⟨ps,rfl,h,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,term,s.branch_neutral plain⟩,
      ⟨h.remaining,budget.steps-(steps+1)⟩)
  failure

-- Only the observed branches are fixed. A repeated observation must
-- require the same operand, even when its carrier also occurs elsewhere.
inductive Need where
  | free
  | fixed (term : Raw)
  | both (left right : Need)

def Need.insert : Need → Path → Raw → Option Need
  | .free,[],t => some (.fixed t)
  | .fixed x,[],t => if x = t then some (.fixed t) else none
  | .free,true::ps,t => return .both (← Need.free.insert ps t) .free
  | .free,false::ps,t => return .both .free (← Need.free.insert ps t)
  | .both l r,true::ps,t => return .both (← l.insert ps t) r
  | .both l r,false::ps,t => return .both l (← r.insert ps t)
  | _,_,_ => none

def Need.Fits : Need → Raw → Prop
  | .free,_ => True
  | .fixed x,t => x = t
  | .both l r,.pair x y => l.Fits x ∧ r.Fits y
  | _,_ => False

def Need.accepts : Need → Raw → Bool
  | .free,_ => true
  | .fixed x,t => decide (x = t)
  | .both l r,.pair x y => l.accepts x && r.accepts y
  | _,_ => false

-- There is no assumption about the syntax or number of choices of
-- a free leaf. Its supplier must establish the very same LF judgment.
def Need.Supplied (s : Service q) : Need → Raw → Raw → Prop
  | .free,a,t => s.Branch a t
  | .fixed x,_,t => x = t
  | .both l r,.both a b,.pair x y => l.Supplied s a x ∧ r.Supplied s b y
  | _,_,_ => False

def add (current : Need × Budget) (a : Claim) : Option (Need × Budget) := do
  let (o,b) ← recognize s a current.2
  return (← current.1.insert o.directions a.witness,b)

structure Constraints (src : EventText.ModuleSource.Source) where
  request : Request
  parsed : parse src = some request
  frame : Service request
  prepared : service request = some frame
  need : Need
  left : Budget
  checked : request.claims.foldlM (add frame) (.free,⟨frame.remaining,16384⟩) = some (need,left)

-- The shape of each equation determines whether it could be a pin.
-- Failing a later typing, budget or placement check cannot change it.
def Service.pins : Bool :=
  q.claims.all fun a =>
    a.lhs == observe a.directions s.call && a.rhs == a.witness &&
    neutral s.binders.length a.witness

def constrain {src : EventText.ModuleSource.Source} (parsed : parse src = some q)
    (prepared : service q = some s) : Option (Constraints src) := do
  let ⟨(need,left),checked⟩ ← (q.claims.foldlM (add s) (.free,⟨s.remaining,16384⟩)).attach
  return ⟨q,parsed,s,prepared,need,left,checked⟩

-- Derive a constraint tree from the complete source, before there
-- is any caller. Every law shares the same remaining allowances.
def constraints (src : EventText.ModuleSource.Source) : Option (Constraints src) := do
  let ⟨q,parsed⟩ ← (parse src).attach
  let ⟨s,prepared⟩ ← (service q).attach
  constrain s parsed prepared

theorem constraints_at {src : EventText.ModuleSource.Source} (parsed : parse src = some q)
    (prepared : service q = some s) : constraints src = constrain s parsed prepared := by
  simp only [constraints,Option.attach_eq_some _ ⟨_,parsed⟩,
    Option.attach_eq_some _ ⟨_,prepared⟩,Option.bind_eq_bind,Option.bind_some]

#print axioms constraints_at

-- Match the decoded LF term at exactly its declared binder count.
def Constraints.matches {src} (c : Constraints src) (caller : Raw) : Bool :=
  (EventText.strip c.frame.binders.length caller).any c.need.accepts

#print axioms service
#print axioms recognize
#print axioms constraints
end No.OpenLaw
