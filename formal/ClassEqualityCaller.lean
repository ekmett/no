import ClassEqualitySource
import ModuleClassPath
import ModuleClassContextSound

/- Replay the caller supplied in the equality, before reduction. Each
   written application has one graph application. Only a selected class
   head supplies an extra carrier and an anonymous dictionary. -/
namespace No.ClassEqualityCaller
set_option autoImplicit false
open EventText (objectKey)
open EventText.ModuleAssembly (resolve qualifier)
open Explicit (Raw)
open Index (Ty Proof normal)
open ModuleClassDeclarations (Certificate)
open ModuleClassHeads (Inventory Origin OccursAt Specialization)
open ModuleClassContext (advance request permitted)
open ModuleClassPath (erase)
open RefineSource (Expr)
open PlanTree (Scope)

variable {src : EventText.ModuleSource.Source}

-- A command and the left side of an equality use the same lexical
-- authority. The registration and expected result can differ at each
-- declaration boundary.
structure Context (src : EventText.ModuleSource.Source) where
  state : EventText.ClassUnary.State
  scope : EventText.ModuleAssembly.Scope
  bound : EventText.ModuleAssembly.bind state.exports src.entry = some scope
  assembly : EventText.ModuleClassAssembly.Assembly
  atom : Nat
  expr : Expr

def context (q : ClassEqualitySource.Request src) : Context src :=
  ⟨q.state,q.scope,q.bound,q.assembly,q.atom,q.claim.lhs⟩

-- The lexical name must resolve to the actual slot used by this
-- graph, including on the left side of every partial application.
structure Global (q : Context src) (c : Certificate q.assembly.probe)
    (vars : List String) (x : String) (key : Nat) : Prop where
  free : vars.idxOf? x = none
  slot : key = objectKey (key / 3)
  name : ∃ label, resolve q.scope (qualifier src.entry) x = some label ∧
    label ∈ q.assembly.visible ∧
    (c.registration.header.objects.map Prod.fst)[key / 3]? = some label

set_option autoImplicit true in
inductive Written (q : Context src) (c : Certificate q.assembly.probe) :
    List String → Expr → Raw → Prop where
  | localVar : vars.idxOf? x = some i → Written q c vars (.name x) (.var i)
  | atom : Global q c vars x k → Written q c vars (.name x) (.atom k)
  | call : Global q c vars x k →
      Written q c vars (.name x) (.app (.app (.atom k) a) (.atom d))
  | app : Written q c vars f u → Written q c vars x v →
      Written q c vars (.app f x) (.app u v)
  | lam : Written q c (x::vars) b t → Written q c vars (.lam x b) (.lam t)

structure Valid (q : Context src) (c : Certificate q.assembly.probe) (lhs : Raw)
    (active : Bool := true) (goal : Ty := .base (.atom q.atom)) : Prop where
  written : Written q c [] q.expr lhs
  evidence : ∃ e, erase 0 e = lhs ∧ Index.verify (c.declarations.map normal) goal e ∧
    ModuleClassContext.Valid q.assembly c (.ready none) 0 active e

variable {q : Context src} {c : Certificate q.assembly.probe}

theorem Global.origin {vars x key} (ok : Global q c vars x key) :
    ∃ label, EventText.ModuleAssembly.Allowed q.state.exports src.entry x label ∧
      label ∈ q.assembly.visible ∧
      (c.registration.header.objects.map Prod.fst)[key / 3]? = some label := by
  obtain ⟨label,hit,seen,atSlot⟩ := ok.name
  exact ⟨label,EventText.ModuleAssembly.resolved q.bound hit,seen,atSlot⟩

private def globalName (q : Context src) (c : Certificate q.assembly.probe)
    (vars : List String) (x : String) (key : Nat) : Option (PLift (Global q c vars x key)) := do
  let ⟨n,hit⟩ ← (resolve q.scope (qualifier src.entry) x).attach
  if ok : vars.idxOf? x = none ∧ key = objectKey (key/3) ∧ n ∈ q.assembly.visible ∧
      (c.registration.header.objects.map Prod.fst)[key/3]? = some n then
    return ⟨ok.1,ok.2.1,n,hit,ok.2.2⟩
  failure

private def returns : Ty → Option Nat
  | .base (.atom k) => some k
  | .arr _ _ b => returns b
  | _ => none

private def carrier : Raw → Option Nat
  | .nat => some 0
  | .atom key => some (key/3)
  | _ => none

-- The carrier only proposes a row. The typed declaration and the
-- exact erasure of the selected candidate must still agree below.
private def propose (q : Context src) (c : Certificate q.assembly.probe)
    (s : Scope) (vars : List String) (x : String) :
    (t : Raw) → Option {_k : Nat // Written q c vars (.name x) t}
  | .var i => do
    if ok : vars.idxOf? x = some i then
      return ⟨← returns (← s.objects[i]?),.localVar ok⟩
    failure
  | .atom j => do
    let (_, .atom k) ← c.registration.header.objects[j/3]? | failure
    return ⟨k,.atom (← globalName q c vars x j).down⟩
  | .app (.app (.atom j) a) (.atom _) => do
    let k ← carrier a
    return ⟨k,.call (← globalName q c vars x j).down⟩
  | _ => none

private structure Prefix (q : Context src) (c : Certificate q.assembly.probe)
    (s : Scope) (vars : List String) (x : Expr) (t : Raw) where
  ty : Ty
  term : Proof
  active : Bool
  origin : Origin
  written : Written q c vars x t
  exactTerm : erase s.objects.length term = t
  valid : ModuleClassContext.Valid q.assembly c (.prefixOf origin) s.objects.length active term

private structure Operand (q : Context src) (c : Certificate q.assembly.probe)
    (s : Scope) (vars : List String) (x : Expr) (t : Raw) (r : ModuleClassContext.Request) where
  term : Proof
  active : Bool
  written : Written q c vars x t
  exactTerm : erase s.objects.length term = t
  valid : ModuleClassContext.Valid q.assembly c (.ready r) s.objects.length active term

private abbrev Work := StateT Nat Option

private def spend (cost : Nat) : Work Unit := do
  let n ← get
  guard (cost ≤ n)
  set (n-cost)

-- Use the class planner's shared budget. The additional lookups for
-- a private specialization inspect two declarations and their spines.
private def inspection : Origin → ModuleClassContext.Request → Nat
  | .privateCall child extra _,some (parent,given) => child + parent + extra + given + 3
  | _,_ => 1

private def leaf (inv : Inventory q.assembly c)
    (s : Scope) (vars : List String) (x : String) (t : Raw) :
    Work (Prefix q c s vars (.name x) t) := do
  let ⟨k,ok⟩ ← liftM (propose q c s vars x t)
  spend (ModuleClassHeads.cost inv s k)
  let heads := ModuleClassHeads.candidates inv s k true
  let exactHead := fun h : ModuleClassHeads.Candidate q.assembly c s => erase s.objects.length h.term == t
  let ⟨h,hit⟩ ← liftM (heads.find? exactHead).attach
  have same := List.find?_some hit
  return ⟨h.ty,h.term,h.active,h.origin,ok,beq_iff_eq.mp same,
    ModuleClassContext.Valid.start h⟩

-- Read both trees together. A request belongs to one visible operand,
-- and is checked only after all applications in its spine are present.
mutual
private def infer (inv : Inventory q.assembly c) (s : Scope) (vars : List String) :
    Nat → (x : Expr) → (t : Raw) → Work (Prefix q c s vars x t)
  | 0,_,_ => failure
  | _+1,.name x,t => leaf inv s vars x t
  | n+1,.app f x,.app u v => do
    spend 1
    let fn ← infer inv s vars n f u
    let .arr grade dom cod := fn.ty | failure
    let arg ← against inv s vars (request fn.origin) dom n x v
    return ⟨cod,.app grade dom fn.term arg.term,fn.active || arg.active,advance fn.origin,
      .app fn.written arg.written,by rw [erase,fn.exactTerm,arg.exactTerm],
      .app fn.valid arg.valid⟩
  | _,_,_ => failure
termination_by depth _ _ => depth * 2
decreasing_by all_goals omega

private def against (inv : Inventory q.assembly c) (s : Scope) (vars : List String)
    (r : ModuleClassContext.Request) (goal : Ty) :
    Nat → (x : Expr) → (t : Raw) → Work (Operand q c s vars x t r)
  | 0,_,_ => failure
  | n+1,.lam x b,.lam t => do
    spend 1
    let .arr .one dom cod := goal | failure
    let arg ← against inv (s.obj dom) (x::vars) none cod n b t
    return ⟨.lam .one arg.term,arg.active,.lam arg.written,
      congrArg Raw.lam arg.exactTerm,.lam arg.valid⟩
  | n+1,x,t => do
    let fn ← infer inv s vars (n+1) x t
    spend (inspection fn.origin r)
    if ok : fn.ty = goal ∧ permitted c fn.origin r then
      return ⟨fn.term,fn.active,fn.written,fn.exactTerm,.finish fn.valid ok.2⟩
    failure
termination_by depth _ _ => depth * 2 + 1
decreasing_by all_goals omega
end

def replay (q : Context src) (c : Certificate q.assembly.probe)
    (inv : Inventory q.assembly c) (lhs : Raw) (budget : Nat)
    (goal : Ty := .base (.atom q.atom)) :
    Option ({on : Bool // Valid q c lhs on goal} × Nat) := do
  let (arg,left) ← (against inv (ModuleClassTransitions.outer c) [] none goal 256 q.expr lhs).run budget
  if ok : Index.verify (c.declarations.map normal) goal arg.term then
    return (⟨arg.active,arg.written,arg.term,arg.exactTerm,ok,arg.valid⟩,left)
  failure

-- Equality requires dispatch. A normalization request can also ask
-- for the normal form of a constructor already at the expected type.
def check (q : ClassEqualitySource.Request src) (c : Certificate q.assembly.probe) (lhs : Raw) : Bool :=
  (ModuleClassHeads.inventory q.assembly c).any fun inv =>
    (replay (context q) c inv lhs 16384).any (·.1.val)

theorem checked {q : ClassEqualitySource.Request src} {c : Certificate q.assembly.probe} {lhs : Raw}
    (ok : check q c lhs = true) : Valid (context q) c lhs := by
  simp only [check,Option.any_eq_true] at ok
  obtain ⟨_,_,⟨⟨on,h⟩,_⟩,_,yes⟩ := ok
  change on = true at yes
  exact yes ▸ h

-- The candidate still has to pass both replay and raw checking.
def build (q : ClassEqualitySource.Request src) {a : EventText.ModuleClassAssembly.Assembly}
    {c : Certificate a.probe} (inv : Inventory a c) : Nat → Nat → Expr → Option (Raw × Index.Ty)
  | 0,_,_ => none
  | _+1,k,.name x => do
    let name ← resolve q.scope (qualifier src.entry) x
    let j ← (c.registration.header.objects.map Prod.fst).idxOf? name
    if j < c.registration.block.first then
      let (_, .atom t) ← c.registration.header.objects[j]? | failure
      return (.atom (objectKey j),.base (.atom t))
    let h ← ModuleClassHeads.dispatch inv (ModuleClassTransitions.outer c) k j
    return (ModuleClassPath.erase 0 h.term,h.ty)
  | n+1,k,.app f x => do
    let (fn,.arr _ (.base (.atom dom)) cod) ← build q inv n k f | failure
    let (arg,ty) ← build q inv n dom x
    guard (ty = .base (.atom dom))
    return (.app fn arg,cod)
  | _,_,_ => none

open ModuleClassContext (Authorized)

-- Every occurrence, including a call whose type is forced by its
-- enclosing domain, selects the registered dictionary for that carrier.
private theorem selected {n depth m k d : Nat} {e : Proof} {mark : Bool}
    (auth : Authorized q.assembly c n mark e) (occ : OccursAt n e depth m k d) :
    Specialization q.assembly c m k d := by
  induction auth generalizing depth m k d with
  | ordinary legal => exact (legal.calls occ).toSpecialization
  | hidden sel _ _ =>
    cases occ with
    | call fn arg =>
      cases Nat.add_left_cancel fn
      cases Nat.add_left_cancel arg
      exact sel
    | fn inner | arg inner => cases inner
  | app op _ left right | forced _ op _ left right =>
    cases occ with
    | call _ _ => cases op with | ordinary legal => cases legal
    | fn inner => exact left inner
    | arg inner => exact right inner
  | pair _ _ left right =>
    cases occ with
    | left inner => exact left inner
    | right inner => exact right inner
  | lam _ body => cases occ with | lam inner => exact body inner

theorem Valid.dispatch {lhs : Raw} {goal : Ty} (ok : Valid q c lhs true goal) :
    ∃ e, erase 0 e = lhs ∧ Authorized q.assembly c 0 false e ∧
      (∃ n m k d, OccursAt 0 e n m k d ∧ ModuleClassHeads.Call q.assembly c m k d) ∧
      ∀ {n m k d}, OccursAt 0 e n m k d → Specialization q.assembly c m k d := by
  obtain ⟨e,eq,_,valid⟩ := ok.evidence
  exact ⟨e,eq,valid.authorized,valid.dispatch,fun h => selected valid.authorized h⟩

#print axioms Global.origin
#print axioms checked
#print axioms Valid.dispatch
end No.ClassEqualityCaller
