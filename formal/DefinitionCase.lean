import DefinitionGraph
import DefinitionAction
import DefinitionSource
import CaseResume

/- A definition is checked at a fresh final declaration. Match the real
   syntax and its definition graph to two ordinary indexed openings.
   One checks the caller with that declaration opaque. The other checks
   the closed body at the declared type. Neither checks the result. -/
namespace No.EventText
open Index IndexEvents Usage MixedReduct
open Explicit (Raw)
open Eliminators (apps instantiate Forward Prefix)

namespace Delta

structure Input (source dag : String) where
  header : Header
  state : IndexEvents.Statement
  proof : IndexEvents.Program state
  term : Raw
  parsed : EventText.header source = some header
  reads : IndexEvents.statement header dag = some state
  indexed : state.graph.indexed
  annotated : IndexEvents.program state = some proof
  expanded : state.graph.expand 256 state.graph.root = some term

def readInput (source dag : String) : Option (Input source dag) := do
  let ⟨h,parsed⟩ ← (EventText.header source).attach
  let ⟨s,reads⟩ ← (IndexEvents.statement h dag).attach
  let ⟨p,found⟩ ← (IndexEvents.program s).attach
  let ⟨t,exp⟩ ← (s.graph.expand 256 s.graph.root).attach
  if index : s.graph.indexed then return ⟨h,s,p,t,parsed,reads,index,found,exp⟩
  else failure

variable {real raw source dag bodySource bodyDag after tape record : String}

theorem Input.model (i : Input source dag) :
    readGraph i.header dag = some i.state.graph ∧ IndexEvents.model i.header i.state.graph = some i.state := by
  obtain ⟨g,graph,model⟩ := Option.bind_eq_some_iff.mp i.reads
  have same : i.state.graph = g := by
    have result := model
    simp [IndexEvents.model,Option.bind_eq_some_iff] at result
    obtain ⟨_,_,_,eq⟩ := result
    rw [← eq]
  rw [same]
  exact ⟨graph,model⟩

theorem Input.interpreted (i : Input source dag) {j}
    (built : EventProof.interpret i.header dag = some j) :
    ∃ payload, j = .indexed i.proof payload := by
  simp [EventProof.interpret,i.model.1,Option.bind_eq_some_iff,i.indexed,i.model.2,i.annotated] at built
  obtain ⟨_,_,rfl⟩ := built
  exact ⟨_,rfl⟩

theorem Input.checked (i : Input source dag) (link : EventProof.linkText dag source tape record = true) :
    Index.verify i.state.globals i.state.goal i.proof.term := by
  obtain ⟨_,j,_,src,built,_,_,_,valid⟩ := EventProof.text_evidence link
  obtain rfl := Option.some.inj (src.symm.trans i.parsed)
  obtain ⟨_,rfl⟩ := i.interpreted built
  exact valid.2.1

def earlier (slot : Nat) (body : Raw) : Bool :=
  (Eliminators.refs 0 body).all fun
    | .global i => decide (i < objectKey slot)
    | .bound _ => false

structure Declaration (real raw source dag bodySource bodyDag : String) where
  caller : Input source dag
  callee : Input bodySource bodyDag
  name : String
  slot : Nat
  syntaxParts : SourceOverlay
  actual : Graph
  node : Nat
  tokens : sourceOverlay real source bodySource name = some syntaxParts
  body : syntaxParts.readBody caller.header = some callee.term
  registered : readDefinition caller.header name slot raw = some (actual,node)
  realCaller : actual.expand 256 actual.root = some caller.term
  realBody : actual.expand 256 node = some callee.term
  newest : slot+1 = caller.header.objects.length
  declared : caller.state.globals[slot]? = some callee.state.goal
  signature : caller.state.globals.take callee.state.globals.length = callee.state.globals
  prior : earlier slot callee.term

def declaration (real raw source dag bodySource bodyDag : String) :
    Option (Declaration real raw source dag bodySource bodyDag) := do
  let caller ← readInput source dag
  let callee ← readInput bodySource bodyDag
  let slot := caller.header.objects.length - 1
  let (name,_) ← caller.header.objects[slot]?
  let ⟨syntaxParts,tokens⟩ ← (sourceOverlay real source bodySource name).attach
  let ⟨(actual,node),registered⟩ ← (readDefinition caller.header name slot raw).attach
  if ok : syntaxParts.readBody caller.header = some callee.term ∧
      actual.expand 256 actual.root = some caller.term ∧ actual.expand 256 node = some callee.term ∧
      slot+1 = caller.header.objects.length ∧ caller.state.globals[slot]? = some callee.state.goal ∧
      caller.state.globals.take callee.state.globals.length = callee.state.globals ∧
      earlier slot callee.term then
    let ⟨syntaxEq,termEq,bodyEq,last,declared,extension,prior⟩ := ok
    return ⟨caller,callee,name,slot,syntaxParts,actual,node,tokens,syntaxEq,registered,termEq,bodyEq,
      last,declared,extension,prior⟩
  else failure

#print axioms Input.checked

variable {d : Declaration real raw source dag bodySource bodyDag}

private theorem lift_fixed {t : Raw} {cut : Nat}
    (closed : ∀ i, Eliminators.Ref.bound i ∉ Eliminators.refs cut t) :
    Eliminators.lift 1 cut t = t := by
  induction t generalizing cut with
  | var i =>
    by_cases h : i < cut
    · simp [Eliminators.lift,h]
    · exact (closed (i-cut) (by simp [Eliminators.refs,h])).elim
  | _ => simp_all [Eliminators.lift,Eliminators.refs,not_or,forall_and]

theorem Declaration.closed (d : Declaration real raw source dag bodySource bodyDag) :
    Eliminators.Scoped 0 d.callee.term := by
  intro i hit
  have valid := List.all_eq_true.mp d.prior (.bound i) hit
  contradiction

theorem Declaration.checked (d : Declaration real raw source dag bodySource bodyDag)
    (input : d.caller.state.globals.all (Ty.fits 0))
    (body : Index.verify d.callee.state.globals d.callee.state.goal d.callee.proof.term) :
    MixedReduct.Definition d.caller.state.globals d.slot d.callee.term d.callee.proof.term := by
  have ev : Represents d.callee.state.graph d.callee.term d.callee.proof.term :=
    .source d.callee.expanded d.callee.proof.source
  have fixed := lift_fixed (cut:=0) (t:=d.callee.term) (fun i hit => Nat.not_lt_zero i (d.closed i hit))
  refine ⟨fixed,ev.view d.callee.model.1,_,d.declared,?_⟩
  let extra := d.caller.state.globals.drop d.callee.state.globals.length
  have same : d.callee.state.globals ++ extra = d.caller.state.globals :=
    (congrArg (· ++ extra) d.signature.symm).trans (List.take_append_drop _ _)
  have valid := input
  rw [← same,List.all_append] at valid
  rw [← same]
  exact Index.verify_append body (Bool.and_eq_true_iff.mp valid).2

-- Follow the designated occurrence only. The caller equation below
-- checks every sibling, the operator prefix and the retained handler.
private def follow : List Demand → Raw → Option Raw
  | [],t => some t
  | .arg _ :: fs,.app f _ | .subject _ :: fs,.app _ f | .proj _ :: fs,.proj _ f
  | .cases .. :: fs,.cases f .. => follow fs f
  | _,_ => none

def frames (site : Demand.Focus) (fn h : Raw) :=
  site.frames ++ [.arg h,.subject fn]

-- Every later observation must preserve the declaration if it
-- still occurs. An intermediate graph need not expose a new case.
structure Residual (d : Declaration real raw source dag bodySource bodyDag) (text : String) where
  graph : Graph
  node : Option Nat
  parsed : readResidual d.caller.header d.name d.slot text = some (graph,node)
  matchesBody : node.all (fun i => graph.expand 256 i == some d.callee.term)

def residual (d : Declaration real raw source dag bodySource bodyDag) (text : String) :
    Option (Residual d text) := do
  let ⟨(graph,node),parsed⟩ ← (readResidual d.caller.header d.name d.slot text).attach
  if same : node.all (fun i => graph.expand 256 i == some d.callee.term) then
    return ⟨graph,node,parsed,same⟩
  else failure

-- The destination additionally fixes the complete waiting call and
-- its lexical environment. Each reduction path supplies its own subject.
structure Target (d : Declaration real raw source dag bodySource bodyDag) (after : String)
    extends Residual d after where
  n : Nat
  site : Demand.Focus
  fn : Raw
  handlers : Raw
  env : Layout
  subject : Raw
  tracked : graph.focus d.caller.header = some (n,site)
  reached : graph.expand 256 graph.root = some (closeLams n (Demand.plug site.frames site.reached))
  layoutAt : bodyLayout n (layout d.caller.state.globals) d.caller.state.goal = some env
  instanceOf : site.reached = .app (.app fn subject) handlers

def target (d : Declaration real raw source dag bodySource bodyDag) (after : String) :
    Option (Target d after) := do
  let dst ← residual d after
  let ⟨(n,site),tracked⟩ ← (dst.graph.focus d.caller.header).attach
  match shape : site.reached with
  | .app (.app fn subject) handlers =>
    let ⟨env,inside⟩ ← (bodyLayout n (layout d.caller.state.globals) d.caller.state.goal).attach
    if reached : dst.graph.expand 256 dst.graph.root =
        some (closeLams n (Demand.plug site.frames site.reached)) then
      return ⟨dst,n,site,fn,handlers,env,subject,tracked,reached,inside,shape⟩
    else failure
  | _ => failure

structure Window (d : Declaration real raw source dag bodySource bodyDag) (after : String)
    (input : Raw := d.caller.term) extends Target d after where
  front : List Raw
  rest : List Raw
  body : Raw
  before : input = closeLams n (Demand.plug (frames site fn handlers)
      (apps (.atom (objectKey d.slot)) (front ++ rest)))
  defn : d.callee.term = closeLams front.length body
  operands : ∃ vs, Inputs env front vs ∧ Stopped env (outerDepth d.callee.term) front rest
  value : subject = apps (instantiate front.reverse 0 body) rest

def window (d : Declaration real raw source dag bodySource bodyDag) (after : String)
    (input : Raw := d.caller.term) : Option (Window d after input) := do
  let dst ← target d after
  let ctx := frames dst.site dst.fn dst.handlers
  let call ← follow ctx (← strip dst.n input)
  let args := (Eliminators.spine call).2
  let fields := visiblePrefix dst.env (outerDepth d.callee.term) args
  let ⟨body,head⟩ ← (strip fields.1.length d.callee.term).attach
  guard (CoreReduct.fitsFields body fields.1 fields.2)
  if ok : input = closeLams dst.n (Demand.plug ctx (apps (.atom (objectKey d.slot)) args)) ∧
      dst.subject = apps (instantiate fields.1.reverse 0 body) fields.2 then
    have valid := visiblePrefix_ok dst.env (outerDepth d.callee.term) args
    return ⟨dst,fields.1,fields.2,body,
      by rw [← show args = fields.1 ++ fields.2 from valid.1]; exact ok.1,
      strip_exact head,valid.2,ok.2⟩
  else failure

end Delta

def observesDefinition (real raw source dag bodySource bodyDag after : String) : Bool :=
  match Delta.declaration real raw source dag bodySource bodyDag with
  | none => false
  | some d => (Delta.window d after).isSome

namespace Delta
variable {real raw source dag bodySource bodyDag after : String}
  {d : Declaration real raw source dag bodySource bodyDag}

def Declaration.install (d : Declaration real raw source dag bodySource bodyDag)
    (op : Operator) : Prefix :=
  let original := op.registry d.caller.header
  {original with body := fun key =>
    if key = objectKey d.slot then some d.callee.term else original.body key}

theorem Declaration.ordered (d : Declaration real raw source dag bodySource bodyDag)
    (op : Operator) : Eliminators.Earlier (d.install op) (objectKey d.slot) d.callee.term := by
  intro i hit
  have bound : i < objectKey d.slot := of_decide_eq_true (List.all_eq_true.mp d.prior (.global i) hit)
  have same : (d.install op).rank = (installed d.caller.header.data).rank := by cases op <;> rfl
  rw [same]
  simp [installed,objectKey] at bound ⊢
  split <;> omega

variable {input : Raw}

def Target.result (w : Target d after) :=
  closeLams w.n (Demand.plug w.site.frames w.site.reached)

theorem Target.rebuild (w : Target d after) :
    w.result = closeLams w.n (Demand.plug (frames w.site w.fn w.handlers) w.subject) := by
  rw [Target.result,w.instanceOf]
  simp [frames,Demand.plug,Demand.fill]

def Window.result (w : Window d after input) := w.toTarget.result

theorem Window.rebuild (w : Window d after input) :
    w.result = closeLams w.n (Demand.plug (frames w.site w.fn w.handlers)
      (apps (instantiate w.front.reverse 0 w.body) w.rest)) := by
  rw [Window.result,w.toTarget.rebuild,w.value]

private theorem through {s a b} (h : Forward s a b) (xs) :
    Forward s (apps a xs) (apps b xs) := by
  have step := Demand.map_forward h (xs.map Demand.arg).reverse
  rwa [Demand.plug_args,Demand.plug_args] at step

theorem Window.forward_at (w : Window d after input) {env : Prefix}
    (body : env.body (objectKey d.slot) = some d.callee.term) :
    Forward env input w.result := by
  have openHead : Forward env (.atom (objectKey d.slot)) d.callee.term := .delta body
  have first := through openHead (w.front ++ w.rest)
  have next := through ((CoreReduct.beta_parallel w.front w.body).2 env) w.rest
  conv => lhs; rw [w.before]
  rw [w.rebuild]
  apply close_forward
  apply Demand.map_forward
  apply Forward.trans first
  rw [w.defn]
  simpa [apps,List.foldl_append] using next

theorem Window.forward (w : Window d after input) (op : Operator) :
    Forward (d.install op) input w.result :=
  w.forward_at (by simp [Declaration.install])

-- The declaration may move to a different address. Any remaining
-- occurrence must resolve to the original registered source and body.
def Preserved (d : Declaration real raw source dag bodySource bodyDag) (w : Residual d after) : Prop :=
  match w.node with
  | none => ∀ j, w.graph.code j ≠ some (.global d.slot)
  | some k =>
    readDefinition d.caller.header d.name d.slot after = some (w.graph,k) ∧
    w.graph.expand 256 k = some d.callee.term ∧
    ∃ i, w.graph.code i = some (.global d.slot) ∧ 0 < k ∧ k < i ∧
      ∀ j, w.graph.code j = some (.global d.slot) → j = i

theorem Residual.preserved (w : Residual d after) : Preserved d w := by
  have found := w.parsed
  have same := w.matchesBody
  unfold Preserved
  cases node : w.node <;> rw [node] at found same
  · exact readResidual_absent found
  · have reg := readDefinition_iff.mpr found
    exact ⟨reg,by simpa using same,(readDefinition_unique reg).2⟩

theorem Target.installed (w : Target d after) {op : Operator}
    (reg : op.Registered d.caller.header w.graph) :
    (op.registry d.caller.header).elim (objectKey op.slot) = some (op.owner.family,op.mode) := by
  cases op with
  | simple _ _ => exact case_present d.caller.header.history.order reg.2
  | projected _ _ =>
    obtain ⟨bound,entry⟩ := residual_projection w.parsed reg.2.1
    exact (projected_registration_at bound entry).2

-- The registry, the exact lexical occurrence, the typed closed body
-- and its charge in the caller come from the same two openings.
def VerifiedAt (d : Declaration real raw source dag bodySource bodyDag) (w : Window d after input)
    (term : Proof) : Prop :=
  (∃ i, d.actual.code i = some (.global d.slot) ∧ 0 < d.node ∧ d.node < i ∧
    ∀ j, d.actual.code j = some (.global d.slot) → j = i) ∧
  Preserved d w.toResidual ∧
  MixedReduct.Definition d.caller.state.globals d.slot d.callee.term d.callee.proof.term ∧
  (∃ op : Operator, op.Registered d.caller.header w.graph ∧
    (d.install op).elim (objectKey op.slot) = some (op.owner.family,op.mode) ∧
    Eliminators.Earlier (d.install op) (objectKey d.slot) d.callee.term ∧
    Demand.Route d.caller.header w.graph w.site.frames ∧ op.Principal w.site.reached w.site.method ∧
    Forward (d.install op) input w.result) ∧
  ∃ vs out, Inputs w.env w.front vs ∧
    applyIn (specializeDefinition w.env.roles d.callee.proof.term vs w.rest) w.n
      (frames w.site w.fn w.handlers) term = some out ∧
    View [] w.result out ∧ Index.verify d.caller.state.globals d.caller.state.goal out ∧
    run (out.flow (Index.signature d.caller.state.globals)) = run d.caller.proof.flow

theorem Window.checkedAt (w : Window d after input) {p : Proof}
    (src : Represents d.caller.state.graph input p)
    (caller : Index.verify d.caller.state.globals d.caller.state.goal p)
    (paid : run (p.flow (Index.signature d.caller.state.globals)) = run d.caller.proof.flow)
    (body : Index.verify d.callee.state.globals d.callee.state.goal d.callee.proof.term) :
    VerifiedAt d w p := by
  have verified := caller
  simp only [Index.verify,Bool.and_eq_true] at verified
  have valid := d.checked verified.1.1.1.1 body
  obtain ⟨_,_,op,_,reg,path,_,fired⟩ := Graph.focus_some w.tracked
  refine ⟨(readDefinition_unique d.registered).2,w.preserved,valid,
    ⟨op,reg,w.installed reg,d.ordered op,path,fired.principal,w.forward op⟩,?_⟩
  obtain ⟨vs,read,_⟩ := w.operands
  rw [w.before] at src
  rw [w.defn] at valid
  obtain ⟨out,found,repr,ok,same⟩ :=
    verified_definition d.caller.model.1 valid w.layoutAt read src caller
  exact ⟨vs,out,read,found,by rwa [w.rebuild],ok,same.trans paid⟩

abbrev Verified (d : Declaration real raw source dag bodySource bodyDag) (w : Window d after) :=
  VerifiedAt d w d.caller.proof.term

theorem Window.checked (w : Window d after)
    (caller : Index.verify d.caller.state.globals d.caller.state.goal d.caller.proof.term)
    (body : Index.verify d.callee.state.globals d.callee.state.goal d.callee.proof.term) :
    Verified d w := by
  exact w.checkedAt (.source d.caller.expanded d.caller.proof.source) caller rfl body

end Delta

theorem observed_definition {real raw source dag bodySource bodyDag after tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true)
    (seen : observesDefinition real raw source dag bodySource bodyDag after = true) :
    ∃ d : Delta.Declaration real raw source dag bodySource bodyDag,
      ∃ w : Delta.Window d after, Delta.Verified d w := by
  unfold observesDefinition at seen
  split at seen <;> try contradiction
  rename_i d _
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp seen
  exact ⟨d,w,w.checked (d.caller.checked caller) (d.callee.checked body)⟩

#print axioms Delta.Declaration.closed
#print axioms Delta.Declaration.ordered
#print axioms Delta.Declaration.checked
#print axioms Delta.Residual.preserved
#print axioms Delta.Target.installed
#print axioms Delta.Window.forward
#print axioms observed_definition
end No.EventText
