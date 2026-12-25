import DefinitionCase

/- A case can select a defined method in the subject of another
   case. Follow the inner dispatch in the opaque caller and unfold
   exactly the selected occurrence under the original frames. -/
namespace No.EventText
open Index Usage
open Explicit (Raw)
open Eliminators (apps spine Forward Prefix)

namespace Delta
variable {real raw source dag bodySource bodyDag method after : String}
  {d : Declaration real raw source dag bodySource bodyDag}

deriving instance DecidableEq for Demand.Focus

-- Read the immediate dispatch before deciding which reductions
-- expose the definition, or which new call follows the method.
structure Dispatch (d : Declaration real raw source dag bodySource bodyDag)
    (method : String) where
  n : Nat
  site : Demand.Focus
  graph : Graph
  node : Nat
  demanded : d.caller.state.graph.focus d.caller.header = some (n,site)
  original : d.actual.focus d.caller.header = some (n,site)
  parsed : readDefinition d.caller.header d.name d.slot method = some (graph,node)
  payload : graph.expand 256 node = some d.callee.term
  observed : graph.expand 256 graph.root = some (atSite n site)

def dispatch (d : Declaration real raw source dag bodySource bodyDag)
    (method : String) : Option (Dispatch d method) := do
  let ⟨(n,site),hit⟩ ← (d.caller.state.graph.focus d.caller.header).attach
  let ⟨(g,i),parsed⟩ ← (readDefinition d.caller.header d.name d.slot method).attach
  if ok : d.actual.focus d.caller.header = some (n,site) ∧
      g.expand 256 i = some d.callee.term ∧ g.expand 256 g.root = some (atSite n site) then
    return ⟨n,site,g,i,hit,ok.1,parsed,ok.2.1,ok.2.2⟩
  else failure

structure Activation (d : Declaration real raw source dag bodySource bodyDag)
    (method after : String) extends Dispatch d method where
  next : Window d after (atSite n site selectMethod)
  projects : atSite n site ≠ atSite n site selectMethod
  depth : n = next.n
  context : site.frames = frames next.site next.fn next.handlers
  head : selectMethod site.method =
    apps (.atom (objectKey d.slot)) (next.front ++ next.rest)

def activation (d : Declaration real raw source dag bodySource bodyDag)
    (method after : String) : Option (Activation d method after) := do
  let start ← dispatch d method
  let chosen := atSite start.n start.site selectMethod
  let w ← window d after chosen
  if ok : atSite start.n start.site ≠ chosen ∧ start.n = w.n ∧
      start.site.frames = frames w.site w.fn w.handlers ∧
      selectMethod start.site.method = apps (.atom (objectKey d.slot)) (w.front ++ w.rest) then
    let ⟨pick,depth,context,head⟩ := ok
    return ⟨start,w,pick,depth,context,head⟩
  else failure

end Delta

def observesHandler (real raw source dag bodySource bodyDag method after : String) : Bool :=
  match Delta.declaration real raw source dag bodySource bodyDag with
  | none => false
  | some d => (Delta.activation d method after).isSome

namespace Delta
variable {real raw source dag bodySource bodyDag method after : String}
  {d : Declaration real raw source dag bodySource bodyDag}

def Dispatch.reached (a : Dispatch d method) :=
  closeLams a.n (Demand.plug a.site.frames a.site.reached)

theorem Dispatch.fired (a : Dispatch d method) {tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ op j, EventProof.interpret d.caller.header dag = some j ∧
      Demanded d.caller.header d.caller.state.graph op a.reached (atSite a.n a.site) ∧
      TypedReduct d.caller.state.graph j (atSite a.n a.site) := by
  obtain ⟨h,g,j,src,graph,built,_,run⟩ := linked_demand link
  cases Option.some.inj (src.symm.trans d.caller.parsed)
  cases Option.some.inj (graph.symm.trans d.caller.model.1)
  have first : d.caller.state.graph.demandStep d.caller.header =
      some (a.reached,atSite a.n a.site) := by rw [Graph.demandStep,a.demanded]; rfl
  obtain ⟨_,op,demand,_,typed⟩ := (run _ _).mp first
  exact ⟨op,j,built,demand,typed⟩

private theorem Activation.dispatch (a : Activation d method after) {tape record}
    (link : EventProof.linkText dag source tape record = true) :
    ∃ op j, EventProof.interpret d.caller.header dag = some j ∧
      Demanded d.caller.header d.caller.state.graph op a.reached (atSite a.n a.site) ∧
      SelectedAt d.caller.header d.caller.state.graph op a.reached
        (atSite a.n a.site) (atSite a.n a.site selectMethod) ∧
      TypedReduct d.caller.state.graph j (atSite a.n a.site selectMethod) := by
  obtain ⟨op,j,built,demand,typed⟩ := a.fired link
  have second : d.caller.state.graph.demandStep d.caller.header selectMethod =
      some (a.reached,atSite a.n a.site selectMethod) := by rw [Graph.demandStep,a.demanded]; rfl
  obtain ⟨picked,_,arm⟩ := demand.select d.caller.model.1 typed second a.projects
  exact ⟨op,j,built,demand,picked,arm⟩

-- Install both witnessed operators and the single checked definition
-- together. A repeated projected slot must refer to the same source
-- family and mode even when the graph address has changed.
def session (d : Declaration real raw source dag bodySource bodyDag)
    (inner outer : Operator) : Prefix :=
  let original := d.install outer
  {original with elim := fun key =>
    if key = objectKey inner.slot then some (inner.owner.family,inner.mode)
    else original.elim key}

theorem session_prior {inner outer : Operator} {key entry}
    (reg : inner.Registered d.caller.header d.caller.state.graph)
    (old : (installed d.caller.header.data).elim key = some entry) :
    (session d inner outer).elim key = some entry := by
  simp only [session]
  split
  · rename_i hit
    subst key
    cases inner with
    | simple => exact (case_present d.caller.header.history.order reg.2).symm.trans old
    | projected =>
      have fresh := (projected_registration d.caller.model.1 reg.2.1).1
      exact Option.noConfusion (fresh.symm.trans old)
  · cases outer with
    | simple => exact old
    | projected => exact projected_prior _ old

theorem Target.agreeWith (w : Target d after) {graph text}
    (reads : readGraph d.caller.header text = some graph)
    {first second : Operator} (inner : first.Registered d.caller.header graph)
    (outer : second.Registered d.caller.header w.graph) (same : first.slot = second.slot) :
    (first.owner.family,first.mode) = (second.owner.family,second.mode) := by
  have reg := (Operator.registration reads inner).2
  have next := w.installed outer
  cases first with
  | simple =>
    cases second with
    | simple =>
      rw [same] at reg
      exact Option.some.inj (reg.symm.trans next)
    | projected =>
      obtain ⟨bound,entry⟩ := residual_projection w.parsed outer.2.1
      have absent := (projected_registration_at bound entry).1
      rw [same] at reg
      exact Option.noConfusion (absent.symm.trans reg)
  | projected =>
    cases second with
    | simple =>
      have absent := (projected_registration reads inner.2.1).1
      rw [← same] at next
      exact Option.noConfusion (absent.symm.trans next)
    | projected =>
      cases same_residual_projection reads inner.2.1 w.parsed outer.2.1 same
      rfl

theorem Target.agree (w : Target d after)
    {first second : Operator} (inner : first.Registered d.caller.header d.caller.state.graph)
    (outer : second.Registered d.caller.header w.graph) (same : first.slot = second.slot) :
    (first.owner.family,first.mode) = (second.owner.family,second.mode) :=
  w.agreeWith d.caller.model.1 inner outer same

theorem Target.active (w : Target d after)
    {first second : Operator} (inner : first.Registered d.caller.header d.caller.state.graph)
    (outer : second.Registered d.caller.header w.graph) :
    (session d first second).elim (objectKey second.slot) =
      some (second.owner.family,second.mode) := by
  simp only [session]
  split
  · rename_i eq
    exact congrArg some (w.agree inner outer (by unfold objectKey at eq; omega))
  · exact w.installed outer

#print axioms session_prior

theorem demanded_at {op : Operator} {mid method : Raw} {env : Prefix}
    (demand : Demanded d.caller.header d.caller.state.graph op mid method)
    (active : env.elim (objectKey op.slot) = some (op.owner.family,op.mode)) :
    ∃ exact, CaseReduction env d.caller.term exact method := by
  obtain ⟨_,_,_,n,fs,_,_,call,_,_,_,origin,exp,rfl,rfl,visit,_⟩ := demand
  have started : Forward env d.caller.term (closeLams n (Demand.plug fs call)) := by
    rw [Option.some.inj (d.caller.expanded.symm.trans exp)]
    exact close_forward (.trans (origin.forward env) (Demand.map_forward (visit.forward env) fs)) n
  have enabled := Operator.fire_iff.mpr visit.principal
  rw [Operator.fire_eq] at enabled
  obtain ⟨exact,step⟩ := converted_forward active enabled
  obtain ⟨⟨target,left,right⟩,method⟩ := (Demand.reduction step fs).close n
  exact ⟨_,⟨_,.trans started left,right⟩,method⟩

private theorem selected_at {op : Operator} {mid immediate chosen}
    (pick : SelectedAt d.caller.header d.caller.state.graph op mid immediate chosen)
    (env : Prefix) : Forward env immediate chosen := by
  obtain ⟨n,fs,t,arm,_,_,_,_,_,_,_,_,rfl,rfl,selected,_⟩ := pick
  apply close_forward
  apply Demand.map_forward
  have fields := Demand.map_forward (selected.forward env) ((spine t).2.map Demand.arg).reverse
  rwa [Demand.plug_args,Demand.plug_args,Eliminators.spine_eq] at fields

-- The intermediate graph still refers to the same source definition.
-- It can have fresh node numbers and needs no independent typing claim.
def Activated (d : Declaration real raw source dag bodySource bodyDag)
    (a : Activation d method after) : Prop :=
  (∃ i, a.graph.code i = some (.global d.slot) ∧ 0 < a.node ∧ a.node < i ∧
    ∀ j, a.graph.code j = some (.global d.slot) → j = i) ∧
  ∃ (inner outer : Operator) (proof : Proof) (exact : Raw),
    let env := session d inner outer
    let initial := atSite a.n a.site
    let chosen := atSite a.n a.site selectMethod
    Demanded d.caller.header d.caller.state.graph inner a.reached initial ∧
    SelectedAt d.caller.header d.caller.state.graph inner a.reached initial chosen ∧
    MixedReduct.Represents d.caller.state.graph chosen proof ∧
    Index.verify d.caller.state.globals d.caller.state.goal proof ∧
    run (proof.flow (Index.signature d.caller.state.globals)) = run d.caller.proof.flow ∧
    VerifiedAt d a.next proof ∧
    outer.Registered d.caller.header a.next.graph ∧
    outer.Principal a.next.site.reached a.next.site.method ∧
    env.elim (objectKey inner.slot) = some (inner.owner.family,inner.mode) ∧
    env.elim (objectKey outer.slot) = some (outer.owner.family,outer.mode) ∧
    env.body (objectKey d.slot) = some d.callee.term ∧
    Eliminators.Earlier env (objectKey d.slot) d.callee.term ∧
    CaseReduction env d.caller.term exact initial ∧ Forward env initial chosen ∧
    Forward env chosen a.next.result ∧ CaseReduction env d.caller.term exact a.next.result

theorem Activation.checked (a : Activation d method after) {tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true) :
    Activated d a := by
  obtain ⟨op,j,built,demand,picked,typed⟩ := a.dispatch caller
  obtain ⟨_,rfl⟩ := d.caller.interpreted built
  obtain ⟨proof,input,ok,paid⟩ := typed
  have verified := a.next.checkedAt input ok paid (d.callee.checked body)
  obtain ⟨outer,reg,_,_,_,principal,_⟩ := verified.2.2.2.1
  have enabled : (session d op outer).elim (objectKey op.slot) =
      some (op.owner.family,op.mode) := by simp [session]
  have bound : (session d op outer).body (objectKey d.slot) = some d.callee.term := by
    simp [session,Declaration.install]
  obtain ⟨exact,first⟩ := demanded_at demand enabled
  have arm := selected_at picked (session d op outer)
  have last := a.next.forward_at bound
  exact ⟨(readDefinition_unique a.parsed).2,op,outer,proof,exact,demand,picked,input,ok,paid,verified,
    reg,principal,enabled,a.next.active demand.1 reg,bound,d.ordered outer,first,arm,last,
    ⟨first.1,.trans first.2 (.trans arm last)⟩⟩

end Delta

theorem observed_handler {real raw source dag bodySource bodyDag method after tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true)
    (seen : observesHandler real raw source dag bodySource bodyDag method after = true) :
    ∃ d : Delta.Declaration real raw source dag bodySource bodyDag,
      ∃ a : Delta.Activation d method after, Delta.Activated d a := by
  unfold observesHandler at seen
  split at seen <;> try contradiction
  rename_i d _
  obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp seen
  exact ⟨d,a,a.checked caller body⟩

#print axioms Delta.Dispatch.fired
#print axioms Delta.Target.active
#print axioms Delta.demanded_at
#print axioms Delta.Activation.checked
#print axioms observed_handler
end No.EventText
