import DefinitionHandler
import WeakHead

/- Open the actual inner method, compute its weak-head transitions
   and compare only their observations. The graphs in the trace do not
   provide the next term, any annotation, or a new evaluation context. -/
namespace No.EventText
open Index IndexEvents Usage MixedReduct
open Explicit (Raw)
open Eliminators (Forward Prefix)

namespace Weak

def Rule.label : Rule → String
  | .beta => "beta"
  | .delta _ => "delta"
  | .proj _ => "proj"

abbrev Observations := List (String × String)

end Weak

namespace Delta
open Weak

variable {real raw source dag bodySource bodyDag method after : String}
  {d : Declaration real raw source dag bodySource bodyDag}

def Declaration.library (d : Declaration real raw source dag bodySource bodyDag) : Library :=
  fun key => if key = d.slot then some (d.callee.term,d.callee.proof.term) else none

private theorem Declaration.availableAt (d : Declaration real raw source dag bodySource bodyDag)
    (caller : Index.verify d.caller.state.globals d.caller.state.goal d.caller.proof.term)
    (body : Index.verify d.callee.state.globals d.callee.state.goal d.callee.proof.term)
    (inner outer : Operator) :
    Weak.Installed d.library d.caller.state.globals (session d inner outer) := by
  intro slot value e hit
  simp [Declaration.library] at hit
  obtain ⟨rfl,rfl,rfl⟩ := hit
  simp only [Index.verify,Bool.and_eq_true] at caller
  exact ⟨by simp [session,Declaration.install],d.ordered outer,
    d.checked caller.1.1.1.1 body⟩

theorem Declaration.available (d : Declaration real raw source dag bodySource bodyDag)
    {tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true)
    (inner outer : Operator) :
    Weak.Installed d.library d.caller.state.globals (session d inner outer) :=
  d.availableAt (d.caller.checked caller) (d.callee.checked body) inner outer

-- Demand frames are stored outside first. The nearest subject
-- separates the waiting call from any operations on the result of
-- the inner method. Both sides are read from the original dispatch.
def Dispatch.pending (a : Dispatch d method) :=
  (a.site.frames.reverse.takeWhile Demand.outer).reverse

def Dispatch.waiting (a : Dispatch d method) :=
  (a.site.frames.reverse.dropWhile Demand.outer).reverse

theorem Dispatch.split (a : Dispatch d method) :
    a.site.frames = a.waiting ++ a.pending ∧ a.pending.all Demand.outer := by
  unfold waiting pending
  rw [← List.reverse_append,List.takeWhile_append_dropWhile,List.reverse_reverse]
  simp

theorem Dispatch.nearest {a : Dispatch d method} {site fn h rest} :
    a.waiting = frames site fn h ∧ a.pending = rest ↔
      a.site.frames = frames site fn h ++ rest ∧ rest.all Demand.outer := by
  constructor
  · rintro ⟨caller,rfl⟩
    rw [← caller]
    exact a.split
  · rintro ⟨eq,ok⟩
    have plain : ∀ f ∈ rest.reverse, Demand.outer f := by
      intro f hit
      exact List.all_eq_true.mp ok f (List.mem_reverse.mp hit)
    simp only [waiting,pending,eq,List.reverse_append,
      List.dropWhile_append_of_pos plain,List.takeWhile_append_of_pos plain]
    simp [frames,Demand.outer]

def Dispatch.input (a : Dispatch d method) := Demand.plug a.pending a.site.method

def Dispatch.see (a : Dispatch d method) (x : Raw) :=
  closeLams a.n (Demand.plug a.waiting x)

theorem Dispatch.restore (a : Dispatch d method) :
    a.see a.input = atSite a.n a.site := by
  simpa only [see,input,atSite,Demand.plug,id_eq,List.foldr_append] using
    congrArg (fun fs => closeLams a.n (Demand.plug fs a.site.method)) a.split.1.symm

-- A comparison is made against the newly computed term, including the
-- original untouched siblings. A surviving alias has the same body.
def Compares (a : Dispatch d method) (m : Move) (text : String × String) : Prop :=
  m.rule.label = text.1 ∧ ∃ r : Residual d text.2,
    Preserved d r ∧ r.graph.expand 256 r.graph.root = some (a.see m.result)

private def agrees (a : Dispatch d method) (m : Move) (text : String × String) : Bool :=
  (m.rule.label == text.1) &&
    match residual d text.2 with
    | none => false
    | some r => decide (r.graph.expand 256 r.graph.root = some (a.see m.result))

private def compareAll (a : Dispatch d method) : List Move → Observations → Bool
  | [],[] => true
  | m::ms,row::rows => agrees a m row && compareAll a ms rows
  | _,_ => false

def Recorded (a : Dispatch d method) (ms : List Move) (rows : Observations) : Prop :=
  ∀ (i : Nat) (m : Move), ms[i]? = some m → ∃ row, rows[i]? = some row ∧ Compares a m row

private theorem compared {a : Dispatch d method} {ms rows}
    (ok : compareAll a ms rows) : Recorded a ms rows := by
  induction ms generalizing rows with
  | nil => simp [Recorded]
  | cons m ms ih =>
    cases rows with
    | nil => contradiction
    | cons row rows =>
      obtain ⟨one,left⟩ := Bool.and_eq_true_iff.mp ok
      rintro (_|i) x hit
      · obtain rfl := Option.some.inj hit
        obtain ⟨label,same⟩ := Bool.and_eq_true_iff.mp one
        split at same <;> try contradiction
        rename_i r _
        exact ⟨row,rfl,eq_of_beq label,r,r.preserved,of_decide_eq_true same⟩
      · exact ih left i x hit

structure Path (d : Declaration real raw source dag bodySource bodyDag)
    (method after : String) (steps : Observations) where
  start : Dispatch d method
  stop : Target d after
  trace : List Move
  nonempty : 0 < steps.length
  depth : start.n = stop.n
  caller : start.waiting = frames stop.site stop.fn stop.handlers
  generated : runSteps d.library stop.env steps.length start.input = some trace
  agrees : Recorded start trace steps
  endAt : finish start.input trace = stop.subject
  terminal : step d.library stop.env stop.subject = none

-- Limit the number of intermediate graphs before evaluating the trace.
def path (d : Declaration real raw source dag bodySource bodyDag) (method after : String)
    (steps : Observations) : Option (Path d method after steps) := do
  if bounds : 0 < steps.length ∧ steps.length ≤ 256 then
    let start ← dispatch d method
    let stop ← target d after
    if fixed : start.n = stop.n ∧ start.waiting = frames stop.site stop.fn stop.handlers then
      let ⟨trace,generated⟩ ← (runSteps d.library stop.env steps.length start.input).attach
      if ok : finish start.input trace = stop.subject ∧
          (step d.library stop.env stop.subject).isNone ∧ compareAll start trace steps then
        return ⟨start,stop,trace,bounds.1,fixed.1,fixed.2,generated,compared ok.2.2,ok.1,
          Option.isNone_iff_eq_none.mp ok.2.1⟩
    failure
  else failure

end Delta

def observesWeak (real raw source dag bodySource bodyDag method : String)
    (steps : Weak.Observations) (after : String) : Bool :=
  match Delta.declaration real raw source dag bodySource bodyDag with
  | none => false
  | some d => (Delta.path d method after steps).isSome

#print axioms Delta.Declaration.available

namespace Delta
open Weak
variable {real raw source dag bodySource bodyDag method after : String}
  {d : Declaration real raw source dag bodySource bodyDag} {rows : Observations}

theorem Path.suspension (p : Path d method after rows) :
    p.start.site.frames = frames p.stop.site p.stop.fn p.stop.handlers ++ p.start.pending ∧
    p.start.pending.all Demand.outer ∧
    bodyLayout p.start.n (layout d.caller.state.globals) d.caller.state.goal = some p.stop.env :=
  ⟨(Dispatch.nearest.mp ⟨p.caller,rfl⟩).1,p.start.split.2,by rw [p.depth]; exact p.stop.layoutAt⟩

theorem Path.endpoint (p : Path d method after rows) :
    p.start.see (finish p.start.input p.trace) = p.stop.result := by
  rw [Dispatch.see,p.endAt,p.stop.rebuild,p.depth,p.caller]

theorem Path.unique (p : Path d method after rows) {k ms}
    (hit : runSteps d.library p.stop.env k p.start.input = some ms)
    (last : step d.library p.stop.env (finish p.start.input ms) = none) :
    k = rows.length ∧ ms = p.trace :=
  terminal_unique p.generated (by rw [p.endAt]; exact p.terminal) hit last

-- Neither the reported intermediate method nor the destination can
-- choose which suspended frames are consumed.
theorem Path.agree (p : Path d method after rows) {other next steps} (q : Path d other next steps) :
    p.start.waiting = q.start.waiting ∧ p.start.input = q.start.input ∧
    rows.length = steps.length ∧ p.trace = q.trace ∧ p.stop.result = q.stop.result := by
  obtain ⟨depth,site⟩ := Prod.mk.inj (Option.some.inj (p.start.demanded.symm.trans q.start.demanded))
  have context : p.start.waiting = q.start.waiting := by rw [Dispatch.waiting,Dispatch.waiting,site]
  have active : p.start.input = q.start.input := by simp only [Dispatch.input,Dispatch.pending,site]
  have env := p.suspension.2.2
  rw [depth] at env
  have shared := Option.some.inj (env.symm.trans q.suspension.2.2)
  have generated := p.generated
  rw [shared,active] at generated
  obtain ⟨size,trace⟩ := q.unique generated (by rw [← active,p.endAt,← shared]; exact p.terminal)
  refine ⟨context,active,size,trace,?_⟩
  rw [← p.endpoint,← q.endpoint,Dispatch.see,Dispatch.see,depth,context,active,trace]

def Path.CheckedAt (p : Path d method after rows) (registry : Prefix)
    (exact : Raw) (e : Proof) (front : List Move) (result : Raw) : Prop :=
  CaseReduction registry d.caller.term exact result ∧
  ∃ out, applyIn (applySteps front) p.start.n p.start.waiting e = some out ∧
    View [] result out ∧ Index.verify d.caller.state.globals d.caller.state.goal out ∧
    run (out.flow (Index.signature d.caller.state.globals)) = run d.caller.proof.flow

private theorem Path.check (p : Path d method after rows) {registry exact e}
    (known : Weak.Installed d.library d.caller.state.globals registry)
    (began : CaseReduction registry d.caller.term exact (atSite p.start.n p.start.site))
    (source : Represents d.caller.state.graph (atSite p.start.n p.start.site) e)
    (typed : Index.verify d.caller.state.globals d.caller.state.goal e)
    (paid : run (e.flow (Index.signature d.caller.state.globals)) = run d.caller.proof.flow)
    {front rest} (cut : p.trace = front ++ rest) :
    p.CheckedAt registry exact e front (p.start.see (finish p.start.input front)) := by
  rw [← p.start.restore] at began source
  have path := p.generated
  rw [cut,show rows.length = rows.length - 1 + 1 from by have := p.nonempty; omega] at path
  obtain ⟨taken,out,applied,view,ok,usage⟩ :=
    verified_prefix d.caller.model.1 p.suspension.2.2 known path source typed
  exact ⟨⟨began.1,.trans began.2 taken⟩,out,applied,view,ok,usage.trans paid⟩

-- The same dispatch derivation, caller context and registry govern all
-- intermediate terms and the terminal outer constructor application.
def Checked (d : Declaration real raw source dag bodySource bodyDag)
    (p : Path d method after rows) : Prop :=
  Preserved d p.stop.toResidual ∧
  ∃ (inner outer : Operator) (exact : Raw) (e : Proof),
    let registry := session d inner outer
    let initial := atSite p.start.n p.start.site
    Demanded d.caller.header d.caller.state.graph inner p.start.reached initial ∧
    CaseReduction registry d.caller.term exact initial ∧
    Weak.Installed d.library d.caller.state.globals registry ∧
    outer.Registered d.caller.header p.stop.graph ∧
    registry.elim (objectKey outer.slot) = some (outer.owner.family,outer.mode) ∧
    outer.Principal p.stop.site.reached p.stop.site.method ∧
    Represents d.caller.state.graph initial e ∧
    Index.verify d.caller.state.globals d.caller.state.goal e ∧
    (∀ front rest, p.trace = front ++ rest →
      p.CheckedAt registry exact e front (p.start.see (finish p.start.input front))) ∧
    p.CheckedAt registry exact e p.trace p.stop.result

theorem Dispatch.firedAt (a : Dispatch d method)
    (verified : Index.verify d.caller.state.globals d.caller.state.goal d.caller.proof.term) :
    ∃ op, Demanded d.caller.header d.caller.state.graph op a.reached (atSite a.n a.site) ∧
      ∃ e, Represents d.caller.state.graph (atSite a.n a.site) e ∧
        Index.verify d.caller.state.globals d.caller.state.goal e ∧
        run (e.flow (Index.signature d.caller.state.globals)) = run d.caller.proof.flow := by
  obtain ⟨_,expanded,op,t,reg,route,focus,visit⟩ := Graph.focus_some a.demanded
  have input := d.caller.model
  refine ⟨op,demand_at input.1 reg route focus expanded visit,?_⟩
  apply MixedReduct.preserve_under input.1 input.2 d.caller.proof.source verified expanded focus
  cases op with
  | simple _ _ => exact .simple reg.2 visit.visit.2
  | projected _ _ => exact .projected reg.2.1 reg.2.2 visit.visit.2

theorem Path.checkedAt (p : Path d method after rows)
    (caller : Index.verify d.caller.state.globals d.caller.state.goal d.caller.proof.term)
    (body : Index.verify d.callee.state.globals d.callee.state.goal d.callee.proof.term) :
    Checked d p := by
  obtain ⟨op,demand,e,src,ok,paid⟩ := p.start.firedAt caller
  obtain ⟨_,_,outer,_,reg,_,_,fired⟩ := Graph.focus_some p.stop.tracked
  have enabled : (session d op outer).elim (objectKey op.slot) =
      some (op.owner.family,op.mode) := by simp [session]
  obtain ⟨exact,start⟩ := demanded_at demand enabled
  have live : Weak.Installed d.library d.caller.state.globals (session d op outer) :=
    d.availableAt caller body op outer
  refine ⟨p.stop.preserved,op,outer,exact,e,demand,start,live,reg,
    p.stop.active demand.1 reg,fired.principal,src,ok,?_,?_⟩
  · exact fun _ _ cut => p.check live start src ok paid cut
  · rw [← p.endpoint]
    exact p.check live start src ok paid (List.append_nil _).symm

theorem Path.checked (p : Path d method after rows) {tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true) :
    Checked d p :=
  p.checkedAt (d.caller.checked caller) (d.callee.checked body)

end Delta

theorem observed_weak {real raw source dag bodySource bodyDag method steps after tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true)
    (seen : observesWeak real raw source dag bodySource bodyDag method steps after = true) :
    ∃ d : Delta.Declaration real raw source dag bodySource bodyDag,
      ∃ p : Delta.Path d method after steps, Delta.Checked d p := by
  unfold observesWeak at seen
  split at seen <;> try contradiction
  rename_i d _
  obtain ⟨p,_⟩ := Option.isSome_iff_exists.mp seen
  exact ⟨d,p,p.checked caller body⟩

#print axioms Delta.Dispatch.nearest
#print axioms Delta.Dispatch.restore
#print axioms Delta.Path.suspension
#print axioms Delta.Path.agree
#print axioms Delta.Path.endpoint
#print axioms Delta.Path.unique
#print axioms Delta.Path.checked
#print axioms observed_weak
end No.EventText
