import WeakCase

/- Carry a checked weak-head path to the next demanded case.
   The boundary supplies the opaque graph needed for annotation,
   never an event table or a replacement for the computed result. -/
namespace No.EventText.Delta
open Index IndexEvents Usage
open Explicit (Raw)
open Weak

variable {real raw source dag bodySource bodyDag method after shadow : String}
  {d : Declaration real raw source dag bodySource bodyDag} {rows : Observations}

-- The entire root, including the caller, must be the previous endpoint.
-- The same checked definition must occur in this intermediate graph.
structure Handoff (p : Path d method after rows) (shadow : String) where
  next : Declaration real after source shadow bodySource bodyDag
  same : next.actual = p.stop.graph
  payload : next.callee = d.callee
  name : next.name = d.name
  slot : next.slot = d.slot
  globals : next.caller.state.globals = d.caller.state.globals
  goal : next.caller.state.goal = d.caller.state.goal
  root : next.caller.term = p.stop.result
  nextAt : next.caller.state.graph.focus next.caller.header = some (p.stop.n,p.stop.site)
  checked : Index.verify next.caller.state.globals next.caller.state.goal next.caller.proof.term

def handoff (p : Path d method after rows) (shadow : String) : Option (Handoff p shadow) := do
  let ⟨i,node⟩ ← p.stop.node.attach
  let caller ← inputAt d.caller.header d.caller.parsed shadow
  if valid : caller.term = p.stop.result ∧
      caller.state.globals = d.caller.state.globals ∧ caller.state.goal = d.caller.state.goal ∧
      caller.state.graph.focus caller.header = some (p.stop.n,p.stop.site) ∧
      Index.verify caller.state.globals caller.state.goal caller.proof.term then
    let ⟨eq,globals,goal,focus,ok⟩ := valid
    have h := Option.some.inj (caller.parsed.symm.trans d.caller.parsed)
    return by
      have stored := p.stop.preserved
      unfold Preserved at stored
      rw [node] at stored
      let next : Declaration real after source shadow bodySource bodyDag :=
        { caller, callee := d.callee, name := d.name, slot := d.slot
          syntaxParts := d.syntaxParts, actual := p.stop.graph, node := i, tokens := d.tokens
          body := by rw [h]; exact d.body
          registered := by rw [h]; exact stored.1
          realCaller := by rw [eq]; exact p.stop.reached
          realBody := stored.2.1
          newest := by rw [h]; exact d.newest
          declared := by rw [globals]; exact d.declared
          signature := by rw [globals]; exact d.signature
          prior := d.prior }
      exact ⟨next,rfl,rfl,rfl,rfl,globals,goal,eq,focus,ok⟩
  else failure

variable {p : Path d method after rows}

theorem Handoff.resume (h : Handoff p shadow) {m} (start : Dispatch h.next m) :
    start.n = p.stop.n ∧ start.site = p.stop.site ∧
      start.reached = p.stop.result ∧ h.next.caller.term = start.reached := by
  obtain ⟨depth,site⟩ := Prod.mk.inj (Option.some.inj (start.demanded.symm.trans h.nextAt))
  refine ⟨depth,site,?_,?_⟩ <;> rw [Dispatch.reached,depth,site] <;> first | exact h.root | rfl

#print axioms Handoff.resume

-- A re-opened call may use different cell numbers. Reading the same
-- saturated head still selects the same family and reduction rule.
theorem Handoff.operator (h : Handoff p shadow) :
    let site := p.stop.site
    ∃ incoming outgoing : Operator,
      outgoing.Registered d.caller.header p.stop.graph ∧
      outgoing.Principal site.reached site.method ∧
      incoming.Registered h.next.caller.header h.next.caller.state.graph ∧
      incoming.Principal site.reached site.method ∧
      incoming.slot = outgoing.slot ∧
      (incoming.owner.family,incoming.mode) = (outgoing.owner.family,outgoing.mode) := by
  obtain ⟨_,_,outgoing,_,endAt,_,_,previous⟩ := Graph.focus_some p.stop.tracked
  obtain ⟨_,_,incoming,_,startAt,_,_,current⟩ := Graph.focus_some h.nextAt
  have endCall := previous.principal
  have startCall := current.principal
  refine ⟨incoming,outgoing,endAt,endCall,startAt,startCall,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,l,_⟩ := startCall
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩ := endCall
  have same := congrArg (fun t => (Eliminators.spine t).1) (l.symm.trans r)
  simp [Eliminators.spine,Eliminators.spine_apps,objectKey] at same
  have slot : incoming.slot = outgoing.slot := by omega
  have graph := h.next.caller.model.1
  have heads := Option.some.inj (h.next.caller.parsed.symm.trans d.caller.parsed)
  rw [heads] at graph startAt
  exact ⟨slot,p.stop.agreeWith graph startAt endAt slot⟩

-- Compare the proof transported through the entire previous path with
-- the annotation of the new input. Both are checked at the same goal.
theorem Handoff.verified (h : Handoff p shadow) (steps : Checked d p) :
    ∃ e, MixedReduct.View [] h.next.caller.term e ∧
      Index.verify h.next.caller.state.globals h.next.caller.state.goal e ∧
      run (e.flow (Index.signature h.next.caller.state.globals)) = run h.next.caller.proof.flow ∧
      run h.next.caller.proof.flow = run d.caller.proof.flow := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,_,view,typed,usage⟩ := steps
  have paid := (Index.verifiedIn typed).2
  have fresh := (Index.verifiedIn h.checked).2
  have charge : run h.next.caller.proof.flow = run d.caller.proof.flow :=
    (reusable fresh).trans ((reusable paid).symm.trans usage)
  refine ⟨e,?_,?_,?_,charge⟩
  · rw [h.root]; exact view
  · rw [h.globals,h.goal]; exact typed
  · rw [h.globals,charge]; exact usage

structure Leg where
  method : String
  steps : Observations
  after : String

structure Resume extends Leg where
  shadow : String

def cost (last : Leg) (steps : List Resume) :=
  (steps.map (fun r => r.steps.length)).sum + last.steps.length

-- One weak-head budget for the whole chain. Each nonempty path ends at
-- the exact case occurrence needed at the next dispatch.
def replay {raw dag : String} (d : Declaration real raw source dag bodySource bodyDag)
    (last : Leg) (budget : Nat) : List Resume → Bool
  | [] => decide (last.steps.length ≤ budget) &&
    (path d last.method last.after last.steps).isSome
  | part::later => decide (part.steps.length ≤ budget) &&
    match path d part.method part.after part.steps with
    | none => false
    | some p =>
      match handoff p part.shadow with
      | none => false
      | some q => replay q.next last (budget - part.steps.length) later

theorem replay_cost {steps last budget} (ok : replay d last budget steps) :
    steps.length + 1 ≤ cost last steps ∧ cost last steps ≤ budget := by
  induction steps generalizing raw dag d budget with
  | nil =>
    simp only [replay,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
    obtain ⟨bound,p,_⟩ := ok
    simpa [cost] using And.intro p.nonempty bound
  | cons part later ih =>
    rw [replay,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨bound,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i p _
    split at ok <;> try contradiction
    have below := ih ok
    have nonempty := p.nonempty
    simp only [cost,List.length_cons,List.map_cons,List.sum_cons] at below ⊢
    omega

variable {first firstDag : String}
  {root : Declaration real first source firstDag bodySource bodyDag}

structure AtRoot (root : Declaration real first source firstDag bodySource bodyDag)
    (d : Declaration real raw source dag bodySource bodyDag) : Prop where
  slot : d.slot = root.slot
  name : d.name = root.name
  body : d.callee = root.callee
  globals : d.caller.state.globals = root.caller.state.globals
  goal : d.caller.state.goal = root.caller.state.goal
  paid : run d.caller.proof.flow = run root.caller.proof.flow
  verified : Index.verify d.caller.state.globals d.caller.state.goal d.caller.proof.term

theorem AtRoot.extend (h : Handoff p shadow) (context : AtRoot root d) (steps : Checked d p) :
    AtRoot root h.next := by
  obtain ⟨_,_,_,_,paid⟩ := h.verified steps
  exact ⟨h.slot.trans context.slot,h.name.trans context.name,h.payload.trans context.body,
    h.globals.trans context.globals,h.goal.trans context.goal,paid.trans context.paid,h.checked⟩

inductive Chain (root : Declaration real first source firstDag bodySource bodyDag) (last : Leg) :
    {raw dag : String} → Declaration real raw source dag bodySource bodyDag → List Resume → Prop where
  | finish {raw dag} {d : Declaration real raw source dag bodySource bodyDag}
      (p : Path d last.method last.after last.steps) :
      AtRoot root d → Checked d p → Chain root last d []
  | next {raw dag} {d : Declaration real raw source dag bodySource bodyDag} {part : Resume} {later}
      (p : Path d part.method part.after part.steps) (h : Handoff p part.shadow) :
      AtRoot root d → Checked d p → Chain root last h.next later → Chain root last d (part::later)

theorem replay_checked {steps last budget} (same : AtRoot root d)
    (body : Index.verify root.callee.state.globals root.callee.state.goal root.callee.proof.term)
    (ok : replay d last budget steps) :
    Chain root last d steps := by
  induction steps generalizing raw dag d budget with
  | nil =>
    simp only [replay,Bool.and_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨_,p,_⟩ := ok
    exact .finish p same (p.checkedAt same.verified (by rw [same.body]; exact body))
  | cons part later ih =>
    rw [replay,Bool.and_eq_true] at ok
    obtain ⟨_,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i p _
    split at ok <;> try contradiction
    rename_i h _
    have checked := p.checkedAt same.verified (by rw [same.body]; exact body)
    exact .next p h same checked (ih (same.extend h checked) ok)

-- All prefixes of a resumed leg are typed in the original scope, and
-- every successful residual is the same as on the very first caller.
def Preserves (root : Declaration real first source firstDag bodySource bodyDag)
    (t : Raw) : Prop :=
  ∃ e, MixedReduct.View [] t e ∧ Index.verify root.caller.state.globals root.caller.state.goal e ∧
    run (e.flow (Index.signature root.caller.state.globals)) = run root.caller.proof.flow

theorem AtRoot.preserves (h : AtRoot root d) (ok : Checked d p) :
    (∀ front rest, p.trace = front ++ rest →
      Preserves root (p.start.see (finish p.start.input front))) ∧
      Preserves root p.stop.result := by
  obtain ⟨_,inner,outer,exact,e,_,_,_,_,_,_,_,_,through,last⟩ := ok
  have atPoint : ∀ {front t}, p.CheckedAt (session d inner outer) exact e front t →
      Preserves root t := by
    rintro _ _ ⟨_,_,_,view,valid,usage⟩
    exact ⟨_,view,by rwa [← h.globals,← h.goal],
      by rw [← h.globals,usage,h.paid]⟩
  exact ⟨fun _ _ cut => atPoint (through _ _ cut),atPoint last⟩

theorem Chain.endpoint {last steps} (ok : Chain root last d steps) :
    ∃ raw dag, ∃ e : Declaration real raw source dag bodySource bodyDag,
      ∃ p : Path e last.method last.after last.steps,
        AtRoot root e ∧ Checked e p ∧ Preserves root p.stop.result := by
  induction ok with
  | finish p same checked =>
    exact ⟨_,_,_,p,same,checked,(same.preserves checked).2⟩
  | next _ _ _ _ _ ih => exact ih

#print axioms Handoff.operator
#print axioms Handoff.verified
#print axioms replay_checked
#print axioms AtRoot.preserves
#print axioms Chain.endpoint
end No.EventText.Delta

namespace No.EventText
open Delta

def observesChain (real raw source dag bodySource bodyDag : String)
    (steps : List Resume) (last : Leg) : Bool :=
  (declaration real raw source dag bodySource bodyDag).any fun d => replay d last 256 steps

theorem chain_single {real raw source dag bodySource bodyDag} (leg : Leg) :
    observesChain real raw source dag bodySource bodyDag [] leg =
      observesWeak real raw source dag bodySource bodyDag leg.method leg.steps leg.after := by
  unfold observesChain observesWeak
  cases declaration real raw source dag bodySource bodyDag with
  | none => rfl
  | some d =>
    by_cases bound : leg.steps.length ≤ 256
    · simp [replay,bound]
    · simp [replay,path,bound]; rfl

theorem observed_chain {real raw source dag bodySource bodyDag steps last tape record bodyTape bodyRecord}
    (caller : EventProof.linkText dag source tape record = true)
    (body : EventProof.linkText bodyDag bodySource bodyTape bodyRecord = true)
    (ok : observesChain real raw source dag bodySource bodyDag steps last) :
    steps.length + 1 ≤ cost last steps ∧ cost last steps ≤ 256 ∧
      ∃ d : Declaration real raw source dag bodySource bodyDag,
        declaration real raw source dag bodySource bodyDag = some d ∧ Chain d last d steps := by
  simp only [observesChain,Option.any_eq_true] at ok
  obtain ⟨d,read,hit⟩ := ok
  obtain ⟨lower,upper⟩ := replay_cost hit
  exact ⟨lower,upper,d,read,replay_checked ⟨rfl,rfl,rfl,rfl,rfl,rfl,d.caller.checked caller⟩
    (d.callee.checked body) hit⟩

#print axioms chain_single
#print axioms observed_chain
end No.EventText
