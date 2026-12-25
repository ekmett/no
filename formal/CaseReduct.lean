import GraphOperand
import CaseReplay
import CoreReduct
import DemandPath

namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (apps refs Ref)

variable {g : Graph} {Γ : Context} {h : Header} {dag : String} {k n slot : Nat}
  {r a b : Ty} {f f' x y z : Raw} {u : Flow}

attribute [local simp] Context.motives Context.types Context.indices

-- A demanded path starts at an actual checked graph node. Rebuilding
-- its surrounding syntax requires evidence but no new graph addresses.
private def Moves (g : Graph) (Γ : Context) (x y : Raw) :=
  ∀ {r u}, Node g Γ x r u → ∃ v, Typed g Γ y r v ∧ Simulates u v

private theorem Moves.same (x : Raw) : Moves g Γ x x := by
  rintro r u ⟨_,_,_,raw,read,ok,fit,rfl⟩
  exact ⟨_,⟨_,.source raw read,ok,fit,rfl⟩,Simulates.refl _⟩

private theorem Moves.select (step : Moves g Γ y z)
    (graph : readGraph h dag = some g) (pick : Selection x y) : Moves g Γ x z := by
  intro r u node
  obtain ⟨_,selected,used⟩ := node.select graph pick
  obtain ⟨_,rebuilt,tail⟩ := step selected
  exact ⟨_,rebuilt,used.trans tail⟩

-- An unchanged operand retains its original read, grade and scope.
private theorem Edge.attach {charge : Flow → Flow} (edge : Edge g Γ a x b charge)
    (typed : Typed g Γ f a u) : Typed g Γ (.app f x) b (charge u) := by
  obtain ⟨_,src,ok,fit,rfl⟩ := typed
  cases edge with
  | app arg dom =>
    obtain ⟨_,_,_,exp,read,valid,scope,rfl⟩ := arg
    exact ⟨_,.app src (.source exp read),Bool.and_eq_true_iff.mpr ⟨ok,valid⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dom,fit⟩,scope⟩,rfl⟩
  | atNat exp ix body scope =>
    exact ⟨_,.atNat src exp ix,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,fit⟩,scope⟩,rfl⟩
  | atTy exp ty body scope =>
    exact ⟨_,.atTy src exp ty,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,scope⟩,fit⟩,rfl⟩
  | atMotive link exp motive arity body scope =>
    exact ⟨_,.atMotive src link exp motive,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,arity⟩,ok⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,scope⟩,fit⟩,rfl⟩

private theorem Moves.arg (graph : readGraph h dag = some g)
    (step : Moves g Γ f f') (hit : Ref.global (objectKey slot) ∈ refs 0 f) (x : Raw) :
    Moves g Γ (.app f x) (.app f' x) := by
  intro r u node
  obtain ⟨_,_,_,fn,edge,rfl⟩ := node.application graph (List.mem_append_left _ hit)
  obtain ⟨_,out,used⟩ := step fn
  exact ⟨_,edge.attach out,edge.retain used⟩

private theorem Moves.head {xs} (graph : readGraph h dag = some g)
    (path : HeadPath slot f xs) : Moves g Γ f (apps (.atom (objectKey slot)) xs) := by
  induction path with
  | atom pick => exact Moves.select (Moves.same _) graph pick
  | app pick prior ih =>
    rw [apps,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact Moves.select (Moves.arg graph ih (prior.refs 0) _) graph pick

-- A subject can change alongside its function. Only the term edge
-- can contain the operator. The function still pays its charge first.
private theorem Moves.subject (graph : readGraph h dag = some g)
    (fn : Moves g Γ f f') (step : Moves g Γ x y)
    (hit : Ref.global (objectKey slot) ∈ refs 0 x) :
    Moves g Γ (.app f x) (.app f' y) := by
  intro r u node
  obtain ⟨_,_,_,head,edge,rfl⟩ := node.application graph (List.mem_append_right _ hit)
  obtain ⟨_,next,used⟩ := fn head
  cases edge with
  | app arg dom =>
    obtain ⟨_,src,ok,fit,rfl⟩ := next
    obtain ⟨_,⟨_,rep,valid,scope,rfl⟩,tail⟩ := step arg
    exact ⟨_,⟨_,.app src rep,Bool.and_eq_true_iff.mpr ⟨ok,valid⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dom,fit⟩,scope⟩,rfl⟩,
      Simulates.trans (used.after _) (tail.argument _ _)⟩
  | atNat exp arg =>
    obtain ⟨_,ix,_⟩ := Option.bind_eq_some_iff.mp arg
    exact (expanded_index graph ix exp hit).elim
  | atTy exp arg =>
    obtain ⟨_,ty,_⟩ := Option.bind_eq_some_iff.mp arg
    exact (expanded_type graph ty exp hit).elim
  | atMotive _ exp arg => exact (expanded_motive graph arg exp hit).elim

private theorem Moves.frame (graph : readGraph h dag = some g)
    (step : Moves g Γ x y) (hit : Ref.global (objectKey slot) ∈ refs 0 x) (frame : Demand) :
    Moves g Γ (frame.fill x) (frame.fill y) := by
  cases frame with
  | arg operand => exact Moves.arg graph step hit operand
  | subject fn => exact Moves.subject graph (Moves.same fn) step hit
  | proj side =>
    intro r u node
    obtain ⟨_,sibling,operand⟩ := Node.project graph node
    obtain ⟨_,⟨_,src,checked,scope,rfl⟩,used⟩ := step operand
    cases side
    · exact ⟨_,⟨_,.snd src,checked,Bool.and_eq_true_iff.mpr ⟨sibling,scope⟩,rfl⟩,used⟩
    · exact ⟨_,⟨_,.fst src,checked,Bool.and_eq_true_iff.mpr ⟨sibling,scope⟩,rfl⟩,used⟩
  | cases l r =>
    rintro target u ⟨fuel,_,_,raw,read,ok,fit,rfl⟩
    cases fuel with
    | zero => contradiction
    | succ n =>
      obtain ⟨i,sub,j,k,code,left,right⟩ := Demand.expose (.cases l r) hit raw
      cases read
      case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
      all_goals simp only [code,Option.some.injEq,CheckEvents.Node.cases.injEq,reduceCtorEq] at *
      case cases ss sl sr eq =>
        obtain ⟨rfl,rfl,rfl⟩ := eq
        simp only [Index.check,Bool.and_eq_true] at ok
        simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
        obtain ⟨_,⟨_,rep,typed,scope,rfl⟩,used⟩ :=
          step ⟨_,_,_,sub,ss,ok.1.1,fit.1.1.2,rfl⟩
        refine ⟨_,⟨_,.cases rep (.source left sl) (.source right sr),
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨typed,ok.1.2⟩,ok.2⟩,?_,rfl⟩,used.after _⟩
        simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true]
        exact ⟨⟨⟨fit.1.1.1,scope⟩,fit.1.2⟩,fit.2⟩

private theorem Moves.through {raw fs} (graph : readGraph h dag = some g)
    (path : Demand.Path raw fs x) (hit : Ref.global (objectKey slot) ∈ refs 0 x)
    (step : Moves g Γ x y) : Moves g Γ raw (Demand.plug fs y) := by
  induction path with
  | here => exact step
  | pick sel _ ih => exact Moves.select (ih hit step) graph sel
  | frame f tail ih => exact Moves.frame graph (ih hit step) (tail.occurs hit) f
  | subject head tail ih =>
    exact Moves.subject graph (Moves.head graph head) (ih hit step) (tail.occurs hit)

-- Descend with the actual body and result type of each checked lambda.
-- A successful run includes a consumed slot for each freshly bound
-- linear object or index. Preserve this when rebuilding the binder.
private theorem lift_step {e fuel raw lhs rhs fs}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e) (typed : Index.check Γ.objects r e)
    (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some (closeLams n raw))
    (path : Demand.Path raw fs lhs) (done : Fired h g lhs rhs) :
    ∃ out, Evidence g Γ.roles (closeLams n (Demand.plug fs rhs)) out ∧ Index.check Γ.objects r out ∧
      Γ.fitsTerm out ∧ Simulates (e.flow Γ.grades) (out.flow Γ.grades) := by
  induction n generalizing Γ k r e fuel with
  | zero =>
    have step : Moves g Γ lhs rhs := by
      rintro _ _ ⟨_,_,_,raw,src,ok,scope,rfl⟩
      exact at_node graph globals src ok scope raw done
    obtain ⟨_,hit⟩ := done.occurs []
    have node : Node g Γ raw r (e.flow Γ.grades) := ⟨_,_,_,expanded,source,typed,fit,rfl⟩
    obtain ⟨_,⟨_,src,ok,scope,rfl⟩,same⟩ := Moves.through graph path hit step node
    exact ⟨_,src,ok,scope,same⟩
  | succ n ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨i,code,sub⟩ := Graph.expand_lam expanded
      cases source
      case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
      all_goals simp [code] at *
      all_goals subst_vars
      all_goals cases r <;> simp [Index.check] at typed
      all_goals simp only [Context.fitsTerm,Proof.fitsIn] at fit
      case lam.arr =>
        rename_i body q a b
        obtain ⟨rfl,typed⟩ := typed
        obtain ⟨out,src,yes,valid,used⟩ :=
          ih (globals.obj _ a) body typed
            (by simpa [Context.fitsTerm,obj] using fit) sub
        refine ⟨.lam _ out,.lam src,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,yes⟩,
          ?_,used.scope _⟩
        simpa [Context.fitsTerm,obj,Proof.fitsIn] using valid
      case intro.pi =>
        rename_i body q b
        obtain ⟨rfl,typed⟩ := typed
        obtain ⟨out,src,yes,valid,used⟩ :=
          ih (globals.enter .index (by decide) _ Nat.succ id id) body typed
            (by simpa [Context.fitsTerm,enter] using fit) sub
        refine ⟨.intro _ out,.intro src,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,yes⟩,
          ?_,used.scope _⟩
        simpa [Context.fitsTerm,enter,Proof.fitsIn] using valid
      case introTy.allTy =>
        rename_i body b
        obtain ⟨out,src,yes,valid,used⟩ :=
          ih (globals.enter .typeVar (by decide) .zero id Nat.succ id) body typed
            (by simpa [Context.fitsTerm,enter] using fit) sub
        refine ⟨.introTy out,.introTy src,yes,?_,used⟩
        simpa [Context.fitsTerm,enter,Proof.fitsIn] using valid
      case introMotive.allMotive =>
        rename_i body arity b
        obtain ⟨out,src,yes,valid,used⟩ :=
          ih (globals.enter .motive (by decide) .zero id id Nat.succ) body typed
            (by simpa [Context.fitsTerm,enter] using fit) sub
        refine ⟨.introMotive out,.introMotive src,yes,?_,used⟩
        simpa [Context.fitsTerm,enter,Proof.fitsIn] using valid

theorem preserve_under {s e raw lhs rhs fs}
    (graph : readGraph h dag = some g)
    (head : IndexEvents.model h g = some s)
    (source : IndexEvents.Reads g [] g.root e)
    (ok : Index.verify s.globals s.goal e)
    (expanded : g.expand 256 g.root = some (closeLams n raw))
    (path : Demand.Path raw fs lhs) (done : Fired h g lhs rhs) :
    ∃ t, Represents g (closeLams n (Demand.plug fs rhs)) t ∧ Index.verify s.globals s.goal t ∧
      run (t.flow (Index.signature s.globals)) = run (e.flow (Index.signature s.globals)) := by
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨scope,fit⟩,typed⟩,used⟩ := ok
  obtain ⟨out,src,valid,fits,sim⟩ :=
    lift_step graph (available head) source typed fit expanded path done
  refine ⟨out,src,?_,sim.run_eq used⟩
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨scope,fits⟩,valid⟩,sim used⟩

#print axioms preserve_under
end No.EventText.MixedReduct

namespace No.EventText
open Explicit (Raw)
open Usage

-- The graph being checked is the source of the handler and all arguments.
-- Only projections and applications are new. Outer lambdas are retained,
-- with no beta or projection step on the selected method.
def TypedReduct (g : Graph) (j : EventProof.Judgment) (rhs : Raw) : Prop :=
  match j with
  | .core s _ p _ =>
    ∃ t, CoreReduct.Represents s g rhs t ∧
      Quantitative.verify s.globals (List.replicate s.globals.length .many) s.target.ty t [] =
        some [] ∧
      run (Quantitative.flow (List.replicate s.globals.length .many) s.target.ty t) = run p.flow
  | .indexed (s:=s) p _ =>
    ∃ t, MixedReduct.Represents g rhs t ∧ Index.verify s.globals s.goal t ∧
      run (t.flow (Index.signature s.globals)) = run p.flow

theorem typed_registered {h dag g j n raw lhs rhs fs} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (expanded : g.expand 256 g.root = some (closeLams n raw))
    (path : Demand.Path raw fs lhs) (done : MixedReduct.Fired h g lhs rhs) : TypedReduct g j (closeLams n (Demand.plug fs rhs)) := by
  simp [EventProof.interpret,graph,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,interpreted⟩ := built
  split at interpreted <;> simp [Option.bind_eq_some_iff] at interpreted
  · obtain ⟨s,model,p,_,rfl⟩ := interpreted
    obtain ⟨read,verified,_⟩ := valid
    have same : s.graph = g := by
      simp [IndexEvents.model,Option.bind_eq_some_iff] at model
      obtain ⟨_,_,_,rfl⟩ := model
      rfl
    rw [same] at read
    exact MixedReduct.preserve_under graph model read verified expanded path done
  · obtain ⟨s,head,p,_,rfl⟩ := interpreted
    obtain ⟨read,verified,_⟩ := valid
    cases done with
    | simple mem fired => exact CoreReduct.preserve_under head mem read verified expanded path fired
    | projected hit _ _ => grind [read_projection_indexed]

theorem typed_under {h dag g j d n lhs rhs fs} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (mem : d ∈ h.data) (expanded : g.expand 256 g.root = some (closeLams n (Demand.plug fs lhs)))
    (done : d.fire lhs = some rhs) : TypedReduct g j (closeLams n (Demand.plug fs rhs)) :=
  typed_registered graph built valid expanded (.plain _ _) (.simple mem (CaseVisit.direct done))

theorem typed_projected {h dag g j i p n fs lhs rhs}
    (graph : readGraph h dag = some g) (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (hit : g.projection i = some p) (mode : p.mode ∈ indexedModes)
    (expanded : g.expand 256 g.root = some (closeLams n (Demand.plug fs lhs)))
    (done : p.fire lhs = some rhs) : TypedReduct g j (closeLams n (Demand.plug fs rhs)) :=
  typed_registered graph built valid expanded (.plain _ _) (.projected hit mode (CaseVisit.direct done))

#print axioms typed_projected

private theorem typed_case {h dag g j d rhs} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (mem : d ∈ h.data) (found : g.caseStep d = some rhs) : TypedReduct g j rhs := by
  obtain ⟨_,expanded,done⟩ := Option.bind_eq_some_iff.mp found
  exact typed_under (n:=0) (fs:=[]) graph built valid mem expanded done

theorem linked_case_reduct {dag source tape record}
    (ok : EventProof.linkText dag source tape record = true) :
    ∃ h g j, header source = some h ∧ readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ TextRecord.decodePlan tape = some (j.tape dag) ∧
      j.valid ∧ ∀ d ∈ h.data, CaseRoot g d → d ∈ selected h g ∧
        ∃ rhs, g.caseStep d = some rhs ∧ CaseAt h g d rhs ∧
          CaseFlow.Reduces h g d j.flow rhs ∧ TypedReduct g j rhs := by
  obtain ⟨h,g,j,src,graph,built,decode,valid,reduces⟩ := linked_case_flow ok
  refine ⟨h,g,j,src,graph,built,decode,valid,?_⟩
  intro d mem ready
  obtain ⟨sel,rhs,found,step,flow⟩ := reduces d mem ready
  exact ⟨sel,rhs,found,step,flow,typed_case graph built valid mem found⟩

theorem observed_reduct {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observes source dag after = true) :
    ∃ h g j d r rhs, header source = some h ∧ readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ d ∈ h.data ∧
      readGraph h after = some r ∧ r.expand 256 r.root = some rhs ∧
      CaseAt h g d rhs ∧ CaseFlow.Reduces h g d j.flow rhs ∧ TypedReduct g j rhs := by
  obtain ⟨h,g,j,d,r,rhs,src,graph,built,valid,mem,output,exactRhs,found,step,flow⟩ :=
    observed_case link seen
  exact ⟨h,g,j,d,r,rhs,src,graph,built,valid,mem,output,exactRhs,step,flow,
    typed_case graph built valid mem found⟩

-- Replayed rows suffice even without generating an arithmetic record.
theorem witnessed_under {h dag s rows inputs}
    (decoded : IndexEvents.statement h dag = some s)
    (accepted : IndexEvents.witness s rows = some inputs) :
    ∃ p, IndexEvents.program s = some p ∧ Index.verify s.globals s.goal p.term ∧
      ∀ {n raw lhs rhs fs},
        s.graph.expand 256 s.graph.root = some (closeLams n raw) →
        Demand.Path raw fs lhs → MixedReduct.Fired h s.graph lhs rhs →
        ∃ t, MixedReduct.Represents s.graph (closeLams n (Demand.plug fs rhs)) t ∧ Index.verify s.globals s.goal t ∧
          run (t.flow (Index.signature s.globals)) = run p.flow := by
  obtain ⟨p,built,_⟩ := IndexEvents.canonical_reading decoded accepted
  have verified := IndexEvents.replay_verified decoded accepted built
  obtain ⟨g,graph,model⟩ := Option.bind_eq_some_iff.mp decoded
  have same : s.graph = g := by
    simp [IndexEvents.model,Option.bind_eq_some_iff] at model
    obtain ⟨_,_,_,rfl⟩ := model
    rfl
  subst g
  exact ⟨p,built,verified,fun exp => MixedReduct.preserve_under graph model p.source verified exp⟩

theorem witnessed_case_reduct {h dag s rows inputs}
    (decoded : IndexEvents.statement h dag = some s)
    (accepted : IndexEvents.witness s rows = some inputs) :
    ∃ p, IndexEvents.program s = some p ∧ Index.verify s.globals s.goal p.term ∧
      ∀ d ∈ h.data, CaseRoot s.graph d → ∃ rhs,
        s.graph.caseStep d = some rhs ∧ CaseAt h s.graph d rhs ∧
          ∃ t, MixedReduct.Represents s.graph rhs t ∧ Index.verify s.globals s.goal t ∧
            run (t.flow (Index.signature s.globals)) = run p.flow := by
  obtain ⟨p,built,verified,under⟩ := witnessed_under decoded accepted
  refine ⟨p,built,verified,?_⟩
  intro d mem ready
  obtain ⟨rhs,found⟩ := ready.progress
  have step := Graph.case_at mem found
  obtain ⟨_,exp,done⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨rhs,found,step,under (n:=0) (fs:=[]) exp .here (.simple mem (CaseVisit.direct done))⟩

#print axioms typed_under
#print axioms linked_case_reduct
#print axioms observed_reduct
#print axioms witnessed_under
#print axioms witnessed_case_reduct
end No.EventText
