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
