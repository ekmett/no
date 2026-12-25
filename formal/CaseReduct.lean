import GraphOperand
import CaseReplay
import CoreReduct

namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)

variable {g : Graph} {Γ : Context} {h : Header} {dag : String} {k n : Nat}
  {r : Ty}

-- The function has already been checked. Retain its charge and
-- preserve the argument's run at the grade selected by that function.
private theorem argument {x y : Flow} (step : Simulates x y) (q : Kernel.Grade) (f : Flow) :
    Simulates (.seq f (Quantitative.arg q x)) (.seq f (Quantitative.arg q y)) := by
  intro b r ok
  obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp ok
  refine Option.bind_eq_some_iff.mpr ⟨mid,left,?_⟩
  cases q with
  | zero => exact right
  | one => exact step right
  | many =>
    simp [Quantitative.arg,run] at right ⊢
    exact ⟨step right.1,right.2⟩

attribute [local simp] Context.motives Context.types Context.indices

-- A successful read fixes the elimination form, including whether an
-- application is a term, an index, a type, or a motive specialization.
private theorem through {e fuel lhs rhs fs}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e) (typed : Index.check Γ.objects r e)
    (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some (Demand.plug fs lhs)) (done : Fired h g lhs rhs) :
    ∃ out, Evidence g Γ.roles (Demand.plug fs rhs) out ∧ Index.check Γ.objects r out ∧
      Γ.fitsTerm out ∧ Simulates (e.flow Γ.grades) (out.flow Γ.grades) := by
  induction fs generalizing k r e fuel with
  | nil =>
    obtain ⟨_,⟨_,src,checked,scope,rfl⟩,used⟩ :=
      at_node graph globals source typed fit expanded done
    exact ⟨_,src,checked,scope,used⟩
  | cons frame fs ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨slot,hit⟩ := done.occurs fs
      obtain ⟨i,sub,src⟩ := frame.expose hit expanded
      rw [Demand.plug_cons]
      cases frame with
      | arg x =>
        obtain ⟨j,code,operand⟩ := src
        cases source
        case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
        case atMotive sf sx link =>
          obtain ⟨rfl,rfl⟩ := CheckEvents.Node.app.inj (Option.some.inj (code.symm.trans link))
          simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
          simp only [Index.check,Bool.and_eq_true] at typed
          obtain ⟨out,rep,ok,valid,same⟩ := ih sf typed.2 fit.2 sub
          exact ⟨_,.atMotive rep code operand sx,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr typed.1,ok⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,valid⟩,same⟩
        all_goals simp [code] at *
        all_goals simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
        all_goals simp only [Index.check,Bool.and_eq_true] at typed
        case app sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ :=
            ih sf typed.1 fit.1.2 sub
          refine ⟨_,.app rep (.source operand sx),Bool.and_eq_true_iff.mpr ⟨ok,typed.2⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,valid⟩,fit.2⟩,?_⟩
          exact same.after _
        case atNat sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ := ih sf typed.2 fit.1.2 sub
          refine ⟨_,.atNat rep operand sx,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,valid⟩,fit.2⟩,?_⟩
          exact same.after _
        case atTy sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ := ih sf typed.2 fit.2 sub
          exact ⟨_,.atTy rep operand sx,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,valid⟩,same⟩
      | subject fn =>
        obtain ⟨j,code,pre⟩ := src
        cases source
        case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
        case atMotive sf sx link =>
          obtain ⟨rfl,rfl⟩ := CheckEvents.Node.app.inj (Option.some.inj (code.symm.trans link))
          exact (expanded_motive graph sx sub hit).elim
        all_goals simp [code] at *
        case app sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
          simp only [Index.check,Bool.and_eq_true] at typed
          obtain ⟨out,rep,ok,valid,same⟩ := ih sx typed.2 fit.2 sub
          exact ⟨_,.app (.source pre sf) rep,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,valid⟩,argument same _ _⟩
        case atNat sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨_,ix,_⟩ := Option.bind_eq_some_iff.mp sx
          exact (expanded_index graph ix sub hit).elim
        case atTy sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨_,ty,_⟩ := Option.bind_eq_some_iff.mp sx
          exact (expanded_type graph ty sub hit).elim
      | proj side =>
        simp only [Demand.Source] at src
        cases source
        case natural arg => exact (CaseFlow.no_ix graph src (by simp) arg).elim
        all_goals simp [src] at *
        all_goals simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
        all_goals rw [Index.check] at typed
        case fst sp eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ := ih sp typed fit.2 sub
          exact ⟨_,.fst rep,ok,Bool.and_eq_true_iff.mpr ⟨fit.1,valid⟩,same⟩
        case snd sp eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ := ih sp typed fit.2 sub
          exact ⟨_,.snd rep,ok,Bool.and_eq_true_iff.mpr ⟨fit.1,valid⟩,same⟩
      | cases l r =>
        obtain ⟨j,k,code,left,right⟩ := src
        cases source
        case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
        all_goals simp [code] at *
        case cases ss sl sr eq =>
          obtain ⟨rfl,rfl,rfl⟩ := eq
          simp only [Index.check,Bool.and_eq_true] at typed
          simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
          obtain ⟨out,rep,ok,valid,same⟩ := ih ss typed.1.1 fit.1.1.2 sub
          refine ⟨_,.cases rep (.source left sl) (.source right sr),
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,typed.1.2⟩,typed.2⟩,?_,?_⟩
          · simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true]
            exact ⟨⟨⟨fit.1.1.1,valid⟩,fit.1.2⟩,fit.2⟩
          · exact same.after _

-- Descend with the actual body and result type of each checked lambda.
-- A successful run includes a consumed slot for each freshly bound
-- linear object or index. Preserve this when rebuilding the binder.
private theorem lift_step {e fuel lhs rhs fs}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e) (typed : Index.check Γ.objects r e)
    (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some (closeLams n (Demand.plug fs lhs))) (done : Fired h g lhs rhs) :
    ∃ out, Evidence g Γ.roles (closeLams n (Demand.plug fs rhs)) out ∧ Index.check Γ.objects r out ∧
      Γ.fitsTerm out ∧ Simulates (e.flow Γ.grades) (out.flow Γ.grades) := by
  induction n generalizing Γ k r e fuel with
  | zero => exact through graph globals source typed fit expanded done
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

theorem preserve_under {s e lhs rhs fs}
    (graph : readGraph h dag = some g)
    (head : IndexEvents.model h g = some s)
    (source : IndexEvents.Reads g [] g.root e)
    (ok : Index.verify s.globals s.goal e)
    (expanded : g.expand 256 g.root = some (closeLams n (Demand.plug fs lhs))) (done : Fired h g lhs rhs) :
    ∃ t, Represents g (closeLams n (Demand.plug fs rhs)) t ∧ Index.verify s.globals s.goal t ∧
      run (t.flow (Index.signature s.globals)) = run (e.flow (Index.signature s.globals)) := by
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨scope,fit⟩,typed⟩,used⟩ := ok
  obtain ⟨out,src,valid,fits,sim⟩ :=
    lift_step graph (available head) source typed fit expanded done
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

private theorem typed_registered {h dag g j n lhs rhs fs} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (expanded : g.expand 256 g.root = some (closeLams n (Demand.plug fs lhs)))
    (done : MixedReduct.Fired h g lhs rhs) : TypedReduct g j (closeLams n (Demand.plug fs rhs)) := by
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
    exact MixedReduct.preserve_under graph model read verified expanded done
  · obtain ⟨s,head,p,_,rfl⟩ := interpreted
    obtain ⟨read,verified,_⟩ := valid
    cases done with
    | simple mem fired => exact CoreReduct.preserve_under head mem read verified expanded fired
    | projected hit _ _ => grind [read_projection_indexed]

theorem typed_under {h dag g j d n lhs rhs fs} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (mem : d ∈ h.data) (expanded : g.expand 256 g.root = some (closeLams n (Demand.plug fs lhs)))
    (done : d.fire lhs = some rhs) : TypedReduct g j (closeLams n (Demand.plug fs rhs)) :=
  typed_registered graph built valid expanded (.simple mem done)

theorem typed_projected {h dag g j i p n fs lhs rhs}
    (graph : readGraph h dag = some g) (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (hit : g.projection i = some p) (mode : p.mode ∈ indexedModes)
    (expanded : g.expand 256 g.root = some (closeLams n (Demand.plug fs lhs)))
    (done : p.fire lhs = some rhs) : TypedReduct g j (closeLams n (Demand.plug fs rhs)) :=
  typed_registered graph built valid expanded (.projected hit mode done)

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
      ∀ {n lhs rhs fs},
        s.graph.expand 256 s.graph.root = some (closeLams n (Demand.plug fs lhs)) →
        MixedReduct.Fired h s.graph lhs rhs →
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
  exact ⟨rhs,found,step,under (n:=0) (fs:=[]) exp (.simple mem done)⟩

#print axioms typed_under
#print axioms linked_case_reduct
#print axioms observed_reduct
#print axioms witnessed_under
#print axioms witnessed_case_reduct
end No.EventText
