import CaseHead
import CaseSpine
import CoreReduct

namespace No.EventText.MixedReduct
open Index IndexEvents Usage CasePrefix
open Explicit (Raw)
open Eliminators (apps telescope)
open CaseFlow (mixedGrades)

variable {g : Graph} {Γ : List Ty} {h : Header} {dag : String} {k i m n slot : Nat}
  {a b c t r : Ty} {xs : List Raw} {f x : Raw}

-- Nat arguments may be quoted indices or ordinary proofs when the
-- codomain is independent. Either way the actual node is recoverable.
private theorem edge_one (edge : Edge g Γ (arrow .one a b) x t)
    (norm : normal (arrow .one a b) = arrow .one a b) :
    t = b ∧ Node g Γ x a .one ∧ a.fits 0 := by
  generalize h : arrow .one a b = u at edge
  cases edge with
  | app term fit =>
    obtain ⟨rfl,rfl,rfl⟩ := arrow_inj h
    exact ⟨rfl,term,fit⟩
  | atNat exp ix _ scope used =>
    rw [normal_arrow] at norm
    have result := (arrow_inj norm).2.2
    unfold arrow at h
    split at h <;> simp at h
    obtain ⟨rfl,rfl⟩ := h
    subst a
    exact ⟨by rw [inst_weaken,result],⟨_,_,_,exp,.natural ix,by simp [Index.check],scope,used⟩,rfl⟩
  | atTy | atMotive =>
    unfold arrow at h
    split at h <;> contradiction

private theorem choose {handler : Raw} (picked : Pick i m a b) (fit : a.fits 0)
    (typed : Typed g Γ handler a) : Typed g Γ (CaseFlow.choose handler i m) b := by
  induction picked generalizing handler with
  | single => exact typed
  | @first m a b =>
    obtain ⟨e,src,ok,scope,used⟩ := typed
    have right := (Bool.and_eq_true_iff.mp fit).2
    simp [CaseFlow.choose,CaseFlow.route]
    exact ⟨.fst b e,.fst src,ok,Bool.and_eq_true_iff.mpr ⟨right,scope⟩,used⟩
  | @next i m t r d _ ih =>
    obtain ⟨e,src,ok,scope,used⟩ := typed
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp fit
    have taken : Typed g Γ (.proj false handler) t :=
      ⟨_,.snd src,ok,Bool.and_eq_true_iff.mpr ⟨left,scope⟩,used⟩
    simpa only [CaseFlow.choose,CaseFlow.route,Nat.succ_lt_succ_iff,List.replicate_succ,
      List.cons_append,List.foldl_cons] using ih right taken

private theorem specialize_nat {u} (head : Head i m n k (weaken c) a)
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) :
    Head i m n k c (normal (inst a u)) := by
  have bound : n ≤ (mixedGrades (weaken c)).length := by
    simpa only [weaken,ren,CaseFlow.ren_grades] using le
  have h := head.subst bound (Core.cons u Ix.var) Ty.tvar
  change Head i m n k (normal (inst (weaken c) u)) (normal (inst a u)) at h
  rwa [inst_weaken,nf] at h

private theorem peel (head : Head i m n (k+1) c a) (edge : Edge g Γ a x t)
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) (result : normal t = t) :
    Head i m n k c t := by
  cases edge with
  | @atTy _ _ _ u b _ _ _ _ =>
    cases head with
    | ty body =>
      have bound : n ≤ (mixedGrades (weakenTy c)).length := by
        simpa only [weakenTy,ren,CaseFlow.ren_grades] using le
      have h := body.subst bound Ix.var (Core.cons u Ty.tvar)
      change Head i m n k (normal (instTy (weakenTy c) u)) (normal (instTy b u)) at h
      rwa [instTy_weakenTy,nf] at h
  | atNat =>
    cases head with
    | ix body => exact specialize_nat body le nf
  | app =>
    unfold arrow at head
    split at head
    · cases head with
      | ix body =>
        have h := specialize_nat (u:=.lit 0) body le nf
        rwa [inst_weaken,result] at h
    · cases head
  | atMotive => cases head

private theorem specialize (sp : Spine g Γ slot xs t)
    (init : Γ[slot]? = some (normal a)) (head : Head i m n (xs.length+k) c (normal a))
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) :
    Head i m n k c t := by
  induction sp generalizing k with
  | start hit =>
    obtain rfl := Option.some.inj (hit.symm.trans init)
    simpa using head
  | push prev edge ih =>
    simp only [List.length_append,List.length_singleton,Nat.add_right_comm _ 1 k,
      Nat.add_assoc] at head
    exact peel (ih head) edge le nf ((prev.push edge).normalized init)

private theorem eliminate {subject hnd : Raw}
    (call : Spine g Γ slot (xs ++ [subject,hnd]) r)
    (init : Γ[slot]? = some (normal a))
    (head : Head i m n xs.length c (normal a))
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) :
    (∃ t, Node g Γ subject t .one) ∧
    Typed g Γ (CaseFlow.choose hnd i m) (ret n c r) := by
  rw [show [subject,hnd] = [subject] ++ [hnd] from rfl,← List.append_assoc] at call
  obtain ⟨_,prev,last⟩ := call.pop
  obtain ⟨_,pre,arg⟩ := prev.pop
  have formed := specialize (k:=0) pre init head le nf
  cases formed with
  | done picked =>
    obtain ⟨rfl,treated,_⟩ := edge_one arg (pre.normalized init)
    obtain ⟨rfl,⟨_,_,_,exp,src,typed,scope,used⟩,fit⟩ := edge_one last (prev.normalized init)
    exact ⟨⟨_,treated⟩,choose picked fit ⟨_,.source exp src,typed,scope,used⟩⟩

private theorem goal_closed {s} (head : IndexEvents.model h g = some s) : Closed s.goal := by
  simp [IndexEvents.model,IndexEvents.profile,Option.bind_eq_some_iff] at head
  obtain ⟨_,_,⟨_,read⟩,rfl⟩ := head
  refine ⟨normal_idem _,?_⟩
  intro ν τ κ
  simp only [Statement.goal,← normal_renAll,read_fixed read]

theorem preserve {s d e rhs}
    (graph : readGraph h dag = some g)
    (head : IndexEvents.model h g = some s)
    (source : IndexEvents.Reads g [] g.root e)
    (ok : Index.verify s.globals s.goal e)
    (step : CaseAt h g d rhs) :
    ∃ t, Represents g rhs t ∧ Index.verify s.globals s.goal t ∧
      run (t.flow (Index.signature s.globals)) = run (e.flow (Index.signature s.globals)) := by
  obtain ⟨_,op,i,name,ty,p,hnd,xs,is,method,root,count,_,_,_,_,hit,decl,len,picked,eq,_⟩ := step
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨scope,fit⟩,typed⟩,used⟩ := ok
  have call := from_graph graph source typed fit used root
  obtain ⟨a,elim,init⟩ := CaseFlow.mixed_read head op
  obtain ⟨c,ctor,start⟩ := CaseFlow.mixed_read head decl
  have shape := registered hit ctor elim
  have arity : ([p] ++ is).length = d.params.length + 1 := by simp [count]
  rw [← arity,← len] at shape
  have le : xs.length ≤ (mixedGrades (normal c)).length := by
    rw [← CaseFlow.mixed_slot head decl start]
    simp [CaseFlow.grades,len]
  obtain ⟨⟨_,_,_,_,exp,read,checked,localFit,charged⟩,selected⟩ :=
    eliminate call init shape le (normal_idem _)
  have fields := from_graph graph read checked localFit charged exp
  have same : method = CaseFlow.choose hnd i d.ctors.length := by
    simpa [DataBlock.family,dataFamily] using CaseFlow.projection picked
  rw [eq,same]
  obtain ⟨t,src,valid,fits,done⟩ := fields.replay (n:=0) start (goal_closed head) le selected
  exact ⟨t,src,by simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
                  exact ⟨⟨⟨scope,fits⟩,valid⟩,done⟩,
    ((Footprint.exhausts 0 _).mp done).run_eq ((Footprint.exhausts 0 _).mp used)⟩

#print axioms preserve
end No.EventText.MixedReduct

namespace No.EventText
open Explicit (Raw)
open Usage

-- The graph being checked is the source of the handler and all arguments.
-- Only projections and applications are new. In particular the result is
-- the immediate method application, before any beta or projection steps.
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

private theorem typed_case {h dag g j d rhs} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (valid : j.valid)
    (mem : d ∈ h.data) (step : CaseAt h g d rhs) : TypedReduct g j rhs := by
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
    exact MixedReduct.preserve graph model read verified step
  · obtain ⟨s,head,p,_,rfl⟩ := interpreted
    obtain ⟨read,verified,_⟩ := valid
    exact CoreReduct.preserve head mem read verified step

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
  exact ⟨sel,rhs,found,step,flow,typed_case graph built valid mem step⟩

theorem observed_reduct {source dag after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observes source dag after = true) :
    ∃ h g j d r rhs, header source = some h ∧ readGraph h dag = some g ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ d ∈ h.data ∧
      readGraph h after = some r ∧ r.expand 256 r.root = some rhs ∧
      CaseAt h g d rhs ∧ CaseFlow.Reduces h g d j.flow rhs ∧ TypedReduct g j rhs := by
  obtain ⟨h,g,j,d,r,rhs,src,graph,built,valid,mem,output,exactRhs,step,flow⟩ :=
    observed_case link seen
  exact ⟨h,g,j,d,r,rhs,src,graph,built,valid,mem,output,exactRhs,step,flow,
    typed_case graph built valid mem step⟩

-- Replayed rows suffice even without generating an arithmetic record.
theorem witnessed_case_reduct {h dag s rows inputs}
    (decoded : IndexEvents.statement h dag = some s)
    (accepted : IndexEvents.witness s rows = some inputs) :
    ∃ p, IndexEvents.program s = some p ∧ Index.verify s.globals s.goal p.term ∧
      ∀ d ∈ h.data, CaseRoot s.graph d → ∃ rhs,
        s.graph.caseStep d = some rhs ∧ CaseAt h s.graph d rhs ∧
          ∃ t, MixedReduct.Represents s.graph rhs t ∧ Index.verify s.globals s.goal t ∧
            run (t.flow (Index.signature s.globals)) = run p.flow := by
  obtain ⟨p,built,_⟩ := IndexEvents.canonical_reading decoded accepted
  have verified := IndexEvents.replay_verified decoded accepted built
  obtain ⟨g,graph,model⟩ := Option.bind_eq_some_iff.mp decoded
  have same : s.graph = g := by
    simp [IndexEvents.model,Option.bind_eq_some_iff] at model
    obtain ⟨_,_,_,rfl⟩ := model
    rfl
  subst g
  refine ⟨p,built,verified,?_⟩
  intro d mem ready
  obtain ⟨rhs,found⟩ := ready.progress
  have step := Graph.case_at mem found
  exact ⟨rhs,found,step,MixedReduct.preserve graph model p.source verified step⟩

#print axioms linked_case_reduct
#print axioms observed_reduct
#print axioms witnessed_case_reduct
end No.EventText
