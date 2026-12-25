import CaseProjectedHead
import ProjectedStep
import CaseSpine
import CoreReduct

namespace No.EventText.MixedReduct
open Index IndexEvents Usage CasePrefix
open Explicit (Raw)
open Eliminators (apps telescope Ref refs)
open CaseFlow (mixedGrades)

variable {g : Graph} {Γ : Context} {h : Header} {dag : String} {k i m n slot : Nat}
  {a b c t r : Ty} {xs : List Raw} {f x : Raw} {u v : Flow} {charge : Flow → Flow}

-- Nat arguments may be quoted indices or ordinary proofs when the
-- codomain is independent. Either way the actual node is recoverable.
private theorem edge_one (edge : Edge g Γ (arrow .one a b) x t charge)
    (norm : normal (arrow .one a b) = arrow .one a b) :
    t = b ∧ Γ.fits a ∧ ∃ y, Node g Γ x a y ∧ charge = fun z => Flow.seq z y := by
  generalize h : arrow .one a b = u at edge
  cases edge with
  | app term fit =>
    obtain ⟨rfl,rfl,rfl⟩ := arrow_inj h
    exact ⟨rfl,fit,_,term,rfl⟩
  | atNat exp ix _ scope =>
    rw [normal_arrow] at norm
    have result := (arrow_inj norm).2.2
    unfold arrow at h
    split at h <;> simp at h
    obtain ⟨rfl,rfl⟩ := h
    subst a
    exact ⟨by rw [inst_weaken,result],rfl,_,
      ⟨_,_,_,exp,.natural ix,by simp [Index.check],scope,rfl⟩,rfl⟩
  | atTy | atMotive =>
    unfold arrow at h
    split at h <;> contradiction

private theorem chosen_fits (picked : Pick i m a b) (fit : Γ.fits a) : Γ.fits b := by
  induction picked with
  | single => exact fit
  | first => exact (Bool.and_eq_true_iff.mp fit).1
  | next _ ih => exact ih (Bool.and_eq_true_iff.mp fit).2

private theorem choose {handler : Raw} (picked : Pick i m a b) (fit : Γ.fits a)
    (typed : Typed g Γ handler a v) : Typed g Γ (CaseFlow.choose handler i m) b v := by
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
    have taken : Typed g Γ (.proj false handler) t v :=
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

private theorem peel (head : Head i m n (k+1) c a) (edge : Edge g Γ a x t charge)
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) (result : normal t = t) :
    Head i m n k c t ∧ ∀ u, run (charge u) = run u := by
  cases edge with
  | @atTy _ _ _ u b _ _ _ _ =>
    refine ⟨?_,fun _ => rfl⟩
    cases head with
    | ty body =>
      have bound : n ≤ (mixedGrades (weakenTy c)).length := by
        simpa only [weakenTy,ren,CaseFlow.ren_grades] using le
      have h := body.subst bound Ix.var (Core.cons u Ty.tvar)
      change Head i m n k (normal (instTy (weakenTy c) u)) (normal (instTy b u)) at h
      rwa [instTy_weakenTy,nf] at h
  | atNat =>
    cases head with
    | ix body =>
      exact ⟨specialize_nat body le nf,by intro u; funext r; simp [run,Quantitative.arg]⟩
  | app =>
    unfold arrow at head
    split at head
    · cases head with
      | ix body =>
        have h := specialize_nat (u:=.lit 0) body le nf
        rw [inst_weaken,result] at h
        exact ⟨h,by intro u; funext r; simp [run,Quantitative.arg]⟩
    · cases head
  | @atMotive _ _ _ _ _ arity p b _ _ _ _ _ _ =>
    refine ⟨?_,fun _ => rfl⟩
    cases head with
    | motive body =>
      have bound : n ≤ (mixedGrades (weakenMotive c)).length := by
        simpa only [weakenMotive,CaseFlow.ren_grades] using le
      have h := body.substMotive bound (Core.cons (fun _ => p) motiveId)
      change Head i m n k (normal (instMotive (weakenMotive c) p)) (normal (instMotive b p)) at h
      rwa [instMotive_weakenMotive,nf] at h

private theorem specialize (sp : Spine g Γ slot xs t u)
    (init : Γ.lookup slot = some (normal a)) (head : Head i m n (xs.length+k) c (normal a))
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) :
    Head i m n k c t ∧ run u = run .skip := by
  induction sp generalizing k with
  | start hit =>
    obtain rfl := Option.some.inj (hit.symm.trans init)
    exact ⟨by simpa using head,rfl⟩
  | push prev edge ih =>
    simp only [List.length_append,List.length_singleton,Nat.add_right_comm _ 1 k,
      Nat.add_assoc] at head
    obtain ⟨opened,silent⟩ := ih head
    obtain ⟨current,unchanged⟩ := peel opened edge le nf ((prev.push edge).normalized init)
    exact ⟨current,(unchanged _).trans silent⟩

private theorem eliminate {subject hnd : Raw}
    (call : Spine g Γ slot (xs ++ [subject,hnd]) r u)
    (init : Γ.lookup slot = some (normal a))
    (head : Head i m n xs.length c (normal a))
    (le : n ≤ (mixedGrades c).length) (nf : normal c = c) :
    ∃ t d a b, Node g Γ subject t a ∧ Method n c d t r ∧ Γ.fits d ∧
      Typed g Γ (CaseFlow.choose hnd i m) d b ∧
      run u = run (.seq b a) := by
  rw [show [subject,hnd] = [subject] ++ [hnd] from rfl,← List.append_assoc] at call
  obtain ⟨_,_,_,prev,last,rfl⟩ := call.pop
  obtain ⟨_,_,_,pre,arg,rfl⟩ := prev.pop
  obtain ⟨formed,silent⟩ := specialize (k:=0) pre init head le nf
  cases formed with
  | done picked method =>
    obtain ⟨rfl,_,a,treated,rfl⟩ := edge_one arg (pre.normalized init)
    obtain ⟨rfl,fit,b,⟨_,_,_,exp,src,typed,scope,rfl⟩,rfl⟩ := edge_one last (prev.normalized init)
    refine ⟨_,_,a,_,treated,method,chosen_fits picked fit,
      choose picked fit ⟨_,.source exp src,typed,scope,rfl⟩,?_⟩
    rw [Eliminators.commute]
    funext budget
    simp [run,silent]

-- Crossing a binder renumbers the global references or weakens their
-- types. A closed declaration still has its registered type and a
-- reusable grade, at any offset in the caller's linear budget.
private def Available (h : Header) (g : Graph) (Γ : Context) := ∀ {slot name f},
  (h.objects ++ h.extra g)[slot]? = some (name,f) →
  ∃ t, IndexEvents.readTy [] f = some t ∧ Γ.lookup slot = some (normal t) ∧
    Γ.free slot ∧ CaseFlow.grades f = mixedGrades (normal t)

private def initial (s : Statement) : Context :=
  ⟨[],s.globals,Index.signature s.globals⟩

private theorem available {s} (model : IndexEvents.model h g = some s) :
    Available h g (initial s) := by
  intro slot name f decl
  obtain ⟨t,read,hit⟩ := CaseFlow.profile_read model decl
  refine ⟨t,read,?_,?_,?_⟩
  · simpa [Context.lookup,initial] using hit
  · intro n
    simpa [initial] using CaseFlow.lookup hit n
  · rw [CaseFlow.norm_grades]
    simp [IndexEvents.readTy,guard,Option.bind_eq_some_iff] at read
    exact (CaseFlow.ix_grades _ read.2.1).1

private def obj (Γ : Context) (q : Kernel.Grade) (a : Ty) : Context :=
  ⟨.proof::Γ.roles,a::Γ.objects,(.proof,q)::Γ.grades⟩

private def enter (Γ : Context) (k : Kind) (q : Kernel.Grade) (f : Ty → Ty) : Context :=
  ⟨k::Γ.roles,Γ.objects.map f,(k,q)::Γ.grades⟩

private theorem Available.obj {Γ : Context} (ok : Available h g Γ) (q a) :
    Available h g (obj Γ q a) := by
  intro slot name f decl
  obtain ⟨t,read,hit,free,shape⟩ := ok decl
  refine ⟨t,read,?_,?_,shape⟩
  · simpa [Context.lookup,MixedReduct.obj,Nat.succ_add] using hit
  · intro n
    simp [MixedReduct.obj,Nat.succ_add,Index.use]
    exact free _

private theorem Available.enter {Γ : Context} (ok : Available h g Γ)
    (k : Kind) (ne : k ≠ .proof) (q ν τ κ) :
    Available h g (enter Γ k q (renAll ν τ κ)) := by
  intro slot name f decl
  obtain ⟨t,read,hit,free,shape⟩ := ok decl
  refine ⟨t,read,?_,?_,shape⟩
  · have closed : renAll ν τ κ (normal t) = normal t := by
      rw [← normal_renAll,read_fixed read]
    unfold Context.lookup at hit
    simp [Context.lookup,MixedReduct.enter,ne,hit,closed]
  · intro n
    simp [MixedReduct.enter,ne,Index.use]
    exact free _

-- The primitive step records its actual family, graph slot and rule.
-- Both variants use the same method projection and field replay.
inductive Fired (h : Header) (g : Graph) (lhs rhs : Raw) : Prop
  | simple {d : DataBlock} : d ∈ h.data → d.fire lhs = some rhs → Fired h g lhs rhs
  | projected {i p} : g.projection i = some p → p.mode = .dependent →
      p.fire lhs = some rhs → Fired h g lhs rhs

private theorem Fired.occurs {lhs rhs} (ok : Fired h g lhs rhs) (fs : List Demand) :
    ∃ slot, Ref.global (objectKey slot) ∈ refs 0 (Demand.plug fs lhs) := by
  cases ok with
  | simple _ done => exact ⟨_,Demand.occurs done fs 0⟩
  | projected _ _ done => exact ⟨_,Demand.projected_occurs done fs 0⟩

private theorem Available.ordinary {name f} (globals : Available h g Γ)
    (decl : h.objects[slot]? = some (name,f)) :
    ∃ t, IndexEvents.readTy [] f = some t ∧ Γ.lookup slot = some (normal t) ∧
      Γ.free slot ∧ CaseFlow.grades f = mixedGrades (normal t) :=
  globals ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp decl).choose).trans decl)

private theorem replay_method {e fuel pre j hnd}
    (graph : readGraph h dag = some g)
    (source : IndexEvents.Reads g Γ.roles k e)
    (typed : Index.check Γ.objects r e) (fit : Γ.fitsTerm e)
    (root : g.expand fuel k = some (apps (.atom (objectKey slot))
      (pre ++ [apps (.atom (objectKey j)) xs,hnd])))
    (init : Γ.lookup slot = some (normal a)) (idle : Γ.free slot)
    (start : Γ.lookup j = some (normal c)) (free : Γ.free j)
    (le : xs.length ≤ (mixedGrades (normal c)).length)
    (shape : Head i m xs.length pre.length (normal c) (normal a)) :
    ∃ v, Typed g Γ (apps (CaseFlow.choose hnd i m) xs) r v ∧
      run v = run (e.flow Γ.grades) := by
  have call := from_graph graph idle source typed fit root
  obtain ⟨_,_,_,_,⟨_,_,_,exp,read,checked,localFit,rfl⟩,method,scope,selected,flows⟩ :=
    eliminate call init shape le (normal_idem _)
  have fields := from_graph graph free read checked localFit exp
  obtain ⟨_,v,out,_,valid,done⟩ :=
    fields.replay (n:=0) start (call.normalized init) le method scope selected
  rw [out.result] at valid
  exact ⟨v,valid,done.trans flows.symm⟩

private theorem at_node {e lhs rhs fuel}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e)
    (typed : Index.check Γ.objects r e) (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some lhs) (step : Fired h g lhs rhs) :
    ∃ v, Typed g Γ rhs r v ∧ run v = run (e.flow Γ.grades) := by
  cases step with
  | @simple d mem done =>
    obtain ⟨_,op,i,name,ty,p,hnd,xs,is,method,root,count,_,_,_,_,hit,decl,len,picked,eq,_⟩ :=
      Graph.case_at_node mem expanded done
    obtain ⟨a,elim,init,idle,_⟩ := globals.ordinary op
    obtain ⟨c,ctor,start,free,grades⟩ := globals.ordinary decl
    have shape := registered hit ctor elim
    have arity : ([p] ++ is).length = d.params.length + 1 := by simp [count]
    have same : method = CaseFlow.choose hnd i d.ctors.length := by
      simpa [DataBlock.family,dataFamily] using CaseFlow.projection picked
    rw [eq,same]
    rw [← arity,← len] at shape
    exact replay_method graph source typed fit root init idle start free
      (by rw [← grades]; simp [CaseFlow.grades,len]) shape
  | @projected j op hit mode done =>
    obtain ⟨_,_,_,decl,i,name,ty,p,hnd,xs,is,method,root,count,_,_,_,slot,entry,len,picked,eq⟩ :=
      Graph.projected_at_node graph hit mode expanded done
    obtain ⟨a,elim,init,idle,_⟩ := globals decl
    obtain ⟨c,ctor,start,free,grades⟩ := globals.ordinary entry
    have shape := projected slot (mode ▸ op.checked) ctor elim
    have arity : ([p] ++ is).length = op.owner.params.length + 1 := by simp [count]
    have same : method = CaseFlow.choose hnd i op.owner.ctors.length := by
      simpa [DataBlock.family,dataFamily] using CaseFlow.projection picked
    rw [eq,same]
    rw [← arity,← len] at shape
    exact replay_method graph source typed fit root init idle start free
      (by rw [← grades]; simp [CaseFlow.grades,len]) shape

attribute [local simp] Context.motives Context.types Context.indices

private theorem under_grade (q : Kernel.Grade) (same : run u = run v) :
    run (Quantitative.scope q u) = run (Quantitative.scope q v) := by
  cases q <;> funext budget <;> simp [Quantitative.scope,run,same]

-- A successful read fixes the elimination form, including whether an
-- application is a term, an index, a type, or a motive specialization.
private theorem through {e fuel lhs rhs fs}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e) (typed : Index.check Γ.objects r e)
    (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some (Demand.plug fs lhs)) (done : Fired h g lhs rhs) :
    ∃ out, Evidence g Γ.roles (Demand.plug fs rhs) out ∧ Index.check Γ.objects r out ∧
      Γ.fitsTerm out ∧ run (out.flow Γ.grades) = run (e.flow Γ.grades) := by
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
          funext budget; simp [Proof.flow,run,same]
        case atNat sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ := ih sf typed.2 fit.1.2 sub
          refine ⟨_,.atNat rep operand sx,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,valid⟩,fit.2⟩,?_⟩
          funext budget; simp [Proof.flow,run,same]
        case atTy sf sx eq =>
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨out,rep,ok,valid,same⟩ := ih sf typed.2 fit.2 sub
          exact ⟨_,.atTy rep operand sx,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,valid⟩,same⟩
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
          · funext budget; simp [Proof.flow,run,same]

-- Descend with the actual body and result type of each checked lambda.
-- Rebuilding uses equality of runs on arbitrary initial budgets, including
-- the freshly bound linear slot for each grade-one object or index.
private theorem lift_step {e fuel lhs rhs fs}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e) (typed : Index.check Γ.objects r e)
    (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some (closeLams n (Demand.plug fs lhs))) (done : Fired h g lhs rhs) :
    ∃ out, Evidence g Γ.roles (closeLams n (Demand.plug fs rhs)) out ∧ Index.check Γ.objects r out ∧
      Γ.fitsTerm out ∧ run (out.flow Γ.grades) = run (e.flow Γ.grades) := by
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
          ?_,under_grade _ used⟩
        simpa [Context.fitsTerm,obj,Proof.fitsIn] using valid
      case intro.pi =>
        rename_i body q b
        obtain ⟨rfl,typed⟩ := typed
        obtain ⟨out,src,yes,valid,used⟩ :=
          ih (globals.enter .index (by decide) _ Nat.succ id id) body typed
            (by simpa [Context.fitsTerm,enter] using fit) sub
        refine ⟨.intro _ out,.intro src,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,yes⟩,
          ?_,under_grade _ used⟩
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
  obtain ⟨out,src,valid,fits,equal⟩ :=
    lift_step graph (available head) source typed fit expanded done
  refine ⟨out,src,?_,equal⟩
  simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨scope,fits⟩,valid⟩,(congrFun equal []).trans used⟩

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
    (hit : g.projection i = some p) (mode : p.mode = .dependent)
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
