import SelectionNode
import InductionReplay
import ProjectedStep

namespace No.EventText.MixedReduct
open Index IndexEvents Usage CasePrefix
open Explicit (Raw)
open Eliminators (apps telescope Ref refs)
open CaseFlow (mixedGrades)

variable {g : Graph} {Γ : Context} {h : Header} {dag : String} {k i m n slot : Nat}
  {a b c t r : Ty} {xs : List Raw} {f x : Raw} {u v : Flow} {charge : Flow → Flow}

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
    obtain ⟨rfl,_,a,treated,rfl⟩ := edge_arrow arg (pre.normalized init)
    obtain ⟨rfl,fit,b,⟨_,_,_,exp,src,typed,scope,rfl⟩,rfl⟩ := edge_arrow last (prev.normalized init)
    refine ⟨_,_,a,_,treated,method,chosen_fits picked fit,
      choose picked fit ⟨_,.source exp src,typed,scope,rfl⟩,?_⟩
    rw [Eliminators.commute]
    funext budget
    simp [run,silent,Quantitative.arg]

-- Crossing a binder renumbers the global references or weakens their
-- types. A closed declaration still has its registered type and a
-- reusable grade, at any offset in the caller's linear budget.
def Available (h : Header) (g : Graph) (Γ : Context) := ∀ {slot name f},
  (h.objects ++ h.extra g)[slot]? = some (name,f) →
  ∃ t, IndexEvents.readTy [] f = some t ∧ Γ.lookup slot = some (normal t) ∧
    Γ.free slot ∧ CaseFlow.grades f = mixedGrades (normal t)

def initial (s : Statement) : Context :=
  ⟨[],s.globals,Index.signature s.globals⟩

theorem available {s} (model : IndexEvents.model h g = some s) :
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

def obj (Γ : Context) (q : Kernel.Grade) (a : Ty) : Context :=
  ⟨.proof::Γ.roles,a::Γ.objects,(.proof,q)::Γ.grades⟩

def enter (Γ : Context) (k : Kind) (q : Kernel.Grade) (f : Ty → Ty) : Context :=
  ⟨k::Γ.roles,Γ.objects.map f,(k,q)::Γ.grades⟩

theorem Available.obj {Γ : Context} (ok : Available h g Γ) (q a) :
    Available h g (obj Γ q a) := by
  intro slot name f decl
  obtain ⟨t,read,hit,free,shape⟩ := ok decl
  refine ⟨t,read,?_,?_,shape⟩
  · simpa [Context.lookup,MixedReduct.obj,Nat.succ_add] using hit
  · intro n
    simp [MixedReduct.obj,Nat.succ_add,Index.use]
    exact free _

theorem Available.enter {Γ : Context} (ok : Available h g Γ)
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
  | simple {d : DataBlock} : d ∈ h.data → CaseVisit d.fire lhs rhs → Fired h g lhs rhs
  | projected {i p} : g.projection i = some p → p.mode ∈ indexedModes →
      CaseVisit p.fire lhs rhs → Fired h g lhs rhs

theorem Fired.occurs {lhs rhs} (ok : Fired h g lhs rhs) (fs : List Demand) :
    ∃ slot, Ref.global (objectKey slot) ∈ refs 0 (Demand.plug fs lhs) := by
  cases ok with
  | simple _ done => exact ⟨_,CaseVisit.occurs done fs 0⟩
  | projected _ _ done => exact ⟨_,CaseVisit.occurs done fs 0⟩

private theorem Available.ordinary {name f} (globals : Available h g Γ)
    (decl : h.objects[slot]? = some (name,f)) :
    ∃ t, IndexEvents.readTy [] f = some t ∧ Γ.lookup slot = some (normal t) ∧
      Γ.free slot ∧ CaseFlow.grades f = mixedGrades (normal t) :=
  globals ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp decl).choose).trans decl)

-- Reconstruct the call at its original type by replaying the same
-- checked spine. No handler or argument annotations are added.
private theorem identity_steps (a : Ty) : Steps a a Eq := by
  constructor
  · rintro _ _ _ rfl _
    exact ⟨_,rfl,rfl⟩
  · rintro _ _ rfl _
    exact ⟨_,rfl,rfl⟩
  · rintro _ rfl _
    exact ⟨_,rfl,rfl⟩
  · rintro _ _ rfl checked _
    exact ⟨_,rfl,checked,rfl⟩

private theorem Spine.reached {op f}
    (code : g.code op = some (.global slot)) (read : readTy [] f = some a)
    (init : Γ.lookup slot = some (normal a)) (idle : Γ.free slot)
    (sp : Spine g Γ slot xs r u) :
    Γ.fits r ∧ Typed g Γ (apps (.atom (objectKey slot)) xs) r u := by
  induction sp with
  | start hit =>
    obtain rfl := Option.some.inj (hit.symm.trans init)
    have scopedTy : Γ.fits (normal a) :=
      Index.Scope.normal_fits ((Index.Scope.ty_scope ..).mpr (read_fixed read ..))
    exact ⟨scopedTy,_,.source (n:=1) (i:=op)
      (by simp [Graph.expand,code,apps]) (.global code),
      by simpa [Index.check,Context.lookup] using init,rfl,idle _⟩
  | push prev edge ih =>
    obtain ⟨_,rfl,fit,typed⟩ := edge.transfer ((prev.push edge).normalized init)
      (identity_steps _) ih.1 ih.2
    rw [apps,List.foldl_append]
    exact ⟨fit,typed⟩

private theorem replay_method {pre j hnd}
    (graph : readGraph h dag = some g)
    (call : Spine g Γ slot (pre ++ [apps (.atom (objectKey j)) xs,hnd]) r u)
    (init : Γ.lookup slot = some (normal a))
    (start : Γ.lookup j = some (normal c)) (free : Γ.free j)
    (le : xs.length ≤ (mixedGrades (normal c)).length)
    (shape : Head i m xs.length pre.length (normal c) (normal a)) :
    ∃ v, Typed g Γ (apps (CaseFlow.choose hnd i m) xs) r v ∧
      Simulates u v := by
  obtain ⟨_,_,_,_,⟨_,_,_,exp,read,checked,localFit,rfl⟩,method,scope,selected,flows⟩ :=
    eliminate call init shape le (normal_idem _)
  have fields := from_graph graph free read checked localFit exp
  obtain ⟨_,v,out,_,valid,done⟩ :=
    fields.replay (n:=0) start (call.normalized init) le method scope selected
  rw [out.result] at valid
  exact ⟨v,valid,Simulates.of_eq (done.trans flows.symm)⟩


-- Select through the term argument once and retain the resulting
-- checked spine. It can witness the reached call or supply the field
-- eliminator which performs the next method step.
private theorem replay {fuel e pre j hnd original op lhs rhs reduced}
    (graph : readGraph h dag = some g)
    (source : IndexEvents.Reads g Γ.roles k e)
    (typed : Index.check Γ.objects r e) (fit : Γ.fitsTerm e)
    (root : g.expand fuel k = some lhs) (path : HeadPath slot lhs (pre ++ [original,hnd]))
    (pick : Selection original (apps (.atom (objectKey j)) xs))
    (decl : readTy [] op = some a) (init : Γ.lookup slot = some (normal a)) (idle : Γ.free slot)
    (choice : rhs = apps (.atom (objectKey slot)) (pre ++ [apps (.atom (objectKey j)) xs,hnd]) ∨
      rhs = reduced)
    (contract : ∀ v, Spine g Γ slot (pre ++ [apps (.atom (objectKey j)) xs,hnd]) r v →
      ∃ w, Typed g Γ reduced r w ∧ Simulates v w) :
    ∃ v, Typed g Γ rhs r v ∧ Simulates (e.flow Γ.grades) v := by
  obtain ⟨_,before,selected⟩ := head_path graph idle
    ⟨_,_,_,root,source,typed,fit,rfl⟩ path
  obtain ⟨v,call,used⟩ := before.select (k:=j) graph pick
    (CaseFlow.head_ref (by simp [Eliminators.spine_apps,Eliminators.spine]))
  rcases choice with rfl|rfl
  · obtain ⟨_,code⟩ := Graph.origin root (path.refs 0)
    exact ⟨v,(call.reached code decl init idle).2,selected.trans used⟩
  · obtain ⟨w,result,next⟩ := contract v call
    exact ⟨w,result,selected.trans (used.trans next)⟩

theorem at_node {e lhs rhs fuel}
    (graph : readGraph h dag = some g) (globals : Available h g Γ)
    (source : IndexEvents.Reads g Γ.roles k e)
    (typed : Index.check Γ.objects r e) (fit : Γ.fitsTerm e)
    (expanded : g.expand fuel k = some lhs) (step : Fired h g lhs rhs) :
    ∃ v, Typed g Γ rhs r v ∧ Simulates (e.flow Γ.grades) v := by
  cases step with
  | @simple d mem done =>
    obtain ⟨i,name,ty,p,hnd,xs,is,original,path,pick,count,hit,len,choice⟩ :=
      CaseVisit.shape (d:=d) (m:=.simple) (slot:=d.caseSlot) done
    have slots := h.history.slots _ mem
    obtain ⟨a,elim,init,idle,_⟩ := globals.ordinary slots.caseAt
    obtain ⟨c,ctor,start,free,grades⟩ := globals.ordinary (slots.ctorAt hit)
    refine replay graph source typed fit expanded path pick elim init idle choice ?_
    intro v call
    simp only [Eliminators.arguments,Eliminators.simple_children,List.map_nil,List.append_nil]
    have shape := registered hit ctor elim
    have arity : ([p] ++ is).length = d.params.length + 1 := by simp [count]
    rw [← arity,← len] at shape
    exact replay_method graph call init start free
      (by rw [← grades]; simp [CaseFlow.grades,len]) shape
  | @projected j op hit mode done =>
    obtain ⟨i,name,ty,p,hnd,xs,is,original,path,pick,count,slot,len,choice⟩ :=
      CaseVisit.shape (d:=op.owner) (m:=op.mode) (slot:=op.slot) done
    obtain ⟨code,mem,_,decl⟩ := read_projection graph hit
    obtain ⟨a,elim,init,idle,_⟩ := globals decl
    obtain ⟨c,ctor,start,free,grades⟩ := globals.ordinary ((h.history.slots _ mem).ctorAt slot)
    refine replay graph source typed fit expanded path pick elim init idle choice ?_
    intro v call
    simp [indexedModes] at mode
    rcases mode with dep|ind
    · have plain (key c) : Eliminators.children .dependent key c = [] :=
        Eliminators.simple_children key c
      simp only [dep,Eliminators.arguments,plain,List.map_nil,List.append_nil]
      have shape := projected slot (dep ▸ op.checked) ctor elim
      have arity : ([p] ++ is).length = op.owner.params.length + 1 := by simp [count]
      rw [← arity,← len] at shape
      exact replay_method graph call init start free
        (by rw [← grades]; simp [CaseFlow.grades,len]) shape
    · rw [ind]
      have product : op.owner.projected .induction = some op.form := ind ▸ op.checked
      obtain ⟨_,_,_,arms,_⟩ := DataBlock.projected_shape product
      have selected : (op.owner.ctors.map Prod.snd)[i]? = some ty := by simp [slot]
      obtain ⟨_,member,_⟩ := mapped_slot arms selected
      obtain ⟨_,_,_,_,_,⟨_,_,_,exp,read,checked,localFit,rfl⟩,calls,last,shape,method,scope,used⟩ :=
        induction_call slot product ctor elim code init idle call count
      have fields := from_graph graph free read checked localFit exp
      exact replay_induction graph start ctor member op.owner.checkedCase.1
        (op.owner.constructorAt slot).2 calls shape scope method fields len last used

#print axioms at_node
end No.EventText.MixedReduct
