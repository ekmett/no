import ProjectedOpen
import MixedSelection
import HandlerFields

/- Selecting an inline handler acts at the method computed by the
   original dispatch. The input gives the type and residual even when
   the projected or selected term no longer carries its annotations. -/
namespace No.EventText
open Explicit (Raw)
open Eliminators
open Usage

variable {h : Header} {g : Graph} {dag : String} {j : EventProof.Judgment} {x y : Raw}

theorem TypedReduct.select (graph : readGraph h dag = some g)
    (typed : TypedReduct g j x) (step : MethodStep x y) :
    TypedReduct g j y := by
  cases j with
  | core s _ _ _ =>
    obtain ⟨_,rep,ok,runs⟩ := typed
    unfold Quantitative.verify at ok
    split at ok
    case isFalse => contradiction
    rename_i checked
    obtain ⟨out,src,valid,sim⟩ :=
      CoreReduct.At.select (gs:=List.replicate s.globals.length .many) rep checked.2.2 step
    exact ⟨out,src,if_pos ⟨checked.1,checked.2.1,valid⟩ |>.trans (sim ok),(sim.run_eq ok).trans runs⟩
  | @indexed s p _ =>
    obtain ⟨e,rep,ok,runs⟩ := typed
    simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨scope,fit⟩,valid⟩,used⟩ := ok
    have source : MixedReduct.Typed g (MixedReduct.initial s) x s.goal
        (e.flow (Index.signature s.globals)) := ⟨e,rep,valid,fit,rfl⟩
    obtain ⟨_,⟨out,src,yes,fits,rfl⟩,sim⟩ := source.select graph step
    refine ⟨out,src,?_,(sim.run_eq used).trans runs⟩
    simp only [Index.verify,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨scope,fits⟩,yes⟩,sim used⟩

theorem TypedReduct.route {n fs} (graph : readGraph h dag = some g)
    (typed : TypedReduct g j (closeLams n (Demand.plug fs x))) (choose : Selection x y) :
    TypedReduct g j (closeLams n (Demand.plug fs y)) := by
  induction choose generalizing fs with
  | same => exact typed
  | left _ _ pair next =>
    have inner := pair (fs:=fs ++ [.proj true]) (by simpa [Demand.plug,Demand.fill] using typed)
    simp only [Demand.plug,List.foldr_append,List.foldr_cons,List.foldr_nil,Demand.fill] at inner
    exact next (inner.select graph (MethodStep.left.under n fs))
  | right _ _ pair next =>
    have inner := pair (fs:=fs ++ [.proj false]) (by simpa [Demand.plug,Demand.fill] using typed)
    simp only [Demand.plug,List.foldr_append,List.foldr_cons,List.foldr_nil,Demand.fill] at inner
    exact next (inner.select graph (MethodStep.right.under n fs))

theorem TypedReduct.method {n fs} (graph : readGraph h dag = some g)
    (typed : TypedReduct g j (closeLams n (Demand.plug fs x))) (env) :
    let u := closeLams n (Demand.plug fs x)
    let v := closeLams n (Demand.plug fs (selectMethod x))
    Forward env u v ∧ TypedReduct g j v := by
  rcases selectMethod_shape x with same | ⟨head,pick,_,hit⟩
  · rw [same]; exact ⟨.refl,typed⟩
  rw [hit]
  let args := ((spine x).2.map Demand.arg).reverse
  have extend (t) : Demand.plug (fs ++ args) t = Demand.plug fs (apps t (spine x).2) := by
    rw [← Demand.plug_args]
    simp [args,Demand.plug]
  have before := extend (spine x).1
  rw [spine_eq] at before
  rw [← before] at typed ⊢
  rw [← extend]
  refine ⟨?_,typed.route graph pick⟩
  exact close_forward (Demand.map_forward (pick.forward env) _) _

-- The projection belongs to the fired method, before rebuilding
-- any enclosing application or pending subject. It leaves every field
-- and recursive call in the exact order given by the case rule.
def SelectionSite (h : Header) (g : Graph) (op : Operator) (reached immediate selected : Raw)
    (n : Nat) (fs : List Demand) (method arm : Raw) : Prop :=
  ∃ raw t call, Demand.Route h g fs ∧ Demand.Path raw fs t ∧
    g.expand 256 g.root = some (closeLams n raw) ∧ op.Exposes t call method ∧
    reached = closeLams n (Demand.plug fs call) ∧
    immediate = closeLams n (Demand.plug fs method) ∧
    selected = closeLams n (Demand.plug fs (apps arm (spine method).2)) ∧
    Selection (spine method).1 arm ∧ (∀ side x, arm ≠ .proj side x)

def SelectedAt (h : Header) (g : Graph) (op : Operator) (reached immediate selected : Raw) : Prop :=
  ∃ n fs method arm, SelectionSite h g op reached immediate selected n fs method arm

theorem Demanded.select {op middle method chosen}
    (graph : readGraph h dag = some g) (path : Demanded h g op middle method)
    (typed : TypedReduct g j method)
    (observed : g.demandStep h selectMethod = some (middle,chosen)) (diff : method ≠ chosen) :
    SelectedAt h g op middle method chosen ∧ Forward (op.registry h) method chosen ∧
      TypedReduct g j chosen := by
  obtain ⟨reg,_,_,n,fs,raw,t,m,u,_,route,origin,exp,rfl,rfl,visit,_⟩ := path
  have exact := (Graph.demandStep_iff graph selectMethod).mpr
    ⟨n,raw,_,_,exp,rfl,rfl,op,fs,t,m,u,reg,route,origin,rfl,rfl,visit⟩
  obtain rfl := (Prod.mk.inj (Option.some.inj (observed.symm.trans exact))).2
  refine ⟨?_,typed.method graph _⟩
  rcases selectMethod_shape u with same | ⟨arm,pick,final,hit⟩
  · exact (diff (by rw [same])).elim
  exact ⟨_,_,_,arm,_,_,_,route,origin,exp,visit,rfl,rfl,by rw [hit],pick,final⟩

def Header.expandGraph (h : Header) (dag : String) : Option Raw := do
  let g ← readGraph h dag
  g.expand 256 g.root

def observesSelection (source dag immediate chosen : String) : Bool :=
  (do
    let h ← header source
    let g ← readGraph h dag
    let method ← h.expandGraph immediate
    let arm ← h.expandGraph chosen
    let (middle,rhs) ← g.demandStep h
    return decide (rhs = method ∧ method ≠ arm ∧
      g.demandStep h selectMethod = some (middle,arm))) == some true

-- Only the original event opening is required. In particular the
-- projected pair and its selected lambda need no fresh annotations.
theorem observed_selection {source dag immediate chosen tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesSelection source dag immediate chosen = true) :
    ∃ s g j op mid method arm, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧ s.expandGraph immediate = some method ∧
      s.expandGraph chosen = some arm ∧ Demanded s g op mid method ∧
      SelectedAt s g op mid method arm ∧ Forward (op.registry s) method arm ∧
      TypedReduct g j mid ∧ TypedReduct g j method ∧ TypedReduct g j arm := by
  obtain ⟨s,g,j,src,graph,built,valid,checked⟩ := linked_demand link
  simp [observesSelection,src,graph,Option.bind_eq_some_iff] at seen
  obtain ⟨method,immediate,arm,chosen,mid,_,done,rfl,diff,sel⟩ := seen
  obtain ⟨_,op,path,reached,typed⟩ := (checked _ _).mp done
  obtain ⟨atMethod,forward,out⟩ := path.select graph typed sel diff
  exact ⟨_,_,_,_,_,_,_,src,graph,built,valid,immediate,chosen,path,
    atMethod,forward,reached,typed,out⟩

-- The projected method may have further callers. Consume precisely
-- the arguments of this dispatch, before restoring the caller's frames.
-- Every corresponding lambda must be visible before substitution.
private def strip : Nat → Raw → Option Raw
  | 0,t => some t
  | n+1,.lam t => strip n t
  | _,_ => none

private theorem strip_exact {n t b} (ok : strip n t = some b) : t = closeLams n b := by
  induction n generalizing t with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    cases t <;> try contradiction
    exact congrArg Raw.lam (ih ok)

private def fieldsBody (method : Raw) : Option Raw := do
  let (head,args) := spine method
  guard (!args.isEmpty)
  let body ← strip args.length (exposePairs head)
  guard (CoreReduct.fitsFields body args)
  return body

def applyFields (method : Raw) : Raw :=
  match fieldsBody method with
  | none => selectMethod method
  | some b => instantiate (spine method).2.reverse 0 b

def BetaReduct (h : Header) (g : Graph) (j : EventProof.Judgment) (op : Operator)
    (middle immediate chosen result : Raw) : Prop :=
  match j with
  | .indexed .. => False
  | .core s _ p _ =>
    let grades := List.replicate s.globals.length Kernel.Grade.many
    ∃ n fs method b e u,
      let xs := (spine method).2
      xs ≠ [] ∧ SelectionSite h g op middle immediate chosen n fs method (closeLams xs.length b) ∧
      result = closeLams n (Demand.plug fs (instantiate xs.reverse 0 b)) ∧
      CoreReduct.Represents s g chosen e ∧
      Quantitative.verify s.globals grades s.target.ty e [] = some [] ∧
      CoreReduct.Sync s g b xs [] n fs e (Core.erase u) ∧
      CoreReduct.Erasure [] result (Core.erase u) ∧ Core.Steps (Core.erase e) (Core.erase u) ∧
      Quantitative.verify s.globals grades s.target.ty u [] = some [] ∧
      run (Quantitative.flow grades s.target.ty u) = run p.flow

def observesBeta (source dag chosen result : String) : Bool :=
  (do
    let h ← header source
    let g ← readGraph h dag
    let arm ← h.expandGraph chosen
    let after ← h.expandGraph result
    let (middle,rhs) ← g.demandStep h applyFields
    return decide (g.indexed = false ∧ g.demandStep h selectMethod = some (middle,arm) ∧
      arm ≠ after ∧ rhs = after)) == some true

private theorem contract {reached middle immediate chosen result op}
    (graph : readGraph h dag = some g) (demand : Demanded h g op middle immediate)
    (selected : SelectedAt h g op middle immediate chosen)
    (observed : g.demandStep h applyFields = some (reached,result)) (diff : chosen ≠ result)
    (typed : TypedReduct g j chosen) (core : ∃ s g p bytes, j = .core s g p bytes) :
    Forward (op.registry h) chosen result ∧ BetaReduct h g j op middle immediate chosen result := by
  obtain ⟨n,fs,method,arm,site⟩ := selected
  obtain ⟨raw,t,call,route,origin,exp,visit,rfl,rfl,rfl,pick,final⟩ := site
  have actual := (Graph.demandStep_iff graph applyFields).mpr
    ⟨n,raw,_,_,exp,rfl,rfl,op,fs,t,call,method,demand.1,route,origin,rfl,rfl,visit⟩
  obtain rfl := (Prod.mk.inj (Option.some.inj (observed.symm.trans actual))).2
  obtain ⟨b,seen⟩ : ∃ b, fieldsBody method = some b := by
    cases hit : fieldsBody method with
    | some => exact ⟨_,rfl⟩
    | none =>
      have selected : selectMethod method = apps arm (spine method).2 := by
        simp only [selectMethod,pick.complete final]
      exact (diff (by rw [applyFields,hit,selected])).elim
  have hit := seen
  simp [fieldsBody,guard,Option.bind_eq_some_iff,pick.complete final] at hit
  obtain ⟨nonempty,binder,_⟩ := hit
  obtain rfl := strip_exact binder
  rw [applyFields,seen]
  refine ⟨close_forward (Demand.map_forward ((CoreReduct.beta_parallel _ _).2 _) _) n,?_⟩
  obtain ⟨s,g',p,bytes,rfl⟩ := core
  obtain ⟨e,rep,ok,runs⟩ := typed
  have checked := ok
  unfold Quantitative.verify at checked
  split at checked <;> try contradiction
  rename_i good
  obtain ⟨u,sync,valid,same⟩ := rep.recheck nonempty ok
  obtain ⟨repr,steps⟩ := sync.effect
  have accepted := (congrFun same []).trans ok
  refine ⟨n,fs,method,b,e,u,nonempty,⟨raw,t,call,route,origin,exp,visit,rfl,rfl,rfl,pick,final⟩,
    rfl,rep,ok,sync,repr,steps,accepted,?_⟩
  unfold Quantitative.verify at accepted
  rw [if_pos ⟨good.1,good.2.1,valid⟩] at accepted
  exact (reusable accepted).trans ((reusable checked).symm.trans runs)

theorem observed_beta {source dag immediate chosen result tape record}
    (link : EventProof.linkText dag source tape record = true)
    (selection : observesSelection source dag immediate chosen = true)
    (step : observesBeta source dag chosen result = true) :
    ∃ s g j op mid method arm out, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧ s.expandGraph immediate = some method ∧
      s.expandGraph chosen = some arm ∧ s.expandGraph result = some out ∧
      Demanded s g op mid method ∧ SelectedAt s g op mid method arm ∧
      Forward (op.registry s) method arm ∧ Forward (op.registry s) arm out ∧
      TypedReduct g j method ∧ TypedReduct g j arm ∧ BetaReduct s g j op mid method arm out := by
  obtain ⟨s,g,j,op,mid,method,arm,src,graph,built,valid,read,sel,demand,selected,
    start,_,typed,checked⟩ := observed_selection link selection
  simp [observesBeta,src,graph,sel,Option.bind_eq_some_iff] at step
  obtain ⟨out,done,_,_,after,core,_,diff,rfl⟩ := step
  have plain : ∃ s g p bytes, j = .core s g p bytes := by
    simp [EventProof.interpret,graph,core,Option.bind_eq_some_iff] at built
    obtain ⟨_,_,_,_,_,_,rfl⟩ := built
    exact ⟨_,_,_,_,rfl⟩
  obtain ⟨forward,result⟩ := contract graph demand selected after diff checked plain
  exact ⟨_,_,_,_,_,_,_,_,src,graph,built,valid,read,sel,done,demand,selected,
    start,forward,typed,checked,result⟩

#print axioms TypedReduct.select
#print axioms TypedReduct.method
#print axioms Demanded.select
#print axioms observed_selection
#print axioms observed_beta
end No.EventText
