import ProjectedOpen
import MixedSelection
import MethodBeta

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
def SelectedAt (h : Header) (g : Graph) (op : Operator) (reached immediate selected : Raw) : Prop :=
  ∃ n fs raw t call method arm, Demand.Route h g fs ∧ Demand.Path raw fs t ∧
    g.expand 256 g.root = some (closeLams n raw) ∧ op.Exposes t call method ∧
    reached = closeLams n (Demand.plug fs call) ∧
    immediate = closeLams n (Demand.plug fs method) ∧
    selected = closeLams n (Demand.plug fs (apps arm (spine method).2)) ∧
    Selection (spine method).1 arm ∧ (∀ side x, arm ≠ .proj side x)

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
  exact ⟨_,_,_,_,_,_,arm,route,origin,exp,visit,rfl,rfl,by rw [hit],pick,final⟩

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

private def callBeta : Raw → Option Raw
  | .app (.lam b) x => some (instantiate [x] 0 b)
  | _ => none

-- Keep the raw term of the substitution, including erased type
-- applications. Only its Core evidence is compared after erasure.
def BetaReduct (g : Graph) (j : EventProof.Judgment) (chosen result : Raw) : Prop :=
  match j with
  | .indexed .. => False
  | .core s _ p _ =>
    let grades := List.replicate s.globals.length Kernel.Grade.many
    ∃ e u, CoreReduct.Represents s g chosen e ∧
      Quantitative.verify s.globals grades s.target.ty e [] = some [] ∧
      CoreReduct.Erasure [] result (Core.erase u) ∧ Core.Reduce (Core.erase e) (Core.erase u) ∧
      Quantitative.verify s.globals grades s.target.ty u [] = some [] ∧
      run (Quantitative.flow grades s.target.ty u) = run p.flow

def observesBeta (source dag chosen result : String) : Bool :=
  (do
    let h ← header source
    let g ← readGraph h dag
    let arm ← h.expandGraph chosen
    let after ← h.expandGraph result
    return decide (g.indexed = false ∧ underLams callBeta arm = some after)) == some true

theorem observed_beta {source dag immediate chosen result tape record}
    (link : EventProof.linkText dag source tape record = true)
    (selection : observesSelection source dag immediate chosen = true)
    (step : observesBeta source dag chosen result = true) :
    ∃ s g j op mid method arm out, header source = some s ∧ readGraph s dag = some g ∧
      EventProof.interpret s dag = some j ∧ j.valid ∧ s.expandGraph immediate = some method ∧
      s.expandGraph chosen = some arm ∧ s.expandGraph result = some out ∧
      Demanded s g op mid method ∧ SelectedAt s g op mid method arm ∧
      Forward (op.registry s) method arm ∧ Forward (op.registry s) arm out ∧
      TypedReduct g j method ∧ TypedReduct g j arm ∧ BetaReduct g j arm out := by
  obtain ⟨s,g,j,op,mid,method,arm,src,graph,built,valid,read,sel,demand,selected,
    start,_,typed,checked⟩ := observed_selection link selection
  simp [observesBeta,src,graph,sel,Option.bind_eq_some_iff] at step
  obtain ⟨out,done,core,step⟩ := step
  obtain ⟨n,t,u,rfl,rfl,red⟩ := underLams_some step
  have shape : ∃ b x, t = .app (.lam b) x ∧ u = instantiate [x] 0 b := by
    unfold callBeta at red
    split at red <;> grind
  obtain ⟨b,x,rfl,rfl⟩ := shape
  refine ⟨_,_,_,_,_,_,_,_,src,graph,built,valid,read,sel,done,demand,selected,
    start,close_forward .beta n,typed,checked,?_⟩
  simp [EventProof.interpret,graph,core,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,s,_,p,_,rfl⟩ := built
  obtain ⟨e,rep,ok,runs⟩ := checked
  obtain ⟨u,repr,reduce,_,same⟩ := rep.beta_under ok
  have good := (congrFun same []).trans ok
  refine ⟨e,u,rep,ok,repr,reduce,good,?_⟩
  unfold Quantitative.verify at ok good
  split at ok <;> try contradiction
  split at good <;> try contradiction
  exact (reusable good).trans ((reusable ok).symm.trans runs)

#print axioms TypedReduct.select
#print axioms TypedReduct.method
#print axioms Demanded.select
#print axioms observed_selection
#print axioms observed_beta
end No.EventText
