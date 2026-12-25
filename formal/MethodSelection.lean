import ProjectedOpen
import MixedSelection
import HandlerFields
import MixedMethod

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

-- The chosen binder prefix must be visible before substitution.
-- A function supplied as a field cannot introduce the next binder.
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

-- Distinguish natural, object, type and motive arguments in the
-- actual lexical telescope before selecting an evaluation rule.
def outerDepth : Raw → Nat
  | .lam body => outerDepth body + 1
  | _ => 0

private theorem outerDepth_close {t} (stop : ∀ a, t ≠ Raw.lam a) (n) :
    outerDepth (closeLams n t) = n := by
  induction n with
  | zero => rw [closeLams,outerDepth.eq_2 _ stop]
  | succ n ih => rw [closeLams,outerDepth,ih]

def fieldLayout (h : Header) (g : Graph) : Option (Option MixedReduct.Layout) := do
  if g.indexed then
    let s ← IndexEvents.model h g
    let before ← g.expand 256 g.root
    return some (← MixedReduct.bodyLayout (outerDepth before) (MixedReduct.layout s.globals) s.goal)
  else return none

def LayoutAt (n : Nat) (scope : Option MixedReduct.Layout) : EventProof.Judgment → Prop
  | .core .. => scope = none
  | .indexed (s:=s) _ _ =>
      ∃ env, scope = some env ∧ MixedReduct.bodyLayout n (MixedReduct.layout s.globals) s.goal = some env

theorem layout_at {scope n raw} (graph : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (roles : fieldLayout h g = some scope)
    (expanded : g.expand 256 g.root = some (closeLams n raw))
    (stop : ∀ a, raw ≠ Raw.lam a) : LayoutAt n scope j := by
  simp [EventProof.interpret,graph,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,built⟩ := built
  cases branch : g.indexed with
  | false =>
    simp [branch,Option.bind_eq_some_iff] at built
    obtain ⟨_,_,_,_,rfl⟩ := built
    simpa [LayoutAt,fieldLayout,branch] using roles.symm
  | true =>
    simp [branch,Option.bind_eq_some_iff] at built
    obtain ⟨s,model,_,_,rfl⟩ := built
    simp [fieldLayout,branch,model,expanded,outerDepth_close stop,Option.bind_eq_some_iff] at roles
    obtain ⟨env,matched,rfl⟩ := roles
    exact ⟨env,rfl,matched⟩

-- Stop at the first unknown role or missing binder. In
-- particular, a lambda supplied by substitution cannot extend the
-- part of the method recognized at the original site.
private def visiblePrefix (env : MixedReduct.Layout) : Nat → List Raw → List Raw × List Raw
  | n+1,x::xs =>
    match MixedReduct.classify env x with
    | none => ([],x::xs)
    | some _ =>
      let (front,rest) := visiblePrefix env n xs
      (x::front,rest)
  | _,args => ([],args)

-- A later field would require both a remaining visible binder and
-- a checked role for the operand at this exact position.
def MixedReduct.Stopped (env : MixedReduct.Layout) (n : Nat) (front rest : List Raw) : Prop :=
  ∀ x xs, rest = x::xs → front.length = n ∨ MixedReduct.classify env x = none

private theorem visiblePrefix_ok (env n args) :
    let z := visiblePrefix env n args
    args = z.1 ++ z.2 ∧ ∃ vs, MixedReduct.Inputs env z.1 vs ∧ MixedReduct.Stopped env n z.1 z.2 := by
  induction args generalizing n with
  | nil => cases n <;> exact ⟨rfl,_,.nil,by simp [MixedReduct.Stopped,visiblePrefix]⟩
  | cons x xs ih =>
    cases n with
    | zero => exact ⟨rfl,_,.nil,fun _ _ _ => .inl rfl⟩
    | succ n =>
      rw [visiblePrefix]
      cases hit : MixedReduct.classify env x
      · refine ⟨rfl,_,.nil,?_⟩
        rintro y ys eq
        obtain ⟨rfl,_⟩ := List.cons.inj eq
        exact .inr hit
      · have read := MixedReduct.classified hit
        specialize ih n
        cases prefixAt : visiblePrefix env n xs with
        | mk front rest =>
          rw [prefixAt] at ih
          obtain ⟨eq,vs,indices,stopped⟩ := ih
          exact ⟨congrArg (List.cons _) eq,_,indices.prepend read,
            fun y ys e => (stopped y ys e).imp_left (congrArg Nat.succ)⟩

private def partition (scope : Option MixedReduct.Layout) (n : Nat) (args : List Raw) :
    Option (List Raw × List Raw) := do
  let parts := match scope with
    | none => (args,[])
    | some env => visiblePrefix env n args
  guard (!parts.1.isEmpty)
  return parts

private theorem partition_ok {scope n args front rest}
    (hit : partition scope n args = some (front,rest)) :
    args = front ++ rest ∧ front ≠ [] ∧
      match scope with
      | none => rest = []
      | some env => ∃ vs, MixedReduct.Inputs env front vs ∧ MixedReduct.Stopped env n front rest := by
  cases scope with
  | none =>
    simp [partition,guard,Option.bind_eq_some_iff] at hit
    obtain ⟨nonempty,rfl,rfl⟩ := hit
    exact ⟨by simp,nonempty,rfl⟩
  | some env =>
    simp [partition,guard,Option.bind_eq_some_iff] at hit
    have result := visiblePrefix_ok env n args
    rw [hit.2] at result
    rw [hit.2] at hit
    exact ⟨result.1,hit.1,result.2⟩

private def fieldsBody (scope : Option MixedReduct.Layout) (method : Raw) :
    Option (List Raw × List Raw × Raw) := do
  let (head,args) := spine method
  let arm := exposePairs head
  let (front,rest) ← partition scope (outerDepth arm) args
  let body ← strip front.length arm
  guard (CoreReduct.fitsFields body front rest)
  return (front,rest,body)

def replayFields (scope : Option MixedReduct.Layout) (method : Raw) : Raw :=
  match fieldsBody scope method with
  | none => selectMethod method
  | some (front,rest,b) => apps (instantiate front.reverse 0 b) rest

private theorem pending_context (fs : List Demand) (t : Raw) (args : List Raw) :
    Demand.plug (fs ++ (args.map Demand.arg).reverse) t = Demand.plug fs (apps t args) := by
  rw [← Demand.plug_args]
  simp [Demand.plug]

def BetaReduct (h : Header) (g : Graph) (j : EventProof.Judgment) (op : Operator)
    (middle immediate chosen result : Raw) : Prop :=
  ∃ n fs method b xs rest,
    (spine method).2 = xs ++ rest ∧
    xs ≠ [] ∧ SelectionSite h g op middle immediate chosen n fs method (closeLams xs.length b) ∧
    result = closeLams n (Demand.plug fs (apps (instantiate xs.reverse 0 b) rest)) ∧
    match j with
    | .core s _ p _ =>
      let grades := List.replicate s.globals.length Kernel.Grade.many
      rest = [] ∧ ∃ e u, CoreReduct.Represents s g chosen e ∧
        Quantitative.verify s.globals grades s.target.ty e [] = some [] ∧
        CoreReduct.Sync s g b xs [] n fs e (Core.erase u) ∧
        CoreReduct.Erasure [] result (Core.erase u) ∧ Core.Steps (Core.erase e) (Core.erase u) ∧
        Quantitative.verify s.globals grades s.target.ty u [] = some [] ∧
        run (Quantitative.flow grades s.target.ty u) = run p.flow
    | .indexed (s:=s) p _ =>
      ∃ env vs e u, MixedReduct.bodyLayout n (MixedReduct.layout s.globals) s.goal = some env ∧
        MixedReduct.Inputs env xs vs ∧ MixedReduct.Stopped env (outerDepth (closeLams xs.length b)) xs rest ∧
        replayFields (some env) method = apps (instantiate xs.reverse 0 b) rest ∧
        MixedReduct.Represents g chosen e ∧ Index.verify s.globals s.goal e ∧
        MixedReduct.applyIn (MixedReduct.applyInputs vs) n (fs ++ (rest.map Demand.arg).reverse) e = some u ∧
        MixedReduct.View [] result u ∧ Index.verify s.globals s.goal u ∧
        run (Index.Proof.flow (Index.signature s.globals) u) = run p.flow

def observesBeta (source dag chosen result : String) : Bool :=
  (do
    let h ← header source
    let g ← readGraph h dag
    let arm ← h.expandGraph chosen
    let after ← h.expandGraph result
    let scope ← fieldLayout h g
    let (middle,rhs) ← g.demandStep h (replayFields scope)
    return decide (g.demandStep h selectMethod = some (middle,arm) ∧
      arm ≠ after ∧ rhs = after)) == some true

private theorem contract {scope reached middle immediate chosen result op}
    (graph : readGraph h dag = some g) (demand : Demanded h g op middle immediate)
    (selected : SelectedAt h g op middle immediate chosen)
    (built : EventProof.interpret h dag = some j) (roles : fieldLayout h g = some scope)
    (observed : g.demandStep h (replayFields scope) = some (reached,result))
    (diff : chosen ≠ result) (typed : TypedReduct g j chosen) :
    Forward (op.registry h) chosen result ∧ BetaReduct h g j op middle immediate chosen result := by
  obtain ⟨n,fs,method,arm,site⟩ := selected
  obtain ⟨raw,t,call,route,origin,exp,visit,rfl,rfl,rfl,pick,final⟩ := site
  have actual := (Graph.demandStep_iff graph (replayFields scope)).mpr
    ⟨n,raw,_,_,exp,rfl,rfl,op,fs,t,call,method,demand.1,route,origin,rfl,rfl,visit⟩
  obtain rfl := (Prod.mk.inj (Option.some.inj (observed.symm.trans actual))).2
  have atSite : Demand.FiredAt h g raw (Demand.plug fs call) (Demand.plug fs method) :=
    ⟨op,fs,t,call,method,demand.1,route,origin,rfl,rfl,visit⟩
  have kinds := layout_at graph built roles exp atSite.not_lam
  have selected : selectMethod method = apps arm (spine method).2 := by
    simp only [selectMethod,pick.complete final]
  obtain ⟨xs,rest,b,seen⟩ : ∃ xs rest b, fieldsBody scope method = some (xs,rest,b) := by
    cases hit : fieldsBody scope method with
    | some pair => exact ⟨_,_,_,rfl⟩
    | none => exact (diff (by rw [replayFields,hit,selected])).elim
  have hit := seen
  simp [fieldsBody,guard,Option.bind_eq_some_iff,pick.complete final] at hit
  obtain ⟨xs,rest,parts,b,binder,_,rfl,rfl,rfl⟩ := hit
  obtain ⟨args,nonempty,permit⟩ := partition_ok parts
  obtain rfl := strip_exact binder
  have exposed : Demand.plug fs (apps (closeLams xs.length b) (spine method).2) =
      Demand.plug (fs ++ (rest.map Demand.arg).reverse) (apps (closeLams xs.length b) xs) := by
    rw [args,pending_context]
    simp [apps,List.foldl_append]
  simp only [replayFields,seen]
  refine ⟨?_,n,fs,method,b,xs,rest,args,nonempty,
    ⟨raw,t,call,route,origin,exp,visit,rfl,rfl,rfl,pick,final⟩,rfl,?_⟩
  · rw [exposed,← pending_context fs _ rest]
    exact close_forward (Demand.map_forward ((CoreReduct.beta_parallel _ _).2 _) _) n
  rw [exposed] at typed ⊢
  cases j with
  | core =>
    cases kinds
    cases permit
    simp only [List.map_nil,List.reverse_nil,List.append_nil,apps,List.foldl_nil] at typed ⊢
    obtain ⟨e,rep,ok,runs⟩ := typed
    have checked := ok
    unfold Quantitative.verify at checked
    split at checked <;> try contradiction
    rename_i good
    obtain ⟨u,sync,valid,same⟩ := rep.recheck nonempty ok
    obtain ⟨repr,steps⟩ := sync.effect
    have accepted := (congrFun same []).trans ok
    refine ⟨trivial,e,u,rep,ok,sync,repr,steps,accepted,?_⟩
    unfold Quantitative.verify at accepted
    rw [if_pos ⟨good.1,good.2.1,valid⟩] at accepted
    exact (reusable accepted).trans ((reusable checked).symm.trans runs)
  | indexed =>
    obtain ⟨env,rfl,inside⟩ := kinds
    obtain ⟨e,rep,ok,runs⟩ := typed
    obtain ⟨vs,read,stoppedAfter⟩ := permit
    rw [← pending_context fs _ rest]
    obtain ⟨u,whereAt,view,verified,same⟩ := MixedReduct.verified_inputs graph inside read nonempty
      (body:=b) (fs:=fs ++ (rest.map Demand.arg).reverse) rep ok
    exact ⟨env,vs,e,u,inside,read,stoppedAfter,by rw [replayFields,seen],
      rep,ok,whereAt,view,verified,same.trans runs⟩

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
  obtain ⟨out,done,scope,roles,_,_,after,_,diff,rfl⟩ := step
  obtain ⟨forward,result⟩ := contract graph demand selected built roles after diff checked
  exact ⟨_,_,_,_,_,_,_,_,src,graph,built,valid,read,sel,done,demand,selected,
    start,forward,typed,checked,result⟩

#print axioms TypedReduct.select
#print axioms TypedReduct.method
#print axioms Demanded.select
#print axioms observed_selection
#print axioms observed_beta
end No.EventText
