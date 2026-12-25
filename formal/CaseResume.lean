import MethodSelection

/- Contract an application using the indexed evidence itself. Its
   annotations can survive a prior substitution even when the raw
   operand no longer occurs at any node of the source graph. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)

def betaReady : Proof → Bool
  | .convert _ p => betaReady p
  | .app _ d _ y => d != .base .nat || (quotedNatural y).isSome
  | _ => true

-- A derived grade-zero argument can have been normalized. Read the
-- written operand for substitution so that its syntax is preserved.
def betaProof (ks : Roles) (x : Raw) : Proof → Option Proof
  | .convert a p => (betaProof ks x p).map (.convert a)
  | p@(.app _ d _ y) =>
    if d = .base .nat then do appendIndex some (← quotedNatural y) p
    else appendObject some p
  | p@(.atNat ..) => do appendIndex some (← readIx ks (← parseIndex x)) p
  | p => appendParameter some p

private theorem quoted_view {ks t e v} (input : View ks t e) (hit : quotedNatural e = some v) :
    ∃ y, t = indexRaw y ∧ readIx ks y = some v ∧ ∀ grades, e.flow grades = v.flow grades := by
  induction input <;> simp [quotedNatural] at hit
  case natural read => subst v; exact ⟨_,rfl,read,fun _ => rfl⟩
  case convert ih =>
    obtain ⟨y,rfl,read,same⟩ := ih hit
    exact ⟨y,rfl,read,same⟩

private abbrev Fits (ks : Roles) :=
  Proof.fitsIn (ks.count .motive) (ks.count .typeVar) (ks.count .index)

theorem beta_view {ks body x e objects grades goal}
    (ready : betaReady e) (view : View ks (.app (.lam body) x) e)
    (ok : Index.check objects goal e) (fit : Fits ks e) :
    ∃ u, betaProof ks x e = some u ∧ View ks (Eliminators.instantiate [x] 0 body) u ∧
      Index.check objects goal u ∧ Fits ks u ∧ Simulates (e.flow grades) (u.flow grades) := by
  generalize src : Raw.app (.lam body) x = t at view
  induction view generalizing goal
  case natural t => rename_i raw _; cases raw <;> cases src
  case convert a _ ih =>
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true] at ok fit
    obtain ⟨u,done,raw,typed,bounds,use⟩ := ih ready ok.2 fit.2 src
    exact ⟨_,by rw [betaProof,done]; rfl,.convert raw,
      Bool.and_eq_true_iff.mpr ⟨ok.1,typed⟩,Bool.and_eq_true_iff.mpr ⟨fit.1,bounds⟩,use⟩
  all_goals cases src
  case app =>
    rename_i ks f y q d fn _ operand _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true] at ok fit
    by_cases nat : d = .base .nat
    · subst d
      have present : (quotedNatural y).isSome := by simpa [betaReady] using ready
      obtain ⟨v,hit⟩ := Option.isSome_iff_exists.mp present
      obtain ⟨_,rfl,read,same⟩ := quoted_view operand hit
      rw [arrow,if_pos rfl] at ok
      obtain ⟨z,done,raw,typed,bounds,use⟩ :=
        next_valid (goal:=goal) (tag:=none) (grades:=grades) read fn ok.1 fit.1.2 rfl
      refine ⟨z,?_,raw,typed,bounds,?_⟩
      · rw [betaProof,if_pos rfl,hit]
        exact done
      · rw [Proof.flow,same]
        exact use
    · rw [arrow,if_neg nat] at ok
      obtain ⟨z,done,raw,typed,bounds,use⟩ :=
        object_valid (grades:=grades) nat fn operand ok.1 ok.2 fit.1.2 fit.2 fit.1.1
      exact ⟨z,by rw [betaProof,if_neg nat]; exact done,raw,typed,bounds,use⟩
  case atNat =>
    rename_i ks f written u v q b read same fn _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨rfl,checked⟩ := ok
    have eq : u.normal = v.normal := same.elim (congrArg Ix.normal) And.right
    obtain ⟨z,done,raw,typed,bounds,use⟩ := next_valid
      (goal:=normal (inst b v)) (tag:=some b) (grades:=grades) read fn checked fit.1.2
      ⟨rfl,(inst_congr rfl eq).symm,fit.1.1⟩
    refine ⟨z,?_,raw,typed,bounds,?_⟩
    · rw [betaProof,show parseIndex (indexRaw written) = some written from parseIndex_iff.mpr rfl]
      simpa only [Option.bind_eq_bind,Option.bind_some,read] using done
    · rcases same with rfl | ⟨rfl,_⟩
      · exact use
      · intro budget residual paid
        apply use
        simpa [Proof.flow,Quantitative.arg,run] using paid
  case atTy =>
    rename_i ks f a b fn _ _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨rfl,checked⟩ := ok
    obtain ⟨z,done,raw,typed,bounds,same⟩ := specialize_at (x:=x) (grades:=grades)
      (k:=.typeVar) (w:=0) (View.binder fn) checked fit.2 fit.1.1 fit.1.2 rfl
    rw [TypeSubst.type_zero] at typed
    exact ⟨z,by simp only [betaProof,appendParameter,Option.bind_some]; exact done,raw,typed,bounds,
      Simulates.of_eq (congrArg run same)⟩
  case atMotive =>
    rename_i ks f k p b fn _ _
    simp only [Index.check,Fits,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok fit
    obtain ⟨⟨rfl,width⟩,checked⟩ := ok
    obtain ⟨z,done,raw,typed,bounds,same⟩ := specialize_at (x:=x) (grades:=grades)
      (k:=.motive) (View.binder fn) checked fit.2 fit.1.1 fit.1.2 rfl
    rw [TypeSubst.motive_zero _ width] at typed
    exact ⟨z,by simp only [betaProof,appendParameter,width,if_true,Option.bind_some]; exact done,
      raw,typed,bounds,Simulates.of_eq (congrArg run same)⟩

#print axioms beta_view

end No.EventText.MixedReduct

/- A selected handler can put a lambda from one of its fields in
   function position. Contract that newly exposed application where
   the waiting outer subject demands it. The result need only supply
   its graph for comparison, since the source gives the evidence. -/
namespace No.EventText
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (apps instantiate)

namespace MixedReduct

-- A substituted type argument need not have a graph node. Here a
-- natural proof must still be readable as an arithmetic expression.
def resumable (env : Layout) (x : Raw) : Bool :=
  ((parseIndex x).bind (readIx env.roles)).isSome ||
    erasedField env.roles x || (stableShape env x).knownObject

private theorem can_beta {env : Layout} {objects : List Ty} {x b e goal}
    (allowed : resumable env x) (slots : objects.map shape = env.slots)
    (src : View env.roles (.app (.lam b) x) e) (ok : Index.check objects goal e) :
    betaReady e := by
  obtain ⟨ks,slots'⟩ := env
  obtain rfl : objects.map shape = slots' := slots
  change View ks (.app (.lam b) x) e at src
  generalize raw : Raw.app (.lam b) x = t at src
  induction src generalizing goal
  case natural => rfl
  case convert ih => exact ih (Bool.and_eq_true_iff.mp ok).2 allowed raw
  all_goals cases raw
  all_goals try rfl
  case app =>
    rename_i inner fn arg q d head _ operand _
    by_cases nat : d = .base .nat
    · subst d
      simp only [resumable,Bool.or_eq_true] at allowed
      rcases allowed with (ix|erased)|obj
      · obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ix
        obtain ⟨_,parsed,read⟩ := Option.bind_eq_some_iff.mp hit
        obtain rfl := parseIndex_iff.mp parsed
        simp [betaReady,View.quoted operand read]
      · exact (erased_not_term erased operand).elim
      · exact (Shape.excludes_nat (View.stable operand (Bool.and_eq_true_iff.mp ok).2) obj rfl).elim
    · simp [betaReady,nat]

def resumeAction (env : Layout) (rest : List Raw) (vs : List Field) (x : Raw) (e : Proof) :=
  ((rest.map Demand.arg).reverse.foldr frame (applyInputs vs) e).bind (betaProof env.roles x)

theorem verified_resume {s dag g n fs goal objects env xs vs rest b y x e}
    (graph : readGraph s dag = some g)
    (roles : bodyLayout n (layout objects) goal = some env)
    (read : Inputs env xs vs) (more : xs ≠ [])
    (src : Represents g (closeLams n (Demand.plug fs
      (apps (closeLams xs.length b) (xs ++ rest)))) e)
    (ok : Index.verify objects goal e)
    (exposed : apps (instantiate xs.reverse 0 b) rest = .app (.lam y) x)
    (allowed : resumable env x) :
    ∃ out, applyIn (resumeAction env rest vs x) n fs e = some out ∧
      View [] (closeLams n (Demand.plug fs (instantiate [x] 0 y))) out ∧
      Index.verify objects goal out ∧
      run (out.flow (Index.signature objects)) = run (e.flow (Index.signature objects)) := by
  let call := apps (closeLams xs.length b) xs
  have hot : ¬ MethodStep.inert true call := by
    unfold call
    cases xs with
    | nil => contradiction
    | cons x xs => exact active xs (by simp [closeLams,MethodStep.inert])
  let frames := (rest.map Demand.arg).reverse
  have original : apps (closeLams xs.length b) (xs ++ rest) = Demand.plug frames call := by
    unfold frames
    rw [Demand.plug_args]
    simp [apps,List.foldl_append,call]
  rw [original] at src
  apply verified_action graph roles (beneath hot frames) _ src ok
  have step : Action g env (Demand.plug frames call)
      (Demand.plug frames (instantiate xs.reverse 0 b))
      (frames.foldr frame (applyInputs vs)) :=
    Action.frames graph hot (consume_inputs graph read b) frames
  rw [show Demand.plug frames (instantiate xs.reverse 0 b) = .app (.lam y) x from
    (Demand.plug_args _ _).trans exposed] at step
  intro ctx gs ty p slots view check fit
  obtain ⟨u,done,before,typed,valid,used⟩ := step (grades:=gs) slots view check fit
  obtain ⟨v,hit,after,typed',valid',paid⟩ :=
    beta_view (grades:=gs) (can_beta allowed slots before typed) before typed valid
  exact ⟨v,by rw [resumeAction,done,Option.bind_some]; exact hit,after,typed',valid',
    Simulates.trans used paid⟩

#print axioms verified_resume
end MixedReduct

-- The waiting site ends with a complete subject and handler frame.
-- The caller's typed syntax supplies every other operand.
deriving instance DecidableEq for Demand

private def boundary (env : MixedReduct.Layout) (c d : Demand.Focus) : Bool :=
  match replayFields (some env) c.method,d.reached with
  | .app (.lam body) x, .app (.app fn value) h =>
    MixedReduct.resumable env x && CoreReduct.fitsFields body [x] &&
      decide (c.frames = d.frames ++ [.arg h,.subject fn] ∧ value = instantiate [x] 0 body)
  | _,_ => false

private theorem boundary_ok {env c d} (accepted : boundary env c d) :
    ∃ fn h body x, c.frames = d.frames ++ [.arg h,.subject fn] ∧
      replayFields (some env) c.method = .app (.lam body) x ∧
      MixedReduct.resumable env x ∧
      d.reached = .app (.app fn (instantiate [x] 0 body)) h := by
  unfold boundary at accepted
  split at accepted
  · rename_i body x fn value handlers redex target
    simp only [Bool.and_eq_true,decide_eq_true_eq] at accepted
    obtain ⟨⟨ok,_⟩,frames,rfl⟩ := accepted
    exact ⟨fn,handlers,body,x,frames,redex,ok,target⟩
  · contradiction

-- Compare the complete sequence against one focused occurrence.
-- Replaying the input traversal separately at each stage is unnecessary.
private def atSite (n : Nat) (c : Demand.Focus) (f : Raw → Raw) :=
  closeLams n (Demand.plug c.frames (f c.method))

def observesResume (source dag immediate chosen beta after : String) : Bool :=
  (do
    let h ← header source
    let g ← readGraph h dag
    let method ← h.expandGraph immediate
    let arm ← h.expandGraph chosen
    let result ← h.expandGraph beta
    let (n,c) ← g.focus h
    let env ← (← fieldLayout h g)
    guard (atSite n c id = method ∧ method ≠ arm ∧ atSite n c selectMethod = arm ∧
      arm ≠ result ∧ atSite n c (replayFields (some env)) = result)
    let other ← readGraph h after
    let (m,d) ← other.focus h
    let out ← other.expand 256 other.root
    return boundary env c d && decide (n = m ∧ out = closeLams n (Demand.plug d.frames d.reached))) ==
      some true

def Resumed (s : Header) (g r : Graph) (j : EventProof.Judgment) (arm before after : Raw) : Prop :=
  ∃ n c d fn h b x, g.focus s = some (n,c) ∧ r.focus s = some (n,d) ∧
    c.frames = d.frames ++ [.arg h,.subject fn] ∧
    before = closeLams n (Demand.plug c.frames (.app (.lam b) x)) ∧
    d.reached = .app (.app fn (instantiate [x] 0 b)) h ∧
    after = closeLams n (Demand.plug d.frames d.reached) ∧
    (∃ outer : Operator, outer.Registered s r ∧ Demand.Route s r d.frames ∧
      outer.Principal d.reached d.method) ∧
    match j with
    | .core .. => False
    | .indexed (s:=st) p _ =>
      ∃ env xs rest vs e out, (Eliminators.spine c.method).2 = xs ++ rest ∧
        MixedReduct.Inputs env xs vs ∧
        MixedReduct.bodyLayout n (MixedReduct.layout st.globals) st.goal = some env ∧
        MixedReduct.Represents g arm e ∧ Index.verify st.globals st.goal e ∧
        MixedReduct.applyIn (MixedReduct.resumeAction env rest vs x) n c.frames e = some out ∧
        MixedReduct.View [] after out ∧ Index.verify st.globals st.goal out ∧
        run (out.flow (Index.signature st.globals)) = run p.flow

private theorem resumed_at {h g r dag j op mid immediate arm beta out n m c d env text}
    (src : readGraph h dag = some g)
    (built : EventProof.interpret h dag = some j) (accepted : j.valid)
    (redex : Demanded h g op mid immediate)
    (typed : BetaReduct h g j op mid immediate arm beta)
    (scope : fieldLayout h g = some (some env))
    (focus : g.focus h = some (n,c)) (post : readGraph h text = some r)
    (next : r.focus h = some (m,d)) (check : boundary env c d)
    (same : n = m) (actual : out = closeLams n (Demand.plug d.frames d.reached)) :
    Eliminators.Forward (op.registry h) beta out ∧ Resumed h g r j arm beta out := by
  subst m out
  obtain ⟨_,_,outer,_,reg,route,_,exposed⟩ := (Graph.focus_iff post).mp next
  obtain ⟨k,frames,method,b,xs,rest,args,nonempty,site,rfl,evidence⟩ := typed
  obtain ⟨raw,t,call,path,origin,exp,visit,_,_,rfl,_⟩ := site
  have found : g.focus h = some (k,⟨frames,call,method⟩) :=
    (Graph.focus_iff src).mpr ⟨raw,exp,op,t,redex.1,path,origin,visit⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (focus.symm.trans found))
  have step : Demand.FiredAt h g raw (Demand.plug frames call) (Demand.plug frames method) :=
    ⟨op,_,_,_,_,redex.1,path,origin,rfl,rfl,visit⟩
  have layout := layout_at src built scope exp step.not_lam
  obtain ⟨fn,handler,y,x,stack,head,allow,principal⟩ := boundary_ok check
  change frames = _ at stack
  change replayFields _ method = _ at head
  cases j with
  | core => contradiction
  | indexed =>
    obtain ⟨_,eq,inside⟩ := layout
    cases eq
    obtain ⟨env',vs,e,u,sc,read,_,replay,rep,valid,_,_,_,_⟩ := evidence
    cases Option.some.inj (inside.symm.trans sc)
    rw [replay] at head
    have chosen := rep
    rw [args] at rep
    obtain ⟨v,applyEq,view,checked,runEq⟩ :=
      MixedReduct.verified_resume src inside read nonempty rep valid head allow
    have reached : Demand.plug d.frames d.reached = Demand.plug frames (instantiate [x] 0 y) := by
      rw [principal,stack]
      simp [Demand.plug,Demand.fill]
    constructor
    · rw [head,reached]
      exact close_forward (Demand.map_forward .beta frames) _
    · refine ⟨_,_,_,fn,handler,y,x,focus,next,stack,?_,principal,rfl,
        ⟨outer,reg,route,exposed.principal⟩,_,_,_,_,_,v,args,read,inside,chosen,valid,
        applyEq,?_,checked,?_⟩
      · rw [head]
      · rwa [reached]
      · have paid := of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2
        exact runEq.trans ((reusable paid).trans (reusable accepted.2.2.2).symm)

theorem observed_resume {source dag immediate arm beta after tape record}
    (link : EventProof.linkText dag source tape record = true)
    (seen : observesResume source dag immediate arm beta after = true) :
    ∃ h g r j op mid method chosen result out,
      header source = some h ∧ readGraph h dag = some g ∧ readGraph h after = some r ∧
      EventProof.interpret h dag = some j ∧ j.valid ∧ h.expandGraph immediate = some method ∧
      h.expandGraph arm = some chosen ∧ h.expandGraph beta = some result ∧
      r.expand 256 r.root = some out ∧ Demanded h g op mid method ∧
      SelectedAt h g op mid method chosen ∧ BetaReduct h g j op mid method chosen result ∧
      Eliminators.Forward (op.registry h) result out ∧ Resumed h g r j chosen result out := by
  simp [observesResume,Option.bind_eq_some_iff,guard] at seen
  obtain ⟨h,src,g,graph,method,first,chosen,second,result,third,n,c,focus,sc,scope,env,rfl,
    ⟨before,diff,pick,more,done⟩,r,post,m,d,next,out,raw,bound,same,after⟩ := seen
  have selection : observesSelection source dag immediate arm = true := by
    simp [observesSelection,src,graph,first,second,Graph.demandStep,focus,Demand.Focus.observe]
    exact ⟨before,diff,pick⟩
  have contract : observesBeta source dag arm beta = true := by
    simp [observesBeta,src,graph,second,third,scope,Graph.demandStep,focus,Demand.Focus.observe]
    exact ⟨pick,more,done⟩
  obtain ⟨_,_,j,op,mid,_,_,_,src',graph',built,valid,first',second',third',redex,selected,
    _,_,_,_,typed⟩ := observed_beta link selection contract
  cases Option.some.inj (src.symm.trans src')
  cases Option.some.inj (graph.symm.trans graph')
  cases Option.some.inj (first.symm.trans first')
  cases Option.some.inj (second.symm.trans second')
  cases Option.some.inj (third.symm.trans third')
  exact ⟨_,_,_,_,_,_,_,_,_,_,src,graph,post,built,valid,first,second,third,raw,redex,selected,
    typed,resumed_at graph built valid redex typed scope focus post next bound same after⟩

#print axioms observed_resume
end No.EventText
