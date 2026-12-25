import DemandPath
import Selection
import CaseSpine
import CaseResource
import GraphOperand

/- Follow a demanded additive projection to an actual child of the
   graph. Preserve its lexical context, type, and every successful
   resource run through the selected subject and the final handler. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
open Eliminators (Ref refs)

variable {g : Graph} {h : Header} {dag : String} {Γ : Context}
  {x y hnd : Raw} {a b t r : Ty} {u v : Flow} {k slot : Nat}

theorem Node.project {side} (graph : readGraph h dag = some g)
    (node : Node g Γ (.proj side x) t u) :
    ∃ s, Γ.fits s ∧ Node g Γ x (if side then .both t s else .both s t) u := by
  obtain ⟨fuel,_,_,raw,read,ok,fit,rfl⟩ := node
  cases fuel with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,code,part⟩ := Graph.expand_proj raw
    cases read
    case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
    all_goals simp [code] at *
    all_goals
      rename_i prior eq
      obtain ⟨rfl,rfl⟩ := eq
      simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
      rw [Index.check] at ok
      exact ⟨_,fit.1,_,_,_,part,prior,ok,fit.2,rfl⟩

private theorem Node.split (graph : readGraph h dag = some g)
    (node : Node g Γ (.pair x y) (.both a b) u) :
    ∃ l r, Node g Γ x a l ∧ Node g Γ y b r ∧ u = .alt l r := by
  obtain ⟨fuel,_,_,raw,read,ok,fit,rfl⟩ := node
  cases fuel with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,j,code,left,right⟩ := Graph.expand_pair raw
    cases read
    case natural arg => exact (CaseFlow.no_ix graph code (by simp) arg).elim
    all_goals simp only [code,Option.some.injEq,CheckEvents.Node.pair.injEq,reduceCtorEq] at *
    rename_i first second eq
    obtain ⟨rfl,rfl⟩ := eq
    simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at fit
    simp only [Index.check,Bool.and_eq_true] at ok
    exact ⟨_,_,⟨_,_,_,left,first,ok.1,fit.1,rfl⟩,⟨_,_,_,right,second,ok.2,fit.2,rfl⟩,rfl⟩

theorem Node.select (graph : readGraph h dag = some g)
    (node : Node g Γ x t u) (choose : Selection x y) :
    ∃ v, Node g Γ y t v ∧ Simulates u v := by
  induction choose generalizing t u with
  | same => exact ⟨_,node,Simulates.refl _⟩
  | left _ _ pair next =>
    obtain ⟨_,_,src⟩ := node.project graph
    obtain ⟨_,got,step⟩ := pair src
    obtain ⟨_,_,left,_,rfl⟩ := got.split graph
    obtain ⟨_,out,tail⟩ := next left
    exact ⟨_,out,step.trans (Simulates.trans (Simulates.left _ _) tail)⟩
  | right _ _ pair next =>
    obtain ⟨_,_,src⟩ := node.project graph
    obtain ⟨_,got,step⟩ := pair src
    obtain ⟨_,_,_,right,rfl⟩ := got.split graph
    obtain ⟨_,out,tail⟩ := next right
    exact ⟨_,out,step.trans (Simulates.trans (Simulates.right _ _) tail)⟩

theorem Edge.retain {charge : Flow → Flow}
    (last : Edge g Γ a hnd b charge) (used : Simulates u v) :
    Simulates (charge u) (charge v) := by
  cases last with
  | app | atNat => exact used.after _
  | atTy | atMotive => exact used

theorem head_path {lhs xs}
    (graph : readGraph h dag = some g) (free : Γ.free slot)
    (node : Node g Γ lhs t u) (path : HeadPath slot lhs xs) :
    ∃ v, Spine g Γ slot xs t v ∧ Simulates u v := by
  induction path generalizing t u with
  | atom pick =>
    obtain ⟨_,⟨_,_,_,exp,src,ok,fit,rfl⟩,used⟩ := node.select graph pick
    exact ⟨_,from_graph (xs:=[]) graph free src ok fit exp,used⟩
  | app pick path ih =>
    obtain ⟨_,atApp,used⟩ := node.select graph pick
    obtain ⟨_,_,_,prior,edge,rfl⟩ :=
      atApp.application graph (List.mem_append_left _ (path.refs 0))
    obtain ⟨_,sp,more⟩ := ih prior
    exact ⟨_,sp.push edge,used.trans (edge.retain more)⟩

#print axioms head_path
#print axioms Node.select


section
open Eliminators (apps)

variable {f f' z : Raw}

-- A demanded path starts at an actual checked graph node. Rebuilding
-- its surrounding syntax requires evidence but no new graph addresses.
def Moves (g : Graph) (Γ : Context) (x y : Raw) :=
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

theorem Moves.head {xs} (graph : readGraph h dag = some g)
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

theorem Moves.through {raw fs} (graph : readGraph h dag = some g)
    (path : Demand.Path raw fs x) (hit : Ref.global (objectKey slot) ∈ refs 0 x)
    (step : Moves g Γ x y) : Moves g Γ raw (Demand.plug fs y) := by
  induction path with
  | here => exact step
  | pick sel _ ih => exact Moves.select (ih hit step) graph sel
  | frame f tail ih => exact Moves.frame graph (ih hit step) (tail.occurs hit) f
  | subject head tail ih =>
    exact Moves.subject graph (Moves.head graph head) (ih hit step) (tail.occurs hit)

#print axioms Moves.through
end
end No.EventText.MixedReduct
