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

-- Only a proof argument can contain the demanded operator. The other
-- operand forms are excluded by their actual checked graph views.
theorem Spine.select {pre : List Raw} (graph : readGraph h dag = some g)
    (sp : Spine g Γ slot (pre ++ [x,hnd]) r u) (pick : Selection x y)
    (present : Ref.global (objectKey k) ∈ refs 0 y) :
    ∃ v, Spine g Γ slot (pre ++ [y,hnd]) r v ∧ Simulates u v := by
  have hit := pick.refs 0 present
  have split : pre ++ [x,hnd] = pre ++ [x] ++ [hnd] := (List.append_assoc pre [x] [hnd]).symm
  rw [split] at sp
  obtain ⟨_,_,_,before,last,rfl⟩ := sp.pop
  obtain ⟨_,_,_,initial,subject,rfl⟩ := before.pop
  cases subject with
  | app node dom =>
    obtain ⟨_,selected,used⟩ := node.select graph pick
    have next := (initial.push (.app selected dom)).push last
    rw [List.append_assoc] at next
    exact ⟨_,next,last.retain (used.argument _ _)⟩
  | atNat exp arg =>
    obtain ⟨_,ix,_⟩ := Option.bind_eq_some_iff.mp arg
    exact (expanded_index graph ix exp hit).elim
  | atTy exp arg =>
    obtain ⟨_,ty,_⟩ := Option.bind_eq_some_iff.mp arg
    exact (expanded_type graph ty exp hit).elim
  | atMotive _ exp arg => exact (expanded_motive graph arg exp hit).elim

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
#print axioms Spine.select
end No.EventText.MixedReduct
