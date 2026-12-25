import MethodStep
import SelectionNode

/- Reconstruct the proof of a selection at a mixed lexical position.
   The enclosing function can be specialized at any kind of operand.
   Only its term arguments may themselves evaluate. -/
namespace No.EventText.MixedReduct
open Index IndexEvents Usage
open Explicit (Raw)
attribute [local simp] Context.motives Context.types Context.indices

variable {h : Header} {dag : String} {g : Graph} {ks : Roles} {e : Proof} {x y : Raw}

-- A global is active at a definition site but has no inner frame.
-- Every other active expression exposes a checked constructor.
-- Expose the checked frame whether it was constructed during dispatch
-- or read from an actual node of the original graph.
theorem Evidence.expose (graph : readGraph h dag = some g)
    (rep : Evidence g ks x e) (step : ¬ MethodStep.inert false x)
    (nested : ∀ i, x ≠ .atom i := by simp [closeLams]) : Evidence g ks x e false := by
  cases rep
  case source n k exp read =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases read
      case natural arg =>
        obtain ⟨_,ix,_⟩ := Option.bind_eq_some_iff.mp arg
        exact (step (MethodStep.erased_inert (ErasedOperand.index_at graph ix exp false))).elim
      all_goals simp [Graph.expand, *, Option.bind_eq_some_iff] at exp
      case global =>
        obtain rfl := exp
        exact (nested _ rfl).elim
      case var | pair | inl | inr =>
        first | obtain rfl := exp | obtain ⟨_,_,_,_,rfl⟩ := exp | obtain ⟨_,_,rfl⟩ := exp
        exact (step trivial).elim
      case lam src _ =>
        obtain ⟨_,body,rfl⟩ := exp
        exact .lam (.source body src)
      case intro src _ =>
        obtain ⟨_,body,rfl⟩ := exp
        exact .intro (.source body src)
      case introTy src _ =>
        obtain ⟨_,body,rfl⟩ := exp
        exact .introTy (.source body src)
      case introMotive src _ =>
        obtain ⟨_,body,rfl⟩ := exp
        exact .introMotive (.source body src)
      case fst src _ =>
        obtain ⟨_,arg,rfl⟩ := exp
        exact .fst (.source arg src)
      case snd src _ =>
        obtain ⟨_,arg,rfl⟩ := exp
        exact .snd (.source arg src)
      case cases ss sl sr _ =>
        obtain ⟨_,arg,_,left,_,right,rfl⟩ := exp
        exact .cases (.source arg ss) (.source left sl) (.source right sr)
      case app sf sx _ =>
        obtain ⟨_,fn,_,arg,rfl⟩ := exp
        exact .app (.source fn sf) (.source arg sx)
      case atNat sf sx _ =>
        obtain ⟨_,fn,_,arg,rfl⟩ := exp
        exact .atNat (.source fn sf) arg sx
      case atTy sf sx _ =>
        obtain ⟨_,fn,_,arg,rfl⟩ := exp
        exact .atTy (.source fn sf) arg sx
      case atMotive sf sx code =>
        obtain ⟨_,fn,_,arg,rfl⟩ := exp
        exact .atMotive (.source fn sf) code arg sx
  all_goals constructor <;> assumption

private theorem pair {Γ : Context} {a b}
    (graph : readGraph h dag = some g) (rep : Evidence g Γ.roles (.pair x y) e)
    (ok : Index.check Γ.objects (.both a b) e) (fits : Γ.fitsTerm e) :
    ∃ l r, Typed g Γ x a l ∧ Typed g Γ y b r ∧ e.flow Γ.grades = .alt l r := by
  cases rep with
  | source exp read =>
    have src : Node g Γ (.pair x y) (.both a b) (e.flow Γ.grades) :=
      ⟨_,_,_,exp,read,ok,fits,rfl⟩
    obtain ⟨l,r,⟨_,_,_,p,q,x,u,left⟩,⟨_,_,_,s,t,y,v,right⟩,same⟩ := src.split graph
    exact ⟨_,_,⟨_,.source p q,x,u,left⟩,⟨_,.source s t,y,v,right⟩,same⟩

-- The active subterm is under the same mixed binders as its source.
-- In particular a function can retain a freshly computed induction
-- index, but a selection can never descend into that index itself.
theorem Typed.select {Γ : Context} {a u} (graph : readGraph h dag = some g)
    (typed : Typed g Γ x a u) (step : MethodStep x y) :
    ∃ v, Typed g Γ y a v ∧ Simulates u v := by
  induction step generalizing Γ a u with
  | left =>
    obtain ⟨_,rep,ok,fit,rfl⟩ := typed
    cases rep.expose graph id with
    | fst src =>
      rename_i b
      obtain ⟨_,_,left,_,same⟩ := pair (Γ:=Γ) (a:=a) (b:=b) graph src ok (Bool.and_eq_true_iff.mp fit).2
      rw [Proof.flow,same]
      exact ⟨_,left,Simulates.left _ _⟩
  | right =>
    obtain ⟨_,rep,ok,fit,rfl⟩ := typed
    cases rep.expose graph id with
    | snd src =>
      rename_i b
      obtain ⟨_,_,_,right,same⟩ := pair (Γ:=Γ) (a:=b) (b:=a) graph src ok (Bool.and_eq_true_iff.mp fit).2
      rw [Proof.flow,same]
      exact ⟨_,right,Simulates.right _ _⟩
  | frame f step ih =>
    obtain ⟨_,rep,ok,fit,rfl⟩ := typed
    have view := rep.expose graph ((step.frame f).active false) (by cases f <;> simp [Demand.fill])
    clear rep
    cases f with
    | arg x =>
      cases view <;>
        simp only [Index.check,Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at ok fit
      case app sf sx =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,sf,ok.1,fit.1.2,rfl⟩
        exact ⟨_,⟨_,.app body sx,Bool.and_eq_true_iff.mpr ⟨valid,ok.2⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩,rfl⟩,used.after _⟩
      case atNat idx sf exp =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,sf,ok.2,fit.1.2,rfl⟩
        exact ⟨_,⟨_,.atNat body exp idx,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩,rfl⟩,used.after _⟩
      case derived idx sf =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,sf,ok.2,fit.1.2,rfl⟩
        exact ⟨_,⟨_,.derived body idx,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨fit.1.1,scope⟩,fit.2⟩,rfl⟩,used.after _⟩
      case atTy ty sf exp =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,sf,ok.2,fit.2,rfl⟩
        exact ⟨_,⟨_,.atTy body exp ty,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,rfl⟩,used⟩
      case atMotive link arg sf exp =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,sf,ok.2,fit.2,rfl⟩
        exact ⟨_,⟨_,.atMotive body link exp arg,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ok.1,valid⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,rfl⟩,used⟩
    | subject f =>
      cases view with
      | app sf sx =>
        simp only [Index.check,Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at ok fit
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,sx,ok.2,fit.2,rfl⟩
        exact ⟨_,⟨_,.app sf body,Bool.and_eq_true_iff.mpr ⟨ok.1,valid⟩,
          Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr fit.1,scope⟩,rfl⟩,used.argument _ _⟩
      | derived => exact (step.excludes .index).elim
      | atNat _ exp arg =>
        obtain ⟨_,ix,_⟩ := Option.bind_eq_some_iff.mp arg
        exact (step.excludes (.index_at graph ix exp)).elim
      | atTy _ exp arg =>
        obtain ⟨_,ty,_⟩ := Option.bind_eq_some_iff.mp arg
        exact (step.excludes (.type_at graph ty exp)).elim
      | atMotive _ _ exp arg => exact (step.excludes (.motive_at graph arg exp)).elim
    | proj side =>
      cases view <;> simp only [Index.check,Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at ok fit
      case fst src =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ := ih (Γ:=Γ) ⟨_,src,ok,fit.2,rfl⟩
        exact ⟨_,⟨_,.fst body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,rfl⟩,used⟩
      case snd src =>
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ := ih (Γ:=Γ) ⟨_,src,ok,fit.2,rfl⟩
        exact ⟨_,⟨_,.snd body,valid,Bool.and_eq_true_iff.mpr ⟨fit.1,scope⟩,rfl⟩,used⟩
    | cases l r =>
      cases view with
      | cases ss sl sr =>
        rename_i d b
        simp only [Index.check,Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true] at ok fit
        obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
          ih (Γ:=Γ) ⟨_,ss,ok.1.1,fit.1.1.2,rfl⟩
        refine ⟨_,⟨_,.cases (a:=d) (b:=b) body sl sr,?_,?_,rfl⟩,used.after _⟩
        · simp only [Index.check,Bool.and_eq_true]; exact ⟨⟨valid,ok.1.2⟩,ok.2⟩
        · simp only [Context.fitsTerm,Proof.fitsIn,Bool.and_eq_true]
          exact ⟨⟨⟨fit.1.1.1,scope⟩,fit.1.2⟩,fit.2⟩
  | lam step ih =>
    obtain ⟨_,rep,ok,fit,rfl⟩ := typed
    cases rep.expose graph ((step.lam).active false)
    all_goals cases a <;> simp [Index.check] at ok
    all_goals simp only [Context.fitsTerm,Proof.fitsIn] at fit
    case lam.arr src q a b =>
      obtain ⟨eq,good⟩ := ok
      subst q
      rename_i q
      let Δ : Context := ⟨.proof :: Γ.roles,a :: Γ.objects,(.proof,q) :: Γ.grades⟩
      obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
        ih (Γ:=Δ) ⟨_,src,good,by simpa [Context.fitsTerm,Δ] using fit,rfl⟩
      refine ⟨_,⟨_,.lam (q:=q) body,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,valid⟩,?_,rfl⟩,used.scope _⟩
      simpa [Context.fitsTerm,Δ,Proof.fitsIn] using scope
    case intro.pi src q b =>
      obtain ⟨eq,good⟩ := ok
      subst q
      rename_i q
      let Δ : Context := ⟨.index :: Γ.roles,Γ.objects.map weaken,(.index,q) :: Γ.grades⟩
      obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
        ih (Γ:=Δ) ⟨_,src,good,by simpa [Context.fitsTerm,Δ] using fit,rfl⟩
      refine ⟨_,⟨_,.intro (q:=q) body,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,valid⟩,?_,rfl⟩,used.scope _⟩
      simpa [Context.fitsTerm,Δ,Proof.fitsIn] using scope
    case introTy.allTy src b =>
      let Δ : Context := ⟨.typeVar :: Γ.roles,Γ.objects.map weakenTy,(.typeVar,.zero) :: Γ.grades⟩
      obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
        ih (Γ:=Δ) ⟨_,src,ok,by simpa [Context.fitsTerm,Δ] using fit,rfl⟩
      refine ⟨_,⟨_,.introTy body,valid,?_,rfl⟩,used⟩
      simpa [Context.fitsTerm,Δ,Proof.fitsIn] using scope
    case introMotive.allMotive src k b =>
      let Δ : Context := ⟨.motive :: Γ.roles,Γ.objects.map weakenMotive,(.motive,.zero) :: Γ.grades⟩
      obtain ⟨_,⟨_,body,valid,scope,rfl⟩,used⟩ :=
        ih (Γ:=Δ) ⟨_,src,ok,by simpa [Context.fitsTerm,Δ] using fit,rfl⟩
      refine ⟨_,⟨_,.introMotive body,valid,?_,rfl⟩,used⟩
      simpa [Context.fitsTerm,Δ,Proof.fitsIn] using scope

#print axioms Typed.select
end No.EventText.MixedReduct
