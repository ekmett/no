import CoreReduct
import MethodStep

/- A dispatched method may still project an inline handler. Recover
   the operands from either its new elimination frames or the original
   checked subgraph. The selected term retains its actual binder roles. -/
namespace No.EventText.CoreReduct
open Core Usage
open Explicit (Raw)
open Quantitative (flow)

variable {s : Signature} {g : Graph} {cs : Explicit.Ctx} {e : Evidence}
  {x y f l r : Raw}

private theorem At.projection {side} (rep : At s g cs (.proj side x) e) :
    ∃ b p, At s g cs x p ∧ e = (if side then .fst b p else .snd b p) := by
  cases rep with
  | fst src | snd src => exact ⟨_,_,src,rfl⟩
  | source exp read =>
    rename_i n k
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨i,code,operand⟩ := Graph.expand_proj exp
      cases read <;> simp only [Graph.statement,code,Option.some.injEq,
        CheckEvents.Node.proj.injEq,reduceCtorEq] at *
      all_goals
        rename_i src eq
        obtain ⟨rfl,rfl⟩ := eq
        exact ⟨_,_,.source operand src,rfl⟩

-- No synthetic frame forms a pair. Both arms and their original
-- evidence indices therefore come from a single checked graph node.
private theorem At.components (rep : At s g cs (.pair x y) e) :
    ∃ p q, At s g cs x p ∧ At s g cs y q ∧ e = .pair p q := by
  cases rep with
  | source exp read =>
    rename_i n k
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨i,j,code,left,right⟩ := Graph.expand_pair exp
      cases read <;> simp only [Graph.statement,code,Option.some.injEq,
        CheckEvents.Node.pair.injEq,reduceCtorEq] at *
      rename_i first second eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_,_,.source left first,.source right second,rfl⟩

theorem At.binder (rep : At s g cs (.lam x) e) :
    (∃ a p, At s g (some a :: cs) x p ∧ e = .lam p) ∨
      ∃ p, At s g (Explicit.under cs) x p ∧ e = .introTy p := by
  cases rep with
  | lam src => exact .inl ⟨_,_,src,rfl⟩
  | intro src => exact .inr ⟨_,src,rfl⟩
  | source exp read =>
    rename_i n k
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨i,code,body⟩ := Graph.expand_lam exp
      cases read <;> simp only [Graph.statement,code,Option.some.injEq,
        CheckEvents.Node.lam.injEq,reduceCtorEq] at *
      case lam src eq => subst_vars; exact .inl ⟨_,_,.source body src,rfl⟩
      case intro src eq => subst_vars; exact .inr ⟨_,.source body src,rfl⟩

private theorem At.branches (rep : At s g cs (.cases x l r) e) :
    ∃ a b p u v, At s g cs x p ∧ At s g cs l u ∧ At s g cs r v ∧ e = .cases a b p u v := by
  cases rep with
  | cases sp sl sr => exact ⟨_,_,_,_,_,sp,sl,sr,rfl⟩
  | source exp read =>
    rename_i n k
    cases n with
    | zero => contradiction
    | succ n =>
      cases read <;> simp only [Graph.statement] at *
      all_goals simp_all only [Graph.expand,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,reduceCtorEq,and_false,exists_false]
      rename_i ss sl sr _
      obtain ⟨_,sub,_,left,_,right,rfl,rfl,rfl⟩ := exp
      exact ⟨_,_,_,_,_,.source sub ss,.source left sl,.source right sr,rfl⟩

-- A type application keeps its operand and its original graph address.
-- The distinction also decides whether beta consumes an object or type.
inductive Application (s : Signature) (g : Graph) (cs : Explicit.Ctx) (f x : Raw) :
    Evidence → Prop where
  | term : At s g cs f p → At s g cs x q → Application s g cs f x (.app grade a p q)
  | inst : At s g cs f p → g.expand n i = some x → (g.statement s).argument cs i = some a →
      Application s g cs f x (.elimTy b a p)

theorem At.application (rep : At s g cs (.app f x) e) : Application s g cs f x e := by
  cases rep with
  | app sf sx => exact .term sf sx
  | inst sf arg sa => exact .inst sf arg sa
  | @source _ n _ _ _ exp read =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases read <;> simp only [Graph.statement] at *
      all_goals simp_all only [Graph.expand,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,reduceCtorEq,and_false,exists_false]
      case app sf sx _ =>
        obtain ⟨_,fn,_,arg,rfl,rfl⟩ := exp
        exact .term (.source fn sf) (.source arg sx)
      case inst sf sa _ =>
        obtain ⟨_,fn,_,arg,rfl,rfl⟩ := exp
        exact .inst (.source fn sf) arg sa

-- The expected type and both contexts remain fixed at the selected
-- occurrence. Only a successful resource run is required to survive.
theorem At.select {Γ a gs} (rep : At s g cs x e) (typed : check Γ a e = true)
    (step : MethodStep x y) :
    ∃ out, At s g cs y out ∧ check Γ a out = true ∧
      Simulates (flow gs a e) (flow gs a out) := by
  induction step generalizing cs Γ a gs e with
  | left =>
    obtain ⟨_,_,pair,rfl⟩ := rep.projection
    obtain ⟨_,_,left,_,rfl⟩ := pair.components
    simp [check] at typed
    exact ⟨_,left,typed.1,Simulates.left _ _⟩
  | right =>
    obtain ⟨_,_,pair,rfl⟩ := rep.projection
    obtain ⟨_,_,_,right,rfl⟩ := pair.components
    simp [check] at typed
    exact ⟨_,right,typed.2,Simulates.right _ _⟩
  | frame frame step ih =>
    cases frame with
    | arg x =>
      cases rep.application with
      | term sf sx =>
        simp only [check,Bool.and_eq_true] at typed
        obtain ⟨out,fn,ok,used⟩ := ih (gs:=gs) sf typed.1
        exact ⟨_,.app fn sx,Bool.and_eq_true_iff.mpr ⟨ok,typed.2⟩,used.after _⟩
      | inst sf raw arg =>
        simp only [check,Bool.and_eq_true] at typed
        obtain ⟨out,fn,ok,used⟩ := ih (gs:=gs) sf typed.2
        exact ⟨_,.inst fn raw arg,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,used⟩
    | subject f =>
      cases rep.application with
      | term sf sx =>
        simp only [check,Bool.and_eq_true] at typed
        obtain ⟨out,x,ok,used⟩ := ih (gs:=gs) sx typed.2
        exact ⟨_,.app sf x,Bool.and_eq_true_iff.mpr ⟨typed.1,ok⟩,used.argument _ _⟩
      | inst _ raw arg => exact (step.excludes (ErasedOperand.core_at (s:=s) arg raw)).elim
    | proj side =>
      obtain ⟨_,_,pair,rfl⟩ := rep.projection
      cases side
      · obtain ⟨out,src,ok,used⟩ := ih (gs:=gs) pair (by simpa [check] using typed)
        exact ⟨_,.snd src,ok,used⟩
      · obtain ⟨out,src,ok,used⟩ := ih (gs:=gs) pair (by simpa [check] using typed)
        exact ⟨_,.fst src,ok,used⟩
    | cases l r =>
      obtain ⟨_,_,_,_,_,ss,sl,sr,rfl⟩ := rep.branches
      simp only [check,Bool.and_eq_true] at typed
      obtain ⟨out,src,ok,used⟩ := ih (gs:=gs) ss typed.1.1
      exact ⟨_,.cases src sl sr,
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ok,typed.1.2⟩,typed.2⟩,used.after _⟩
  | lam _ ih =>
    rcases rep.binder with ⟨_,_,body,rfl⟩ | ⟨_,body,rfl⟩
    · cases a <;> simp [check] at typed
      rename_i _ _ q
      obtain ⟨out,src,ok,used⟩ := ih (gs:=q::gs) body typed
      exact ⟨_,.lam src,ok,used.scope q⟩
    · cases a <;> simp [check] at typed
      obtain ⟨out,src,ok,used⟩ := ih (gs:=gs) body typed
      exact ⟨_,.intro src,ok,used⟩

#print axioms At.binder
#print axioms At.application
#print axioms At.select
end No.EventText.CoreReduct
