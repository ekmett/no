import LFSequenceSchema
import LFRelativeChainSound

/- At every genuine history of the right length and beneath any
   telescope, the source types computed above have the original
   kernel judgments. No earlier definition is replaced or assumed. -/
namespace No.LFSequencePlan.Schema
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry arrayPrefix InScope inScope_iff)
open LFRelative.Sequence (History scope)
open Eliminators (Signature Spine instantiate)

variable {rows : Array Entry} {stop : Nat} {ty t : Raw} {σ : Signature}

theorem prior_ok {k : Nat} (hit : prior rows stop k = some ty) :
    (arrayPrefix rows stop).globals k = some ty := by
  unfold prior at hit
  split at hit <;> first | contradiction | exact hit

private theorem inferred (same : σ.globals = (arrayPrefix rows stop).globals)
    (hit : residual rows stop t = some ty) :
    ∃ args flow, σ.infer t = some ⟨ty,args,flow⟩ := by
  induction t generalizing ty with
  | atom i =>
    refine ⟨[],.skip,?_⟩
    have decl : σ.globals i = some ty := same.symm ▸ prior_ok hit
    simp [Signature.infer,decl]
  | app f x ih _ =>
    cases x <;> try contradiction
    rename_i i _
    rw [residual] at hit
    obtain ⟨a,got,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨args,u,known⟩ := ih got
    split at more <;> try contradiction
    rename_i q k b
    simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨_,decl,rfl⟩ := more
    have read : σ.check (.atom k) (.atom i) = some .skip := by
      have atI : σ.globals i = some (.atom k) := same.symm ▸ prior_ok decl
      simp [Signature.check,Signature.infer,Signature.fit,Signature.agrees,Spine.ty,instantiate,atI]
    refine ⟨.atom i::args,.seq u (Quantitative.arg q .skip),?_⟩
    rw [Signature.infer,known]
    simp [Signature.view,Signature.push,instantiate,read]
  | _ => contradiction

private theorem object_ok (same : σ.globals = (arrayPrefix rows stop).globals)
    (ok : object rows stop ty) : σ.formed ty = some .object := by
  induction ty using object.induct generalizing σ with
  | case1 q a b l r =>
    rw [object,Bool.and_eq_true] at ok
    exact Signature.formed_pi.mpr ⟨⟨.object,l same ok.1,.inl rfl⟩,r same ok.2⟩
  | case2 t np =>
    rw [object.eq_2 _ _ _ np,decide_eq_true_eq] at ok
    obtain ⟨args,u,typed⟩ := inferred same ok
    have neutral : ∀ b, t ≠ .lam b := by rintro _ rfl; contradiction
    apply Signature.formed_of_check (u:=u)
    rw [Signature.check.eq_2 _ _ _ _ neutral,typed]
    simp [Signature.fit,Spine.ty,instantiate,Signature.agrees]

theorem formed_scope (ok : formed rows stop ty) : InScope stop ty :=
  inScope_iff.mp (Bool.and_eq_true_iff.mp ok).1

theorem formed_ok (ok : formed rows stop ty) (past : History) (atSlot : past.size = stop) :
    (scope rows past).formed ty = some .object :=
  object_ok (rows:=rows) (stop:=stop) (by rw [← atSlot]; rfl) (Bool.and_eq_true_iff.mp ok).2

open Eliminators (Scoped)
open LFRelative (Derives)

-- Even the codomain of an accepted product contains no local slot.
private theorem residual_closed (ok : residual rows stop t = some ty) (d i : Nat) :
    Eliminators.Ref.bound i ∉ Eliminators.refs d t := by
  induction t generalizing ty with
  | atom => simp [Eliminators.refs]
  | app f x ih _ =>
    cases x <;> try contradiction
    rw [residual] at ok
    obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
    simp [Eliminators.refs,ih read]
  | _ => contradiction

theorem object_closed (ok : object rows stop ty) : Scoped 0 ty := by
  suffices ∀ d i, Eliminators.Ref.bound i ∉ Eliminators.refs d ty from
    fun i mem => False.elim (this 0 i mem)
  induction ty using object.induct with
  | case1 q a b l r =>
    rw [object,Bool.and_eq_true] at ok
    intro d i
    simp [Eliminators.refs,l ok.1,r ok.2]
  | case2 t np =>
    rw [object.eq_2 _ _ _ np,decide_eq_true_eq] at ok
    exact residual_closed ok

#print axioms object_closed

-- A nondependent codomain survives application with the original
-- argument at its actual grade. Both inputs are declared globals.
theorem apply {i j g a b t}
    (fn : σ.globals i = some (.pi g a b)) (arg : σ.globals j = some t)
    (compatible : EventText.Join σ.env t a)
    (closed : Scoped 0 b) :
    ∃ u, Derives σ (.app (.atom i) (.atom j)) b u ∧ Usage.run u [] = some [] := by
  have typed := Derives.app (Derives.global fn) (.convert (.global arg) compatible)
  rw [closed.instantiate_fixed] at typed
  exact ⟨_,typed,by cases g <;> rfl⟩

-- Moving a closed function under the new binder preserves both
-- endpoint types. The nearest variable has exactly the binder grade.
theorem eta {i g a b}
    (fn : σ.globals i = some (.pi g a b)) (dom : Scoped 0 a) (cod : Scoped 0 b) :
    ∃ u, Derives σ (.lam (.app (.atom i) (.var 0))) (.pi g a b) u ∧
      Usage.run u [] = some [] := by
  let localSig := {σ with locals := (g,a)::σ.locals}
  have arg := Derives.localVar (σ:=localSig) (i:=0) (q:=g) (a:=a) rfl
  rw [Eliminators.lift_fixed dom.no_bound] at arg
  have typed := Derives.app (Derives.global (σ:=localSig) fn) arg
  rw [cod.instantiate_fixed] at typed
  exact ⟨_,Derives.lam typed,by cases g <;> rfl⟩

#print axioms apply
#print axioms eta
#print axioms formed_scope
#print axioms formed_ok
end No.LFSequencePlan.Schema
