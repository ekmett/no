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

theorem namedField_ok {i : Nat} (ok : namedField rows stop ty i) :
    (arrayPrefix rows stop).globals i = some ty ∧
      (ty = .nat ∨ ∃ k, ty = .atom k ∧ prior rows stop k = some .universe) := by
  obtain ⟨sort,decl⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨prior_ok (of_decide_eq_true decl),?_⟩
  cases ty <;> simp [indexSort] at sort ⊢
  exact sort

#print axioms namedField_ok

private theorem inferred {comparisons : Bool} (same : σ.globals = (arrayPrefix rows stop).globals)
    (hit : residualWith rows stop comparisons t = some ty) :
    ∃ args flow, σ.infer t = some ⟨ty,args,flow⟩ := by
  induction t generalizing ty with
  | nat =>
    cases hit
    exact ⟨[],.skip,by simp [Signature.infer]⟩
  | lt | ne =>
    rw [residualWith] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨[],.skip,by simp [Signature.infer]⟩
  | atom i =>
    refine ⟨[],.skip,?_⟩
    have decl : σ.globals i = some ty := same.symm ▸ prior_ok hit
    simp [Signature.infer,decl]
  | app f x ih _ =>
    cases x <;> try contradiction
    case num n _ =>
      rw [residualWith] at hit
      obtain ⟨a,got,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨args,u,known⟩ := ih got
      split at more <;> try contradiction
      rename_i q body
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      refine ⟨.num n::args,.seq u (Quantitative.arg q .skip),?_⟩
      rw [Signature.infer,known]
      simp [Signature.push,instantiate,Signature.check,Signature.infer,Signature.fit,
        Signature.agrees,Spine.ty]
    rename_i i _
    rw [residualWith] at hit
    obtain ⟨a,got,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨args,u,known⟩ := ih got
    split at more <;> try contradiction
    rename_i q dom b
    simp [guard,Option.bind_eq_some_iff] at more
    obtain ⟨valid,rfl⟩ := more
    obtain ⟨atI,sort⟩ := namedField_ok valid
    rw [← same] at atI
    refine ⟨.atom i::args,.seq u (Quantitative.arg q .skip),?_⟩
    rw [Signature.infer,known]
    rcases sort with rfl|⟨k,rfl,_⟩ <;>
      simp [Signature.push,instantiate,Signature.check,Signature.infer,Signature.fit,
        Signature.agrees,Spine.ty,atI]
  | _ => contradiction

private theorem object_ok {comparisons : Bool} (same : σ.globals = (arrayPrefix rows stop).globals)
    (ok : objectWith rows stop comparisons ty) : σ.formed ty = some .object := by
  induction ty using objectWith.induct generalizing σ with
  | case1 q a b l r =>
    rw [objectWith,Bool.and_eq_true] at ok
    exact Signature.formed_pi.mpr ⟨⟨.object,l same ok.1,.inl rfl⟩,r same ok.2⟩
  | case2 t np =>
    rw [objectWith.eq_2 _ _ _ _ np,decide_eq_true_eq] at ok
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
private theorem residual_closed {comparisons : Bool}
    (ok : residualWith rows stop comparisons t = some ty) (d i : Nat) :
    Eliminators.Ref.bound i ∉ Eliminators.refs d t := by
  induction t generalizing ty with
  | nat | lt | ne | atom => simp [Eliminators.refs]
  | app f x ih _ =>
    cases x <;> try contradiction
    all_goals
      rw [residualWith] at ok
      obtain ⟨_,read,_⟩ := Option.bind_eq_some_iff.mp ok
      simp [Eliminators.refs,ih read]
  | _ => contradiction

theorem object_closed {comparisons : Bool}
    (ok : objectWith rows stop comparisons ty) : Scoped 0 ty := by
  suffices ∀ d i, Eliminators.Ref.bound i ∉ Eliminators.refs d ty from
    fun i mem => False.elim (this 0 i mem)
  induction ty using objectWith.induct with
  | case1 q a b l r =>
    rw [objectWith,Bool.and_eq_true] at ok
    intro d i
    simp [Eliminators.refs,l ok.1,r ok.2]
  | case2 t np =>
    rw [objectWith.eq_2 _ _ _ _ np,decide_eq_true_eq] at ok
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

open LFRelative.Meter (subst_ok)
variable {fuel left start : Nat} {h : Spine} {c : Kernel.Class} {p out : Pins}

def Holds (σ : Signature) (start : Nat) (p : Pins) : Prop :=
  ∀ i j, p[i]? = some (some j) → 3 ≤ j → j < start+3 →
    σ.agrees (.atom (start+3+i)) (.atom j)

private theorem pin_ok {i j : Nat} (hit : pin start i j p = some out)
    (ok : Holds σ start out) :
    Holds σ start p ∧ σ.agrees (.atom i) (.atom j) := by
  unfold pin at hit
  obtain ⟨_,bounds,more⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard] at bounds
  dsimp only at more
  split at more <;> try contradiction
  rename_i sz
  obtain ⟨_,valid,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  constructor
  · intro k v read lo hi
    apply ok k v _ lo hi
    rw [Array.getElem?_set]
    split
    · subst k
      rw [Array.getElem?_eq_getElem sz] at read
      unfold guard at valid
      split at valid <;> try contradiction
      grind
    · exact read
  · have h := ok (i-(start+3)) j (by simp) bounds.2.1 bounds.2.2
    rw [Nat.add_sub_of_le bounds.1] at h
    exact h

private theorem compare_ok {a b : Raw} (hit : compareArgs start a b p = some out)
    (ok : Holds σ start out) : Holds σ start p ∧ σ.agrees a b := by
  induction a,b,p using compareArgs.induct generalizing out with
  | case1 f i g j p ih =>
    rw [compareArgs] at hit
    obtain ⟨s,pre,more⟩ := Option.bind_eq_some_iff.mp hit
    have ends : Holds σ start s ∧ σ.agrees (.atom i) (.atom j) := by
      split at more
      · subst j; cases more; exact ⟨ok,rfl⟩
      split at more
      · obtain ⟨earlier,h⟩ := pin_ok more ok
        exact ⟨earlier,Eq.symm h⟩
      · exact pin_ok more ok
    have ⟨before,head⟩ := ih pre ends.1
    refine ⟨before,?_⟩
    rw [Signature.agrees,Eliminators.aliases.eq_2,Eliminators.aliases.eq_2]
    have arg := ends.2
    unfold Signature.agrees at head arg
    rw [head,arg]
  | case2 f i g j p yes ih =>
    rw [compareArgs,if_pos yes] at hit
    obtain ⟨before,head⟩ := ih hit ok
    refine ⟨before,?_⟩
    rw [Signature.agrees,Eliminators.aliases.eq_2,Eliminators.aliases.eq_2]
    unfold Signature.agrees at head
    rw [head,yes.1]
  | case3 f i g j p ne =>
    rw [compareArgs,if_neg ne] at hit
    contradiction
  | case4 t p no args =>
    rw [compareArgs.eq_3 _ _ _ _ no args,if_pos rfl] at hit
    cases hit
    exact ⟨ok,rfl⟩
  | case5 t u p no args ne =>
    rw [compareArgs.eq_3 _ _ _ _ no args,if_neg ne] at hit
    contradiction

private theorem exact_check (read : σ.infer t = some h) (matchTy : σ.agrees h.ty ty) :
    σ.check ty t = some h.flow := by
  have neutral : ∀ b, t ≠ .lam b := by
    rintro _ rfl
    simp [Signature.infer] at read
  rw [Signature.check.eq_2 _ _ _ _ neutral,read]
  simp only [Option.bind_some, Signature.fit, if_pos matchTy]

private theorem strict_ok (same : σ.globals = (arrayPrefix rows stop).globals)
    (hit : strict rows start stop σ.locals t fuel p = some (h,left,out))
    (ok : Holds σ start out) :
    σ.infer t = some h ∧ left ≤ fuel ∧ Holds σ start p := by
  induction t generalizing fuel h left p out with
  | nat | lt | ne =>
    cases hit
    exact ⟨by simp [Signature.infer],Nat.le_refl _,ok⟩
  | num n =>
    rw [strict] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨by simp [Signature.infer],Nat.le_refl _,ok⟩
  | atom i =>
    rw [strict] at hit
    obtain ⟨ty,decl,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    exact ⟨by simp [Signature.infer,same,prior_ok decl],Nat.le_refl _,ok⟩
  | var i =>
    rw [strict] at hit
    obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨q,a⟩,decl,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨n,_,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    exact ⟨by simp [Signature.infer,decl], Nat.le_trans (Nat.le_of_lt n.property) (Nat.sub_le ..),ok⟩
  | app f x ih ix =>
    rw [strict] at hit
    obtain ⟨⟨head,n,p₁⟩,found,more⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at more
    split at more <;> try contradiction
    rename_i q a b prod
    obtain ⟨⟨arg,m,p₂⟩,got,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨dom,l⟩,domSub,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨actual,r⟩,tySub,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,cmp,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    dsimp only at domSub tySub
    obtain ⟨after,agree⟩ := compare_ok cmp ok
    obtain ⟨argTy,argCost,before⟩ := ix got after
    obtain ⟨headTy,fnCost,priorOK⟩ := ih found before
    rw [(subst_ok tySub).1,(subst_ok domSub).1] at agree
    have typed := exact_check argTy agree
    refine ⟨?_,?_,priorOK⟩
    · rw [Signature.infer,headTy]
      simp [Signature.push,prod,typed]
    · have := (subst_ok tySub).2.2.2
      have := (subst_ok domSub).2.2.2
      omega
  | _ => contradiction

private theorem sort_ok {ls : Eliminators.Telescope} (same : σ.globals = (arrayPrefix rows stop).globals)
    (hit : sortOf rows start stop ls ty fuel p = some (c,left,out))
    (ok : Holds σ start out) :
    ({σ with locals := ls} : Signature).formed ty = some c ∧ left ≤ fuel ∧ Holds σ start p := by
  induction ls,ty,fuel,p using sortOf.induct generalizing c left out with
  | case1 =>
    rw [sortOf] at hit
    cases hit
    exact ⟨Signature.formed_universe _,Nat.le_refl _,ok⟩
  | case2 ls q a b fuel p dom cod =>
    rw [sortOf] at hit
    obtain ⟨⟨d,n,p₁⟩,first,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,grade,next⟩ := Option.bind_eq_some_iff.mp more
    have valid : d = .object ∨ q = .zero := by
      unfold guard at grade
      split at grade <;> first | assumption | contradiction
    obtain ⟨body,after,prev⟩ := cod n p₁ next ok
    obtain ⟨domain,before,priorOK⟩ := dom first prev
    exact ⟨Signature.formed_pi.mpr ⟨⟨d,domain,valid⟩,body⟩,Nat.le_trans after before,priorOK⟩
  | case3 ls t fuel p nu np =>
    rw [sortOf.eq_3 _ _ _ _ _ _ _ nu np] at hit
    obtain ⟨⟨head,n,p₁⟩,found,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨actual,r⟩,tySub,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,eq,done⟩ := Option.bind_eq_some_iff.mp more
    have eq : actual = .universe := by simpa [guard] using eq
    cases done
    obtain ⟨typed,spent,priorOK⟩ := strict_ok (σ:={σ with locals := ls}) same found ok
    exact ⟨Signature.formed_of_check (exact_check typed (by rw [Spine.ty,← (subst_ok tySub).1,eq]; rfl)),
      by have := (subst_ok tySub).2.2.2; omega,priorOK⟩

theorem classifyWith_ok (hit : classifyWith rows start stop ty fuel p = some (c,left,out))
    (ok : Holds σ start out) :
    InScope stop ty ∧ ( {σ with globals := (arrayPrefix rows stop).globals, locals := []} :
      Signature).formed ty = some c ∧ left < fuel ∧ Holds σ start p := by
  unfold classifyWith at hit
  obtain ⟨n,_,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,inside,next⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨formed,spent,before⟩ := sort_ok
    (σ:={σ with globals := (arrayPrefix rows stop).globals}) rfl next ok
  exact ⟨inScope_iff.mp (by simpa [guard] using inside),formed,Nat.lt_of_le_of_lt spent n.property,before⟩

private theorem unconditional (hit : classify rows stop ty fuel = some (c,left)) (s : Signature) :
    InScope stop ty ∧ ({s with globals := (arrayPrefix rows stop).globals, locals := []} :
      Signature).formed ty = some c ∧ left < fuel := by
  unfold classify at hit
  obtain ⟨⟨k,n,pins⟩,checked,done⟩ := Option.bind_eq_some_iff.mp hit
  cases done
  have noPins : Holds s 0 pins := by intro i j _ lo hi; omega
  obtain ⟨inside,formed,spent,_⟩ := classifyWith_ok checked noPins
  exact ⟨inside,formed,spent⟩

theorem classify_scope (hit : classify rows stop ty fuel = some (c,left)) : InScope stop ty :=
  (unconditional hit (arrayPrefix rows stop)).1

theorem classify_ok (hit : classify rows stop ty fuel = some (c,left))
    (past : History) (size : past.size = stop) :
    (scope rows past).formed ty = some c := by
  subst stop
  exact (unconditional hit (scope rows past)).2.1

theorem classify_lt (hit : classify rows stop ty fuel = some (c,left)) : left < fuel :=
  (unconditional hit (arrayPrefix rows stop)).2.2

-- A declaration checks the written proposition, independently of
-- whether later selected bodies can yield a decision for it.
private def facts : Array Entry := #[⟨"a",.nat,[]⟩,⟨"b",.nat,[]⟩,⟨"t",.universe,[]⟩]

#guard formed facts 2 (.app (.app .lt (.num 1)) (.atom 4))
#guard formed facts 2 (.app (.app .ne (.atom 3)) (.atom 3))
#guard formed facts 2 (.pi .one (.app (.app .lt (.atom 3)) (.atom 4)) .nat)
#guard (classify facts 2 (.app (.app .ne (.atom 3)) (.atom 4)) 1000).isSome
#guard !formed facts 1 (.app (.app .lt (.num 1)) (.atom 4))
#guard !formed facts 3 (.app (.app .ne (.atom 5)) (.num 0))
#guard !formed facts 2 (.app (.app .lt (.atom 4)) (.num (2^256)))
#guard !object facts 2 (.app (.app .ne (.atom 3)) (.atom 4))

#print axioms classifyWith_ok
#print axioms classify_lt
#print axioms classify_scope
#print axioms classify_ok
end No.LFSequencePlan.Schema
