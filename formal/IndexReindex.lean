import IndexTransit

/- Substitute natural indices throughout proof annotations. Specializing
   a product can close an arithmetic expression. Recheck conversion only
   when its new normal form differs from the substituted old target. -/
namespace No.Index

def Proof.adjust (σ : Nat → Ix) (result instanceTy : Ty) (e : Proof) : Proof :=
  if map σ (normal result) = normal instanceTy then e else .convert (normal instanceTy) e

def Proof.reindex (σ : Nat → Ix) : Proof → Proof
  | .natural x => .natural (replace σ x)
  | .lam q body => .lam q (body.reindex σ)
  | .app q a f x => .app q (map σ a) (f.reindex σ) (x.reindex σ)
  | .intro q body => .intro q (body.reindex (lift σ))
  | .introTy body => .introTy (body.reindex σ)
  | .introMotive body => .introMotive (body.reindex σ)
  | .atNat q b f x =>
    let body := map (lift σ) b
    let arg := replace σ x
    adjust σ (inst b x) (inst body arg) (.atNat q body (f.reindex σ) arg)
  | .atTy b a f =>
    let body := map σ b
    let arg := map σ a
    adjust σ (instTy b a) (instTy body arg) (.atTy body arg (f.reindex σ))
  | .atMotive k b p f =>
    let body := map σ b
    let arg := map (liftSub k σ) p
    adjust σ (instMotive b p) (instMotive body arg) (.atMotive k body arg (f.reindex σ))
  | .pair x y => .pair (x.reindex σ) (y.reindex σ)
  | .fst b x => .fst (map σ b) (x.reindex σ)
  | .snd a x => .snd (map σ a) (x.reindex σ)
  | .inl x => .inl (x.reindex σ)
  | .inr x => .inr (x.reindex σ)
  | .cases a b s l r => .cases (map σ a) (map σ b) (s.reindex σ) (l.reindex σ) (r.reindex σ)
  | .counter q x e => .counter q (replace σ x) (e.reindex σ)
  | .unpack q b p k => .unpack q (map (lift σ) b) (p.reindex σ) (k.reindex σ)
  | .cut a x y => .cut (map σ a) (x.reindex σ) (y.reindex σ)
  | .double x => .double (x.reindex σ)
  | .cancel x => .cancel (x.reindex σ)
  | .convert a x => .convert (map σ a) (x.reindex σ)
  | e => e

@[simp] theorem Proof.adjust_flow (σ b a e gs) :
    (adjust σ b a e).flow gs = e.flow gs := by
  unfold adjust
  split <;> rfl

namespace Scope
def Within (σ : Nat → Ix) (n k : Nat) := ∀ i, i < n → (σ i).fits k = true

variable {m u n k : Nat} {σ : Nat → Ix}

theorem Within.push (ok : Within σ n k) : Within (lift σ) (n+1) (k+1) := by
  rintro (_|i) bound
  · simp [lift,Ix.fits]
  · have h := (ix_scope ..).mp (ok i (Nat.lt_of_succ_lt_succ bound))
    apply (ix_scope ..).mpr
    rw [lift,shift,replace_comp]
    conv => rhs; rw [← h,replace_comp]
    rfl

theorem Within.many (ok : Within σ n k) (width) :
    Within (liftSub width σ) (n+width) (k+width) := by
  induction width with
  | zero => exact ok
  | succ _ ih => exact ih.push

theorem Within.index (ok : Within σ n k) {x : Ix} (fit : x.fits n) :
    (replace σ x).fits k := by
  induction x with
  | var i => exact ok _ (of_decide_eq_true fit)
  | _ => simp_all [Ix.fits,replace]

theorem Within.one {x : Ix} (fit : x.fits n) : Within (Core.cons x Ix.var) (n+1) n := by
  rintro (_|i) bound
  · exact fit
  · exact decide_eq_true (Nat.lt_of_succ_lt_succ bound)


mutual
  theorem Within.ty {m u n k : Nat} {σ : Nat → Ix} (ok : Within σ n k) {a : Ty} (fit : a.fitsIn m u n) :
      (map σ a).fitsIn m u k := by
    cases a with
    | family p xs => exact ok.args fit
    | pi q b => exact ok.push.ty (a:=b) fit
    | allTy b =>
      rw [map,mixed,type_identity]
      exact ok.ty (a:=b) (u:=u+1) fit
    | allMotive _ b => exact ok.ty (a:=b) (m:=m+1) fit
    | lt x y | ne x y =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨ok.index left,ok.index right⟩
    | both a b | arr _ a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨ok.ty left,ok.ty right⟩
    | neg a => exact ok.ty (a:=a) fit
    | motive i xs =>
      simp only [map,mixed,Ty.fitsIn,Bool.and_eq_true,List.all_eq_true] at fit ⊢
      refine ⟨fit.1,?_⟩
      intro x mem
      obtain ⟨y,hit,rfl⟩ := List.mem_map.mp mem
      exact ok.index (fit.2 _ hit)
    | _ => exact fit
  termination_by structural a

  theorem Within.args {m u n k : Nat} {σ : Nat → Ix} (ok : Within σ n k) {xs : Args} (fit : xs.fitsIn m u n) :
      (xs.mixed σ Ty.tvar).fitsIn m u k := by
    cases xs with
    | nil => rfl
    | nat _ _ =>
      obtain ⟨x,rest⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨ok.index x,ok.args rest⟩
    | ty _ _ =>
      obtain ⟨x,rest⟩ := Bool.and_eq_true_iff.mp fit
      exact Bool.and_eq_true_iff.mpr ⟨ok.ty x,ok.args rest⟩
  termination_by structural xs
end

end Scope

private theorem ground_map {x : Ix} {n} (ok : ground x = some n) (σ) : replace σ x = x := by
  induction x generalizing n with
  | var => contradiction
  | lit => rfl
  | add _ _ l r | mul _ _ l r =>
    obtain ⟨_,a,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,b,_⟩ := Option.bind_eq_some_iff.mp h
    simp [replace,l a,r b]

private theorem truth_map {a : Ty} {b} (ok : truth a = some b) (σ) :
    map σ a = a := by
  cases a with
  | lt x y | ne x y =>
    obtain ⟨_,a,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,b,_⟩ := Option.bind_eq_some_iff.mp h
    simp [map,mixed,ground_map a,ground_map b]
  | neg t =>
    obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ok
    exact congrArg Ty.neg (truth_map h σ)
  | both t u =>
    obtain ⟨_,a,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,b,_⟩ := Option.bind_eq_some_iff.mp h
    change Ty.both (map σ t) (map σ u) = _
    rw [truth_map a σ,truth_map b σ]
  | _ => contradiction
termination_by structural a

private theorem Proof.adjust_ok {Γ t a e σ}
    (same : map σ t = a) (valid : check Γ (normal a) e) :
    check Γ (map σ (normal t)) (adjust σ t a e) := by
  unfold adjust
  split
  · rwa [show map σ (normal t) = normal a by assumption]
  · simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    rw [normal_idem,map,normal_mixed (σ':=σ) (fun _ => rfl),← map,same]
    exact ⟨rfl,valid⟩

private theorem Proof.adjust_fits {m u n} {a : Ty} {e : Proof}
    (fit : a.fitsIn m u n) (body : e.fitsIn m u n) (σ t) :
    (adjust σ t a e).fitsIn m u n := by
  unfold adjust
  split
  · exact body
  · exact Bool.and_eq_true_iff.mpr ⟨Scope.normal_fits fit,body⟩


open Scope

private theorem map_shift (σ a) : map (lift σ) (weaken a) = weaken (map σ a) :=
  mixed_weaken σ Ty.tvar a

private theorem map_all (σ b) : map σ (.allTy b) = .allTy (map σ b) := by
  rw [map,mixed,type_identity]

private theorem map_shiftTy (σ a) : map σ (weakenTy a) = weakenTy (map σ a) := by
  simpa only [type_identity] using mixed_weakenTy σ Ty.tvar a

private theorem map_motive (σ a) : map σ (weakenMotive a) = weakenMotive (map σ a) :=
  mixed_weakenMotive σ Ty.tvar a

private theorem map_scope (σ : Nat → Ix) (b : Ty) :
    normal (map σ (normal b)) = normal (map σ b) :=
  normal_mixed (σ:=σ) (fun _ => rfl) Ty.tvar b

private theorem map_pi (σ q b) : map σ (.pi q b) = .pi q (map (lift σ) b) := rfl
private theorem map_arr (σ q a b) : map σ (.arr q a b) = .arr q (map σ a) (map σ b) := rfl
private theorem map_neg (σ b) : map σ (.neg b) = .neg (map σ b) := rfl

-- Both the old and new elimination targets agree after normalization.
-- Explicit tags still carry the exact binder grade and result syntax.
theorem Proof.reindex_checked {σ : Nat → Ix} {m u n k Γ a} {e : Proof}
    (sub : Within σ n k) (ok : check Γ a e) (scope : e.fitsIn m u n) :
    check (Γ.map (map σ)) (map σ a) (e.reindex σ) ∧ (e.reindex σ).fitsIn m u k := by
  induction e generalizing σ m u n k Γ a with
  | localVar i =>
    have hit := of_decide_eq_true ok
    exact ⟨decide_eq_true (by rw [List.getElem?_map,hit];rfl),rfl⟩
  | base =>
    cases a <;> simp [check] at ok
    exact ⟨ok,rfl⟩
  | natural x =>
    obtain rfl := of_decide_eq_true ok
    exact ⟨decide_eq_true rfl,sub.index (x:=x) scope⟩
  | decide =>
    have same := truth_map (eq_of_beq ok : truth a = some true) σ
    rw [same]
    exact ⟨ok,rfl⟩
  | lam q _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨checked,fit⟩ := ih sub ok scope
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,checked⟩,fit⟩
  | app _ _ _ _ left right =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true] at ok scope
    obtain ⟨fn,fnFit⟩ := left sub ok.1 scope.1.2
    obtain ⟨arg,argFit⟩ := right sub ok.2 scope.2
    rw [map_arrow] at fn
    exact ⟨Bool.and_eq_true_iff.mpr ⟨fn,arg⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sub.ty scope.1.1,fnFit⟩,argFit⟩⟩
  | intro q _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨rfl,ok⟩ := ok
    obtain ⟨checked,fit⟩ := ih sub.push ok scope
    have eq : ∀ Γ : List Ty, (Γ.map weaken).map (map (lift σ)) = (Γ.map (map σ)).map weaken :=
      fun Γ => by simp [Function.comp_def,map_shift]
    rw [eq] at checked
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,checked⟩,fit⟩
  | introTy _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨checked,fit⟩ := ih (u:=u+1) sub ok scope
    have eq : ∀ Γ : List Ty, (Γ.map weakenTy).map (map σ) = (Γ.map (map σ)).map weakenTy :=
      fun Γ => by simp [Function.comp_def,map_shiftTy]
    rw [eq] at checked
    rw [map_all]
    exact ⟨checked,fit⟩
  | introMotive _ ih =>
    cases a <;> simp [check] at ok
    obtain ⟨checked,fit⟩ := ih (m:=m+1) sub ok scope
    have eq : ∀ Γ : List Ty, (Γ.map weakenMotive).map (map σ) = (Γ.map (map σ)).map weakenMotive :=
      fun Γ => by simp [Function.comp_def,map_motive]
    rw [eq] at checked
    exact ⟨checked,fit⟩
  | atNat q b f x ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨rfl,valid⟩ := ok
    obtain ⟨fn,fnFit⟩ := ih sub valid scope.1.2
    have body := sub.push.ty scope.1.1
    have arg := sub.index scope.2
    refine ⟨adjust_ok (map_inst σ b x) ?_,adjust_fits (inst_fits body arg) ?_ _ _⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,fn⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,fnFit⟩,arg⟩
  | atTy b t _ ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨rfl,valid⟩ := ok
    obtain ⟨fn,fnFit⟩ := ih sub valid scope.2
    rw [map_all] at fn
    have body := sub.ty scope.1.1
    have arg := sub.ty scope.1.2
    refine ⟨adjust_ok (map_instTy σ b t) ?_,adjust_fits (instTy_fits body arg) ?_ _ _⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,fn⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,arg⟩,fnFit⟩
  | atMotive width b p _ ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨⟨rfl,arity⟩,valid⟩ := ok
    obtain ⟨fn,fnFit⟩ := ih sub valid scope.2
    have arity' : (map σ b).arityOk 0 width := by rw [map_arity]; exact arity
    have body := sub.ty scope.1.1
    have arg := (sub.many width).ty scope.1.2
    refine ⟨adjust_ok (map_instMotive σ p arity) ?_,
      adjust_fits (instMotive_fits arity' body arg) ?_ _ _⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,arity'⟩,fn⟩
    · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨body,arg⟩,fnFit⟩
  | pair _ _ l r =>
    cases a <;> simp [check] at ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp scope
    obtain ⟨left,fit⟩ := l sub ok.1 hl
    obtain ⟨right,valid⟩ := r sub ok.2 hr
    exact ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,Bool.and_eq_true_iff.mpr ⟨fit,valid⟩⟩
  | fst _ _ ih | snd _ _ ih =>
    obtain ⟨dom,arg⟩ := Bool.and_eq_true_iff.mp scope
    rw [check] at ok
    obtain ⟨step,fit⟩ := ih sub ok arg
    exact ⟨step,Bool.and_eq_true_iff.mpr ⟨sub.ty dom,fit⟩⟩
  | cases _ _ _ _ _ is₀ il ir =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true] at ok scope
    obtain ⟨s,sf⟩ := is₀ sub ok.1.1 scope.1.1.2
    obtain ⟨l,lf⟩ := il sub ok.1.2 scope.1.2
    obtain ⟨r,rf⟩ := ir sub ok.2 scope.2
    rw [map_arrow] at l r
    simp only [Proof.reindex,check,Proof.fitsIn,Bool.and_eq_true]
    exact ⟨⟨⟨s,l⟩,r⟩,⟨⟨⟨sub.ty scope.1.1.1.1,sub.ty scope.1.1.1.2⟩,sf⟩,lf⟩,rf⟩
  | inl _ ih | inr _ ih | double _ ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    exact ih sub ok scope
  | counter q x t ih =>
    simp only [check] at ok
    split at ok <;> try contradiction
    obtain ⟨dom,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨idx,fit⟩ := Bool.and_eq_true_iff.mp scope
    obtain ⟨checked,scope⟩ := ih sub valid fit
    rw [map_neg,map_inst] at checked
    exact ⟨Bool.and_eq_true_iff.mpr ⟨dom,checked⟩,
      Bool.and_eq_true_iff.mpr ⟨sub.index idx,scope⟩⟩
  | cancel _ ih =>
    rw [check] at ok
    exact ih sub ok scope
  | cut _ _ _ l r =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨⟨rfl,left⟩,right⟩ := ok
    obtain ⟨fn,fnFit⟩ := l sub left scope.1.2
    obtain ⟨arg,argFit⟩ := r sub right scope.2
    simp only [Proof.reindex,Proof.fitsIn,check,Bool.and_eq_true]
    exact ⟨⟨⟨decide_eq_true rfl,fn⟩,arg⟩,⟨⟨sub.ty scope.1.1,fnFit⟩,argFit⟩⟩
  | unpack _ _ _ _ l r =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true] at ok scope
    obtain ⟨fn,fnFit⟩ := l sub ok.1 scope.1.2
    obtain ⟨arg,argFit⟩ := r sub ok.2 scope.2
    rw [map_pi,map_arr,map_shift] at arg
    exact ⟨Bool.and_eq_true_iff.mpr ⟨fn,arg⟩,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨sub.push.ty scope.1.1,fnFit⟩,argFit⟩⟩
  | convert source _ ih =>
    simp only [check,Proof.fitsIn,Bool.and_eq_true,decide_eq_true_eq] at ok scope
    obtain ⟨step,fit⟩ := ih sub ok.2 scope.2
    have same := congrArg (fun t => normal (map σ t)) ok.1
    simp only [map_scope] at same
    exact ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true same,step⟩,Bool.and_eq_true_iff.mpr ⟨sub.ty scope.1,fit⟩⟩

#print axioms Proof.reindex_checked
end No.Index
