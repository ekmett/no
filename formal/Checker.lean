import Conversion

/- Explicit certificates for the impredicative object judgment. Supply
   local type information at eliminations and conversion sites. No search
   or implicit argument inference runs in the verifier. -/
namespace No.Core
open No.Kernel (Grade)

inductive Evidence where
  | var (index : Nat)
  | num (n : Nat)
  | decide
  | introTy (body : Evidence)
  | elimTy (family instanceTy : Ty) (body : Evidence)
  | hide (instanceTy : Ty) (refutation : Evidence)
  | openTy (family : Ty) (package handler : Evidence)
  | lam (body : Evidence)
  | app (q : Grade) (domain : Ty) (f x : Evidence)
  | pair (x y : Evidence)
  | fst (other : Ty) (p : Evidence)
  | snd (other : Ty) (p : Evidence)
  | inl (x : Evidence)
  | inr (y : Evidence)
  | cases (a b : Ty) (s l r : Evidence)
  | counter (x n : Evidence)
  | unpack (q : Grade) (a b : Ty) (s h : Evidence)
  | cut (a : Ty) (x n : Evidence)
  | convert (fromTy : Ty) (t : Evidence)

def erase : Evidence → Term
  | .var i => .var i
  | .num n => .num n
  | .decide => .decide
  | .introTy t | .elimTy _ _ t | .convert _ t => erase t
  | .hide _ n => .hide (erase n)
  | .openTy _ s h | .unpack _ _ _ s h => .unpack (erase s) (erase h)
  | .lam t => .lam (erase t)
  | .app _ _ f x => .app (erase f) (erase x)
  | .pair x y => .pair (erase x) (erase y)
  | .fst _ p => .proj true (erase p)
  | .snd _ p => .proj false (erase p)
  | .inl x => .inj true (erase x)
  | .inr x => .inj false (erase x)
  | .cases _ _ s l r => .cases (erase s) (erase l) (erase r)
  | .counter x n => .counter (erase x) (erase n)
  | .cut _ x n => .cut (erase x) (erase n)

def check (Γ : Ctx) (goal : Ty) : Evidence → Bool
  | .var i => decide (Γ[i]? = some goal)
  | .num _ => decide (goal = .nat)
  | .decide => (arithmetic goal).1
  | .introTy body =>
    match goal with
    | .allTy b => check (Γ.map raiseTy) b body
    | _ => false
  | .elimTy b s body => decide (goal = inst b s) && check Γ (.allTy b) body
  | .hide s n =>
    match goal with
    | .neg (.allTy b) => check Γ (.neg (inst b s)) n
    | _ => false
  | .openTy b p h => check Γ (.neg (.allTy b)) p &&
      check Γ (.allTy (.arr (.neg b) (raiseTy goal))) h
  | .lam body =>
    match goal with
    | .arr a b _ => check (a::Γ) b body
    | _ => false
  | .app q a f x => check Γ (.arr a goal q) f && check Γ a x
  | .pair x y =>
    match goal with
    | .both a b => check Γ a x && check Γ b y
    | _ => false
  | .fst b p => check Γ (.both goal b) p
  | .snd a p => check Γ (.both a goal) p
  | .inl x =>
    match goal with
    | .neg (.both (.neg a) (.neg _)) => check Γ a x
    | _ => false
  | .inr y =>
    match goal with
    | .neg (.both (.neg _) (.neg b)) => check Γ b y
    | _ => false
  | .cases a b s l r =>
    check Γ (either a b) s && check Γ (.arr a goal) l && check Γ (.arr b goal) r
  | .counter x n =>
    match goal with
    | .neg (.arr a b _) => check Γ a x && check Γ (.neg b) n
    | _ => false
  | .unpack q a b s h => check Γ (.neg (.arr a b q)) s && check Γ (.arr a (.arr (.neg b) goal) q) h
  | .cut a x n => decide (goal = .void) && check Γ a x && check Γ (.neg a) n
  | .convert a t => decide (Conv a goal) && check Γ a t

theorem sound {Γ goal e} (ok : check Γ goal e = true) : Has Γ (erase e) goal := by
  induction e generalizing Γ goal with
  | var i => exact .var (of_decide_eq_true ok)
  | num n =>
    have eq : goal = .nat := of_decide_eq_true ok
    subst goal
    exact .num
  | decide => exact .decide ((arithmetic_iff goal).1.mp ok)
  | introTy t ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact .introTy (ih ok)
    · contradiction
  | elimTy b s _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1]
    exact .elimTy (ih ok.2)
  | hide s _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact .hide (ih ok)
    · contradiction
  | openTy _ _ _ p h =>
    obtain ⟨pOk,hOk⟩ := Bool.and_eq_true_iff.mp ok
    exact .openTy (p pOk) (h hOk)
  | lam _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact .lam (ih ok)
    · contradiction
  | app _ _ _ _ f x =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .app (f a) (x b)
  | pair _ _ x y =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact .pair (x a) (y b)
    · contradiction
  | fst _ _ p => exact .fst (p ok)
  | snd _ _ p => exact .snd (p ok)
  | inl _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact .inl (ih ok)
    · contradiction
  | inr _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact .inr (ih ok)
    · contradiction
  | cases _ _ _ _ _ s l r =>
    simp only [check,Bool.and_eq_true] at ok
    exact .cases (s ok.1.1) (l ok.1.2) (r ok.2)
  | counter _ _ x n =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact .counter (x a) (n b)
    · contradiction
  | unpack _ _ _ _ _ s h =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact .unpack (s a) (h b)
  | cut _ _ _ x n =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1.1]
    exact .cut (x ok.1.2) (n ok.2)
  | convert _ _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .conv (ih ok.2) ok.1

theorem reject_void (e : Evidence) : check [] .void e = false := by
  cases ok : check [] .void e with
  | true => exact False.elim (no_closed_void _ (sound ok))
  | false => rfl

/-- Every derivation admits a finite explicit certificate. This says
    nothing about whether search will find the derivation. -/
theorem complete {Γ t a} (derivation : Has Γ t a) :
    ∃ e, erase e = t ∧ check Γ a e = true := by
  induction derivation with
  | var hit => exact ⟨.var _, rfl, decide_eq_true hit⟩
  | num => exact ⟨.num _, rfl, decide_eq_true rfl⟩
  | decide d => exact ⟨.decide, rfl, (arithmetic_iff _).1.mpr d⟩
  | @introTy Γ t b _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.introTy e,rfl,ok⟩
  | @elimTy Γ t b s _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.elimTy b s e,rfl,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩⟩
  | @hide Γ t b s _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.hide s e,rfl,ok⟩
  | @openTy Γ t b h c _ _ left right =>
    obtain ⟨x,rfl,l⟩ := left
    obtain ⟨y,rfl,r⟩ := right
    exact ⟨.openTy b x y,rfl,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩
  | lam _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.lam e,rfl,ok⟩
  | @app Γ f a b q t _ _ left right =>
    obtain ⟨x,rfl,l⟩ := left
    obtain ⟨y,rfl,r⟩ := right
    exact ⟨.app q a x y,rfl,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩
  | pair _ _ left right =>
    obtain ⟨x,rfl,l⟩ := left
    obtain ⟨y,rfl,r⟩ := right
    exact ⟨.pair x y,rfl,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩
  | @fst Γ p a b _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.fst b e,rfl,ok⟩
  | @snd Γ p a b _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.snd a e,rfl,ok⟩
  | inl _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.inl e,rfl,ok⟩
  | inr _ ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.inr e,rfl,ok⟩
  | @cases Γ s a b l c r _ _ _ scrut left right =>
    obtain ⟨x,rfl,h⟩ := scrut
    obtain ⟨y,rfl,i⟩ := left
    obtain ⟨z,rfl,j⟩ := right
    exact ⟨.cases a b x y z,rfl,by simp [check,h,i,j]⟩
  | counter _ _ left right =>
    obtain ⟨x,rfl,l⟩ := left
    obtain ⟨y,rfl,r⟩ := right
    exact ⟨.counter x y,rfl,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩
  | @unpack Γ s a b q h c _ _ left right =>
    obtain ⟨x,rfl,l⟩ := left
    obtain ⟨y,rfl,r⟩ := right
    exact ⟨.unpack q a b x y,rfl,Bool.and_eq_true_iff.mpr ⟨l,r⟩⟩
  | @cut Γ x a n _ _ left right =>
    obtain ⟨u,rfl,l⟩ := left
    obtain ⟨v,rfl,r⟩ := right
    exact ⟨.cut a u v,rfl,by simp [check,l,r]⟩
  | @conv Γ t a b _ eq ih =>
    obtain ⟨e,rfl,ok⟩ := ih
    exact ⟨.convert a e,rfl,Bool.and_eq_true_iff.mpr ⟨decide_eq_true eq,ok⟩⟩

theorem check_iff {Γ t a} :
    Has Γ t a ↔ ∃ e, erase e = t ∧ check Γ a e = true := by
  refine ⟨complete, ?_⟩
  rintro ⟨e,rfl,h⟩
  exact sound h

open Ty
example : check [] (allTy (arr (atom 0) (atom 0))) (.introTy (.lam (.var 0))) = true := by decide
example : check [] (neg (allTy (atom 0))) (.hide (lt 1 0) .decide) = true := by decide
example : check [] (lt 1 0) .decide = false := by decide
example : check [] nat
    (.openTy (neg nat) (.hide nat (.convert nat (.num 7)))
      (.introTy (.lam (.convert (neg (neg nat)) (.var 0))))) = true := by decide
example : check [] nat
    (.openTy (neg nat) (.hide nat (.convert nat (.num 7)))
      (.introTy (.lam (.var 1)))) = false := by decide

#print axioms check_iff
#print axioms sound
#print axioms reject_void
end No.Core
