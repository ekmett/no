import Quantitative

/- An induction principle for checked evidence that keeps its computed
   flow visible. No budget is imposed here. Even an erased argument has
   to type-check, though its flow may contain blocked reads. -/
namespace No.Quantitative
open No.Core No.Core.Ty No.Usage
open No.Kernel (Grade)

inductive Tracked : Ctx → List Grade → Term → Ty → Flow → Prop where
  | var : Γ[i]? = some a → Tracked Γ gs (.var i) a (lookup gs i)
  | num : Tracked Γ gs (.num n) nat .skip
  | decide : Decides a → Tracked Γ gs .decide a .skip
  | introTy : Tracked (Γ.map raiseTy) gs t b f → Tracked Γ gs t (allTy b) f
  | elimTy : Tracked Γ gs t (allTy b) f → Tracked Γ gs t (inst b s) f
  | conv : Tracked Γ gs t a f → Conv a b → Tracked Γ gs t b f
  | lam : Tracked (a::Γ) (q::gs) t b f → Tracked Γ gs (.lam t) (arr a b q) (scope q f)
  | app : Tracked Γ gs t (arr a b q) f → Tracked Γ gs x a u →
      Tracked Γ gs (.app t x) b (.seq f (arg q u))
  | pair : Tracked Γ gs x a f → Tracked Γ gs y b g →
      Tracked Γ gs (.pair x y) (both a b) (.alt f g)
  | fst : Tracked Γ gs p (both a b) f → Tracked Γ gs (.proj true p) a f
  | snd : Tracked Γ gs p (both a b) f → Tracked Γ gs (.proj false p) b f
  | inl : Tracked Γ gs x a f → Tracked Γ gs (.inj true x) (either a b) f
  | inr : Tracked Γ gs y b f → Tracked Γ gs (.inj false y) (either a b) f
  | cases : Tracked Γ gs s (either a b) f → Tracked Γ gs l (arr a c) g →
      Tracked Γ gs r (arr b c) h → Tracked Γ gs (.cases s l r) c (.seq f (.alt g h))
  | counter : Tracked Γ gs x a f → Tracked Γ gs n (neg b) g →
      Tracked Γ gs (.counter x n) (neg (arr a b q)) (.seq (arg q f) g)
  | unpack : Tracked Γ gs s (neg (arr a b q)) f →
      Tracked Γ gs h (arr a (arr (neg b) c) q) g → Tracked Γ gs (.unpack s h) c (.seq f g)
  | hide : Tracked Γ gs x (neg (inst b s)) f → Tracked Γ gs (.hide x) (neg (allTy b)) f
  | openTy : Tracked Γ gs p (neg (allTy b)) f →
      Tracked Γ gs h (allTy (arr (neg b) (raiseTy c))) g →
      Tracked Γ gs (.unpack p h) c (.seq f g)
  | cut : Tracked Γ gs x a f → Tracked Γ gs n (neg a) g →
      Tracked Γ gs (.cut x n) void (.seq f g)

theorem track {Γ a e} (ok : check Γ a e = true) (gs : List Grade) :
    Tracked Γ gs (erase e) a (flow gs a e) := by
  induction e generalizing Γ a gs with
  | var => exact .var (of_decide_eq_true ok)
  | num =>
    obtain rfl : a = nat := of_decide_eq_true ok
    exact .num
  | decide => exact .decide ((arithmetic_iff a).1.mp ok)
  | introTy _ ih | lam _ ih | hide _ _ ih | inl _ ih | inr _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · first | exact .introTy (ih ok _) | exact .lam (ih ok _) | exact .hide (ih ok _)
            | exact .inl (ih ok _) | exact .inr (ih ok _)
    · contradiction
  | elimTy _ _ _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1]
    exact .elimTy (ih ok.2 _)
  | convert _ _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .conv (ih ok.2 _) ok.1
  | fst _ _ ih => exact .fst (ih ok _)
  | snd _ _ ih => exact .snd (ih ok _)
  | pair _ _ l r | counter _ _ l r =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
      first | exact .pair (l x _) (r y _) | exact .counter (l x _) (r y _)
    · contradiction
  | openTy _ _ _ l r | app _ _ _ _ l r | unpack _ _ _ _ _ l r =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    first | exact .openTy (l x _) (r y _) | exact .app (l x _) (r y _)
          | exact .unpack (l x _) (r y _)
  | cases _ _ _ _ _ s l r =>
    simp only [check,Bool.and_eq_true] at ok
    exact .cases (s ok.1.1 _) (l ok.1.2 _) (r ok.2 _)
  | cut _ _ _ l r =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1.1]
    exact .cut (l ok.1.2 _) (r ok.2 _)

theorem tracked_iff {Γ gs t a f} :
    Tracked Γ gs t a f ↔ ∃ e, erase e = t ∧ check Γ a e = true ∧ flow gs a e = f := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | var hit => exact ⟨.var _,rfl,decide_eq_true hit,rfl⟩
    | num => exact ⟨.num _,rfl,decide_eq_true rfl,rfl⟩
    | decide d => exact ⟨.decide,rfl,(arithmetic_iff _).1.mpr d,rfl⟩
    | introTy _ ih | lam _ ih | inl _ ih | inr _ ih =>
      obtain ⟨e,rfl,ok,rfl⟩ := ih
      first | exact ⟨.introTy e,rfl,ok,rfl⟩ | exact ⟨.lam e,rfl,ok,rfl⟩
            | exact ⟨.inl e,rfl,ok,rfl⟩ | exact ⟨.inr e,rfl,ok,rfl⟩
    | @elimTy _ _ _ b _ s _ ih =>
      obtain ⟨e,rfl,ok,rfl⟩ := ih
      exact ⟨.elimTy b s e,rfl,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ok⟩,rfl⟩
    | @conv _ _ _ a _ _ _ eq ih =>
      obtain ⟨e,rfl,ok,rfl⟩ := ih
      exact ⟨.convert a e,rfl,Bool.and_eq_true_iff.mpr ⟨decide_eq_true eq,ok⟩,rfl⟩
    | @hide _ _ _ _ s _ _ ih =>
      obtain ⟨e,rfl,ok,rfl⟩ := ih
      exact ⟨.hide s e,rfl,ok,rfl⟩
    | @fst _ _ _ _ b _ _ ih =>
      obtain ⟨e,rfl,ok,rfl⟩ := ih
      exact ⟨.fst b e,rfl,ok,rfl⟩
    | @snd _ _ _ a _ _ _ ih =>
      obtain ⟨e,rfl,ok,rfl⟩ := ih
      exact ⟨.snd a e,rfl,ok,rfl⟩
    | pair _ _ l r | counter _ _ l r =>
      obtain ⟨x,rfl,hx,rfl⟩ := l
      obtain ⟨y,rfl,hy,rfl⟩ := r
      first | exact ⟨.pair x y,rfl,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,rfl⟩
            | exact ⟨.counter x y,rfl,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,rfl⟩
    | @app _ _ _ a _ q _ _ _ _ _ l r =>
      obtain ⟨x,rfl,hx,rfl⟩ := l
      obtain ⟨y,rfl,hy,rfl⟩ := r
      exact ⟨.app q a x y,rfl,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,rfl⟩
    | @unpack _ _ _ a b q _ _ _ _ _ _ l r =>
      obtain ⟨x,rfl,hx,rfl⟩ := l
      obtain ⟨y,rfl,hy,rfl⟩ := r
      exact ⟨.unpack q a b x y,rfl,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,rfl⟩
    | @openTy _ _ _ b _ _ _ _ _ _ l r =>
      obtain ⟨x,rfl,hx,rfl⟩ := l
      obtain ⟨y,rfl,hy,rfl⟩ := r
      exact ⟨.openTy b x y,rfl,Bool.and_eq_true_iff.mpr ⟨hx,hy⟩,rfl⟩
    | @cut _ _ _ a _ _ _ _ _ l r =>
      obtain ⟨x,rfl,hx,rfl⟩ := l
      obtain ⟨y,rfl,hy,rfl⟩ := r
      exact ⟨.cut a x y,rfl,by simp [check,hx,hy],rfl⟩
    | @cases _ _ _ a b _ _ _ _ _ _ _ _ _ s l r =>
      obtain ⟨x,rfl,hx,rfl⟩ := s
      obtain ⟨y,rfl,hy,rfl⟩ := l
      obtain ⟨z,rfl,hz,rfl⟩ := r
      exact ⟨.cases a b x y z,rfl,by simp [check,hx,hy,hz],rfl⟩
  · rintro ⟨e,rfl,ok,rfl⟩
    exact track ok _

theorem Tracked.forget {Γ gs t a f} (h : Tracked Γ gs t a f) : Has Γ t a := by
  obtain ⟨_,rfl,ok,_⟩ := tracked_iff.mp h
  exact Core.sound ok

theorem track_has {Γ t a} (h : Has Γ t a) (gs : List Grade) :
    ∃ f, Tracked Γ gs t a f := by
  obtain ⟨_,rfl,ok⟩ := Core.complete h
  exact ⟨_,track ok gs⟩

theorem Tracked.substTy {Γ gs t a f} (h : Tracked Γ gs t a f) (σ) :
    Tracked (Γ.map (replaceTy σ)) gs t (replaceTy σ a) f := by
  induction h generalizing σ with
  | var hit => exact .var (by simp [hit])
  | num => exact .num
  | decide d =>
    apply Tracked.decide
    induction d <;> first | constructor <;> assumption | exact .right (by assumption)
  | lam _ ih => exact .lam (ih σ)
  | app _ _ f x => exact .app (f σ) (x σ)
  | pair _ _ x y => exact .pair (x σ) (y σ)
  | fst _ p => exact .fst (p σ)
  | snd _ p => exact .snd (p σ)
  | inl _ x => exact .inl (x σ)
  | inr _ y => exact .inr (y σ)
  | cases _ _ _ s l r => exact .cases (s σ) (l σ) (r σ)
  | counter _ _ x n => exact .counter (x σ) (n σ)
  | unpack _ _ s f => exact .unpack (s σ) (f σ)
  | cut _ _ x n => exact .cut (x σ) (n σ)
  | conv _ eq ih => exact .conv (ih σ) (eq.substitute σ)
  | introTy _ ih =>
    apply Tracked.introTy
    simpa [List.map_map, Function.comp_def, sub_raise] using ih (liftTy σ)
  | elimTy _ ih =>
    rw [sub_inst]
    exact .elimTy (ih σ)
  | hide _ ih =>
    apply Tracked.hide (s := replaceTy σ _)
    simpa only [replaceTy, sub_inst] using ih σ
  | openTy _ _ s f =>
    refine .openTy (s σ) ?_
    simpa only [replaceTy, sub_raise] using f σ

theorem Tracked.weakenTy {Γ gs t a f} (h : Tracked Γ gs t a f) :
    Tracked (Γ.map raiseTy) gs t (raiseTy a) f := by
  have eq : raiseTy = replaceTy (atom ∘ Nat.succ) := by
    have renameEq (b : Ty) (ρ : Nat → Nat) : ren ρ b = replaceTy (atom ∘ ρ) b := by
      induction b generalizing ρ <;> simp_all [ren,replaceTy]
      congr 2
      funext i
      cases i <;> rfl
    exact funext fun b => renameEq b _
  rw [eq]
  exact h.substTy _

#print axioms tracked_iff
#print axioms Tracked.substTy
end No.Quantitative
