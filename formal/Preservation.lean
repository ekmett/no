import Injectivity
import Tracked

/- Inversion in the presence of erased type applications. A lambda may
   have accumulated arbitrary type abstractions, instantiations and
   conversions before it appears in function position. -/
namespace No.Quantitative
open No.Core No.Core.Ty No.Usage
open No.Kernel (Grade)

private inductive Intro : Ctx → List Grade → Term → Ty → Flow → Prop where
  | lam : Tracked (a::Γ) (q::gs) t b f → Conv goal (arr a b q) →
      Intro Γ gs (.lam t) goal (scope q f)
  | pair : Tracked Γ gs x a f → Tracked Γ gs y b g → Conv goal (both a b) →
      Intro Γ gs (.pair x y) goal (.alt f g)
  | inl : Tracked Γ gs x a f → Conv goal (either a b) → Intro Γ gs (.inj true x) goal f
  | inr : Tracked Γ gs y b f → Conv goal (either a b) → Intro Γ gs (.inj false y) goal f
  | counter : Tracked Γ gs x a f → Tracked Γ gs n (neg b) g → Conv goal (neg (arr a b q)) →
      Intro Γ gs (.counter x n) goal (.seq (arg q f) g)
  | hide : Tracked Γ gs n (neg (inst b s)) f → Conv goal (neg (allTy b)) →
      Intro Γ gs (.hide n) goal f
  | gen : Intro (Γ.map raiseTy) gs t b f → Conv goal (allTy b) → Intro Γ gs t goal f

private theorem Intro.convert {Γ gs t a f b} (h : Intro Γ gs t a f) (eq : Conv a b) :
    Intro Γ gs t b f := by
  cases h with
  | lam x e => exact .lam x (eq.sym.trans e)
  | pair x y e => exact .pair x y (eq.sym.trans e)
  | inl x e => exact .inl x (eq.sym.trans e)
  | inr x e => exact .inr x (eq.sym.trans e)
  | counter x n e => exact .counter x n (eq.sym.trans e)
  | hide x e => exact .hide x (eq.sym.trans e)
  | gen x e => exact .gen x (eq.sym.trans e)

private theorem Intro.substitute {Γ gs t a f} (h : Intro Γ gs t a f) (σ : Nat → Ty) :
    Intro (Γ.map (replaceTy σ)) gs t (replaceTy σ a) f := by
  induction h generalizing σ with
  | lam x e => exact .lam (x.substTy σ) (e.substitute σ)
  | pair x y e => exact .pair (x.substTy σ) (y.substTy σ) (e.substitute σ)
  | inl x e => exact .inl (x.substTy σ) (e.substitute σ)
  | inr x e => exact .inr (x.substTy σ) (e.substitute σ)
  | counter x n e => exact .counter (x.substTy σ) (n.substTy σ) (e.substitute σ)
  | hide x e =>
    have hx := x.substTy σ
    rw [replaceTy,sub_inst] at hx
    exact .hide hx (e.substitute σ)
  | gen _ e ih =>
    refine .gen ?_ (e.substitute σ)
    simpa [List.map_map, Function.comp_def,sub_raise] using ih (liftTy σ)

private theorem Intro.specialize {Γ gs t a f} (h : Intro Γ gs t (allTy a) f) (s : Ty) :
    Intro Γ gs t (inst a s) f := by
  cases h with
  | gen x e =>
    have y := x.substitute (cons s atom)
    have w : ∀ t, replaceTy (cons s atom) (raiseTy t) = t := fun t => inst_raise t s
    simp [List.map_map,Function.comp_def,w] at y
    exact y.convert ((Conv.all_iff.mp e).sym.substitute _)
  | _ => simp [conversion_iff,nf,Core.flip,either] at *

private def introduction : Term → Prop
  | .lam _ | .pair .. | .inj .. | .counter .. | .hide _ => True
  | _ => False

private theorem intro_view {Γ gs t a f} (h : Tracked Γ gs t a f) (i : introduction t) :
    Intro Γ gs t a f := by
  induction h with
  | introTy _ ih => exact .gen (ih i) .refl
  | elimTy _ ih => exact (ih i).specialize _
  | conv _ e ih => exact (ih i).convert e
  | lam x => exact .lam x .refl
  | pair x y => exact .pair x y .refl
  | inl x => exact .inl x .refl
  | inr x => exact .inr x .refl
  | counter x n => exact .counter x n .refl
  | hide x => exact .hide x .refl
  | _ => contradiction

theorem Tracked.lambda {Γ gs a b t q f} (h : Tracked Γ gs (.lam t) (arr a b q) f) :
    ∃ a' b' u, Tracked (a'::Γ) (q::gs) t b' u ∧ Conv a a' ∧ Conv b' b ∧ f = scope q u := by
  cases intro_view h trivial with
  | lam body e =>
    obtain ⟨dom,cod,rfl⟩ := Conv.arr_iff.mp e
    exact ⟨_,_,_,body,dom,cod.sym,rfl⟩
  | gen _ e => simp [conversion_iff,nf] at e

theorem Tracked.components {Γ gs a b x y f} (p : Tracked Γ gs (.pair x y) (both a b) f) :
    ∃ u v, Tracked Γ gs x a u ∧ Tracked Γ gs y b v ∧ f = .alt u v := by
  cases intro_view p trivial with
  | pair l r e =>
    obtain ⟨ea,eb⟩ := Conv.both_iff.mp e
    exact ⟨_,_,l.conv ea.sym,r.conv eb.sym,rfl⟩
  | gen _ e => simp [conversion_iff,nf] at e

theorem Tracked.injection {Γ gs a b x l f} (p : Tracked Γ gs (.inj l x) (either a b) f) :
    Tracked Γ gs x (if l then a else b) f := by
  cases intro_view p trivial with
  | inl arg e =>
    exact arg.conv (Conv.neg_iff.mp (Conv.both_iff.mp (Conv.neg_iff.mp e)).1).sym
  | inr arg e =>
    exact arg.conv (Conv.neg_iff.mp (Conv.both_iff.mp (Conv.neg_iff.mp e)).2).sym
  | gen _ e => simp [either,conversion_iff,nf,Core.flip] at e

theorem Tracked.unpair {Γ gs a b x n q f} (p : Tracked Γ gs (.counter x n) (neg (arr a b q)) f) :
    ∃ u v, Tracked Γ gs x a u ∧ Tracked Γ gs n (neg b) v ∧ f = .seq (arg q u) v := by
  cases intro_view p trivial with
  | counter left right e =>
    obtain ⟨ea,eb,rfl⟩ := Conv.arr_iff.mp (Conv.neg_iff.mp e)
    exact ⟨_,_,left.conv ea.sym,right.conv (.negCong eb.sym),rfl⟩
  | gen _ e => simp [conversion_iff,nf,Core.flip] at e

theorem Tracked.open_hidden {Γ gs b x f} (p : Tracked Γ gs (.hide x) (neg (allTy b)) f) :
    ∃ s, Tracked Γ gs x (neg (inst b s)) f := by
  cases intro_view p trivial with
  | @hide _ _ _ _ s _ _ payload e =>
    have eq := Conv.all_iff.mp (Conv.neg_iff.mp e)
    exact ⟨s,payload.conv (.negCong (eq.sym.substitute (cons s atom)))⟩
  | gen _ e => simp [conversion_iff,nf,Core.flip] at e

theorem Tracked.no_hidden_arrow {Γ gs x a b q f}
    (p : Tracked Γ gs (.hide x) (neg (arr a b q)) f) : False := by
  cases intro_view p trivial <;> simp [conversion_iff,nf,Core.flip] at *

theorem Tracked.no_counter_all {Γ gs x n b f}
    (p : Tracked Γ gs (.counter x n) (neg (allTy b)) f) : False := by
  cases intro_view p trivial <;> simp [conversion_iff,nf,Core.flip] at *

end No.Quantitative

namespace No.Core
open Ty Term No.Quantitative

-- Forget the flow after inversion to recover the ungraded rules.
theorem beta {Γ a b t x q} (f : Has Γ (.lam t) (arr a b q)) (arg : Has Γ x a) :
    Has Γ (subst x t) b := by
  obtain ⟨_,h⟩ := track_has f []
  obtain ⟨_,_,_,body,dom,cod,_⟩ := h.lambda
  exact .conv (body.forget.subst (.conv arg dom)) cod

theorem components {Γ a b x y} (p : Has Γ (.pair x y) (both a b)) :
    Has Γ x a ∧ Has Γ y b := by
  obtain ⟨_,h⟩ := track_has p []
  obtain ⟨_,_,l,r,_⟩ := h.components
  exact ⟨l.forget,r.forget⟩

theorem injection {Γ a b x l} (p : Has Γ (.inj l x) (either a b)) :
    Has Γ x (if l then a else b) := by
  obtain ⟨_,h⟩ := track_has p []
  exact h.injection.forget

theorem unpair {Γ a b x n q} (p : Has Γ (.counter x n) (neg (arr a b q))) :
    Has Γ x a ∧ Has Γ n (neg b) := by
  obtain ⟨_,h⟩ := track_has p []
  obtain ⟨_,_,l,r,_⟩ := h.unpair
  exact ⟨l.forget,r.forget⟩

theorem open_hidden {Γ b x} (p : Has Γ (.hide x) (neg (allTy b))) :
    ∃ s, Has Γ x (neg (inst b s)) := by
  obtain ⟨_,h⟩ := track_has p []
  obtain ⟨s,body⟩ := h.open_hidden
  exact ⟨s,body.forget⟩

-- The principal computation rules, with type parameters erased.
inductive Reduce : Term → Term → Prop where
  | beta : Reduce (.app (.lam t) x) (subst x t)
  | fst : Reduce (.proj true (.pair x y)) x
  | snd : Reduce (.proj false (.pair x y)) y
  | left : Reduce (.cases (.inj true x) l r) (.app l x)
  | right : Reduce (.cases (.inj false y) l r) (.app r y)
  | unpack : Reduce (.unpack (.counter x n) h) (.app (.app h x) n)
  | openTy : Reduce (.unpack (.hide x) h) (.app h x)
  -- Compatible closure, allowing independent subterms to step together.
  | same : Reduce t t
  | lam : Reduce x y → Reduce (.lam x) (.lam y)
  | app : Reduce f g → Reduce x y → Reduce (.app f x) (.app g y)
  | pair : Reduce x y → Reduce v w → Reduce (.pair x v) (.pair y w)
  | proj : Reduce x y → Reduce (.proj l x) (.proj l y)
  | inj : Reduce x y → Reduce (.inj l x) (.inj l y)
  | cases : Reduce s t → Reduce x y → Reduce v w → Reduce (.cases s x v) (.cases t y w)
  | counter : Reduce x y → Reduce v w → Reduce (.counter x v) (.counter y w)
  | hide : Reduce x y → Reduce (.hide x) (.hide y)
  | handler : Reduce x y → Reduce v w → Reduce (.unpack x v) (.unpack y w)
  | cut : Reduce x y → Reduce v w → Reduce (.cut x v) (.cut y w)

theorem preserve {Γ t a u} (h : Has Γ t a) (red : Reduce t u) : Has Γ u a := by
  induction h generalizing u with
  | introTy _ ih => exact .introTy (ih red)
  | elimTy _ ih => exact .elimTy (ih red)
  | conv _ eq ih => exact .conv (ih red) eq
  | var hit => cases red; exact .var hit
  | num => cases red; exact .num
  | decide d => cases red; exact .decide d
  | lam b i => cases red with
    | same => exact .lam b
    | lam r => exact .lam (i r)
  | pair x y i j => cases red with
    | same => exact .pair x y
    | pair r s => exact .pair (i r) (j s)
  | inl x i => cases red with
    | same => exact .inl x
    | inj r => exact .inl (i r)
  | inr x i => cases red with
    | same => exact .inr x
    | inj r => exact .inr (i r)
  | counter x y i j => cases red with
    | same => exact .counter x y
    | counter r s => exact .counter (i r) (j s)
  | hide x i => cases red with
    | same => exact .hide x
    | hide r => exact .hide (i r)
  | cut x y i j => cases red with
    | same => exact .cut x y
    | cut r s => exact .cut (i r) (j s)
  | app f x i j => cases red with
    | beta => exact beta f x
    | same => exact .app f x
    | app r s => exact .app (i r) (j s)
  | fst p i => cases red with
    | fst => exact (components p).1
    | same => exact .fst p
    | proj r => exact .fst (i r)
  | snd p i => cases red with
    | snd => exact (components p).2
    | same => exact .snd p
    | proj r => exact .snd (i r)
  | cases p l r i j k =>
    cases red with
    | same => exact .cases p l r
    | cases a b c => exact .cases (i a) (j b) (k c)
    | left => exact .app l (injection p)
    | right => exact .app r (injection p)
  | unpack p k i j =>
    cases red with
    | same => exact .unpack p k
    | handler r s => exact .unpack (i r) (j s)
    | unpack => exact .app (.app k (unpair p).1) (unpair p).2
    | openTy =>
      obtain ⟨_,h⟩ := track_has p []
      exact h.no_hidden_arrow.elim
  | openTy p k i j =>
    cases red with
    | same => exact .openTy p k
    | handler r s => exact .openTy (i r) (j s)
    | openTy =>
      obtain ⟨s,x⟩ := open_hidden p
      exact (unpack_hide (s:=s) x k).2
    | unpack =>
      obtain ⟨_,h⟩ := track_has p []
      exact h.no_counter_all.elim

inductive Steps : Term → Term → Prop where
  | refl : Steps x x
  | more : Reduce x y → Steps y z → Steps x z

theorem preserve_many {Γ t a u} (h : Has Γ t a) (s : Steps t u) : Has Γ u a := by
  induction s with
  | refl => exact h
  | more r _ ih => exact ih (preserve h r)

theorem recheck {Γ e a u} (h : check Γ a e = true) (s : Steps (erase e) u) :
    ∃ d, erase d = u ∧ check Γ a d = true :=
  complete (preserve_many (sound h) s)

#print axioms beta
#print axioms open_hidden
#print axioms preserve
#print axioms recheck
end No.Core
