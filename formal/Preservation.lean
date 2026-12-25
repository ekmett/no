import Injectivity
import Checker

/- Inversion in the presence of erased type applications. A lambda may
   have accumulated arbitrary type abstractions, instantiations and
   conversions before it appears in function position. -/
namespace No.Core
open Ty Term

private inductive Intro : Ctx → Term → Ty → Prop where
  | lam : Has (a :: Γ) t b → Conv goal (arr a b q) → Intro Γ (.lam t) goal
  | pair : Has Γ x a → Has Γ y b → Conv goal (both a b) → Intro Γ (.pair x y) goal
  | inl : Has Γ x a → Conv goal (either a b) → Intro Γ (.inj true x) goal
  | inr : Has Γ y b → Conv goal (either a b) → Intro Γ (.inj false y) goal
  | counter : Has Γ x a → Has Γ n (neg b) → Conv goal (neg (arr a b q)) →
      Intro Γ (.counter x n) goal
  | hide : Has Γ n (neg (inst b s)) → Conv goal (neg (allTy b)) →
      Intro Γ (.hide n) goal
  | gen : Intro (Γ.map raiseTy) t b → Conv goal (allTy b) → Intro Γ t goal

private theorem Intro.convert {Γ t a b} (h : Intro Γ t a) (eq : Conv a b) : Intro Γ t b := by
  cases h with
  | lam x e => exact .lam x (eq.sym.trans e)
  | pair x y e => exact .pair x y (eq.sym.trans e)
  | inl x e => exact .inl x (eq.sym.trans e)
  | inr x e => exact .inr x (eq.sym.trans e)
  | counter x n e => exact .counter x n (eq.sym.trans e)
  | hide x e => exact .hide x (eq.sym.trans e)
  | gen x e => exact .gen x (eq.sym.trans e)

private theorem Intro.substitute {Γ t a} (h : Intro Γ t a) (σ : Nat → Ty) :
    Intro (Γ.map (replaceTy σ)) t (replaceTy σ a) := by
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

private theorem Intro.specialize {Γ t a} (h : Intro Γ t (allTy a)) (s : Ty) :
    Intro Γ t (inst a s) := by
  cases h with
  | gen x e =>
    have y := x.substitute (cons s atom)
    have w : ∀ t, replaceTy (cons s atom) (raiseTy t) = t := fun t => inst_raise t s
    simp [List.map_map,Function.comp_def,w] at y
    exact y.convert ((Conv.all_iff.mp e).sym.substitute _)
  | _ => simp [conversion_iff,nf,flip,either] at *

private def introduction : Term → Prop
  | .lam _ | .pair .. | .inj .. | .counter .. | .hide _ => True
  | _ => False

private theorem intro_view {Γ t a} (h : Has Γ t a) (i : introduction t) : Intro Γ t a := by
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

theorem beta {Γ a b t x q} (f : Has Γ (.lam t) (arr a b q)) (arg : Has Γ x a) :
    Has Γ (subst x t) b := by
  cases intro_view f trivial with
  | lam body e =>
    obtain ⟨dom,cod,_⟩ := Conv.arr_iff.mp e
    exact .conv (body.subst (.conv arg dom)) cod.sym
  | gen _ e => simp [conversion_iff,nf] at e

theorem components {Γ a b x y} (p : Has Γ (.pair x y) (both a b)) :
    Has Γ x a ∧ Has Γ y b := by
  cases intro_view p trivial with
  | pair l r e =>
    obtain ⟨ea,eb⟩ := Conv.both_iff.mp e
    exact ⟨l.conv ea.sym,r.conv eb.sym⟩
  | gen _ e => simp [conversion_iff,nf] at e

theorem injection {Γ a b x l} (p : Has Γ (.inj l x) (either a b)) :
    Has Γ x (if l then a else b) := by
  cases intro_view p trivial with
  | inl arg e =>
    exact arg.conv (Conv.neg_iff.mp (Conv.both_iff.mp (Conv.neg_iff.mp e)).1).sym
  | inr arg e =>
    exact arg.conv (Conv.neg_iff.mp (Conv.both_iff.mp (Conv.neg_iff.mp e)).2).sym
  | gen _ e => simp [either,conversion_iff,nf,flip] at e

theorem unpair {Γ a b x n q} (p : Has Γ (.counter x n) (neg (arr a b q))) :
    Has Γ x a ∧ Has Γ n (neg b) := by
  cases intro_view p trivial with
  | counter left right e =>
    obtain ⟨ea,eb,_⟩ := Conv.arr_iff.mp (Conv.neg_iff.mp e)
    exact ⟨left.conv ea.sym,right.conv (.negCong eb.sym)⟩
  | gen _ e => simp [conversion_iff,nf,flip] at e

theorem open_hidden {Γ b x} (p : Has Γ (.hide x) (neg (allTy b))) :
    ∃ s, Has Γ x (neg (inst b s)) := by
  cases intro_view p trivial with
  | @hide _ _ _ s _ payload e =>
    have eq := Conv.all_iff.mp (Conv.neg_iff.mp e)
    exact ⟨s,payload.conv (.negCong (eq.sym.substitute (cons s atom)))⟩
  | gen _ e => simp [conversion_iff,nf,flip] at e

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
      cases intro_view p trivial <;> simp [conversion_iff,nf,flip] at *
  | openTy p k i j =>
    cases red with
    | same => exact .openTy p k
    | handler r s => exact .openTy (i r) (j s)
    | openTy =>
      obtain ⟨s,x⟩ := open_hidden p
      exact (unpack_hide (s:=s) x k).2
    | unpack =>
      cases intro_view p trivial <;> simp [conversion_iff,nf,flip] at *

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
