import Adequacy
import Footprint

/- Applying the hypothetical typing in presApp. A block in the object
   derivation becomes two LF binders, x followed by h : of x A. The term
   index sees x. The explicit proof sees h at even index 2*i. -/
namespace No.Stlc.Hoas
open No.Core No.Usage

private theorem ren_comp (t : Raw) (ρ τ) : ren ρ (ren τ t) = ren (ρ ∘ τ) t := by
  induction t generalizing ρ τ <;> simp_all [ren]
  congr 2
  funext i
  cases i <;> rfl

private theorem sub_ren (t : Raw) (ρ τ : Nat → Nat) (s r : Nat → Raw)
    (ok : ∀ i, r (ρ i) = ren τ (s i)) :
    sub r (ren ρ t) = ren τ (sub s t) := by
  induction t generalizing ρ τ s r with
  | var i => exact ok i
  | abs _ ih =>
    apply congrArg Raw.abs
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => simp only [liftIndex,up,ok,ren_comp]; rfl
  | call _ _ f x => simp only [sub,ren,f ρ τ s r ok,x ρ τ s r ok]
  | _ => rfl

private theorem sub_comp (t : Raw) (r s) :
    sub r (sub s t) = sub (sub r ∘ s) t := by
  induction t generalizing r s with
  | var => rfl
  | abs _ ih =>
    simp only [sub,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_ren (s i) Nat.succ Nat.succ r (up r) (fun _ => rfl)
  | call _ _ f x => simp only [sub,f,x]
  | _ => rfl

theorem proof_rename {Γ m a Δ} (d : Of Γ m a) (ρ) (valid : ∀ i, Γ[i]? = Δ[ρ i]?)
    (τ : Nat → Nat) (ok : ∀ i, τ (i*2) = ρ i * 2) :
    proof (d.rename (Δ:=Δ) ρ valid) = ren τ (proof d) := by
  induction d generalizing Δ ρ τ with
  | hyp => simp [Of.rename,proof,ren,ok]
  | lit => rfl
  | lam body ih =>
    simp only [Of.rename,proof,intro,ren]
    apply congrArg (fun p => Raw.call .ofLam (.abs (.abs p)))
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => simp [Nat.succ_mul,liftIndex,ok]
  | app _ _ f x =>
    simp only [Of.rename,proof,elim,ren]
    exact congr (congrArg (fun u => Raw.call (.call .ofApp u)) (f _ _ _ ok)) (x _ _ _ ok)

theorem proof_shift {Γ m a} (d : Of Γ m a) (b : Tp) :
    proof (d.rename (Δ:=b::Γ) Nat.succ (fun _ => rfl)) =
    ren Nat.succ (ren Nat.succ (proof d)) := by
  rw [ren_comp]
  apply proof_rename
  intro i
  simp [Nat.succ_mul]

theorem proof_replace {Γ m a Δ} (d : Of Γ m a) (σ)
    (valid : ∀ i b, Γ[i]? = some b → Of Δ (σ i) b) (s : Nat → Raw)
    (ok : ∀ i b hit, proof (valid i b hit) = s (i*2)) :
    proof (d.replace σ valid) = sub s (proof d) := by
  induction d generalizing Δ σ s with
  | hyp hit => exact ok _ _ hit
  | lit => rfl
  | lam _ ih =>
    simp only [Of.replace,proof,intro,sub]
    apply congrArg (fun p => Raw.call .ofLam (.abs (.abs p)))
    apply ih
    intro i b hit
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Nat.succ_mul,up]
      exact (proof_shift _ _).trans (congrArg (fun p => ren Nat.succ (ren Nat.succ p))
        (ok i b hit))
  | app _ _ f x =>
    simp only [Of.replace,proof,elim,sub]
    exact congr (congrArg (fun u => Raw.call (.call .ofApp u)) (f _ _ _ ok)) (x _ _ _ ok)

-- First apply (λx. λh. p) to v, leaving the h binder in scope.
-- Then apply the resulting abstraction to dv.
def instantiate (p v dv : Raw) : Raw :=
  beta (sub (up (cons v Raw.var)) p) dv

theorem proof_apply {Γ t v a b} (db : Of (a::Γ) t b) (dv : Of Γ v a) :
    proof (db.apply dv) = instantiate (proof db) (encode object v) (proof dv) := by
  unfold Of.apply instantiate beta
  rw [sub_comp]
  apply proof_replace
  intro i c hit
  cases i with
  | zero =>
    simp at hit
    subst c
    rfl
  | succ i =>
    simp [Nat.succ_mul,up,cons,ren,sub,proof]

-- Recover the body before the extra proof binder was inserted.
theorem Typed.body {Γ f a b db} (h : Typed (a::Γ) (ren Nat.succ f) b db) :
    ∃ t, ∃ d : Of (a::Γ) t b, encode (liftIndex object) t = f ∧ proof d = db := by
  obtain ⟨t,d,eq,exactProof⟩ := recover h
  rw [← under_hypothesis] at eq
  exact ⟨t,d,lift_injective eq,exactProof⟩

theorem Typed.instantiate {Γ f a b db v dv}
    (body : Typed (a::Γ) (ren Nat.succ f) b db) (value : Typed Γ v a dv) :
    Typed Γ (beta f v) b (Hoas.instantiate db v dv) := by
  obtain ⟨_,d,rfl,rfl⟩ := body.body
  obtain ⟨_,u,rfl,rfl⟩ := recover value
  rw [← beta_index,← proof_apply]
  exact represents (d.apply u)

theorem Typed.unlimited {Γ m a p} (d : Typed Γ m a p) :
    Levels.exec (blocks .many Γ) (project .many p) [] = some [] := by
  obtain ⟨_,t,rfl,rfl⟩ := recover d
  have h := Levels.same (evidence .many t) (blocks .many Γ) [] (by simp)
  simpa [project_ok,Hoas.unlimited] using h

private theorem footprint {Γ m a s r} (d : Of Γ m a) (ok : run (actions m) s = some r) :
    Footprint.Uses (actions m) (uses m) := by
  obtain ⟨x,h,_⟩ := Footprint.extract ok
  rw [← agree ok h.path d.path]
  exact h

-- The third request needs a typing derivation before it evaluates the
-- instantiated term. No evaluation of that term is assumed here.
theorem apply_residual {Γ t v a b s r} (db : Of (a::Γ) t b) (dv : Of Γ v a)
    (ok : run (actions (.app (.lam t) v)) s = some r) :
    run (actions (subst v t)) s = some r := by
  have input := Of.app (.lam db) dv
  have lin := input.necessary ok
  have counts : uses (subst v t) = uses (.app (.lam t) v) := by
    funext i
    rw [substitution_uses,lin.1.2,Nat.one_mul]
    rfl
  have before := footprint input ok
  obtain ⟨_,after⟩ := (db.apply dv).sufficient (open_subst lin.1.1 lin.2) (s:=s) (by
    intro i
    rw [counts]
    have := balance ok input.path i
    omega)
  have result := footprint (db.apply dv) after
  rw [counts] at result
  exact before.replay result ok

theorem Typed.linear_instantiate {Γ f a b db v dv s r}
    (body : Typed (a::Γ) (ren Nat.succ f) b db) (value : Typed Γ v a dv)
    (fit : List.length s ≤ Γ.length)
    (ok : Levels.exec (blocks .one Γ) (project .one (elim (intro db) dv))
      (liveSet Γ s) = some r) :
    Levels.exec (blocks .one Γ) (project .one (Hoas.instantiate db v dv))
      (liveSet Γ s) = some r := by
  obtain ⟨_,d,rfl,rfl⟩ := body.body
  obtain ⟨_,u,rfl,rfl⟩ := recover value
  let source := Of.app (.lam d) u
  change Levels.exec _ (project .one (proof source)) _ = _ at ok
  rw [project_ok,residual source fit] at ok
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [← proof_apply,project_ok,residual _ fit,apply_residual d u h]
  rfl

-- The first two evaluations preserve the budgets of their respective
-- inputs. Together they discharge linear_instantiate's premise using
-- just the budget at the parent, even with reserved ambient slots.
theorem third_residual {Γ m n f v a b s r}
    (first : Eval m (.lam f)) (second : Eval n v)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a)
    (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (fit : List.length s ≤ Γ.length)
    (ok : Levels.exec (blocks .one Γ) (project .one (proof (.app d₁ d₂)))
      (liveSet Γ s) = some r) :
    Levels.exec (blocks .one Γ) (project .one (proof (db.apply dv)))
      (liveSet Γ s) = some r := by
  rw [project_ok,residual _ fit] at ok
  obtain ⟨endSlots,budget,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp budget
  have fn := Of.lam db
  have firstOk := preserve_residual first d₁ fn (s:=s) (r:=mid) (by rw [d₁.actions_eq]; exact left)
  have secondOk := preserve_residual second d₂ dv (s:=mid) (r:=endSlots)
    (by rw [d₂.actions_eq]; exact right)
  rw [fn.actions_eq] at firstOk
  rw [dv.actions_eq] at secondOk
  have paired : run (actions (.app (.lam f) v)) s = some endSlots :=
    Option.bind_eq_some_iff.mpr ⟨mid,firstOk,secondOk⟩
  rw [project_ok,residual _ fit,apply_residual db dv paired]
  rfl

-- Linear blocks contribute one bit each to the initial budget, and
-- the output lists the exact remaining LF levels. Reusable hypotheses
-- contribute no linear slots.
def LiveAt (q : Kernel.Grade) {Γ m a} (d : Of Γ m a) (bits : Env) (rest : Levels.Levels) :=
  q = .one → bits.length ≤ Γ.length ∧
    Levels.exec (blocks .one Γ) (project .one (proof d)) (liveSet Γ bits) = some rest

def initial (q : Kernel.Grade) (Γ : Context) (bits : Env) :=
  if q = .one then liveSet Γ bits else []

def residualAt (q : Kernel.Grade) (rest : Levels.Levels) :=
  if q = .one then rest else []

variable {q : Kernel.Grade} {Γ : Context} {m n f v : Term} {a b : Tp}
  {bits : Env} {rest : Levels.Levels}

theorem LiveAt.exec {d : Of Γ m a} (allowed : q ≠ .zero) (live : LiveAt q d bits rest) :
    Levels.exec (blocks q Γ) (project q (proof d)) (initial q Γ bits) =
      some (residualAt q rest) := by
  cases q with
  | one => exact (live rfl).2
  | many => exact (represents d).unlimited
  | zero => contradiction

theorem LiveAt.preserve {d : Of Γ m a} (e : Eval m v) (out : Of Γ v a)
    (live : LiveAt q d bits rest) : LiveAt q out bits rest := by
  intro linear
  obtain ⟨fit,start⟩ := live linear
  rw [project_ok,residual d fit] at start
  obtain ⟨r,h,rfl⟩ := Option.map_eq_some_iff.mp start
  have result := preserve_residual (s:=bits) (r:=r) e d out (by rw [d.actions_eq]; exact h)
  rw [out.actions_eq] at result
  exact ⟨fit,by rw [project_ok,residual out fit,result]; rfl⟩

-- Both children start in the same lexical context, but only the
-- hypotheses left by the function are available to the argument.
theorem live_children_at (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a)
    (live : LiveAt q (.app d₁ d₂) bits rest) :
    ∃ mid : Env, LiveAt q d₁ bits (liveSet Γ mid) ∧ LiveAt q d₂ mid rest := by
  by_cases linear : q = .one
  · obtain ⟨fit,start⟩ := live linear
    obtain ⟨levels,left,right⟩ := Option.bind_eq_some_iff.mp start
    have first : Levels.exec (blocks .one Γ) (project .one (proof d₁)) (liveSet Γ bits) =
        some levels := left
    rw [project_ok,residual _ fit] at first
    obtain ⟨mid,run,rfl⟩ := Option.map_eq_some_iff.mp first
    exact ⟨mid,fun _ => ⟨fit,left⟩,fun _ => ⟨by rwa [Levels.length_run run],right⟩⟩
  · exact ⟨[],fun h => (linear h).elim,fun h => (linear h).elim⟩

theorem live_third (e₁ : Eval m (.lam f)) (e₂ : Eval n v)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q (.app d₁ d₂) bits rest) : LiveAt q (db.apply dv) bits rest := by
  intro linear
  obtain ⟨fit,ok⟩ := live linear
  exact ⟨fit,third_residual e₁ e₂ d₁ d₂ db dv fit ok⟩

private theorem live_member {ks : Levels.Levels} {i k : Nat}
    (unique : ks.Nodup) (hit : ks[i]? = some k) (bs : Env) :
    k ∈ Levels.live ks bs ↔ bs[i]? = some true := by
  induction ks generalizing bs i with
  | nil => simp at hit
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    cases i with
    | zero =>
      simp at hit
      subst k
      have absent (bs : Env) : j ∉ Levels.live js bs :=
        fun h => fresh (Levels.subset h)
      cases bs with
      | nil => simp [Levels.live]
      | cons b bs => cases b <;> simp [Levels.live,absent]
    | succ i =>
      have index : js[i]? = some k := hit
      have ne : k ≠ j := fun eq => fresh (eq ▸ List.mem_of_getElem? index)
      cases bs with
      | nil => simp [Levels.live]
      | cons b bs => cases b <;> simp [Levels.live,ne,ih tail index]

-- This characterizes every leftover hypothesis, including a live slot
-- reserved by the caller and a slot already spent before the request.
theorem LiveAt.retained {d : Of Γ m a} (live : LiveAt .one d bits rest)
    {i} (inside : i < Γ.length) :
    (blocks .one Γ).length - 1 - i*2 ∈ rest ↔ bits[i]? = some true ∧ uses m i = 0 := by
  obtain ⟨fit,exec⟩ := live rfl
  rw [project_ok,residual _ fit] at exec
  obtain ⟨r,run,rfl⟩ := Option.map_eq_some_iff.mp exec
  have key := Levels.address (position inside .one).1
  rw [rank inside] at key
  rw [liveSet,live_member (Levels.fresh _) key]
  have eq := balance run d.path i
  unfold units at eq
  split at eq <;> split at eq <;> simp_all

-- The free evidence crosses two binders. A single shift would refer
-- to the erased object variable instead of its typing hypothesis.
example : instantiate (intro (.var 2)) (.var 1) (.var 0) = intro (.var 2) := rfl
example : Levels.exec (blocks .one [.base]) (project .one (.var 1)) [1] = none := by decide

-- An open function argument used underneath the inner binder.
private def fnType := Tp.arr .base .base
private def db : Of [fnType,fnType,.base] (.lam (.app (.var 1) (.var 0))) fnType :=
  .lam (.app (.hyp rfl) (.hyp rfl))
private def dv : Of [fnType,.base] (.lam (.app (.var 1) (.var 0))) fnType :=
  .lam (.app (.hyp rfl) (.hyp rfl))

example : Levels.exec (blocks .one [fnType,.base])
    (project .one (instantiate (proof db) (encode object (.lam (.app (.var 1) (.var 0)))) (proof dv)))
    (liveSet [fnType,.base] [true,true]) = some (liveSet [fnType,.base] [false,true]) := by decide

-- Both patterns type-check in the unrestricted signature, and neither
-- can be used as a linear hypothetical derivation.
private def dropProof : Of [.base] (.num 0) .base := .lit
private def copyProof : Of [fnType] (.lam (.app (.var 1) (.app (.var 1) (.var 0)))) fnType :=
  .lam (.app (.hyp rfl) (.app (.hyp rfl) (.hyp rfl)))

example : Levels.exec [] (project .many (intro (proof copyProof))) [] = some [] :=
  (represents (.lam copyProof)).unlimited
example : Levels.exec [] (project .one (intro (proof dropProof))) [] = none := by decide
example : Levels.exec [] (project .one (intro (proof copyProof))) [] = none := by decide

-- (λh. λx. f (h x)) (λy. g y) spends f, then g. The third
-- hypothesis is reserved for a later premise, and the fourth is spent
-- before we start. Only the third (level 3) survives.
namespace OpenExample

private def ctx : Context := [fnType,fnType,.base,.base]
private def body := Term.lam (.app (.var 2) (.app (.var 1) (.var 0)))
private def value := Term.lam (.app (.var 2) (.var 0))
private def left : Of (fnType::ctx) body fnType :=
  .lam (.app (.hyp rfl) (.app (.hyp rfl) (.hyp rfl)))
private def right : Of ctx value fnType := .lam (.app (.hyp rfl) (.hyp rfl))
private def start := [true,true,true,false]

example : Levels.exec (blocks .one ctx) (project .one (proof (.lam left)))
    (liveSet ctx start) = some [5,3] := by decide

example : LiveAt .one (left.apply right) start [3] :=
  live_third .lam .lam (.lam left) right left right (fun _ => ⟨by decide,by decide⟩)

-- Under both x and y, g has proof index 6. A missing block shift
-- captures f at index 4 and tries to spend it twice.
private def applied (i : Nat) :=
  intro (elim (.var 2) (elim (intro (elim (.var i) (.var 0))) (.var 0)))
example : proof (left.apply right) = applied 6 := rfl
example : Levels.exec (blocks .one ctx) (project .one (applied 4))
    (liveSet ctx start) = none := by decide
example : Levels.exec (blocks .one ctx) (project .one (applied 6))
    (liveSet ctx [true,false,true,false]) = none := by decide

end OpenExample

#print axioms LiveAt.preserve
#print axioms LiveAt.retained
#print axioms live_children_at
#print axioms live_third
#print axioms third_residual
#print axioms proof_shift
#print axioms proof_apply
#print axioms Typed.instantiate
#print axioms Typed.unlimited
#print axioms apply_residual
#print axioms Typed.linear_instantiate
end No.Stlc.Hoas
