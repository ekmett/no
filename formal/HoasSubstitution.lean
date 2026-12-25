import Adequacy
import HoasBudget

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

-- The constructor grade q controls new binders and the treatment of
-- premises. Existing hypotheses keep the grades of their own blocks.
structure LiveAt (q : Kernel.Grade) (gs : Grades) {Γ m a} (d : Of Γ m a)
    (bits : Env) (rest : Levels.Levels) : Prop where
  slots : Fits gs Γ
  bound : bits.length ≤ (Levels.keys (layout gs)).length
  linear : q = .one →
    Levels.exec (layout gs) (project .one (proof d)) (initial gs bits) = some rest
  reusable : q = .many → Independent gs m ∧ rest = initial gs bits

variable {q : Kernel.Grade} {gs : Grades} {Γ : Context} {m n f v : Term} {a b : Tp}
  {bits : Env} {rest : Levels.Levels}

theorem LiveAt.closed {d : Of [] m a}
    (h : q = .one → Levels.exec [] (project .one (proof d)) [] = some []) :
    LiveAt q [] d [] [] :=
  ⟨⟨rfl,by simp⟩,by simp,h,fun _ => ⟨fun i hit => by simp at hit,rfl⟩⟩

private theorem byBits {d : Of Γ m a} (bound : bits.length ≤ (Levels.keys (layout gs)).length) :
    Levels.exec (layout gs) (project q (proof d)) (initial gs bits) =
      (run (budgetFlow q gs d) bits).map (initial gs) := by
  rw [project_ok]
  exact Levels.same _ _ _ bound

theorem LiveAt.exec {d : Of Γ m a} (allowed : q ≠ .zero) (live : LiveAt q gs d bits rest) :
    Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest := by
  cases q with
  | one => exact live.linear rfl
  | many =>
    obtain ⟨free,rfl⟩ := live.reusable rfl
    rw [byBits live.bound,many_exec live.slots d free]
    rfl
  | zero => contradiction

-- At a constructor head the ordinary signature checks its premises
-- with no ambient budget, so a successful level run already implies
-- independence of every ambient linear slot.
theorem LiveAt.ofHead (head : ∀ i, m ≠ .var i) {d : Of Γ m a} (ok : Fits gs Γ)
    (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (h : Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest) :
    LiveAt q gs d bits rest := by
  refine ⟨ok,bound,fun linear => linear ▸ h,fun many => ?_⟩
  subst q
  rw [byBits bound] at h
  obtain ⟨r,pass,rfl⟩ := Option.map_eq_some_iff.mp h
  have same : run (budgetFlow .many gs d) [] = some [] ∧ r = bits := by
    cases d with
    | hyp => exact (head _ rfl).elim
    | lit => exact ⟨rfl,(Option.some.inj pass).symm⟩
    | lam =>
      simp [budgetFlow,evidence,Levels.compact,Levels.argument,Quantitative.scope,run] at pass ⊢
      exact ⟨pass.1,pass.2.symm⟩
    | app =>
      simp [budgetFlow,evidence,Levels.compact,Levels.argument,run] at pass ⊢
      split at pass <;> simp_all
  exact ⟨(many_iff ok d).mp same.1,congrArg (initial gs) same.2⟩

-- A local evaluation has no constructor premises. Its typing proof
-- reads the actual hypothesis, even in the ordinary signature.
theorem LiveAt.ofEval {dest} (e : EvalAt dest m v) {d : Of Γ m a} (ok : Fits gs Γ)
    (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (h : Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest) :
    LiveAt q gs d bits rest ∨ ∃ i, m = .var i ∧ v = .var (dest i) := by
  cases e with
  | hyp => exact .inr ⟨_,rfl,rfl⟩
  | lit | lam | app => exact .inl (LiveAt.ofHead (by simp) ok bound h)

theorem LiveAt.isLinear {d : Of Γ m a} (live : LiveAt .one gs d bits rest) : Linear m := by
  have start := live.linear rfl
  rw [byBits live.bound] at start
  obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp start
  exact need live.slots d h

theorem LiveAt.transfer {d : Of Γ m a} (out : Of Γ v a)
    (counts : Linear m → Linear v ∧ ∀ i, gs[i]? = some .one → uses v i = uses m i)
    (free : Independent gs m → Independent gs v)
    (live : LiveAt q gs d bits rest) : LiveAt q gs out bits rest := by
  refine ⟨live.slots,live.bound,fun linear => ?_,fun many =>
    ⟨free (live.reusable many).1,(live.reusable many).2⟩⟩
  have start := live.linear linear
  rw [byBits live.bound] at start ⊢
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp start
  obtain ⟨lin,same⟩ := counts (need live.slots d h)
  rw [transport_usage live.slots d out h lin (tally_congr same)]
  rfl

theorem LiveAt.preserveAt {dest} {d : Of Γ m a} (e : EvalAt dest m v) (out : Of Γ v a)
    (fixed : Stable gs dest) (live : LiveAt q gs d bits rest) : LiveAt q gs out bits rest :=
  live.transfer out
    (fun h => ⟨e.linear h, fun k hit => e.atIndex h k (fixed k hit)⟩)
    (fun h => h.eval e fixed)

theorem LiveAt.preserve {d : Of Γ m a} (e : Eval m v) (out : Of Γ v a)
    (live : LiveAt q gs d bits rest) : LiveAt q gs out bits rest :=
  live.preserveAt e out (Stable.id gs)

-- Both children have the same lexical context. Only levels left by
-- the function are available to the argument.
theorem live_children_at (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest) :
    ∃ mid : Env, LiveAt q gs d₁ bits (initial gs mid) ∧ LiveAt q gs d₂ mid rest := by
  cases q with
  | one =>
    have first := live.linear rfl
    rw [byBits live.bound] at first
    obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp run
    have fit : mid.length ≤ (Levels.keys (layout gs)).length := by
      rw [Levels.length_run left]; exact live.bound
    refine ⟨mid,⟨live.slots,live.bound,fun _ => ?_,by simp⟩,
      ⟨live.slots,fit,fun _ => ?_,by simp⟩⟩
    · rw [byBits live.bound]; exact congrArg (Option.map (initial gs)) left
    · rw [byBits fit]; exact congrArg (Option.map (initial gs)) right
  | many =>
    obtain ⟨free,rfl⟩ := live.reusable rfl
    obtain ⟨l,r⟩ := independent_app.mp free
    exact ⟨bits,⟨live.slots,live.bound,by simp,fun _ => ⟨l,rfl⟩⟩,
      ⟨live.slots,live.bound,by simp,fun _ => ⟨r,rfl⟩⟩⟩
  | zero => exact ⟨bits,⟨live.slots,live.bound,by simp,by simp⟩,
      ⟨live.slots,live.bound,by simp,by simp⟩⟩

theorem live_third_at {dest} (fixed : Stable gs dest)
    (e₁ : EvalAt dest m (.lam f)) (e₂ : EvalAt dest n v)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest) : LiveAt q gs (db.apply dv) bits rest := by
  apply live.transfer
  · intro lin
    have fn := e₁.linear lin.1
    refine ⟨open_subst fn.1 (e₂.linear lin.2),fun i hit => ?_⟩
    rw [substitution_uses,fn.2,Nat.one_mul,e₂.atIndex lin.2 _ (fixed i hit),
      uses,← e₁.atIndex lin.1 _ (fixed i hit)]
    rfl
  · intro free i hit
    obtain ⟨l,r⟩ := independent_app.mp free
    rw [substitution_uses,r.eval e₂ fixed i hit,Nat.mul_zero,Nat.add_zero]
    exact l.eval e₁ fixed i hit

theorem live_third (e₁ : Eval m (.lam f)) (e₂ : Eval n v)
    (d₁ : Of Γ m (.arr a b)) (d₂ : Of Γ n a) (db : Of (a::Γ) f b) (dv : Of Γ v a)
    (live : LiveAt q gs (.app d₁ d₂) bits rest) : LiveAt q gs (db.apply dv) bits rest :=
  live_third_at (Stable.id gs) e₁ e₂ d₁ d₂ db dv live

-- Applying a hypothetical derivation itself requires no evaluation
-- premise. This is the same resource transfer with a lambda and the
-- supplied value already in place.
theorem Typed.instantiate_usage {f : Raw} {db v dv : Raw}
    (body : Typed (a::Γ) (ren Nat.succ f) b db) (value : Typed Γ v a dv)
    (allowed : q ≠ .zero) (scope : Fits gs Γ)
    (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (input : Levels.exec (layout gs) (project q (elim (intro db) dv))
      (initial gs bits) = some rest) :
    Levels.exec (layout gs) (project q (Hoas.instantiate db v dv))
      (initial gs bits) = some rest := by
  obtain ⟨_,d,rfl,rfl⟩ := body.body
  obtain ⟨_,u,rfl,rfl⟩ := recover value
  have start := LiveAt.ofHead (d:=.app (.lam d) u) (q:=q) (by simp) scope bound input
  rw [← proof_apply]
  apply LiveAt.exec allowed
  apply start.transfer
  · intro lin
    refine ⟨open_subst lin.1.1 lin.2,fun i _ => ?_⟩
    rw [substitution_uses,lin.1.2,Nat.one_mul]
    rfl
  · intro free i hit
    obtain ⟨l,r⟩ := independent_app.mp free
    rw [substitution_uses,r i hit,Nat.mul_zero,Nat.add_zero]
    exact l i hit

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
theorem LiveAt.retained {d : Of Γ m a} (allowed : q ≠ .zero) (live : LiveAt q gs d bits rest)
    {i : Nat} (slot : gs[i]? = some .one) :
    (layout gs).length - 1 - 2*i ∈ rest ↔
      bits[index gs i]? = some true ∧ uses m i = 0 := by
  have key := Levels.address (field slot).1
  by_cases lin : q = .one
  · have exec := live.linear lin
    rw [byBits live.bound] at exec
    obtain ⟨r,run,rfl⟩ := Option.map_eq_some_iff.mp exec
    rw [initial,live_member (Levels.fresh _) key]
    have eq := balance run (counts live.slots d) (index gs i)
    rw [tally_at slot] at eq
    unfold index units at *
    split at eq <;> split at eq <;> simp_all
  · have many : q = .many := by cases q <;> first | rfl | contradiction
    obtain ⟨free,rfl⟩ := live.reusable many
    rw [initial,live_member (Levels.fresh _) key,free i slot,eq_self,and_true]
    rfl

-- A live mark identifies its lexical residual uniquely, including
-- already spent inputs. Thus the obstruction is visible on actual
-- addresses as well as on the compact bit budgets of read_iff.
theorem level_read_iff {i j g h} (scope : Fits gs Γ)
    (d : Of Γ (.var i) a) (out : Of Γ (.var j) a)
    (src : gs[i]? = some g) (dst : gs[j]? = some h)
    (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (input : Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest) :
    Levels.exec (layout gs) (project q (proof out)) (initial gs bits) = some rest ↔
      i = j ∨ g = .many ∧ h = .many := by
  rw [byBits bound] at input ⊢
  obtain ⟨s,pass,rfl⟩ := Option.map_eq_some_iff.mp input
  rw [← read_iff scope d out src dst pass]
  constructor
  · intro h
    obtain ⟨r,done,same⟩ := Option.map_eq_some_iff.mp h
    have eq := Levels.injective (Levels.fresh (layout gs))
      ((Levels.length_run done).trans (Levels.length_run pass).symm)
      (by rw [Levels.length_run done]; exact bound) same
    exact eq ▸ done
  · intro done
    rw [done]
    rfl

-- A local result reads a distinct address only when the two
-- hypotheses are reusable. This applies also to a bare root at grade w.
theorem readAt {dest : Nat → Nat} {i}
    (d : Of Γ (.var i) a) (out : Of Γ (.var (dest i)) a)
    (scope : Fits gs Γ) (fixed : Stable gs dest)
    (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (input : Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest) :
    Levels.exec (layout gs) (project q (proof out)) (initial gs bits) = some rest := by
  cases d with
  | hyp src =>
    cases out with
    | hyp dst =>
      obtain ⟨g,hg,h0⟩ := scope.atIndex src
      obtain ⟨h,hh,nz⟩ := scope.atIndex dst
      apply (level_read_iff scope (.hyp src) (.hyp dst) hg hh bound input).mpr
      by_cases eq : i = dest i
      · exact .inl eq
      refine .inr ⟨?_,?_⟩
      · cases g with
        | zero => contradiction
        | one => exact (eq ((fixed _ hg _).mpr rfl).symm).elim
        | many => rfl
      · cases h with
        | zero => contradiction
        | one => exact (eq ((fixed _ hh _).mp rfl)).elim
        | many => rfl

-- Changing the grade of the signature leaves the lookup itself
-- unchanged. It is the local slot grade that controls consumption.
theorem retained_hyp {j} {d : Of Γ (.var j) a} (ok : Fits gs Γ)
    (bound : bits.length ≤ (Levels.keys (layout gs)).length)
    (h : Levels.exec (layout gs) (project q (proof d)) (initial gs bits) = some rest)
    {i} (slot : gs[i]? = some .one) :
    (layout gs).length - 1 - 2*i ∈ rest ↔
      bits[index gs i]? = some true ∧ uses (.var j) i = 0 := by
  cases d with
  | hyp hit =>
    have live : LiveAt .one gs (.hyp hit) bits rest :=
      ⟨ok,bound,fun _ => h,by simp⟩
    exact live.retained (by decide) slot

example : Levels.exec (layout [.one,.many,.one]) (project .many (.var 0)) [5,1] = some [1] := by decide
example : Levels.exec (layout [.one,.many,.one]) (project .one (.var 2)) [5,1] = some [5,1] := by decide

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

example : LiveAt .one [.one,.one,.one,.one] (left.apply right) start [3] :=
  live_third .lam .lam (.lam left) right left right ⟨⟨rfl,by decide⟩,by decide,fun _ => by decide,by simp⟩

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

#print axioms LiveAt.ofHead
#print axioms LiveAt.ofEval
#print axioms readAt
#print axioms level_read_iff
#print axioms LiveAt.preserveAt
#print axioms live_third_at
#print axioms retained_hyp
#print axioms LiveAt.preserve
#print axioms LiveAt.retained
#print axioms live_children_at
#print axioms live_third
#print axioms proof_shift
#print axioms proof_apply
#print axioms Typed.instantiate
#print axioms Typed.unlimited
#print axioms Typed.instantiate_usage
end No.Stlc.Hoas
