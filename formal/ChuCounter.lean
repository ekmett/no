import Chu
import IndexScope
import Levels

/- Reindex checked negative products. A natural expression may use its
   sole index at the grade of the product. Every other lexical variable
   of the family stays in place, including under further binders. -/
namespace No.Index

theorem replace_comp (σ τ : Nat → Ix) (x : Ix) :
    replace τ (replace σ x) = replace (replace τ ∘ σ) x := by
  induction x <;> simp_all [replace]

private theorem lift_comp (σ τ : Nat → Ix) :
    replace (lift τ) ∘ lift σ = lift (replace τ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp_apply,lift,shift,replace_comp]
    rfl

private theorem type_id : Core.cons (.tvar 0) (weakenTy ∘ Ty.tvar) = Ty.tvar := by
  funext i
  cases i <;> rfl

mutual
  theorem map_comp (σ τ : Nat → Ix) (b : Ty) :
      map τ (map σ b) = map (replace τ ∘ σ) b := by
    cases b with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_map_comp σ τ xs)
    | lt | ne => simp only [map,mixed,replace_comp]
    | motive =>
      have comp : replace τ ∘ replace σ = replace (replace τ ∘ σ) :=
        funext (replace_comp σ τ)
      simp only [map,mixed,List.map_map,comp]
    | pi q b =>
      change Ty.pi q (map (lift τ) (map (lift σ) b)) = Ty.pi q (map (lift (replace τ ∘ σ)) b)
      rw [map_comp,lift_comp]
    | allTy b =>
      simp only [map,mixed,type_id]
      exact congrArg Ty.allTy (map_comp σ τ b)
    | allMotive n b => exact congrArg (Ty.allMotive n) (map_comp σ τ b)
    | arr _ a b | both a b =>
      have l := map_comp σ τ a
      have r := map_comp σ τ b
      simp only [map,mixed] at l r ⊢
      rw [l,r]
    | neg a => exact congrArg Ty.neg (map_comp σ τ a)
  termination_by structural b

  theorem args_map_comp (σ τ : Nat → Ix) (xs : Args) :
      (xs.mixed σ Ty.tvar).mixed τ Ty.tvar = xs.mixed (replace τ ∘ σ) Ty.tvar := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.mixed,replace_comp,args_map_comp σ τ xs]
    | ty a xs =>
      have h := map_comp σ τ a
      simp only [map] at h
      simp only [Args.mixed,h,args_map_comp σ τ xs]
  termination_by structural xs
end

def Ix.apply (f x : Ix) := replace (Core.cons x Ix.var) f

def Ty.pull (b : Ty) (f : Ix) := map (Core.cons f (Ix.var ∘ Nat.succ)) b

theorem inst_pull (b : Ty) (f x : Ix) :
    inst (b.pull f) x = inst b (f.apply x) := by
  unfold Ty.pull inst
  rw [map_comp]
  apply congrArg (fun σ => map σ b)
  funext i
  cases i <;> rfl

theorem Ix.eval_apply (ρ : Env) (f x : Ix) :
    eval ρ (f.apply x) = eval (Core.cons (eval ρ x) ρ) f := by
  rw [Ix.apply,eval_replace]
  apply congrArg (fun σ => eval σ f)
  funext i
  cases i <;> rfl

open Kernel (Grade)

-- An erased witness need not occur computationally. Reusable arguments
-- have already passed the empty-budget test. For linear arguments check
-- the expression's use of its parameter with the ordinary flow checker.
def Ix.admissible (q : Grade) (f : Ix) :=
  f.fits 1 && (q != .one ||
    decide (Usage.run (f.flow [(.index,.one)]) [true] = some [false]))

variable {q : Grade} {f x : Ix} {gs : Grades} {before after : Usage.Env}

private theorem fits_apply {depth} (scope : f.fits 1 = true) (fits : x.fits depth = true) :
    (f.apply x).fits depth = true := by
  unfold Ix.apply
  induction f with
  | lit => rfl
  | var i =>
    simp [Ix.fits] at scope
    obtain rfl : i = 0 := by omega
    exact fits
  | add u v l r | mul u v l r =>
    simp only [Ix.fits,Bool.and_eq_true] at scope
    exact Bool.and_eq_true_iff.mpr ⟨l scope.1,r scope.2⟩

private theorem replay (scope : f.fits 1 = true) (ok : Usage.run (x.flow gs) [] = some []) :
    Usage.run ((f.apply x).flow gs) [] = some [] := by
  unfold Ix.apply
  induction f with
  | lit => rfl
  | var i =>
    simp [Ix.fits] at scope
    obtain rfl : i = 0 := by omega
    exact ok
  | add u v l r | mul u v l r =>
    simp only [Ix.fits,Bool.and_eq_true] at scope
    simp [replace,Ix.flow,Usage.run,l scope.1,r scope.2]

-- Simulate the formal live bit by the caller's before/after budgets.
-- This permits an argument that itself spends several distinct slots.
private theorem spend {start stop : Bool}
    (scope : f.fits 1 = true)
    (checked : Usage.run (f.flow [(.index,.one)]) [start] = some [stop])
    (arg : Usage.run (x.flow gs) before = some after) :
    Usage.run ((f.apply x).flow gs) (if start then before else after) =
      some (if stop then before else after) := by
  unfold Ix.apply
  induction f generalizing start stop with
  | lit =>
    simp [Ix.flow,Usage.run] at checked
    subst stop
    rfl
  | var i =>
    simp [Ix.fits] at scope
    obtain rfl : i = 0 := by omega
    cases start <;> cases stop <;> first | exact arg | contradiction
  | add u v l r | mul u v l r =>
    simp only [Ix.fits,Bool.and_eq_true] at scope
    obtain ⟨mid,left,right⟩ := Option.bind_eq_some_iff.mp checked
    have len := Levels.length_run left
    obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [replace,Ix.flow,Usage.run,l scope.1 left,Option.bind_some]
    exact r scope.2 right

theorem arg_apply (ok : f.admissible q = true)
    (arg : Usage.run (Quantitative.arg q (x.flow gs)) before = some after) :
    Usage.run (Quantitative.arg q ((f.apply x).flow gs)) before = some after := by
  obtain ⟨scope,usage⟩ := Bool.and_eq_true_iff.mp ok
  cases q with
  | zero => exact arg
  | one =>
    simp only [bne_self_eq_false,Bool.false_or,decide_eq_true_eq] at usage
    exact spend scope usage arg
  | many =>
    simp [Quantitative.arg,Usage.run] at arg
    simp [Quantitative.arg,Usage.run,replay scope arg.1,arg.2]

-- Conversely, the single live variable is itself a legal argument.
-- Preserving its exact residual forces the formal linear check.
theorem admissible_iff (scope : f.fits 1 = true) :
    f.admissible q = true ↔ ∀ x : Ix, ∀ gs before after,
      Usage.run (Quantitative.arg q (x.flow gs)) before = some after →
      Usage.run (Quantitative.arg q ((f.apply x).flow gs)) before = some after := by
  refine ⟨fun ok _ _ _ _ => arg_apply ok,?_⟩
  intro all
  cases q with
  | zero | many => simp [Ix.admissible,scope]
  | one =>
    have unchanged : f.apply (.var 0) = f := by
      clear all
      unfold Ix.apply
      induction f with
      | lit => rfl
      | var i =>
        simp [Ix.fits] at scope
        obtain rfl : i = 0 := by omega
        rfl
      | add x y l r | mul x y l r =>
        simp only [Ix.fits,Bool.and_eq_true] at scope
        rw [replace,l scope.1,r scope.2]
    have test := all (.var 0) [(.index,.one)] [true] [false] rfl
    rw [unchanged] at test
    simp [Ix.admissible,scope,
      show Usage.run (f.flow [(.index,.one)]) [true] = some [false] from test]

#print axioms inst_pull
#print axioms arg_apply
#print axioms admissible_iff

-- The same three tests as verify, relative to an open binder telescope
-- and to the exact live slots before and after this occurrence.
structure Frame where
  ctx : List Ty
  grades : Grades
  before : Usage.Env
  after : Usage.Env

def Frame.accepts (s : Frame) (a : Ty) (t : Proof) : Prop :=
  t.fitsIn (s.grades.countP (·.1 == .motive)) (s.grades.countP (·.1 == .typeVar))
    (s.grades.countP (·.1 == .index)) = true ∧
  check s.ctx a t = true ∧ Usage.run (t.flow s.grades) s.before = some s.after

variable {q : Grade} {f x : Ix} {s : Frame} {b : Ty} {n : Proof}

theorem counter_transport (valid : f.admissible q = true)
    (checked : s.accepts (.neg (.pi q (b.pull f))) (.counter q x n)) :
    s.accepts (.neg (.pi q b)) (.counter q (f.apply x) n) := by
  simp only [Frame.accepts,Proof.fitsIn,Bool.and_eq_true,check,inst_pull,Proof.flow] at checked ⊢
  obtain ⟨⟨scope,body⟩,typed,budget⟩ := checked
  obtain ⟨mid,witness,tail⟩ := Option.bind_eq_some_iff.mp budget
  exact ⟨⟨fits_apply (Bool.and_eq_true_iff.mp valid).1 scope,body⟩,typed,
    Option.bind_eq_some_iff.mpr ⟨mid,arg_apply valid witness,tail⟩⟩

private theorem verify_iff {Γ goal t} :
    verify Γ goal t = true ↔ Γ.all (Ty.fits 0) = true ∧ goal.fits 0 = true ∧
      Frame.accepts ⟨Γ,signature Γ,[],[]⟩ goal t := by
  have zero (k : Kind) (h : k ≠ .proof) :
      (signature Γ).countP (·.1 == k) = 0 := by
    induction Γ <;> simp_all [signature,Ne.symm h]
  simp only [verify,Frame.accepts,zero .motive (by decide),zero .typeVar (by decide),
    zero .index (by decide),Proof.fits,Proof.fitsAt,Bool.and_eq_true,and_assoc,decide_eq_true_eq]

theorem verified_transport {Γ} (valid : f.admissible q = true) (scope : b.fits 1 = true)
    (source : verify Γ (.neg (.pi q (b.pull f))) (.counter q x n) = true) :
    verify Γ (.neg (.pi q b)) (.counter q (f.apply x) n) = true := by
  obtain ⟨ctx,_,checked⟩ := verify_iff.mp source
  exact verify_iff.mpr ⟨ctx,scope,counter_transport valid checked⟩

-- The semantic witness is the value of the index program at the actual
-- input. The refutation remains in the corresponding dependent fiber.
theorem refutes_transport {Γ} (valid : f.admissible q = true) (scope : b.fits 1 = true)
    (source : verify Γ (.neg (.pi q (b.pull f))) (.counter q x n) = true)
    (v R ρ) (env : Valid v R ρ Γ) :
    ¬ holds v R (Core.cons (eval (Core.cons (eval ρ x) ρ) f) ρ) b := by
  obtain ⟨_,_,_,typed,_⟩ := verify_iff.mp (verified_transport valid scope source)
  simp only [check,Bool.and_eq_true] at typed
  have reject : ¬ holds v R ρ (inst b (f.apply x)) := sound typed.2 v R ρ env
  rw [←Ix.eval_apply,←instantiate]
  exact reject

#print axioms counter_transport
#print axioms verified_transport
#print axioms refutes_transport
end No.Index

namespace No.Chu
open No.Index
open No.Kernel (Grade)

-- A table receives the challenge for exactly the selected fiber.
-- Reindex its entries, transporting challenges in the opposite direction.
def reindex {R I J : Type} {F : I → Space R} {G : J → Space R}
    (f : I → J) (g : ∀ i, Map (G (f i)) (F i)) : Map (table G) (table F) where
  pos k i := (g i).pos (k (f i))
  neg c := ⟨f c.1,(g c.1).neg c.2⟩
  coherent k c := (g c.1).coherent (k (f c.1)) c.2

theorem reindex_id {R I : Type} (F : I → Space R) :
    reindex (F := F) (G := F) id (fun i => identity (F i)) = identity (table F) := rfl

theorem reindex_comp {R I J K : Type} {F : I → Space R} {G : J → Space R} {H : K → Space R}
    (f : I → J) (g : J → K) (u : ∀ i, Map (G (f i)) (F i)) (v : ∀ j, Map (H (g j)) (G j)) :
    compose (reindex f u) (reindex g v) =
      reindex (F := F) (G := H) (g ∘ f) (fun i => compose (u i) (v (f i))) := rfl

#print axioms reindex_id
#print axioms reindex_comp

namespace Counter

-- Test the supplied refutation itself, without assuming proof
-- irrelevance of the object terms or a subsingleton cut result.
def fiber (s : Frame) (q : Grade) (b : Ty) (R : Type) (x : Ix) : Space R where
  Pos := Proof → R
  Neg := { n : Proof // s.accepts (.neg (.pi q b)) (.counter q x n) }
  cut k n := k n.val

variable {s : Frame} {q : Grade} {b : Ty} {f : Ix} {R : Type}

def along (s : Frame) (b : Ty) (valid : f.admissible q = true) :
    Map (table (fiber s q b R)) (table (fiber s q (b.pull f) R)) :=
  reindex (F := fiber s q (b.pull f) R) (G := fiber s q b R) f.apply
    fun _ => ⟨id,fun n => ⟨n.val,counter_transport valid n.property⟩,fun _ _ => rfl⟩

-- Observing the index and evidence is complete for the negative action.
-- No unrelated witness or second derivation can realize all those cuts.
theorem cut_iff (valid : f.admissible q = true)
    (source : (table (fiber s q (b.pull f) Proof)).Neg)
    (target : (table (fiber s q b Proof)).Neg) :
    (along s b valid (R := Proof)).neg source = target ↔
    ∀ k, (table (fiber s q b Proof)).cut k target =
      (table (fiber s q (b.pull f) Proof)).cut ((along s b valid).pos k) source := by
  constructor
  · rintro rfl k
    exact ((along s b valid).coherent k source).symm
  · intro observed
    obtain ⟨x,⟨n,yes⟩⟩ := source
    obtain ⟨y,⟨m,ok⟩⟩ := target
    have eq : Proof.counter q y m = Proof.counter q (f.apply x) n :=
      observed (Proof.counter q)
    cases eq
    rfl

-- The direct cut checks the raw instance. At elimination the selected
-- type is normalized. Record the original negative type explicitly so
-- the checker can compare the two and check the same evidence there.
def direct (q : Grade) (b : Ty) (t : Proof) (x : Ix) (n : Proof) :=
  Proof.cut (.pi q b) t (.counter q x n)

def atFiber (q : Grade) (b : Ty) (t : Proof) (x : Ix) (n : Proof) :=
  Proof.cut (normal (inst b x)) (.atNat q b t x) (.convert (.neg (inst b x)) n)

section
variable {Γ : List Ty} {a : Ty} {t n : Proof} {x y : Ix}

theorem convert_fiber (body : normal a = normal b) (arg : x.normal = y.normal) :
    check Γ (.neg (normal (inst b y))) (.convert (.neg (inst a x)) n) =
      check Γ (.neg (inst a x)) n := by
  simp [check,normal,normal_idem,inst_congr body arg]

theorem atFiber_check :
    check Γ (.base .void) (atFiber q b t x n) = check Γ (.base .void) (direct q b t x n) := by
  unfold atFiber direct
  rw [check,convert_fiber (a := b) (x := x) rfl rfl]
  simp [check]

theorem atFiber_scope {m u d} :
    (atFiber q b t x n).fitsIn m u d = true ↔ (direct q b t x n).fitsIn m u d = true := by
  simp only [atFiber,direct,Proof.fitsIn,Ty.fitsIn,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨_,⟨⟨body,term⟩,arg⟩⟩,_,negative⟩
    exact ⟨⟨body,term⟩,arg,negative⟩
  · rintro ⟨⟨body,term⟩,arg,negative⟩
    have raw := Scope.inst_fits body arg
    exact ⟨⟨Scope.normal_fits raw,⟨body,term⟩,arg⟩,raw,negative⟩

theorem atFiber_run (gs : Grades) (before : Usage.Env) :
    Usage.run ((atFiber q b t x n).flow gs) before =
      Usage.run ((direct q b t x n).flow gs) before := by
  simp [direct,atFiber,Proof.flow,Usage.run,Option.bind_assoc]

-- This equality includes rejecting terms, scoping the new annotation
-- and discharging all linear slots in the original evidence.
theorem atFiber_verify :
    verify Γ (.base .void) (atFiber q b t x n) = verify Γ (.base .void) (direct q b t x n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [verify,Proof.fits,Proof.fitsAt,Bool.and_eq_true,atFiber_scope,atFiber_check,
    atFiber_run]
end

theorem checked_cut (valid : f.admissible q = true)
    (source : (table (fiber s q (b.pull f) Proof)).Neg)
    {t : Proof} {initial} (typed : check s.ctx (.pi q b) t = true)
    (spent : Usage.run (t.flow s.grades) initial = some s.before) :
    let x := f.apply source.1
    let n := source.2.val
    let cut := (table (fiber s q (b.pull f) Proof)).cut
      ((along s b valid).pos (atFiber q b t)) source
    check s.ctx (.base .void) (direct q b t x n) = true ∧
    check s.ctx (.base .void) cut = true ∧
    Usage.run ((direct q b t x n).flow s.grades) initial = some s.after ∧
    Usage.run (cut.flow s.grades) initial = some s.after := by
  obtain ⟨x,⟨n,accepted⟩⟩ := source
  obtain ⟨_,well,budget⟩ := counter_transport valid accepted
  simp only [table,fiber,along,reindex,id_eq,atFiber_check,atFiber_run]
  simp only [direct,check,typed,Proof.flow,Usage.run,spent,Option.bind_some] at well budget ⊢
  simp_all

-- The witness reads two linear naturals and its refutation reads a third
-- slot. Erasure spends only the refutation. Reuse cannot capture either
-- live natural.
private def family := Ty.pred 0 (.var 0)
private def twice := Ix.add (.var 0) (.var 0)
private def step := Ix.add (.var 0) (.lit 1)
private def witness := Ix.add (.var 0) (.var 1)
private def resources (f : Ix) (out : Usage.Env) : Frame :=
  ⟨[.neg (inst family (f.apply witness))],
    [(.index,.one),(.index,.one),(.proof,.one)],[true,true,true],out⟩

example : (resources step [false,false,false]).accepts (.neg (.pi .one family))
    (.counter .one (step.apply witness) (.localVar 0)) :=
  counter_transport (f := step) (x := witness) rfl ⟨rfl,rfl,rfl⟩

example : (resources twice [true,true,false]).accepts (.neg (.pi .zero family))
    (.counter .zero (twice.apply witness) (.localVar 0)) :=
  counter_transport (f := twice) (x := witness) rfl ⟨rfl,rfl,rfl⟩

example : twice.admissible .one = false := rfl
example : Usage.run (Quantitative.arg .many (witness.flow (resources step []).grades))
    [true,true,true] = none := rfl

-- A variable declared at the raw index 20+1 is unavailable at the
-- normalized index 21 to the syntax-directed local variable rule.
private def sum := step.apply (.lit 20)
private def assumptions : List Ty := [.neg (inst family sum),.pi .one family]
example :
    verify assumptions (.base .void)
      (.cut (normal (inst family sum)) (.atNat .one family (.localVar 1) sum) (.localVar 0)) = false ∧
    verify assumptions (.base .void) (atFiber .one family (.localVar 1) sum (.localVar 0)) = true :=
  ⟨rfl,rfl⟩

#print axioms convert_fiber
#print axioms atFiber_check
#print axioms atFiber_scope
#print axioms atFiber_run
#print axioms atFiber_verify
#print axioms cut_iff
#print axioms checked_cut
end Counter
end No.Chu
