import Quantitative

/- Separate de Bruijn stacks for natural and type indices. A proof
   variable binds neither sort. Family arguments retain their order
   and sort. Rigid core atoms live outside both stacks. -/
namespace No.Index
open No.Kernel (Grade)

inductive Ix where
  | var (i : Nat)
  | lit (n : Nat)
  | add (x y : Ix)
  | mul (x y : Ix)
  deriving DecidableEq

abbrev Env := Nat → Nat
abbrev Props := Nat → Prop
abbrev Relations := Nat → List (Nat ⊕ Prop) → Prop

def eval (ρ : Env) : Ix → Nat
  | .var i => ρ i
  | .lit n => n
  | .add x y => eval ρ x + eval ρ y
  | .mul x y => eval ρ x * eval ρ y

def replace (σ : Nat → Ix) : Ix → Ix
  | .var i => σ i
  | .lit n => .lit n
  | .add x y => .add (replace σ x) (replace σ y)
  | .mul x y => .mul (replace σ x) (replace σ y)

def shift := replace (fun i => .var (i+1))

def lift (σ : Nat → Ix) : Nat → Ix
  | 0 => .var 0
  | i+1 => shift (σ i)

theorem eval_replace (ρ : Env) (σ : Nat → Ix) (e : Ix) :
    eval ρ (replace σ e) = eval (eval ρ ∘ σ) e := by
  induction e <;> simp_all [eval,replace]

theorem eval_shift (ρ : Env) (n : Nat) (e : Ix) :
    eval (Core.cons n ρ) (shift e) = eval ρ e := by
  rw [shift,eval_replace]
  rfl

-- Partial evaluation is permitted only when a comparison is closed.
def ground : Ix → Option Nat
  | .var _ => none
  | .lit n => some n
  | .add x y => return (← ground x) + (← ground y)
  | .mul x y => return (← ground x) * (← ground y)

theorem ground_ok {e : Ix} {n : Nat} (h : ground e = some n) (ρ : Env) :
    eval ρ e = n := by
  induction e generalizing n with
  | var => contradiction
  | lit => exact Option.some.inj h
  | add x y hx hy | mul x y hx hy =>
    obtain ⟨a,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,h2,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [eval,hx h1,hy h2]

-- Fold arithmetic subterms only when both arguments are known.
def Ix.normal : Ix → Ix
  | .add x y => match x.normal,y.normal with
    | .lit a,.lit b => .lit (a+b)
    | u,v => .add u v
  | .mul x y => match x.normal,y.normal with
    | .lit a,.lit b => .lit (a*b)
    | u,v => .mul u v
  | e => e

theorem Ix.eval_normal (ρ : Env) (x : Ix) : eval ρ x.normal = eval ρ x := by
  induction x with
  | add _ _ l r | mul _ _ l r =>
    simp only [normal,eval,←l,←r]
    split <;> first | rfl | simp_all [eval]
  | _ => rfl

mutual
  inductive Ty where
    | base (a : Core.Ty)
    | tvar (i : Nat)
    | family (key : Nat) (args : Args)
    | lt (x y : Ix)
    | ne (x y : Ix)
    | pi (q : Grade) (b : Ty)
    | allTy (b : Ty)
    | arr (q : Grade) (a b : Ty)
    | both (a b : Ty)
    | neg (a : Ty)
    deriving DecidableEq

  inductive Args where
    | nil
    | nat (x : Ix) (rest : Args)
    | ty (a : Ty) (rest : Args)
    deriving DecidableEq
end

abbrev Ty.pred (p : Nat) (x : Ix) := Ty.family p (.nat x .nil)
def either (a b : Ty) := Ty.neg (.both (.neg a) (.neg b))

-- Renamings never introduce an index of the other sort.
mutual
  def ren (ν τ : Nat → Nat) : Ty → Ty
    | .base a => .base a
    | .tvar i => .tvar (τ i)
    | .family p xs => .family p (xs.ren ν τ)
    | .lt x y => .lt (replace (Ix.var ∘ ν) x) (replace (Ix.var ∘ ν) y)
    | .ne x y => .ne (replace (Ix.var ∘ ν) x) (replace (Ix.var ∘ ν) y)
    | .pi q b => .pi q (ren (Core.liftIndex ν) τ b)
    | .allTy b => .allTy (ren ν (Core.liftIndex τ) b)
    | .arr q a b => .arr q (ren ν τ a) (ren ν τ b)
    | .both a b => .both (ren ν τ a) (ren ν τ b)
    | .neg a => .neg (ren ν τ a)
  def Args.ren (ν τ : Nat → Nat) : Args → Args
    | .nil => .nil
    | .nat x xs => .nat (replace (Ix.var ∘ ν) x) (xs.ren ν τ)
    | .ty a xs => .ty (Index.ren ν τ a) (xs.ren ν τ)
end

def weaken := ren Nat.succ id
def weakenTy := ren id Nat.succ

-- A type substitution may itself contain natural indices. Crossing a
-- natural binder must shift those indices even inside type arguments.
mutual
  def mixed (σ : Nat → Ix) (τ : Nat → Ty) : Ty → Ty
    | .base a => .base a
    | .tvar i => τ i
    | .family p xs => .family p (xs.mixed σ τ)
    | .lt x y => .lt (replace σ x) (replace σ y)
    | .ne x y => .ne (replace σ x) (replace σ y)
    | .pi q b => .pi q (mixed (lift σ) (weaken ∘ τ) b)
    | .allTy b => .allTy (mixed σ (Core.cons (.tvar 0) (weakenTy ∘ τ)) b)
    | .arr q a b => .arr q (mixed σ τ a) (mixed σ τ b)
    | .both a b => .both (mixed σ τ a) (mixed σ τ b)
    | .neg a => .neg (mixed σ τ a)
  def Args.mixed (σ : Nat → Ix) (τ : Nat → Ty) : Args → Args
    | .nil => .nil
    | .nat x xs => .nat (replace σ x) (xs.mixed σ τ)
    | .ty a xs => .ty (Index.mixed σ τ a) (xs.mixed σ τ)
end

def map (σ : Nat → Ix) := mixed σ Ty.tvar
def inst (b : Ty) (x : Ix) := map (Core.cons x Ix.var) b
def instTy (b a : Ty) := mixed Ix.var (Core.cons a Ty.tvar) b

-- A nondependent arrow can acquire a natural domain by specialization.
-- The canonical natural binder has to shift the entire codomain.
def arrow (q : Grade) (a b : Ty) :=
  if a = .base .nat then Ty.pi q (weaken b) else .arr q a b

mutual
  def normal : Ty → Ty
    | .base a => .base a
    | .tvar i => .tvar i
    | .family p xs => .family p xs.normal
    | .lt x y => .lt x.normal y.normal
    | .ne x y => .ne x.normal y.normal
    | .pi q b => .pi q (normal b)
    | .allTy b => .allTy (normal b)
    | .arr q a b => arrow q (normal a) (normal b)
    | .both a b => .both (normal a) (normal b)
    | .neg a => .neg (normal a)
  def Args.normal : Args → Args
    | .nil => .nil
    | .nat x xs => .nat x.normal xs.normal
    | .ty a xs => .ty (Index.normal a) xs.normal
end

mutual
  def holds (v : Props) (R : Relations) (ρ : Env) (a : Ty) (δ : Props := v) : Prop :=
    match a with
    | .base t => Core.holds v t
    | .tvar i => δ i
    | .family p xs => R p (arguments v R ρ δ xs)
    | .lt x y => eval ρ x < eval ρ y
    | .ne x y => eval ρ x ≠ eval ρ y
    | .pi _ b => ∀ n : Nat, holds v R (Core.cons n ρ) b δ
    | .allTy b => ∀ P : Prop, holds v R ρ b (Core.cons P δ)
    | .arr _ x y => holds v R ρ x δ → holds v R ρ y δ
    | .both x y => holds v R ρ x δ ∧ holds v R ρ y δ
    | .neg x => ¬ holds v R ρ x δ
  def arguments (v : Props) (R : Relations) (ρ : Env) (δ : Props) :
      Args → List (Nat ⊕ Prop)
    | .nil => []
    | .nat x xs => .inl (eval ρ x) :: arguments v R ρ δ xs
    | .ty a xs => .inr (holds v R ρ a δ) :: arguments v R ρ δ xs
end

-- A simultaneous substitution cancels a renaming as soon as it does so
-- on each of the two variable sorts. The type arguments of a family
-- may themselves contain natural indices and type quantifiers.
private theorem replace_ren {ν : Nat → Nat} {σ : Nat → Ix}
    (h : ∀ i, σ (ν i) = .var i) (x : Ix) : replace σ (replace (Ix.var ∘ ν) x) = x := by
  induction x <;> simp_all [replace]

mutual
  theorem mixed_ren {ν μ : Nat → Nat} {σ : Nat → Ix} {τ : Nat → Ty}
      (hx : ∀ i, σ (ν i) = .var i) (ht : ∀ i, τ (μ i) = .tvar i) (a : Ty) :
      mixed σ τ (ren ν μ a) = a := by
    cases a with
    | base => rfl
    | tvar i => exact ht i
    | family p xs => exact congrArg (Ty.family p) (args_mixed_ren hx ht xs)
    | lt | ne => simp only [ren,mixed,replace_ren hx]
    | pi q b =>
      apply congrArg (Ty.pi q)
      apply mixed_ren
      · intro i
        cases i with
        | zero => rfl
        | succ i => simp only [Core.liftIndex,lift,hx]; rfl
      · intro i
        simp only [Function.comp_apply,ht]
        rfl
    | allTy b =>
      apply congrArg Ty.allTy
      apply mixed_ren hx
      intro i
      cases i with
      | zero => rfl
      | succ i => simp only [Core.liftIndex,Core.cons,Function.comp_apply,ht]; rfl
    | arr _ a b | both a b => simp only [ren,mixed,mixed_ren hx ht a,mixed_ren hx ht b]
    | neg a => exact congrArg Ty.neg (mixed_ren hx ht a)
  termination_by structural a

  theorem args_mixed_ren {ν μ : Nat → Nat} {σ : Nat → Ix} {τ : Nat → Ty}
      (hx : ∀ i, σ (ν i) = .var i) (ht : ∀ i, τ (μ i) = .tvar i) (xs : Args) :
      (xs.ren ν μ).mixed σ τ = xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.ren,Args.mixed,replace_ren hx,args_mixed_ren hx ht xs]
    | ty a xs => simp only [Args.ren,Args.mixed,mixed_ren hx ht a,args_mixed_ren hx ht xs]
  termination_by structural xs
end

theorem inst_weaken (b : Ty) (x : Ix) : inst (weaken b) x = b := by
  unfold inst map weaken
  apply mixed_ren <;> intro i <;> rfl

theorem instTy_weakenTy (b a : Ty) : instTy (weakenTy b) a = b := by
  unfold instTy weakenTy
  apply mixed_ren <;> intro i <;> rfl

-- Specialization normalizes once. Subsequent weakening, including a
-- fresh natural slot introduced by an acquired domain, preserves that
-- normal form.
private theorem Ix.ren_comp (x : Ix) (ν μ : Nat → Nat) :
    replace (Ix.var ∘ ν) (replace (Ix.var ∘ μ) x) = replace (Ix.var ∘ ν ∘ μ) x := by
  induction x <;> simp_all [replace]

theorem Ix.normal_ren (x : Ix) (ν : Nat → Nat) :
    (replace (Ix.var ∘ ν) x).normal = replace (Ix.var ∘ ν) x.normal := by
  induction x with
  | add x y l r | mul x y l r =>
    rw [replace,normal,l,r,normal]
    cases x.normal <;> cases y.normal <;> rfl
  | _ => rfl

theorem Ix.normal_idem (x : Ix) : x.normal.normal = x.normal := by
  induction x with
  | add x y l r | mul x y l r =>
    simp only [Ix.normal]
    split
    · rfl
    · rename_i impossible
      rw [normal,l,r]
      split
      · rename_i a b ha hb
        exact (impossible a b ha hb).elim
      · rfl
  | _ => rfl

private theorem compose_lift (ν μ : Nat → Nat) :
    Core.liftIndex ν ∘ Core.liftIndex μ = Core.liftIndex (ν ∘ μ) := by
  funext i
  cases i <;> rfl

mutual
  theorem ren_comp (a : Ty) (ν τ μ υ) :
      ren ν τ (ren μ υ a) = ren (ν ∘ μ) (τ ∘ υ) a := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_ren_comp xs _ _ _ _)
    | lt | ne => simp only [ren,Ix.ren_comp]
    | pi _ b | allTy b => simp only [ren,ren_comp b,compose_lift]
    | arr _ a b | both a b => simp only [ren,ren_comp a,ren_comp b]
    | neg a => exact congrArg Ty.neg (ren_comp a _ _ _ _)
  termination_by structural a

  theorem args_ren_comp (xs : Args) (ν τ μ υ) :
      (xs.ren μ υ).ren ν τ = xs.ren (ν ∘ μ) (τ ∘ υ) := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.ren,Ix.ren_comp,args_ren_comp xs]
    | ty a xs => simp only [Args.ren,ren_comp a,args_ren_comp xs]
  termination_by structural xs
end

private theorem ren_arrow (ν τ q a b) :
    ren ν τ (arrow q a b) = arrow q (ren ν τ a) (ren ν τ b) := by
  have eq : ren ν τ a = .base .nat ↔ a = .base .nat := by
    cases a <;> simp [ren]
  simp only [arrow,eq]
  split
  · simp only [ren,weaken,ren_comp]
    rfl
  · rfl

mutual
  theorem normal_ren (ν τ a) : normal (ren ν τ a) = ren ν τ (normal a) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_normal_ren _ _ xs)
    | lt | ne => simp only [normal,ren,Ix.normal_ren]
    | pi _ b | allTy b => simp only [normal,ren,normal_ren _ _ b]
    | arr _ a b => simp only [normal,ren,normal_ren _ _ a,normal_ren _ _ b,ren_arrow]
    | both a b => simp only [normal,ren,normal_ren _ _ a,normal_ren _ _ b]
    | neg a => exact congrArg Ty.neg (normal_ren _ _ a)
  termination_by structural a

  theorem args_normal_ren (ν τ xs) : (Args.ren ν τ xs).normal = xs.normal.ren ν τ := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.ren,Args.normal,Ix.normal_ren,args_normal_ren _ _ xs]
    | ty a xs => simp only [Args.ren,Args.normal,normal_ren _ _ a,args_normal_ren _ _ xs]
  termination_by structural xs
end

mutual
  theorem normal_idem (a) : normal (normal a) = normal a := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_normal_idem xs)
    | lt | ne => simp only [normal,Ix.normal_idem]
    | pi _ b | allTy b => simp only [normal,normal_idem b]
    | arr q a b =>
      rw [normal,arrow]
      split
      · simp only [normal,weaken,normal_ren,normal_idem b]
      · rename_i ne
        simp only [normal,normal_idem a,normal_idem b,arrow,if_neg ne]
    | both a b => simp only [normal,normal_idem a,normal_idem b]
    | neg a => exact congrArg Ty.neg (normal_idem a)
  termination_by structural a

  theorem args_normal_idem (xs : Args) : xs.normal.normal = xs.normal := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.normal,Ix.normal_idem,args_normal_idem xs]
    | ty a xs => simp only [Args.normal,normal_idem a,args_normal_idem xs]
  termination_by structural xs
end

private theorem lift_env_eq {α : Type} (x : α) (ρ : Nat → α) (ν : Nat → Nat) :
    Core.cons x ρ ∘ Core.liftIndex ν = Core.cons x (ρ ∘ ν) := by
  funext i
  cases i <;> rfl

mutual
  theorem ren_ok (v R ρ δ ν τ a) :
      holds v R ρ (ren ν τ a) δ ↔ holds v R (ρ ∘ ν) a (δ ∘ τ) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_ren v R ρ δ ν τ xs))
    | lt x y | ne x y => simp only [ren,holds,eval_replace]; rfl
    | pi q b =>
      simp only [ren,holds]
      apply forall_congr'
      intro n
      rw [ren_ok v R _ δ _ τ b,lift_env_eq]
    | allTy b =>
      simp only [ren,holds]
      apply forall_congr'
      intro P
      rw [ren_ok v R ρ _ ν _ b,lift_env_eq]
    | arr q a b => exact imp_congr (ren_ok v R ρ δ ν τ a) (ren_ok v R ρ δ ν τ b)
    | both a b => exact and_congr (ren_ok v R ρ δ ν τ a) (ren_ok v R ρ δ ν τ b)
    | neg a => exact not_congr (ren_ok v R ρ δ ν τ a)
  termination_by structural a

  theorem args_ren (v R ρ δ ν τ xs) :
      arguments v R ρ δ (Args.ren ν τ xs) = arguments v R (ρ ∘ ν) (δ ∘ τ) xs := by
    cases xs with
    | nil => rfl
    | nat x xs =>
      simp only [Args.ren,arguments,args_ren v R ρ δ ν τ xs,eval_replace]
      rfl
    | ty a xs =>
      simp only [Args.ren,arguments,args_ren v R ρ δ ν τ xs,ren_ok v R ρ δ ν τ a]
  termination_by structural xs
end

theorem weakening (v R ρ n a) (δ : Props := v) :
    holds v R (Core.cons n ρ) (weaken a) δ ↔ holds v R ρ a δ :=
  ren_ok v R (Core.cons n ρ) δ Nat.succ id a

theorem weakening_ty (v R ρ δ P a) :
    holds v R ρ (weakenTy a) (Core.cons P δ) ↔ holds v R ρ a δ :=
  ren_ok v R ρ (Core.cons P δ) id Nat.succ a

private theorem lift_nat_eq (ρ n σ) :
    eval (Core.cons n ρ) ∘ lift σ = Core.cons n (eval ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => exact eval_shift ρ n (σ j)

mutual
  theorem substitute_both (v R ρ δ σ τ a) :
      holds v R ρ (mixed σ τ a) δ ↔
        holds v R (eval ρ ∘ σ) a (fun i => holds v R ρ (τ i) δ) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_mixed v R ρ δ σ τ xs))
    | lt x y | ne x y => simp only [mixed,holds,eval_replace]
    | pi q b =>
      simp only [mixed,holds]
      apply forall_congr'
      intro n
      have eq : (fun i => holds v R (Core.cons n ρ) ((weaken ∘ τ) i) δ) =
          (fun i => holds v R ρ (τ i) δ) :=
        funext fun i => propext (weakening v R ρ n (τ i) δ)
      rw [substitute_both v R _ δ _ _ b,lift_nat_eq,eq]
    | allTy b =>
      simp only [mixed,holds]
      apply forall_congr'
      intro P
      have eq : (fun i => holds v R ρ (Core.cons (Ty.tvar 0) (weakenTy ∘ τ) i) (Core.cons P δ)) =
          Core.cons P (fun i => holds v R ρ (τ i) δ) := by
        funext i
        cases i with
        | zero => rfl
        | succ i => exact propext (weakening_ty v R ρ δ P (τ i))
      rw [substitute_both v R ρ _ σ _ b,eq]
    | arr q a b => exact imp_congr (substitute_both v R ρ δ σ τ a) (substitute_both v R ρ δ σ τ b)
    | both a b => exact and_congr (substitute_both v R ρ δ σ τ a) (substitute_both v R ρ δ σ τ b)
    | neg a => exact not_congr (substitute_both v R ρ δ σ τ a)
  termination_by structural a

  theorem args_mixed (v R ρ δ σ τ xs) :
      arguments v R ρ δ (Args.mixed σ τ xs) =
        arguments v R (eval ρ ∘ σ) (fun i => holds v R ρ (τ i) δ) xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.mixed,arguments,args_mixed v R ρ δ σ τ xs,eval_replace]
    | ty a xs =>
      simp only [Args.mixed,arguments,args_mixed v R ρ δ σ τ xs,substitute_both v R ρ δ σ τ a]
  termination_by structural xs
end

theorem substitute (v R ρ σ a) (δ : Props := v) :
    holds v R ρ (map σ a) δ ↔ holds v R (eval ρ ∘ σ) a δ :=
  substitute_both v R ρ δ σ Ty.tvar a

theorem instantiate (v R ρ b x) (δ : Props := v) :
    holds v R ρ (inst b x) δ ↔ holds v R (Core.cons (eval ρ x) ρ) b δ := by
  rw [inst,substitute v R ρ _ b δ]
  have eq : eval ρ ∘ Core.cons x Ix.var = Core.cons (eval ρ x) ρ := by
    funext i
    cases i <;> rfl
  rw [eq]

theorem instantiate_ty (v R ρ δ b a) :
    holds v R ρ (instTy b a) δ ↔ holds v R ρ b (Core.cons (holds v R ρ a δ) δ) := by
  rw [instTy,substitute_both]
  have eq : (fun i => holds v R ρ (Core.cons a Ty.tvar i) δ) =
      Core.cons (holds v R ρ a δ) δ := by
    funext i
    cases i <;> rfl
  rw [eq]
  rfl

theorem nat_arrow (v R ρ δ q b) :
    holds v R ρ (.pi q (weaken b)) δ ↔
      (holds v R ρ (.base .nat) δ → holds v R ρ b δ) :=
  ⟨fun h _ => (weakening v R ρ 0 b δ).mp (h 0),
   fun h n => (weakening v R ρ n b δ).mpr (h trivial)⟩

theorem arrow_ok (v R ρ δ q a b) :
    holds v R ρ (arrow q a b) δ ↔ (holds v R ρ a δ → holds v R ρ b δ) := by
  unfold arrow
  split
  · subst a; exact nat_arrow _ _ _ _ _ _
  · rfl

mutual
  theorem normal_ok (v R ρ δ a) :
      holds v R ρ (normal a) δ ↔ holds v R ρ a δ := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_normal v R ρ δ xs))
    | lt x y | ne x y => simp only [normal,holds,Ix.eval_normal]
    | pi q b => exact forall_congr' fun n => normal_ok v R (Core.cons n ρ) δ b
    | allTy b => exact forall_congr' fun P => normal_ok v R ρ (Core.cons P δ) b
    | arr q a b =>
      rw [normal,arrow_ok]
      exact imp_congr (normal_ok v R ρ δ a) (normal_ok v R ρ δ b)
    | both a b => exact and_congr (normal_ok v R ρ δ a) (normal_ok v R ρ δ b)
    | neg a => exact not_congr (normal_ok v R ρ δ a)
  termination_by structural a

  theorem args_normal (v R ρ δ xs) :
      arguments v R ρ δ (Args.normal xs) = arguments v R ρ δ xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.normal,arguments,args_normal v R ρ δ xs,Ix.eval_normal]
    | ty a xs => simp only [Args.normal,arguments,args_normal v R ρ δ xs,normal_ok v R ρ δ a]
  termination_by structural xs
end

theorem conversion {a b} (same : normal a = normal b) (v R ρ δ) :
    holds v R ρ a δ ↔ holds v R ρ b δ := by
  rw [← normal_ok v R ρ δ a,same,normal_ok]

-- The original unary predicate model is the singleton natural spine.
def unary (S : Nat → Nat → Prop) : Relations
  | p,[.inl n] => S p n
  | _,_ => False

theorem unary_pred (v ρ p x) (S : Nat → Nat → Prop) :
    holds v (unary S) ρ (.pred p x) ↔ S p (eval ρ x) := Iff.rfl

example : inst (.pi .one (.lt (.var 1) (.var 0))) (.var 0) =
    .pi .one (.lt (.var 1) (.var 0)) := rfl
example : inst (.pi .one (.lt (.var 1) (.var 0))) (.lit 17) =
    .pi .one (.lt (.lit 17) (.var 0)) := rfl

-- Both sorts are open in the type argument. Neither free variable
-- may be captured on the way through the two nested products.
example : instTy (.allTy (.pi .one (.tvar 1)))
    (.family 2 (.ty (.tvar 0) (.nat (.var 0) .nil))) =
    .allTy (.pi .one (.family 2 (.ty (.tvar 1) (.nat (.var 1) .nil)))) := rfl
example : normal (instTy (.arr .one (.tvar 0) (.pred 3 (.var 0))) (.base .nat)) =
    .pi .one (.pred 3 (.var 1)) := rfl

#print axioms normal_ren
#print axioms normal_idem
#print axioms mixed_ren
#print axioms inst_weaken
#print axioms instTy_weakenTy

#print axioms ren_ok
#print axioms substitute_both
#print axioms substitute
#print axioms weakening_ty
#print axioms instantiate
#print axioms instantiate_ty
#print axioms nat_arrow
#print axioms normal_ok
#print axioms conversion
#print axioms ground_ok
end No.Index
