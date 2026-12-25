import Quantitative

/- Separate de Bruijn stacks for naturals, types and motives. A proof
   variable binds none of these sorts. Family arguments retain their order
   and sort. Rigid core atoms live outside these stacks. -/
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
abbrev Motives := Nat → List Nat → Prop
def noMotives : Motives := fun _ _ => False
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

-- Arguments are supplied in source order. The rightmost binder
-- occupies de Bruijn slot zero. The ambient environment follows.
def extend (xs : List α) (env : Nat → α) : Nat → α :=
  xs.foldl (fun prior x => Core.cons x prior) env

theorem extend_append (xs ys : List α) (env : Nat → α) :
    extend (xs ++ ys) env = extend ys (extend xs env) := by
  simp only [extend,List.foldl_append]

theorem extend_snoc (xs : List α) (x : α) (env : Nat → α) :
    extend (xs ++ [x]) env = Core.cons x (extend xs env) := by
  rw [extend_append]
  rfl

theorem extend_map (f : α → β) (xs : List α) (env : Nat → α) :
    f ∘ extend xs env = extend (xs.map f) (f ∘ env) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x xs ih =>
    change f ∘ extend xs (Core.cons x env) = extend (xs.map f) (Core.cons (f x) (f ∘ env))
    rw [ih]
    congr 1
    funext i
    cases i <;> rfl

theorem extend_outer (xs : List α) (env : Nat → α) (i : Nat) :
    extend xs env (i + xs.length) = env i := by
  induction xs generalizing env i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm]
    exact ih (Core.cons x env) (i+1)

-- A renaming under the telescope fixes its local slots. The number
-- of local slots is independent of the expressions supplied later.
def liftMany : Nat → (Nat → Nat) → Nat → Nat
  | 0,ν => ν
  | n+1,ν => Core.liftIndex (liftMany n ν)

theorem liftMany_id (n) : liftMany n id = id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [liftMany,ih]
    funext i
    cases i <;> rfl

theorem liftMany_comp (n f g) : liftMany n f ∘ liftMany n g = liftMany n (f ∘ g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (congrFun ih i)

theorem liftMany_lt {n i : Nat} (ν : Nat → Nat) (lt : i < n) : liftMany n ν i = i := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih (Nat.lt_of_succ_lt_succ lt))

theorem extend_lift (xs : List α) (env : Nat → α) (ν : Nat → Nat) :
    extend xs env ∘ liftMany xs.length ν = extend xs (env ∘ ν) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.reverse_cons,extend_snoc,extend_snoc,List.length_append,List.length_singleton,liftMany]
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

def boundIndices (n : Nat) := (List.range n).reverse.map Ix.var

@[simp] theorem boundIndices_length (n : Nat) : (boundIndices n).length = n := by
  simp [boundIndices]

theorem boundIndices_rename (n : Nat) (ν : Nat → Nat) :
    (boundIndices n).map (replace (Ix.var ∘ liftMany n ν)) = boundIndices n := by
  simp only [boundIndices,List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_reverse,List.mem_range] at hi
  simp [replace,liftMany_lt ν hi]

theorem extend_formals (xs : List α) (env : Nat → α) :
    (List.range xs.length).reverse.map (extend xs env) = xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.reverse_cons,List.length_append,List.length_singleton,List.range_succ_eq_map,
      List.reverse_cons,extend_snoc,List.map_append,← List.map_reverse,List.map_map]
    exact congrArg (· ++ [y]) ih

theorem boundIndices_eval (xs : List Nat) (ρ : Env) :
    (boundIndices xs.length).map (eval (extend xs ρ)) = xs := by
  rw [boundIndices,List.map_map]
  exact extend_formals xs ρ

theorem boundIndices_replace (xs : List Ix) (σ : Nat → Ix) :
    (boundIndices xs.length).map (replace (extend xs σ)) = xs := by
  rw [boundIndices,List.map_map]
  exact extend_formals xs σ

mutual
  inductive Ty where
    | base (a : Core.Ty)
    | tvar (i : Nat)
    | motive (i : Nat) (xs : List Ix)
    | family (key : Nat) (args : Args)
    | lt (x y : Ix)
    | ne (x y : Ix)
    | pi (q : Grade) (b : Ty)
    | allTy (b : Ty)
    | allMotive (arity : Nat) (b : Ty)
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
  def renAll (ν τ κ : Nat → Nat) : Ty → Ty
    | .base a => .base a
    | .tvar i => .tvar (τ i)
    | .motive i xs => .motive (κ i) (xs.map (replace (Ix.var ∘ ν)))
    | .family p xs => .family p (xs.renAll ν τ κ)
    | .lt x y => .lt (replace (Ix.var ∘ ν) x) (replace (Ix.var ∘ ν) y)
    | .ne x y => .ne (replace (Ix.var ∘ ν) x) (replace (Ix.var ∘ ν) y)
    | .pi q b => .pi q (renAll (Core.liftIndex ν) τ κ b)
    | .allTy b => .allTy (renAll ν (Core.liftIndex τ) κ b)
    | .allMotive k b => .allMotive k (renAll ν τ (Core.liftIndex κ) b)
    | .arr q a b => .arr q (renAll ν τ κ a) (renAll ν τ κ b)
    | .both a b => .both (renAll ν τ κ a) (renAll ν τ κ b)
    | .neg a => .neg (renAll ν τ κ a)
  def Args.renAll (ν τ κ : Nat → Nat) : Args → Args
    | .nil => .nil
    | .nat x xs => .nat (replace (Ix.var ∘ ν) x) (xs.renAll ν τ κ)
    | .ty a xs => .ty (Index.renAll ν τ κ a) (xs.renAll ν τ κ)
end

def ren (ν τ : Nat → Nat) := renAll ν τ id
def Args.ren (ν τ : Nat → Nat) := Args.renAll ν τ id
def weaken := ren Nat.succ id
def weakenTy := ren id Nat.succ
def weakenMotive := renAll id id Nat.succ

-- A type substitution may itself contain natural indices. Crossing a
-- natural binder must shift those indices even inside type arguments.
mutual
  def mixed (σ : Nat → Ix) (τ : Nat → Ty) : Ty → Ty
    | .base a => .base a
    | .tvar i => τ i
    | .motive i xs => .motive i (xs.map (replace σ))
    | .family p xs => .family p (xs.mixed σ τ)
    | .lt x y => .lt (replace σ x) (replace σ y)
    | .ne x y => .ne (replace σ x) (replace σ y)
    | .pi q b => .pi q (mixed (lift σ) (weaken ∘ τ) b)
    | .allTy b => .allTy (mixed σ (Core.cons (.tvar 0) (weakenTy ∘ τ)) b)
    | .allMotive k b => .allMotive k (mixed σ (weakenMotive ∘ τ) b)
    | .arr q a b => .arr q (mixed σ τ a) (mixed σ τ b)
    | .both a b => .both (mixed σ τ a) (mixed σ τ b)
    | .neg a => .neg (mixed σ τ a)
  def Args.mixed (σ : Nat → Ix) (τ : Nat → Ty) : Args → Args
    | .nil => .nil
    | .nat x xs => .nat (replace σ x) (xs.mixed σ τ)
    | .ty a xs => .ty (Index.mixed σ τ a) (xs.mixed σ τ)
end

def map (σ : Nat → Ix) := mixed σ Ty.tvar
def instMany (b : Ty) (xs : List Ix) := map (extend xs Ix.var) b
def inst (b : Ty) (x : Ix) := map (Core.cons x Ix.var) b
def instTy (b a : Ty) := mixed Ix.var (Core.cons a Ty.tvar) b

-- The replacement at a motive slot is abstracted over its formal
-- telescope. Crossing a natural binder shifts only ambient variables.
-- Lookup at the occurrence arity also makes substitution total on raw
-- syntax. The type checker checks that all uses agree with their binder.
def liftFree (n : Nat) := ren (liftMany n Nat.succ) id
def motiveId (i n : Nat) := Ty.motive i (boundIndices n)
abbrev MotiveSub := Nat → Nat → Ty

mutual
  def motives (π : MotiveSub) : Ty → Ty
    | .base a => .base a
    | .tvar i => .tvar i
    | .motive i xs => instMany (π i xs.length) xs
    | .family p xs => .family p (xs.motives π)
    | .lt x y => .lt x y
    | .ne x y => .ne x y
    | .pi q b => .pi q (motives (fun i n => liftFree n (π i n)) b)
    | .allTy b => .allTy (motives (fun i n => weakenTy (π i n)) b)
    | .allMotive k b =>
      .allMotive k (motives (Core.cons (motiveId 0) (fun i n => weakenMotive (π i n))) b)
    | .arr q a b => .arr q (motives π a) (motives π b)
    | .both a b => .both (motives π a) (motives π b)
    | .neg a => .neg (motives π a)
  def Args.motives (π : MotiveSub) : Args → Args
    | .nil => .nil
    | .nat x xs => .nat x (xs.motives π)
    | .ty a xs => .ty (Index.motives π a) (xs.motives π)
end

def instMotive (b p : Ty) := motives (Core.cons (fun _ => p) motiveId) b

-- A nondependent arrow can acquire a natural domain by specialization.
-- The canonical natural binder has to shift the entire codomain.
def arrow (q : Grade) (a b : Ty) :=
  if a = .base .nat then Ty.pi q (weaken b) else .arr q a b

mutual
  def normal : Ty → Ty
    | .base a => .base a
    | .tvar i => .tvar i
    | .motive i xs => .motive i (xs.map Ix.normal)
    | .family p xs => .family p xs.normal
    | .lt x y => .lt x.normal y.normal
    | .ne x y => .ne x.normal y.normal
    | .pi q b => .pi q (normal b)
    | .allTy b => .allTy (normal b)
    | .allMotive k b => .allMotive k (normal b)
    | .arr q a b => arrow q (normal a) (normal b)
    | .both a b => .both (normal a) (normal b)
    | .neg a => .neg (normal a)
  def Args.normal : Args → Args
    | .nil => .nil
    | .nat x xs => .nat x.normal xs.normal
    | .ty a xs => .ty (Index.normal a) xs.normal
end

mutual
  def holds (v : Props) (R : Relations) (ρ : Env) (a : Ty) (δ : Props := v)
      (μ : Motives := noMotives) : Prop :=
    match a with
    | .base t => Core.holds v t
    | .tvar i => δ i
    | .motive i xs => μ i (xs.map (eval ρ))
    | .family p xs => R p (arguments v R ρ δ μ xs)
    | .lt x y => eval ρ x < eval ρ y
    | .ne x y => eval ρ x ≠ eval ρ y
    | .pi _ b => ∀ n : Nat, holds v R (Core.cons n ρ) b δ μ
    | .allTy b => ∀ P : Prop, holds v R ρ b (Core.cons P δ) μ
    | .allMotive _ b => ∀ P : List Nat → Prop, holds v R ρ b δ (Core.cons P μ)
    | .arr _ x y => holds v R ρ x δ μ → holds v R ρ y δ μ
    | .both x y => holds v R ρ x δ μ ∧ holds v R ρ y δ μ
    | .neg x => ¬ holds v R ρ x δ μ
  def arguments (v : Props) (R : Relations) (ρ : Env) (δ : Props) (μ : Motives) :
      Args → List (Nat ⊕ Prop)
    | .nil => []
    | .nat x xs => .inl (eval ρ x) :: arguments v R ρ δ μ xs
    | .ty a xs => .inr (holds v R ρ a δ μ) :: arguments v R ρ δ μ xs
end

private theorem lift_id : Core.liftIndex id = id := by
  funext i
  cases i <;> rfl

-- A simultaneous substitution cancels a renaming as soon as it does so
-- on each of the two variable sorts. The type arguments of a family
-- may themselves contain natural indices and type quantifiers.
private theorem replace_ren {ν : Nat → Nat} {σ : Nat → Ix}
    (h : ∀ i, σ (ν i) = .var i) (x : Ix) : replace σ (replace (Ix.var ∘ ν) x) = x := by
  induction x <;> simp_all [replace]

mutual
  theorem mixed_ren {ν μ : Nat → Nat} {σ : Nat → Ix} {τ : Nat → Ty}
      (hx : ∀ i, σ (ν i) = .var i) (ht : ∀ i, τ (μ i) = .tvar i) (a : Ty) :
      mixed σ τ (renAll ν μ id a) = a := by
    cases a with
    | base => rfl
    | tvar i => exact ht i
    | family p xs => exact congrArg (Ty.family p) (args_mixed_ren hx ht xs)
    | motive =>
      have eq : replace σ ∘ replace (Ix.var ∘ ν) = id := funext (replace_ren hx)
      simp [renAll,mixed,List.map_map,eq]
    | lt | ne => simp only [renAll,mixed,replace_ren hx]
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
    | allMotive _ b =>
      rw [renAll,mixed,lift_id]
      apply congrArg (Ty.allMotive _)
      apply mixed_ren hx
      intro i
      simp only [Function.comp_apply,ht]
      rfl
    | arr _ a b | both a b => simp only [renAll,mixed,mixed_ren hx ht a,mixed_ren hx ht b]
    | neg a => exact congrArg Ty.neg (mixed_ren hx ht a)
  termination_by structural a

  theorem args_mixed_ren {ν μ : Nat → Nat} {σ : Nat → Ix} {τ : Nat → Ty}
      (hx : ∀ i, σ (ν i) = .var i) (ht : ∀ i, τ (μ i) = .tvar i) (xs : Args) :
      (xs.renAll ν μ id).mixed σ τ = xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.renAll,Args.mixed,replace_ren hx,args_mixed_ren hx ht xs]
    | ty a xs => simp only [Args.renAll,Args.mixed,mixed_ren hx ht a,args_mixed_ren hx ht xs]
  termination_by structural xs
end

theorem instMany_weaken (b : Ty) (xs : List Ix) :
    instMany (ren (· + xs.length) id b) xs = b :=
  mixed_ren (ν:=(· + xs.length)) (μ:=id) (σ:=extend xs Ix.var) (τ:=Ty.tvar)
    (extend_outer xs Ix.var) (fun _ => rfl) b

theorem instMany_single (b : Ty) (x : Ix) : instMany b [x] = inst b x := rfl

theorem inst_weaken (b : Ty) (x : Ix) : inst (weaken b) x = b := by
  unfold inst map weaken
  apply mixed_ren <;> intro i <;> rfl

theorem instTy_weakenTy (b a : Ty) : instTy (weakenTy b) a = b := by
  unfold instTy weakenTy
  apply mixed_ren <;> intro i <;> rfl

private theorem ident_ix (x : Ix) : replace (Ix.var ∘ id) x = x := by
  induction x <;> simp_all [replace]

mutual
  theorem motives_ren {κ : Nat → Nat} {π : MotiveSub}
      (h : ∀ i n, π (κ i) n = motiveId i n) (a : Ty) :
      motives π (renAll id id κ a) = a := by
    cases a with
    | base | tvar => rfl
    | lt | ne => simp only [renAll,motives,ident_ix]
    | motive i xs =>
      have same : xs.map (replace (Ix.var ∘ id)) = xs := by
        conv => rhs; rw [← List.map_id xs]
        exact List.map_congr_left fun x _ => ident_ix x
      simp only [renAll,motives,same,h,motiveId,instMany,map,mixed,boundIndices_replace]
    | family p xs => exact congrArg (Ty.family p) (args_motives_ren h xs)
    | pi _ b =>
      rw [renAll,motives,lift_id]
      apply congrArg (Ty.pi _)
      exact motives_ren (fun i n => by rw [h]; simp [liftFree,ren,motiveId,renAll,boundIndices_rename]) b
    | allTy b =>
      rw [renAll,motives,lift_id]
      apply congrArg Ty.allTy
      apply motives_ren
      intro i n
      have eq := boundIndices_rename n id
      rw [liftMany_id] at eq
      simp only [h,weakenTy,ren,motiveId,renAll,eq,id_eq]
    | allMotive _ b =>
      apply congrArg (Ty.allMotive _)
      apply motives_ren
      intro i n
      cases i with
      | zero => rfl
      | succ i => simp only [Core.liftIndex,Core.cons,h,motiveId,weakenMotive,renAll]; rw [← liftMany_id n,boundIndices_rename]
    | arr _ a b | both a b => simp only [renAll,motives,motives_ren h a,motives_ren h b]
    | neg a => exact congrArg Ty.neg (motives_ren h a)
  termination_by structural a
  theorem args_motives_ren {κ : Nat → Nat} {π : MotiveSub}
      (h : ∀ i n, π (κ i) n = motiveId i n) (xs : Args) :
      (xs.renAll id id κ).motives π = xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.renAll,Args.motives,ident_ix,args_motives_ren h xs]
    | ty a xs => simp only [Args.renAll,Args.motives,motives_ren h a,args_motives_ren h xs]
  termination_by structural xs
end

theorem instMotive_weakenMotive (b p : Ty) : instMotive (weakenMotive b) p = b :=
  motives_ren (κ:=Nat.succ) (π:=Core.cons (fun _ => p) motiveId) (fun _ _ => rfl) b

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
  theorem renAll_comp (a : Ty) (ν τ κ μ υ ξ) :
      renAll ν τ κ (renAll μ υ ξ a) = renAll (ν ∘ μ) (τ ∘ υ) (κ ∘ ξ) a := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_renAll_comp xs _ _ _ _ _ _)
    | motive =>
      have eq : replace (Ix.var ∘ ν) ∘ replace (Ix.var ∘ μ) = replace (Ix.var ∘ ν ∘ μ) :=
        funext fun x => Ix.ren_comp x ν μ
      simp only [renAll,List.map_map,eq,Function.comp_apply]
    | lt | ne => simp only [renAll,Ix.ren_comp]
    | pi _ b | allTy b | allMotive _ b => simp only [renAll,renAll_comp b,compose_lift]
    | arr _ a b | both a b => simp only [renAll,renAll_comp a,renAll_comp b]
    | neg a => exact congrArg Ty.neg (renAll_comp a _ _ _ _ _ _)
  termination_by structural a

  theorem args_renAll_comp (xs : Args) (ν τ κ μ υ ξ) :
      (xs.renAll μ υ ξ).renAll ν τ κ = xs.renAll (ν ∘ μ) (τ ∘ υ) (κ ∘ ξ) := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.renAll,Ix.ren_comp,args_renAll_comp xs]
    | ty a xs => simp only [Args.renAll,renAll_comp a,args_renAll_comp xs]
  termination_by structural xs
end

theorem ren_comp (a : Ty) (ν τ μ υ) :
    ren ν τ (ren μ υ a) = ren (ν ∘ μ) (τ ∘ υ) a :=
  renAll_comp a ν τ id μ υ id

private theorem ren_arrow (ν τ κ q a b) :
    renAll ν τ κ (arrow q a b) = arrow q (renAll ν τ κ a) (renAll ν τ κ b) := by
  have eq : renAll ν τ κ a = .base .nat ↔ a = .base .nat := by
    cases a <;> simp [renAll]
  simp only [arrow,eq]
  split
  · simp only [renAll,weaken,ren,renAll_comp]
    rfl
  · rfl

mutual
  theorem normal_renAll (ν τ κ a) : normal (renAll ν τ κ a) = renAll ν τ κ (normal a) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_normal_renAll _ _ _ xs)
    | motive =>
      have eq : Ix.normal ∘ replace (Ix.var ∘ ν) = replace (Ix.var ∘ ν) ∘ Ix.normal :=
        funext fun x => Ix.normal_ren x ν
      simp only [normal,renAll,List.map_map,eq]
    | lt | ne => simp only [normal,renAll,Ix.normal_ren]
    | pi _ b | allTy b | allMotive _ b => simp only [normal,renAll,normal_renAll _ _ _ b]
    | arr _ a b =>
      simp only [normal,renAll,normal_renAll _ _ _ a,normal_renAll _ _ _ b,ren_arrow]
    | both a b => simp only [normal,renAll,normal_renAll _ _ _ a,normal_renAll _ _ _ b]
    | neg a => exact congrArg Ty.neg (normal_renAll _ _ _ a)
  termination_by structural a

  theorem args_normal_renAll (ν τ κ xs) :
      (Args.renAll ν τ κ xs).normal = xs.normal.renAll ν τ κ := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.renAll,Args.normal,Ix.normal_ren,args_normal_renAll _ _ _ xs]
    | ty a xs => simp only [Args.renAll,Args.normal,normal_renAll _ _ _ a,args_normal_renAll _ _ _ xs]
  termination_by structural xs
end

theorem normal_ren (ν τ a) : normal (ren ν τ a) = ren ν τ (normal a) :=
  normal_renAll ν τ id a

mutual
  theorem normal_idem (a) : normal (normal a) = normal a := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact congrArg (Ty.family p) (args_normal_idem xs)
    | motive => simp only [normal,Ix.normal_idem,List.map_map,Function.comp_def]
    | lt | ne => simp only [normal,Ix.normal_idem]
    | pi _ b | allTy b | allMotive _ b => simp only [normal,normal_idem b]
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
  theorem renAll_ok (v R ρ δ μ ν τ κ a) :
      holds v R ρ (renAll ν τ κ a) δ μ ↔ holds v R (ρ ∘ ν) a (δ ∘ τ) (μ ∘ κ) := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_renAll v R ρ δ μ ν τ κ xs))
    | motive => simp only [renAll,holds,eval_replace,List.map_map,Function.comp_def]; rfl
    | lt | ne => simp only [renAll,holds,eval_replace]; rfl
    | pi q b =>
      simp only [renAll,holds]
      apply forall_congr'
      intro n
      rw [renAll_ok v R _ δ μ _ τ κ b,lift_env_eq]
    | allTy b =>
      simp only [renAll,holds]
      apply forall_congr'
      intro P
      rw [renAll_ok v R ρ _ μ ν _ κ b,lift_env_eq]
    | allMotive _ b =>
      simp only [renAll,holds]
      apply forall_congr'
      intro P
      rw [renAll_ok v R ρ δ _ ν τ _ b,lift_env_eq]
    | arr q a b => exact imp_congr (renAll_ok v R ρ δ μ ν τ κ a) (renAll_ok v R ρ δ μ ν τ κ b)
    | both a b => exact and_congr (renAll_ok v R ρ δ μ ν τ κ a) (renAll_ok v R ρ δ μ ν τ κ b)
    | neg a => exact not_congr (renAll_ok v R ρ δ μ ν τ κ a)
  termination_by structural a

  theorem args_renAll (v R ρ δ μ ν τ κ xs) :
      arguments v R ρ δ μ (Args.renAll ν τ κ xs) =
        arguments v R (ρ ∘ ν) (δ ∘ τ) (μ ∘ κ) xs := by
    cases xs with
    | nil => rfl
    | nat x xs =>
      simp only [Args.renAll,arguments,args_renAll v R ρ δ μ ν τ κ xs,eval_replace]
      rfl
    | ty a xs =>
      simp only [Args.renAll,arguments,args_renAll v R ρ δ μ ν τ κ xs,
        renAll_ok v R ρ δ μ ν τ κ a]
  termination_by structural xs
end

theorem ren_ok (v R ρ δ ν τ a) (μ : Motives := noMotives) :
    holds v R ρ (ren ν τ a) δ μ ↔ holds v R (ρ ∘ ν) a (δ ∘ τ) μ :=
  renAll_ok v R ρ δ μ ν τ id a

theorem weakening (v R ρ n a) (δ : Props := v) (μ : Motives := noMotives) :
    holds v R (Core.cons n ρ) (weaken a) δ μ ↔ holds v R ρ a δ μ :=
  ren_ok v R (Core.cons n ρ) δ Nat.succ id a μ

theorem weakening_ty (v R ρ δ P a) (μ : Motives := noMotives) :
    holds v R ρ (weakenTy a) (Core.cons P δ) μ ↔ holds v R ρ a δ μ :=
  ren_ok v R ρ (Core.cons P δ) id Nat.succ a μ

theorem weakening_motive (v R ρ δ μ P a) :
    holds v R ρ (weakenMotive a) δ (Core.cons P μ) ↔ holds v R ρ a δ μ :=
  renAll_ok v R ρ δ (Core.cons P μ) id id Nat.succ a

theorem liftFree_ok (v R ρ δ μ n xs a) :
    holds v R (extend xs (Core.cons n ρ)) (liftFree xs.length a) δ μ ↔
      holds v R (extend xs ρ) a δ μ := by
  rw [liftFree,ren_ok v R _ _ _ _ _ μ,extend_lift]
  rfl

private theorem lift_nat_eq (ρ n σ) :
    eval (Core.cons n ρ) ∘ lift σ = Core.cons n (eval ρ ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ j => exact eval_shift ρ n (σ j)

mutual
  theorem mixed_ok (v R ρ δ μ σ τ a) :
      holds v R ρ (mixed σ τ a) δ μ ↔
        holds v R (eval ρ ∘ σ) a (fun i => holds v R ρ (τ i) δ μ) μ := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_mixed v R ρ δ μ σ τ xs))
    | motive => simp only [mixed,holds,eval_replace,List.map_map,Function.comp_def]
    | lt | ne => simp only [mixed,holds,eval_replace]
    | pi q b =>
      simp only [mixed,holds]
      apply forall_congr'
      intro n
      have eq : (fun i => holds v R (Core.cons n ρ) ((weaken ∘ τ) i) δ μ) =
          (fun i => holds v R ρ (τ i) δ μ) :=
        funext fun i => propext (weakening v R ρ n (τ i) δ μ)
      rw [mixed_ok v R _ δ μ _ _ b,lift_nat_eq,eq]
    | allTy b =>
      simp only [mixed,holds]
      apply forall_congr'
      intro P
      have eq : (fun i => holds v R ρ (Core.cons (Ty.tvar 0) (weakenTy ∘ τ) i) (Core.cons P δ) μ) =
          Core.cons P (fun i => holds v R ρ (τ i) δ μ) := by
        funext i
        cases i with
        | zero => rfl
        | succ i => exact propext (weakening_ty v R ρ δ P (τ i) μ)
      rw [mixed_ok v R ρ _ μ σ _ b,eq]
    | allMotive _ b =>
      simp only [mixed,holds]
      apply forall_congr'
      intro P
      have eq : (fun i => holds v R ρ ((weakenMotive ∘ τ) i) δ (Core.cons P μ)) =
          (fun i => holds v R ρ (τ i) δ μ) :=
        funext fun i => propext (weakening_motive v R ρ δ μ P (τ i))
      rw [mixed_ok v R ρ δ _ σ _ b,eq]
    | arr q a b => exact imp_congr (mixed_ok v R ρ δ μ σ τ a) (mixed_ok v R ρ δ μ σ τ b)
    | both a b => exact and_congr (mixed_ok v R ρ δ μ σ τ a) (mixed_ok v R ρ δ μ σ τ b)
    | neg a => exact not_congr (mixed_ok v R ρ δ μ σ τ a)
  termination_by structural a

  theorem args_mixed (v R ρ δ μ σ τ xs) :
      arguments v R ρ δ μ (Args.mixed σ τ xs) =
        arguments v R (eval ρ ∘ σ) (fun i => holds v R ρ (τ i) δ μ) μ xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.mixed,arguments,args_mixed v R ρ δ μ σ τ xs,eval_replace]
    | ty a xs =>
      simp only [Args.mixed,arguments,args_mixed v R ρ δ μ σ τ xs,mixed_ok v R ρ δ μ σ τ a]
  termination_by structural xs
end

theorem substitute_both (v R ρ δ σ τ a) (μ : Motives := noMotives) :
    holds v R ρ (mixed σ τ a) δ μ ↔
      holds v R (eval ρ ∘ σ) a (fun i => holds v R ρ (τ i) δ μ) μ :=
  mixed_ok v R ρ δ μ σ τ a

theorem substitute (v R ρ σ a) (δ : Props := v) (μ : Motives := noMotives) :
    holds v R ρ (map σ a) δ μ ↔ holds v R (eval ρ ∘ σ) a δ μ :=
  mixed_ok v R ρ δ μ σ Ty.tvar a

theorem renAll_id (a : Ty) : renAll id id id a = a := by
  have undo (b) : mixed Ix.var Ty.tvar (renAll id id id b) = b :=
    mixed_ren (fun _ => rfl) (fun _ => rfl) b
  rw [← undo (renAll id id id a),renAll_comp]
  exact undo a

@[simp] theorem instMany_nil (b : Ty) : instMany b [] = b := by
  have eq := instMany_weaken b []
  change instMany (renAll id id id b) [] = b at eq
  rwa [renAll_id] at eq

theorem instantiate_many (v R ρ b xs) (δ : Props := v) (μ : Motives := noMotives) :
    holds v R ρ (instMany b xs) δ μ ↔ holds v R (extend (xs.map (eval ρ)) ρ) b δ μ := by
  rw [instMany,substitute v R ρ _ b δ μ,extend_map]
  rfl

theorem instantiate (v R ρ b x) (δ : Props := v) (μ : Motives := noMotives) :
    holds v R ρ (inst b x) δ μ ↔ holds v R (Core.cons (eval ρ x) ρ) b δ μ :=
  instantiate_many v R ρ b [x] δ μ

theorem instantiate_ty (v R ρ δ b a) (μ : Motives := noMotives) :
    holds v R ρ (instTy b a) δ μ ↔ holds v R ρ b (Core.cons (holds v R ρ a δ μ) δ) μ := by
  rw [instTy,mixed_ok]
  have eq : (fun i => holds v R ρ (Core.cons a Ty.tvar i) δ μ) =
      Core.cons (holds v R ρ a δ μ) δ := by
    funext i
    cases i <;> rfl
  rw [eq]
  rfl

-- A motive receives its naturals in source order. Entering all the
-- binders puts the last argument nearest the body.
def motiveValue (v : Props) (R : Relations) (ρ : Env) (δ : Props) (μ : Motives)
    (p : Nat → Ty) : List Nat → Prop :=
  fun xs => holds v R (extend xs ρ) (p xs.length) δ μ

theorem motiveId_value (v R ρ δ μ i) : motiveValue v R ρ δ μ (motiveId i) = μ i := by
  funext xs
  simp only [motiveValue,motiveId,holds,boundIndices_eval]

mutual
  theorem substitute_motives (v R ρ δ μ π a) :
      holds v R ρ (motives π a) δ μ ↔
        holds v R ρ a δ (motiveValue v R ρ δ μ ∘ π) := by
    cases a with
    | base | tvar | lt | ne => rfl
    | motive i xs =>
      simp only [motives,holds,Function.comp_apply,motiveValue,List.length_map]
      exact instantiate_many v R ρ (π i xs.length) xs δ μ
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_motives v R ρ δ μ π xs))
    | pi q b =>
      simp only [motives,holds]
      apply forall_congr'
      intro n
      have eq : motiveValue v R (Core.cons n ρ) δ μ ∘ (fun i n => liftFree n (π i n)) =
          motiveValue v R ρ δ μ ∘ π :=
        funext fun i => funext fun x => propext (liftFree_ok v R ρ δ μ n x (π i x.length))
      rw [substitute_motives v R _ δ μ _ b,eq]
    | allTy b =>
      simp only [motives,holds]
      apply forall_congr'
      intro P
      have eq : motiveValue v R ρ (Core.cons P δ) μ ∘ (fun i n => weakenTy (π i n)) =
          motiveValue v R ρ δ μ ∘ π :=
        funext fun i => funext fun x =>
          propext (weakening_ty v R (extend x ρ) δ P (π i x.length) μ)
      rw [substitute_motives v R ρ _ μ _ b,eq]
    | allMotive _ b =>
      simp only [motives,holds]
      apply forall_congr'
      intro P
      have eq : motiveValue v R ρ δ (Core.cons P μ) ∘
          Core.cons (motiveId 0) (fun i n => weakenMotive (π i n)) =
          Core.cons P (motiveValue v R ρ δ μ ∘ π) := by
        funext i
        cases i with
        | zero => exact motiveId_value v R ρ δ (Core.cons P μ) 0
        | succ i =>
          funext x
          exact propext (weakening_motive v R (extend x ρ) δ μ P (π i x.length))
      rw [substitute_motives v R ρ δ _ _ b,eq]
    | arr q a b =>
      exact imp_congr (substitute_motives v R ρ δ μ π a) (substitute_motives v R ρ δ μ π b)
    | both a b =>
      exact and_congr (substitute_motives v R ρ δ μ π a) (substitute_motives v R ρ δ μ π b)
    | neg a => exact not_congr (substitute_motives v R ρ δ μ π a)
  termination_by structural a

  theorem args_motives (v R ρ δ μ π xs) :
      arguments v R ρ δ μ (Args.motives π xs) =
        arguments v R ρ δ (motiveValue v R ρ δ μ ∘ π) xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.motives,arguments,args_motives v R ρ δ μ π xs]
    | ty a xs =>
      simp only [Args.motives,arguments,args_motives v R ρ δ μ π xs,substitute_motives v R ρ δ μ π a]
  termination_by structural xs
end

theorem instantiate_motive (v R ρ δ μ b p) :
    holds v R ρ (instMotive b p) δ μ ↔
      holds v R ρ b δ (Core.cons (motiveValue v R ρ δ μ (fun _ => p)) μ) := by
  rw [instMotive,substitute_motives]
  have eq : motiveValue v R ρ δ μ ∘ Core.cons (fun _ => p) motiveId =
      Core.cons (motiveValue v R ρ δ μ (fun _ => p)) μ := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact motiveId_value v R ρ δ μ i
  rw [eq]

theorem nat_arrow (v R ρ δ q b) (μ : Motives := noMotives) :
    holds v R ρ (.pi q (weaken b)) δ μ ↔
      (holds v R ρ (.base .nat) δ μ → holds v R ρ b δ μ) :=
  ⟨fun h _ => (weakening v R ρ 0 b δ μ).mp (h 0),
   fun h n => (weakening v R ρ n b δ μ).mpr (h trivial)⟩

theorem arrow_ok (v R ρ δ q a b) (μ : Motives := noMotives) :
    holds v R ρ (arrow q a b) δ μ ↔ (holds v R ρ a δ μ → holds v R ρ b δ μ) := by
  unfold arrow
  split
  · subst a; exact nat_arrow v R ρ δ q b μ
  · rfl

mutual
  theorem normal_ok (v R ρ δ a) (μ : Motives := noMotives) :
      holds v R ρ (normal a) δ μ ↔ holds v R ρ a δ μ := by
    cases a with
    | base | tvar => rfl
    | family p xs => exact Iff.of_eq (congrArg (R p) (args_normal v R ρ δ μ xs))
    | motive => simp only [normal,holds,Ix.eval_normal,List.map_map,Function.comp_def]
    | lt | ne => simp only [normal,holds,Ix.eval_normal]
    | pi q b => exact forall_congr' fun n => normal_ok v R (Core.cons n ρ) δ b μ
    | allTy b => exact forall_congr' fun P => normal_ok v R ρ (Core.cons P δ) b μ
    | allMotive _ b => exact forall_congr' fun P => normal_ok v R ρ δ b (Core.cons P μ)
    | arr q a b =>
      rw [normal,arrow_ok v R ρ δ _ _ _ μ]
      exact imp_congr (normal_ok v R ρ δ a μ) (normal_ok v R ρ δ b μ)
    | both a b => exact and_congr (normal_ok v R ρ δ a μ) (normal_ok v R ρ δ b μ)
    | neg a => exact not_congr (normal_ok v R ρ δ a μ)
  termination_by structural a

  theorem args_normal (v R ρ δ μ xs) :
      arguments v R ρ δ μ (Args.normal xs) = arguments v R ρ δ μ xs := by
    cases xs with
    | nil => rfl
    | nat x xs => simp only [Args.normal,arguments,args_normal v R ρ δ μ xs,Ix.eval_normal]
    | ty a xs => simp only [Args.normal,arguments,args_normal v R ρ δ μ xs,normal_ok v R ρ δ a μ]
  termination_by structural xs
end

theorem conversion {a b} (same : normal a = normal b) (v R ρ δ) (μ : Motives := noMotives) :
    holds v R ρ a δ μ ↔ holds v R ρ b δ μ := by
  rw [← normal_ok v R ρ δ a μ,same,normal_ok v R ρ δ b μ]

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

-- A type argument that mentions an ambient motive keeps referring to
-- that motive under a new quantifier.
example : instTy (.allMotive 1 (.tvar 0)) (.motive 0 [(.lit 3)]) =
    .allMotive 1 (.motive 1 [(.lit 3)]) := rfl

-- A nested natural, type and motive binder must each shift just its
-- own free variables. The locally bound predicate remains untouched.
example : instMotive
    (.allMotive 1 (.allTy (.pi .zero (.both (.motive 0 [(.var 0)]) (.motive 1 [(.var 0)])))))
    (.family 1 (.nat (.var 1) (.ty (.tvar 0) (.ty (.motive 0 [(.var 0)]) .nil)))) =
    .allMotive 1 (.allTy (.pi .zero (.both (.motive 0 [(.var 0)])
      (.family 1 (.nat (.var 1) (.ty (.tvar 1) (.ty (.motive 1 [(.var 0)]) .nil))))))) := rfl

#print axioms instMotive_weakenMotive
#print axioms renAll_ok
#print axioms weakening_motive
#print axioms liftFree_ok
#print axioms substitute_motives
#print axioms instantiate_motive
#print axioms normal_ren
#print axioms normal_idem
#print axioms mixed_ren
#print axioms inst_weaken
#print axioms instTy_weakenTy

#print axioms ren_ok
#print axioms substitute_both
#print axioms substitute
#print axioms weakening_ty
#print axioms boundIndices_eval
#print axioms boundIndices_replace
#print axioms instMany_weaken
#print axioms instantiate_many
#print axioms instantiate
#print axioms instantiate_ty
#print axioms nat_arrow
#print axioms normal_ok
#print axioms conversion
#print axioms ground_ok
end No.Index
