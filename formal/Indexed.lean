import Index

/- Explicit checking for natural, type and motive quantification.
   Logical checking tolerates duplicated assumptions in erased arguments.
   Resource use is derived separately from these same annotations. -/
namespace No.Index
open No.Kernel (Grade)

inductive Proof where
  | localVar (i : Nat)
  | base (e : Core.Evidence)
  | natural (e : Ix)
  | decide
  | lam (q : Grade) (body : Proof)
  | app (q : Grade) (a : Ty) (f x : Proof)
  | intro (q : Grade) (body : Proof)
  | introTy (body : Proof)
  | introMotive (body : Proof)
  | atMotive (arity : Nat) (body motive : Ty) (f : Proof)
  | atTy (b a : Ty) (f : Proof)
  | atNat (q : Grade) (b : Ty) (f : Proof) (x : Ix)
  | pair (x y : Proof)
  | fst (b : Ty) (p : Proof)
  | snd (a : Ty) (p : Proof)
  | inl (x : Proof)
  | inr (x : Proof)
  | cases (a b : Ty) (s l r : Proof)
  | counter (q : Grade) (x : Ix) (refute : Proof)
  | unpack (q : Grade) (b : Ty) (p k : Proof)
  | cut (a : Ty) (x n : Proof)
  | double (x : Proof)
  | cancel (x : Proof)
  -- The source annotation is checked independently of the expected
  -- target. Both must have exactly the same indexed normal form.
  | convert (source : Ty) (x : Proof)

-- An occurrence of the selected motive must supply its full telescope.
-- Entering another motive binder shifts the slot. Its own arity is a
-- separate obligation when it is applied.
mutual
  def Ty.arityOk (slot arity : Nat) : Ty → Bool
    | .motive i xs => decide (i = slot → xs.length = arity)
    | .family _ xs => xs.arityOk slot arity
    | .pi _ b | .allTy b | .neg b => b.arityOk slot arity
    | .allMotive _ b => b.arityOk (slot+1) arity
    | .arr _ a b | .both a b => a.arityOk slot arity && b.arityOk slot arity
    | _ => true
  def Args.arityOk (slot arity : Nat) : Args → Bool
    | .nil => true
    | .nat _ xs => xs.arityOk slot arity
    | .ty a xs => a.arityOk slot arity && xs.arityOk slot arity
end

mutual
  theorem arity_renAll (a : Ty) (ν τ κ : Nat → Nat) (j k : Nat) :
      (renAll ν τ κ a).arityOk j k = true ↔ ∀ i, κ i = j → a.arityOk i k = true := by
    cases a with
    | motive i xs =>
      simp only [renAll,Ty.arityOk,decide_eq_true_eq,List.length_map]
      exact ⟨fun f l e eq => f (eq.symm ▸ e),fun h e => h i e rfl⟩
    | family p xs => exact args_arity_renAll xs ν τ κ j k
    | pi _ b => exact arity_renAll b (Core.liftIndex ν) τ κ j k
    | allTy b => exact arity_renAll b ν (Core.liftIndex τ) κ j k
    | neg b => exact arity_renAll b ν τ κ j k
    | allMotive _ b =>
      rw [renAll,Ty.arityOk,arity_renAll b]
      constructor
      · exact fun h i e => h (i+1) (by simp [Core.liftIndex,e])
      · rintro h (_|i) eq
        · contradiction
        · exact h i (Nat.succ.inj eq)
    | arr _ a b | both a b =>
      simp only [renAll,Ty.arityOk,Bool.and_eq_true,arity_renAll a,arity_renAll b,
        forall_and]
    | _ => simp [renAll,Ty.arityOk]
  termination_by structural a

  theorem args_arity_renAll (xs : Args) (ν τ κ : Nat → Nat) (j k : Nat) :
      (xs.renAll ν τ κ).arityOk j k = true ↔ ∀ i, κ i = j → xs.arityOk i k = true := by
    cases xs with
    | nil => simp [Args.renAll,Args.arityOk]
    | nat _ xs => exact args_arity_renAll xs ν τ κ j k
    | ty a xs =>
      simp only [Args.renAll,Args.arityOk,Bool.and_eq_true,arity_renAll a,
        args_arity_renAll xs,forall_and]
  termination_by structural xs
end

theorem arity_rename {a : Ty} {i j k : Nat} {κ : Nat → Nat}
    (h : a.arityOk i k = true) (pre : ∀ l, κ l = j → l = i) (ν τ : Nat → Nat) :
    (renAll ν τ κ a).arityOk j k = true :=
  (arity_renAll ..).mpr fun l eq => (pre l eq).symm ▸ h

theorem arity_weakenMotive (a : Ty) (k : Nat) : (weakenMotive a).arityOk 0 k = true :=
  (arity_renAll ..).mpr fun _ eq => (Nat.succ_ne_zero _ eq).elim

theorem arity_weaken (a : Ty) (i k : Nat) : (weaken a).arityOk i k = a.arityOk i k := by
  apply Bool.eq_iff_iff.mpr
  simp [weaken,ren,arity_renAll]

mutual
  theorem arity_normal (a : Ty) (i k : Nat) :
      (normal a).arityOk i k = a.arityOk i k := by
    cases a with
    | arr q a b =>
      rw [normal,Ty.arityOk,← arity_normal a,← arity_normal b]
      unfold arrow
      split
      · rename_i eq
        simp [eq,Ty.arityOk,arity_weaken]
      · rfl
    | pi _ b | allTy b | allMotive _ b | neg b => simp only [normal,Ty.arityOk,arity_normal b]
    | both a b => simp only [normal,Ty.arityOk,arity_normal a,arity_normal b]
    | family p xs => exact args_arity_normal xs i k
    | motive => simp [normal,Ty.arityOk]
    | _ => rfl
  termination_by structural a

  theorem args_arity_normal (xs : Args) (i k : Nat) :
      xs.normal.arityOk i k = xs.arityOk i k := by
    cases xs with
    | nil => rfl
    | nat _ xs => exact args_arity_normal xs i k
    | ty a xs => simp only [Args.normal,Args.arityOk,arity_normal a,args_arity_normal xs]
  termination_by structural xs
end

-- Predicate interpretations are total on lists. At a checked binder
-- the values outside its specified arity have no semantic effect.
private def AgreeAt (μ π : Motives) (slot arity : Nat) :=
  ∀ i xs, (i = slot → xs.length = arity) → μ i xs = π i xs

private theorem AgreeAt.push {μ π i k} (h : AgreeAt μ π i k) (P) :
    AgreeAt (Core.cons P μ) (Core.cons P π) (i+1) k := by
  rintro (_|j) xs valid
  · rfl
  · exact h j xs (fun eq => valid (congrArg Nat.succ eq))

mutual
  private theorem arity_holds (a : Ty) {μ π i k} (valid : a.arityOk i k)
      (same : AgreeAt μ π i k) (v R ρ δ) : holds v R ρ a δ μ ↔ holds v R ρ a δ π := by
    cases a with
    | motive j xs =>
      simp only [Ty.arityOk,decide_eq_true_eq] at valid
      exact Iff.of_eq (same j _ (by simpa using valid))
    | family p xs => exact Iff.of_eq (congrArg (R p) (arity_args xs valid same v R ρ δ))
    | pi _ b | allTy b =>
      simp only [holds]
      exact forall_congr' fun _ => arity_holds b valid same ..
    | allMotive _ b =>
      simp only [holds]
      exact forall_congr' fun P => arity_holds b valid (same.push P) ..
    | arr _ a b | both a b =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
      simp only [holds,arity_holds a l same,arity_holds b r same]
    | neg a => exact not_congr (arity_holds a valid same ..)
    | _ => rfl
  termination_by structural a

  private theorem arity_args (xs : Args) {μ π i k} (valid : xs.arityOk i k)
      (same : AgreeAt μ π i k) (v R ρ δ) :
      arguments v R ρ δ μ xs = arguments v R ρ δ π xs := by
    cases xs with
    | nil => rfl
    | nat _ xs => rw [arguments,arguments,arity_args xs valid same]
    | ty a xs =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp valid
      simp only [arguments,arity_holds a l same,arity_args xs r same]
  termination_by structural xs
end

theorem arity_ext {b : Ty} {k} (valid : b.arityOk 0 k) {P Q : List Nat → Prop}
    (agree : ∀ xs, xs.length = k → (P xs ↔ Q xs)) (v R ρ δ μ) :
    holds v R ρ b δ (Core.cons P μ) ↔ holds v R ρ b δ (Core.cons Q μ) := by
  apply arity_holds b valid
  rintro (_|i) xs ok
  · exact propext (agree xs (ok rfl))
  · rfl

-- None is a stuck or nonarithmetic judgment. It cannot justify either
-- polarity. Both conjuncts must reduce before deciding their conjunction.
def truth : Ty → Option Bool
  | .lt x y => return decide ((← ground x) < (← ground y))
  | .ne x y => return decide ((← ground x) ≠ (← ground y))
  | .neg a => return !(← truth a)
  | .both a b => return (← truth a) && (← truth b)
  | _ => none

def arithmetic (a : Ty) : Bool := truth a == some true

theorem truth_ok {a : Ty} {b : Bool} (h : truth a = some b) (v R ρ) (δ : Props := v) (μ : Motives := noMotives) :
    holds v R ρ a δ μ ↔ b = true := by
  cases a with
  | lt x y | ne x y =>
    obtain ⟨m,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,hy,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [holds,ground_ok hx ρ,ground_ok hy ρ]
  | neg a =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [holds,truth_ok hx v R ρ δ μ]
  | both x y =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [holds,truth_ok hx v R ρ δ μ,truth_ok hy v R ρ δ μ]
  | _ => contradiction
termination_by structural a

theorem arithmetic_ok {a : Ty} (h : arithmetic a = true) (v R ρ)
    (δ : Props := v) (μ : Motives := noMotives) : holds v R ρ a δ μ :=
  (truth_ok (eq_of_beq h : truth a = some true) v R ρ δ μ).mpr rfl


def check (Γ : List Ty) (goal : Ty) : Proof → Bool
  | .localVar i => decide (Γ[i]? = some goal)
  | .base e =>
    match goal with
    | .base a => Quantitative.closed a e
    | _ => false
  | .natural _ => decide (goal = .base .nat)
  | .decide => arithmetic goal
  | .lam q body =>
    match goal with
    | .arr p a b => decide (q = p) && check (a::Γ) b body
    | _ => false
  | .app q a f x => check Γ (arrow q a goal) f && check Γ a x
  | .intro q body =>
    match goal with
    | .pi p b => decide (q = p) && check (Γ.map weaken) b body
    | _ => false
  | .introTy body =>
    match goal with
    | .allTy b => check (Γ.map weakenTy) b body
    | _ => false
  | .introMotive body =>
    match goal with
    | .allMotive _ b => check (Γ.map weakenMotive) b body
    | _ => false
  | .atMotive k b p f =>
    decide (goal = normal (instMotive b p)) && b.arityOk 0 k && check Γ (.allMotive k b) f
  | .atTy b a f => decide (goal = normal (instTy b a)) && check Γ (.allTy b) f
  | .atNat q b f x => decide (goal = normal (inst b x)) && check Γ (.pi q b) f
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
  | .cases a b s l r => check Γ (either a b) s &&
      check Γ (arrow .one a goal) l && check Γ (arrow .one b goal) r
  | .counter q x n =>
    match goal with
    | .neg (.pi p b) => decide (q = p) && check Γ (.neg (inst b x)) n
    | _ => false
  | .unpack q b p k => check Γ (.neg (.pi q b)) p &&
      check Γ (.pi q (.arr .one (.neg b) (weaken goal))) k
  | .cut a x n => decide (goal = .base .void) && check Γ a x && check Γ (.neg a) n
  | .double x =>
    match goal with
    | .neg (.neg a) => check Γ a x
    | _ => false
  | .cancel x => check Γ (.neg (.neg goal)) x
  | .convert source x => decide (normal source = normal goal) && check Γ source x

-- Unlike the proposition denoted by a product, its normal form retains
-- the binder quantity, even when a natural arrow becomes a product.
theorem convert_product {Γ p q a b n} :
    check Γ (.neg (.pi q b)) (.convert (.neg (.pi p a)) n) = true ↔
      p = q ∧ normal a = normal b ∧ check Γ (.neg (.pi p a)) n = true := by
  simp only [check,normal,Bool.and_eq_true,decide_eq_true_eq,Ty.neg.injEq,
    Ty.pi.injEq,and_assoc]

theorem arrow_product {p q a b c} :
    normal (.arr p a b) = normal (.pi q c) ↔
      normal a = .base .nat ∧ p = q ∧ weaken (normal b) = normal c := by
  by_cases nat : normal a = .base .nat <;> simp [normal,arrow,nat]

def Valid (v R ρ) (Γ : List Ty) (δ : Props := v) (μ : Motives := noMotives) :=
  ∀ a ∈ Γ, holds v R ρ a δ μ

theorem lift_env {v R ρ Γ δ μ} (h : Valid v R ρ Γ δ μ) (n : Nat) :
    Valid v R (Core.cons n ρ) (Γ.map weaken) δ μ := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (weakening v R ρ n a δ μ).mpr (h a ha)

theorem lift_type {v R ρ Γ δ μ} (h : Valid v R ρ Γ δ μ) (P : Prop) :
    Valid v R ρ (Γ.map weakenTy) (Core.cons P δ) μ := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (weakening_ty v R ρ δ P a μ).mpr (h a ha)

theorem lift_motive {v R ρ Γ δ μ} (h : Valid v R ρ Γ δ μ) (P : List Nat → Prop) :
    Valid v R ρ (Γ.map weakenMotive) δ (Core.cons P μ) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (weakening_motive v R ρ δ μ P a).mpr (h a ha)

theorem soundIn {Γ goal e} (ok : check Γ goal e = true)
    (v R ρ δ μ) (env : Valid v R ρ Γ δ μ) : holds v R ρ goal δ μ := by
  induction e generalizing Γ goal ρ δ μ with
  | localVar i =>
    have hit : Γ[i]? = some goal := of_decide_eq_true ok
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    exact env _ (List.getElem_mem h)
  | base e =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact (Quantitative.derives ok).sound v (by simp [Core.Valid])
    · contradiction
  | natural x =>
    have eq : goal = .base .nat := of_decide_eq_true ok
    rw [eq]; trivial
  | decide => exact arithmetic_ok ok v R ρ δ μ
  | lam _ _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,body⟩ := Bool.and_eq_true_iff.mp ok
      intro x
      apply ih body ρ δ μ
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact x
      · exact env t mem
    · contradiction
  | app q a _ _ f x =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact (arrow_ok v R ρ δ q a goal μ).mp (f left ρ δ μ env) (x right ρ δ μ env)
  | intro _ _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,body⟩ := Bool.and_eq_true_iff.mp ok
      intro n
      exact ih body _ δ μ (lift_env env n)
    · contradiction
  | introTy _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · intro P
      exact ih ok ρ _ μ (lift_type env P)
    · contradiction
  | introMotive _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · intro P
      exact ih ok ρ δ _ (lift_motive env P)
    · contradiction
  | atMotive _ b p _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1.1,normal_ok v R ρ δ _ μ,instantiate_motive]
    exact ih ok.2 ρ δ μ env (motiveValue v R ρ δ μ (fun _ => p))
  | atTy b a _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,normal_ok v R ρ δ _ μ,instantiate_ty v R ρ δ b a μ]
    exact ih ok.2 ρ δ μ env (holds v R ρ a δ μ)
  | atNat _ b _ x ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,normal_ok v R ρ δ _ μ,instantiate v R ρ b x δ μ]
    exact ih ok.2 ρ δ μ env (eval ρ x)
  | pair _ _ x y =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨x l ρ δ μ env,y r ρ δ μ env⟩
    · contradiction
  | fst _ _ p => exact (p ok ρ δ μ env).1
  | snd _ _ p => exact (p ok ρ δ μ env).2
  | inl _ ih | inr _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · intro bad
      first | exact bad.1 (ih ok ρ δ μ env) | exact bad.2 (ih ok ρ δ μ env)
    · contradiction
  | cases a b _ _ _ s l r =>
    simp only [check,Bool.and_eq_true] at ok
    apply Classical.byContradiction
    intro bad
    have left := (arrow_ok v R ρ δ .one a goal μ).mp (l ok.1.2 ρ δ μ env)
    have right := (arrow_ok v R ρ δ .one b goal μ).mp (r ok.2 ρ δ μ env)
    exact s ok.1.1 ρ δ μ env ⟨fun x => bad (left x),fun x => bad (right x)⟩
  | counter q x _ neg =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,n⟩ := Bool.and_eq_true_iff.mp ok
      intro all
      apply neg n ρ δ μ env
      rw [instantiate v R ρ _ _ δ μ]
      exact all (eval ρ x)
    · contradiction
  | unpack _ _ _ _ p k =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    apply Classical.byContradiction
    intro bad
    apply p left ρ δ μ env
    intro n
    apply Classical.byContradiction
    intro neg
    exact bad ((weakening v R ρ n goal δ μ).mp (k right ρ δ μ env n neg))
  | cut _ _ _ x n =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact False.elim (n ok.2 ρ δ μ env (x ok.1.2 ρ δ μ env))
  | double _ x =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact fun h => h (x ok ρ δ μ env)
    · contradiction
  | cancel _ x => exact Classical.byContradiction (x ok ρ δ μ env)
  | convert source _ ih =>
    obtain ⟨same,typed⟩ := Bool.and_eq_true_iff.mp ok
    exact (conversion (of_decide_eq_true same) v R ρ δ μ).mp (ih typed ρ δ μ env)

theorem soundAt {Γ goal e} (ok : check Γ goal e = true)
    (v R ρ δ) (env : Valid v R ρ Γ δ) : holds v R ρ goal δ :=
  soundIn ok v R ρ δ noMotives env

theorem sound {Γ goal e} (ok : check Γ goal e = true)
    (v R ρ) (env : Valid v R ρ Γ) : holds v R ρ goal :=
  soundAt ok v R ρ v env

theorem rejects_void (e : Proof) : check [] (.base .void) e = false := by
  cases h : check [] (.base .void) e with
  | false => rfl
  | true => exact False.elim (sound h (fun _ => False) (fun _ _ => False) (fun _ => 0)
      (by simp [Valid]) False)

#print axioms arity_renAll
#print axioms arity_normal
#print axioms arity_ext
#print axioms arithmetic_ok
#print axioms convert_product
#print axioms arrow_product
#print axioms soundIn
#print axioms soundAt
#print axioms sound
#print axioms rejects_void
end No.Index
