import Index

/- Explicit checking for mixed natural and type quantification. The logical judgment
   deliberately tolerates duplicated assumptions in erased arguments.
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

-- None is a stuck or nonarithmetic judgment. It cannot justify either
-- polarity. Both conjuncts must reduce before deciding their conjunction.
def truth : Ty → Option Bool
  | .lt x y => return decide ((← ground x) < (← ground y))
  | .ne x y => return decide ((← ground x) ≠ (← ground y))
  | .neg a => return !(← truth a)
  | .both a b => return (← truth a) && (← truth b)
  | _ => none

def arithmetic (a : Ty) : Bool := truth a == some true

theorem truth_ok {a : Ty} {b : Bool} (h : truth a = some b) (v R ρ) (δ : Props := v) :
    holds v R ρ a δ ↔ b = true := by
  cases a with
  | lt x y | ne x y =>
    obtain ⟨m,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,hy,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [holds,ground_ok hx ρ,ground_ok hy ρ]
  | neg a =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [holds,truth_ok hx v R ρ δ]
  | both x y =>
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [holds,truth_ok hx v R ρ δ,truth_ok hy v R ρ δ]
  | _ => contradiction
termination_by structural a

theorem arithmetic_ok {a : Ty} (h : arithmetic a = true) (v R ρ) (δ : Props := v) : holds v R ρ a δ :=
  (truth_ok (eq_of_beq h : truth a = some true) v R ρ δ).mpr rfl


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

def Valid (v R ρ) (Γ : List Ty) (δ : Props := v) := ∀ a ∈ Γ, holds v R ρ a δ

theorem lift_env {v R ρ Γ δ} (h : Valid v R ρ Γ δ) (n : Nat) :
    Valid v R (Core.cons n ρ) (Γ.map weaken) δ := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (weakening v R ρ n a δ).mpr (h a ha)

theorem lift_type {v R ρ Γ δ} (h : Valid v R ρ Γ δ) (P : Prop) :
    Valid v R ρ (Γ.map weakenTy) (Core.cons P δ) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (weakening_ty v R ρ δ P a).mpr (h a ha)

theorem soundAt {Γ goal e} (ok : check Γ goal e = true)
    (v R ρ δ) (env : Valid v R ρ Γ δ) : holds v R ρ goal δ := by
  induction e generalizing Γ goal ρ δ with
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
  | decide => exact arithmetic_ok ok v R ρ δ
  | lam _ _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,body⟩ := Bool.and_eq_true_iff.mp ok
      intro x
      apply ih body ρ δ
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact x
      · exact env t mem
    · contradiction
  | app q a _ _ f x =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact (arrow_ok v R ρ δ q a goal).mp (f left ρ δ env) (x right ρ δ env)
  | intro _ _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,body⟩ := Bool.and_eq_true_iff.mp ok
      intro n
      exact ih body _ δ (lift_env env n)
    · contradiction
  | introTy _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · intro P
      exact ih ok ρ _ (lift_type env P)
    · contradiction
  | atTy b a _ ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,normal_ok,instantiate_ty]
    exact ih ok.2 ρ δ env (holds v R ρ a δ)
  | atNat _ b _ x ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ok.1,normal_ok,instantiate v R ρ b x δ]
    exact ih ok.2 ρ δ env (eval ρ x)
  | pair _ _ x y =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨x l ρ δ env,y r ρ δ env⟩
    · contradiction
  | fst _ _ p => exact (p ok ρ δ env).1
  | snd _ _ p => exact (p ok ρ δ env).2
  | inl _ ih | inr _ ih =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · intro bad
      first | exact bad.1 (ih ok ρ δ env) | exact bad.2 (ih ok ρ δ env)
    · contradiction
  | cases a b _ _ _ s l r =>
    simp only [check,Bool.and_eq_true] at ok
    apply Classical.byContradiction
    intro bad
    have left := (arrow_ok v R ρ δ .one a goal).mp (l ok.1.2 ρ δ env)
    have right := (arrow_ok v R ρ δ .one b goal).mp (r ok.2 ρ δ env)
    exact s ok.1.1 ρ δ env ⟨fun x => bad (left x),fun x => bad (right x)⟩
  | counter q x _ neg =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · obtain ⟨_,n⟩ := Bool.and_eq_true_iff.mp ok
      intro all
      apply neg n ρ δ env
      rw [instantiate v R ρ _ _ δ]
      exact all (eval ρ x)
    · contradiction
  | unpack _ _ _ _ p k =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    apply Classical.byContradiction
    intro bad
    apply p left ρ δ env
    intro n
    apply Classical.byContradiction
    intro neg
    exact bad ((weakening v R ρ n goal δ).mp (k right ρ δ env n neg))
  | cut _ _ _ x n =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact False.elim (n ok.2 ρ δ env (x ok.1.2 ρ δ env))
  | double _ x =>
    rw [check.eq_def] at ok
    dsimp only at ok
    split at ok
    · exact fun h => h (x ok ρ δ env)
    · contradiction
  | cancel _ x => exact Classical.byContradiction (x ok ρ δ env)

theorem sound {Γ goal e} (ok : check Γ goal e = true)
    (v R ρ) (env : Valid v R ρ Γ) : holds v R ρ goal :=
  soundAt ok v R ρ v env

theorem rejects_void (e : Proof) : check [] (.base .void) e = false := by
  cases h : check [] (.base .void) e with
  | false => rfl
  | true => exact False.elim (sound h (fun _ => False) (fun _ _ => False) (fun _ => 0)
      (by simp [Valid]) False)

#print axioms arithmetic_ok
#print axioms soundAt
#print axioms sound
#print axioms rejects_void
end No.Index
