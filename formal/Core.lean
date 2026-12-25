import Kernel

/- Impredicative propositional fragment, with independent de Bruijn
   indices for term variables and type variables. Type abstractions and
   applications are implicit in derivations. Arrows retain grades, but
   Has forgets resource restrictions. Quantitative.lean checks them. -/
namespace No.Core
open No.Kernel (Grade)

inductive Ty where
  | atom (i : Nat)
  | allTy (b : Ty)
  | nat
  | lt (x y : Nat)
  | ne (x y : Nat)
  | arr (a b : Ty) (q : Grade := .one)
  | both (a b : Ty)
  | neg (a : Ty)

open Ty

-- The empty type is the impredicative product over every object type.
abbrev Ty.void : Ty := allTy (atom 0)

def liftIndex (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => σ i + 1

def ren (σ : Nat → Nat) : Ty → Ty
  | atom i => atom (σ i)
  | arr a b q => arr (ren σ a) (ren σ b) q
  | both a b => both (ren σ a) (ren σ b)
  | neg a => neg (ren σ a)
  | allTy b => allTy (ren (liftIndex σ) b)
  | a => a

abbrev raiseTy := ren Nat.succ

def liftTy (σ : Nat → Ty) : Nat → Ty
  | 0 => atom 0
  | i+1 => raiseTy (σ i)

def replaceTy (σ : Nat → Ty) : Ty → Ty
  | atom i => σ i
  | arr a b q => arr (replaceTy σ a) (replaceTy σ b) q
  | both a b => both (replaceTy σ a) (replaceTy σ b)
  | neg a => neg (replaceTy σ a)
  | allTy b => allTy (replaceTy (liftTy σ) b)
  | a => a

def cons {α : Type} (x : α) (f : Nat → α) : Nat → α
  | 0 => x
  | i+1 => f i

def inst (b a : Ty) := replaceTy (cons a atom) b

private theorem ren_comp (a : Ty) (σ τ : Nat → Nat) :
    ren σ (ren τ a) = ren (σ ∘ τ) a := by
  induction a generalizing σ τ <;> simp_all [ren]
  congr 2
  funext i
  cases i <;> rfl

private theorem ren_raise (a : Ty) (σ : Nat → Nat) :
    ren (liftIndex σ) (raiseTy a) = raiseTy (ren σ a) := by
  simp only [raiseTy, ren_comp]
  rfl

private theorem ren_sub (a : Ty) (σ : Nat → Nat) (τ : Nat → Ty) :
    ren σ (replaceTy τ a) = replaceTy (ren σ ∘ τ) a := by
  induction a generalizing σ τ <;> simp_all [ren, replaceTy]
  congr 2
  funext i
  cases i with
  | zero => rfl
  | succ i => exact ren_raise (τ i) σ

private theorem sub_ren (a : Ty) (σ : Nat → Ty) (τ : Nat → Nat) :
    replaceTy σ (ren τ a) = replaceTy (σ ∘ τ) a := by
  induction a generalizing σ τ <;> simp_all [ren, replaceTy]
  congr 2
  funext i
  cases i <;> rfl

theorem sub_raise (a : Ty) (σ : Nat → Ty) :
    replaceTy (liftTy σ) (raiseTy a) = raiseTy (replaceTy σ a) := by
  simp only [raiseTy, sub_ren, ren_sub]
  rfl

private theorem sub_identity (a : Ty) : replaceTy atom a = a := by
  have idLift : liftTy atom = atom := by
    funext i
    cases i <;> rfl
  induction a <;> simp_all [replaceTy]

private theorem sub_comp (a : Ty) (σ τ : Nat → Ty) :
    replaceTy σ (replaceTy τ a) = replaceTy (replaceTy σ ∘ τ) a := by
  induction a generalizing σ τ <;> simp_all [replaceTy]
  congr 2
  funext i
  cases i with
  | zero => rfl
  | succ i => exact sub_raise (τ i) σ

theorem sub_inst (b a : Ty) (σ : Nat → Ty) :
    replaceTy σ (inst b a) = inst (replaceTy (liftTy σ) b) (replaceTy σ a) := by
  simp only [inst, sub_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change σ i = replaceTy (cons (replaceTy σ a) atom) (raiseTy (σ i))
    rw [raiseTy, sub_ren]
    exact (sub_identity (σ i)).symm

theorem inst_raise (a s : Ty) : inst (raiseTy a) s = a := by
  rw [inst, raiseTy, sub_ren]
  exact sub_identity a

def either (a b : Ty) := neg (both (neg a) (neg b))

inductive Term where
  | var (i : Nat)
  | num (n : Nat)
  | decide
  | lam (body : Term)
  | app (f arg : Term)
  | pair (x y : Term)
  | proj (left : Bool) (p : Term)
  | inj (left : Bool) (x : Term)
  | cases (s l r : Term)
  | counter (x n : Term)
  | unpack (s h : Term)
  | hide (n : Term)
  | cut (x n : Term)

inductive Conv : Ty → Ty → Prop where
  | refl : Conv a a
  | sym : Conv a b → Conv b a
  | trans : Conv a b → Conv b c → Conv a c
  | invol : Conv (neg (neg a)) a
  | allCong : Conv a b → Conv (allTy a) (allTy b)
  | negCong : Conv a b → Conv (neg a) (neg b)
  | bothCong : Conv a c → Conv b d → Conv (both a b) (both c d)
  | arrCong : Conv a c → Conv b d → Conv (arr a b q) (arr c d q)

theorem Conv.neg_iff {a b} : Conv (neg a) (neg b) ↔ Conv a b :=
  ⟨fun h => .trans (.sym .invol) (.trans (.negCong h) .invol), Conv.negCong⟩

inductive Decides : Ty → Prop where
  | ltYes : x < y → Decides (lt x y)
  | ltNo : y ≤ x → Decides (neg (lt x y))
  | neYes : x ≠ y → Decides (ne x y)
  | neNo : x = y → Decides (neg (ne x y))
  | pair : Decides a → Decides b → Decides (both a b)
  | left : Decides (neg a) → Decides (neg (both a b))
  | right : Decides (neg b) → Decides (neg (both a b))

abbrev Ctx := List Ty

inductive Has : Ctx → Term → Ty → Prop where
  | introTy : Has (Γ.map raiseTy) t b → Has Γ t (allTy b)
  | elimTy : Has Γ t (allTy b) → Has Γ t (inst b s)
  | hide : Has Γ n (neg (inst b s)) → Has Γ (.hide n) (neg (allTy b))
  -- The result c lives outside the hidden binder. Its occurrence inside
  -- the handler is weakened. There is no object type denoting the sort.
  | openTy : Has Γ p (neg (allTy b)) → Has Γ h (allTy (arr (neg b) (raiseTy c))) →
      Has Γ (.unpack p h) c
  | var : Γ[i]? = some a → Has Γ (.var i) a
  | num : Has Γ (.num x) nat
  | decide : Decides a → Has Γ .decide a
  | lam : Has (a :: Γ) t b → Has Γ (.lam t) (arr a b q)
  | app : Has Γ f (arr a b q) → Has Γ x a → Has Γ (.app f x) b
  | pair : Has Γ x a → Has Γ y b → Has Γ (.pair x y) (both a b)
  | fst : Has Γ p (both a b) → Has Γ (.proj true p) a
  | snd : Has Γ p (both a b) → Has Γ (.proj false p) b
  | inl : Has Γ x a → Has Γ (.inj true x) (either a b)
  | inr : Has Γ y b → Has Γ (.inj false y) (either a b)
  | cases : Has Γ s (either a b) → Has Γ l (arr a c) → Has Γ r (arr b c) →
      Has Γ (.cases s l r) c
  | counter : Has Γ x a → Has Γ n (neg b) → Has Γ (.counter x n) (neg (arr a b q))
  | unpack : Has Γ s (neg (arr a b q)) → Has Γ h (arr a (arr (neg b) c) q) →
      Has Γ (.unpack s h) c
  | cut : Has Γ x a → Has Γ n (neg a) → Has Γ (.cut x n) void
  | conv : Has Γ t a → Conv a b → Has Γ t b

-- This is a model, not an identification of terms with their truth values.
def holds (v : Nat → Prop) : Ty → Prop
  | atom i => v i
  | allTy b => ∀ P : Prop, holds (cons P v) b
  | nat => True
  | lt x y => x < y
  | ne x y => x ≠ y
  | arr a b _ => holds v a → holds v b
  | both a b => holds v a ∧ holds v b
  | neg a => ¬ holds v a

private theorem holds_ren (a : Ty) (v : Nat → Prop) (σ : Nat → Nat) :
    holds v (ren σ a) = holds (v ∘ σ) a := by
  induction a generalizing σ v <;> simp_all [ren, holds]
  apply forall_congr'
  intro p
  have eq : cons p v ∘ liftIndex σ = cons p (v ∘ σ) := by
    funext i
    cases i <;> rfl
  rw [eq]

private theorem holds_raise (a : Ty) (P : Prop) (v : Nat → Prop) :
    holds (cons P v) (raiseTy a) = holds v a := by
  rw [raiseTy, holds_ren]
  rfl

private theorem holds_sub (a : Ty) (v : Nat → Prop) (σ : Nat → Ty) :
    holds v (replaceTy σ a) = holds (holds v ∘ σ) a := by
  induction a generalizing v σ <;> simp_all [replaceTy, holds]
  apply forall_congr'
  intro p
  have eq : holds (cons p v) ∘ liftTy σ = cons p (holds v ∘ σ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact holds_raise (σ i) p v
  rw [eq]

private theorem holds_inst (b a : Ty) (v : Nat → Prop) :
    holds v (inst b a) = holds (cons (holds v a) v) b := by
  rw [inst, holds_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem Conv.substitute {a b} (h : Conv a b) (σ) :
    Conv (replaceTy σ a) (replaceTy σ b) := by
  induction h generalizing σ with
  | refl => exact .refl
  | sym _ i => exact .sym (i σ)
  | trans _ _ i j => exact .trans (i σ) (j σ)
  | invol => exact .invol
  | allCong _ i => exact .allCong (i (liftTy σ))
  | negCong _ i => exact .negCong (i σ)
  | bothCong _ _ i j => exact .bothCong (i σ) (j σ)
  | arrCong _ _ i j => exact .arrCong (i σ) (j σ)

theorem Conv.raise_iff {a b} : Conv (raiseTy a) (raiseTy b) ↔ Conv a b := by
  constructor
  · intro h
    have down := h.substitute (cons nat atom)
    simp only [raiseTy,sub_ren] at down
    change Conv (replaceTy atom a) (replaceTy atom b) at down
    simpa only [sub_identity] using down
  · intro h
    have eq : raiseTy = replaceTy (atom ∘ Nat.succ) := by
      funext t
      rw [← sub_ren, sub_identity]
    rw [eq]
    exact h.substitute _

theorem Has.substTy {Γ t a} (h : Has Γ t a) (σ) :
    Has (Γ.map (replaceTy σ)) t (replaceTy σ a) := by
  induction h generalizing σ with
  | var hit => exact .var (by simp [hit])
  | num => exact .num
  | decide d =>
    apply Has.decide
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
    apply Has.introTy
    simpa [List.map_map, Function.comp_def, sub_raise] using ih (liftTy σ)
  | elimTy _ ih =>
    rw [sub_inst]
    exact .elimTy (ih σ)
  | hide _ ih =>
    apply Has.hide (s := replaceTy σ _)
    simpa only [replaceTy, sub_inst] using ih σ
  | openTy _ _ s f =>
    refine .openTy (s σ) ?_
    simpa only [replaceTy, sub_raise] using f σ

theorem Has.weakenTy {Γ t a} (h : Has Γ t a) :
    Has (Γ.map raiseTy) t (raiseTy a) := by
  have eq : raiseTy = replaceTy (atom ∘ Nat.succ) := by
    funext b
    rw [← sub_ren, sub_identity]
  rw [eq]
  exact h.substTy _

theorem Conv.sound {a b} (h : Conv a b) (v) : holds v a ↔ holds v b := by
  induction h generalizing v <;> simp_all [holds]

theorem Decides.sound {a} (h : Decides a) (v) : holds v a := by
  induction h <;> simp_all [holds] <;> grind

def Valid (v : Nat → Prop) (Γ : Ctx) := ∀ (i : Nat) a, Γ[i]? = some a → holds v a

theorem Valid.push {v Γ a} (h : Valid v Γ) (ha : holds v a) : Valid v (a :: Γ) := by
  intro i b look
  cases i with
  | zero => simp at look; subst b; exact ha
  | succ i => exact h i b look

theorem Has.sound {Γ t a} (h : Has Γ t a) (v) (env : Valid v Γ) : holds v a := by
  induction h generalizing v with
  | introTy _ ih =>
    intro P
    apply ih (cons P v)
    intro i a hit
    rw [List.getElem?_map] at hit
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [holds_raise]
    exact env i x hx
  | elimTy _ ih =>
    rw [holds_inst]
    exact ih v env _
  | hide _ ih =>
    intro all
    apply ih v env
    rw [holds_inst]
    exact all _
  | openTy _ _ s f =>
    apply Classical.byContradiction
    intro nc
    apply s v env
    intro P
    apply Classical.byContradiction
    intro negative
    have hc := f v env P negative
    rw [holds_raise] at hc
    exact nc hc
  | var look => exact env _ _ look
  | num => trivial
  | decide ok => exact ok.sound v
  | lam _ ih => exact fun x => ih v (env.push x)
  | app _ _ f x => exact f v env (x v env)
  | pair _ _ x y => exact ⟨x v env, y v env⟩
  | fst _ p => exact (p v env).1
  | snd _ p => exact (p v env).2
  | inl _ x => exact fun h => h.1 (x v env)
  | inr _ y => exact fun h => h.2 (y v env)
  | cases _ _ _ s l r =>
    apply Classical.byContradiction
    intro nc
    exact s v env ⟨fun x => nc (l v env x), fun y => nc (r v env y)⟩
  | counter _ _ x n => exact fun f => n v env (f (x v env))
  | unpack _ _ s f =>
    apply Classical.byContradiction
    intro nc
    exact s v env (fun x => Classical.byContradiction fun n => nc (f v env x n))
  | cut _ _ x n => exact False.elim (n v env (x v env))
  | conv _ eq ih => exact (eq.sound v).mp (ih v env)

theorem no_closed_void (t : Term) : ¬ Has [] t void :=
  fun h => h.sound (fun _ => False) (by simp [Valid]) False

theorem no_closed_false_lt (t : Term) : ¬ Has [] t (lt 1 0) := by
  intro h
  have bad := h.sound (fun _ => False) (by simp [Valid])
  simp [holds] at bad

-- Complementary assumptions do yield a contradiction.
example (a : Ty) : Has [a, neg a] (.cut (.var 0) (.var 1)) void :=
  .cut (.var rfl) (.var rfl)

-- One traversal shared by renamings and simultaneous substitutions.
-- The binder in a handler is an ordinary lam.
def walk {ρ : Type} (read : ρ → Nat → Term) (up : ρ → ρ) (σ : ρ) : Term → Term
  | .var i => read σ i
  | .num n => .num n
  | .decide => .decide
  | .lam t => .lam (walk read up (up σ) t)
  | .app f x => .app (walk read up σ f) (walk read up σ x)
  | .pair x y => .pair (walk read up σ x) (walk read up σ y)
  | .proj l p => .proj l (walk read up σ p)
  | .inj l x => .inj l (walk read up σ x)
  | .cases s l r => .cases (walk read up σ s) (walk read up σ l) (walk read up σ r)
  | .counter x n => .counter (walk read up σ x) (walk read up σ n)
  | .unpack s h => .unpack (walk read up σ s) (walk read up σ h)
  | .hide n => .hide (walk read up σ n)
  | .cut x n => .cut (walk read up σ x) (walk read up σ n)

private theorem map_has {ρ : Type} (read : ρ → Nat → Term) (up : ρ → ρ)
    (OK : Ctx → Ctx → ρ → Prop)
    (lookup : ∀ {Γ Δ σ i a}, OK Γ Δ σ → Γ[i]? = some a → Has Δ (read σ i) a)
    (push : ∀ {Γ Δ σ a}, OK Γ Δ σ → OK (a :: Γ) (a :: Δ) (up σ))
    (pushTy : ∀ {Γ Δ σ}, OK Γ Δ σ → OK (Γ.map raiseTy) (Δ.map raiseTy) σ)
    {Γ Δ t a σ} (h : Has Γ t a) (ok : OK Γ Δ σ) : Has Δ (walk read up σ t) a := by
  induction h generalizing Δ σ with
  | introTy _ ih => exact .introTy (ih (pushTy ok))
  | elimTy _ ih => exact .elimTy (ih ok)
  | hide _ ih => exact .hide (ih ok)
  | openTy _ _ s f => exact .openTy (s ok) (f ok)
  | var hit => exact lookup ok hit
  | num => exact .num
  | decide d => exact .decide d
  | lam _ ih => exact .lam (ih (push ok))
  | app _ _ f x => exact .app (f ok) (x ok)
  | pair _ _ x y => exact .pair (x ok) (y ok)
  | fst _ p => exact .fst (p ok)
  | snd _ p => exact .snd (p ok)
  | inl _ x => exact .inl (x ok)
  | inr _ y => exact .inr (y ok)
  | cases _ _ _ s l r => exact .cases (s ok) (l ok) (r ok)
  | counter _ _ x n => exact .counter (x ok) (n ok)
  | unpack _ _ s f => exact .unpack (s ok) (f ok)
  | cut _ _ x n => exact .cut (x ok) (n ok)
  | conv _ eq ih => exact .conv (ih ok) eq

def shift := walk (fun σ i => .var (σ i)) liftIndex Nat.succ

theorem Has.weaken {Γ t a} (h : Has Γ t a) (b : Ty) : Has (b :: Γ) (shift t) a := by
  let OK := fun (Γ Δ : Ctx) (σ : Nat → Nat) => ∀ i, Γ[i]? = Δ[σ i]?
  refine map_has (fun σ i => .var (σ i)) liftIndex OK ?_ ?_ ?_ (Δ := b :: Γ) (σ := Nat.succ) h (fun _ => rfl)
  · intro Γ Δ σ i a ok hit
    exact .var ((ok i).symm.trans hit)
  · intro Γ Δ σ a ok i
    cases i with
    | zero => rfl
    | succ i => exact ok i
  · intro Γ Δ σ ok i
    simp [ok i]

def liftTerm (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => shift (σ i)

def subst (x : Term) := walk (fun σ i => σ i) liftTerm
  (fun i => match i with | 0 => x | j+1 => .var j)

theorem Has.subst {Γ t a b x} (body : Has (a :: Γ) t b) (arg : Has Γ x a) :
    Has Γ (No.Core.subst x t) b := by
  let OK := fun (Γ Δ : Ctx) (σ : Nat → Term) =>
    ∀ i c, Γ[i]? = some c → Has Δ (σ i) c
  unfold No.Core.subst
  refine map_has (fun σ i => σ i) liftTerm OK (fun ok hit => ok _ _ hit) ?_ ?_ body ?_
  · intro Γ Δ σ a ok i c hit
    cases i with
    | zero => exact .var hit
    | succ i => exact (ok i c hit).weaken a
  · intro Γ Δ σ ok i c hit
    rw [List.getElem?_map] at hit
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact (ok i x hx).weakenTy
  · intro i c hit
    cases i with
    | zero => simp at hit; subst c; exact arg
    | succ i => exact .var hit

/-- The principal reduction for a hidden type package, with the introduction
    and elimination premises explicit. Instantiating the handler restores
    exactly the outside result, regardless of the chosen type witness. -/
theorem unpack_hide {Γ b c s x h} (e : Has Γ x (neg (inst b s)))
    (k : Has Γ h (allTy (arr (neg b) (raiseTy c)))) :
    Has Γ (.unpack (.hide x) h) c ∧ Has Γ (.app h x) c := by
  refine ⟨.openTy (.hide e) k, ?_⟩
  have body := Has.elimTy (s := s) k
  have eq := inst_raise c s
  change Has Γ h (arr (neg (inst b s)) (inst (raiseTy c) s)) at body
  rw [eq] at body
  exact .app body e

-- Substitution under the inner lambda must not capture the argument.
example : subst (.var 0) (.lam (.var 1)) = .lam (.var 1) := rfl

-- C from the Hurkens regression supports a small projection to nat.
-- The type parameter is erased and the visible evidence is doubly negated.
example : Has [] (.unpack (.hide (.num 7)) (.lam (.var 0))) nat := by
  apply Has.openTy (b := neg nat)
  · apply Has.hide (s := nat)
    exact .conv .num (.sym .invol)
  · exact .introTy (.lam (.conv (.var rfl) .invol))

-- The hidden type really can occur in the package body.
example : Has [] (.hide .decide) (neg (allTy (atom 0))) := by
  apply Has.hide (s := lt 1 0)
  exact .decide (.ltNo (by decide))

-- Impredicative instantiation of polymorphic identity at its own type.
example : Has [] (.lam (.var 0))
    (arr (allTy (arr (atom 0) (atom 0))) (allTy (arr (atom 0) (atom 0)))) := by
  apply Has.elimTy (b := arr (atom 0) (atom 0)) (s := allTy (arr (atom 0) (atom 0)))
  exact .introTy (.lam (.var rfl))

#print axioms Has.substTy
#print axioms Has.weaken
#print axioms Has.subst
#print axioms unpack_hide
#print axioms Has.sound
#print axioms Conv.neg_iff
#print axioms no_closed_void
#print axioms no_closed_false_lt
end No.Core
