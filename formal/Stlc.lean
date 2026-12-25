import Scope

/- A de Bruijn model of examples/stlc.no. The proof family is indexed by
   derivations, so its output gives both the result typing and the tree
   made by the preservation clauses and local hypotheses. The model
   assumes the fixed object signature below. It does not parse LF files. -/
namespace No.Stlc
open No.Core

inductive Tp where
  | base
  | arr (a b : Tp)

abbrev Context := List Tp

inductive Of : Context → Term → Tp → Type where
  | hyp : Γ[i]? = some a → Of Γ (.var i) a
  | lit : Of Γ (.num n) .base
  | lam : Of (a::Γ) t b → Of Γ (.lam t) (.arr a b)
  | app : Of Γ m (.arr a b) → Of Γ n a → Of Γ (.app m n) b

-- A local leaf records the input variable. Its result is determined by
-- the chosen destination map. The evaluation policy grants permission
-- for each such input, independently of the typing of the destinations.
inductive EvalAt (dest : Nat → Nat) : Term → Term → Type where
  | hyp : EvalAt dest (.var i) (.var (dest i))
  | lit : EvalAt dest (.num n) (.num n)
  | lam : EvalAt dest (.lam f) (.lam f)
  | app : EvalAt dest m (.lam f) → EvalAt dest n v → EvalAt dest (subst v f) w → EvalAt dest (.app m n) w

abbrev Eval := EvalAt id

def EvalAt.Licensed {dest} (allows : Nat → Prop) {m v} : EvalAt dest m v → Prop
  | .hyp (i:=i) => allows i
  | .lit | .lam => True
  | .app f x b => f.Licensed allows ∧ x.Licensed allows ∧ b.Licensed allows

theorem EvalAt.Licensed.mono {dest} {p q : Nat → Prop} {m v} {e : EvalAt dest m v}
    (ok : e.Licensed p) (incl : ∀ i, p i → q i) : e.Licensed q := by
  induction e with
  | hyp => exact incl _ ok
  | lit | lam => trivial
  | app _ _ _ f x b => exact ⟨f ok.1,x ok.2.1,b ok.2.2⟩

def TypedRoute (Γ : Context) (dest : Nat → Nat) :=
  ∀ i, Γ[i]? = Γ[dest i]?

theorem TypedRoute.id (Γ) : TypedRoute Γ _root_.id := fun _ => rfl

def translate (q : Kernel.Grade) : Tp → Ty
  | .base => .nat
  | .arr a b => .arr (translate q a) (translate q b) q

theorem Of.core {Γ t a} (d : Of Γ t a) (q : Kernel.Grade) :
    Has (Γ.map (translate q)) t (translate q a) := by
  induction d with
  | hyp h => exact .var (by simp [h])
  | lit => exact .num
  | lam _ ih => exact .lam ih
  | app _ _ f x => exact .app f x

-- Weakening and substitution on derivations implement applying the
-- hypothetical premise db to a value v and its derivation dv.
def Of.rename {Γ t a} (d : Of Γ t a) {Δ : Context} (σ : Nat → Nat)
    (ok : ∀ i, Γ[i]? = Δ[σ i]?) :
    Of Δ (walk (fun f i => .var (f i)) liftIndex σ t) a :=
  match d with
  | .hyp h => .hyp ((ok _).symm.trans h)
  | .lit => .lit
  | .lam body => by
    apply Of.lam
    apply body.rename
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ok i
  | .app f x => .app (f.rename σ ok) (x.rename σ ok)
termination_by structural d

def Of.replace {Γ t a} (d : Of Γ t a) {Δ : Context} (σ : Nat → Term)
    (ok : ∀ i a, Γ[i]? = some a → Of Δ (σ i) a) :
    Of Δ (walk (fun f i => f i) liftTerm σ t) a :=
  match d with
  | .hyp h => ok _ _ h
  | .lit => .lit
  | .lam body => by
    apply Of.lam
    apply body.replace
    intro i a h
    cases i with
    | zero => exact .hyp h
    | succ i => exact (ok i a h).rename Nat.succ (fun _ => rfl)
  | .app f x => .app (f.replace σ ok) (x.replace σ ok)
termination_by structural d

def Of.apply {Γ a b t v} (db : Of (a::Γ) t b) (dv : Of Γ v a) :
    Of Γ (subst v t) b := by
  unfold subst
  apply db.replace
  intro i c h
  cases i with
  | zero => simp at h; subst c; exact dv
  | succ i => exact .hyp h

inductive Pres {Γ : Context} {dest : Nat → Nat} :
    {m v : Term} → {a : Tp} → EvalAt dest m v → Of Γ m a → Of Γ v a → Prop where
  | hyp {i a} {h : Γ[i]? = some a} {k : Γ[dest i]? = some a} :
      Pres (.hyp (i:=i)) (.hyp h) (.hyp k)
  | lit : Pres (.lit (n:=n)) .lit .lit
  | lam : Pres .lam (.lam d) (.lam d)
  | app : Pres e1 d1 (.lam db) → Pres e2 d2 dv → Pres e3 (db.apply dv) dw →
      Pres (.app e1 e2 e3) (.app d1 d2) dw

def preserveAt {Γ dest m v} (e : EvalAt dest m v) {a} (d : Of Γ m a) (safe : TypedRoute Γ dest) :
    {out : Of Γ v a // Pres e d out} :=
  match e, d with
  | .hyp, .hyp hit => ⟨.hyp ((safe _).symm.trans hit),.hyp⟩
  | .lit, .lit => ⟨.lit, .lit⟩
  | .lam, .lam d => ⟨.lam d, .lam⟩
  | .app first second third, .app d1 d2 =>
    match preserveAt first d1 safe with
    | ⟨.lam db,pf⟩ =>
      let ⟨dv,pv⟩ := preserveAt second d2 safe
      let ⟨dw,pw⟩ := preserveAt third (db.apply dv) safe
      ⟨dw,.app pf pv pw⟩
termination_by structural e

def preserve {Γ m v} (e : Eval m v) {a} (d : Of Γ m a) :=
  preserveAt e d (TypedRoute.id Γ)

-- Every evaluation subcall sees the original context. For the last
-- call the preserved typing of the argument discharges the fresh
-- variable in the function body.
theorem EvalAt.scoped {Γ dest m v a} (e : EvalAt dest m v) (d : Of Γ m a) (safe : TypedRoute Γ dest) :
    e.Licensed (fun i => i < Γ.length) := by
  induction e generalizing Γ a with
  | hyp =>
    cases d with
    | hyp hit => exact (List.getElem?_eq_some_iff.mp hit).choose
  | lit | lam => trivial
  | app first second _ f x b =>
    cases d with
    | app fn arg =>
      refine ⟨f fn safe,x arg safe,?_⟩
      cases (preserveAt first fn safe).val with
      | lam body => exact b (body.apply (preserveAt second arg safe).val) safe

theorem EvalAt.closed {dest m v a} (e : EvalAt dest m v) (d : Of [] m a) :
    e.Licensed (fun _ => False) :=
  (e.scoped d (by simp [TypedRoute])).mono (fun _ h => Nat.not_lt_zero _ h)

theorem total {Γ m v a} (e : Eval m v) (d : Of Γ m a) :
    ∃ out, Pres e d out :=
  ⟨(preserve e d).val,(preserve e d).property⟩

-- In this fragment typing a literal uses no hypotheses, application
-- splits them, and each lambda must bind precisely one occurrence.
def uses : Term → Nat → Nat
  | .var i, j => if i = j then 1 else 0
  | .app m n, j => uses m j + uses n j
  | .lam m, j => uses m (j+1)
  | _, _ => 0

def Linear : Term → Prop
  | .var _ | .num _ => True
  | .lam m => Linear m ∧ uses m 0 = 1
  | .app m n => Linear m ∧ Linear n
  | _ => False

theorem no_use {t : Term} {i} (out : loose t ≤ i) : uses t i = 0 := by
  induction t generalizing i with
  | var j => simp [loose] at out; simp [uses]; omega
  | lam t ih => simp [loose] at out; exact ih (by omega)
  | app m n x y =>
    simp only [loose,Nat.max_le] at out
    simp [uses,x out.1,y out.2]
  | _ => rfl

abbrev rename (ρ : Nat → Nat) := walk (fun f i => .var (f i)) liftIndex ρ
abbrev replace (σ : Nat → Term) := walk (fun f i => f i) liftTerm σ

-- The count at the chosen level is pulled back by a renaming.
-- With k=0, the chosen level is fresh and has no preimage.
theorem rename_uses (t : Term) {ρ : Nat → Nat} {i j k : Nat}
    (h : ∀ n, uses (.var (ρ n)) i = uses (.var n) j * k) :
    uses (rename ρ t) i = uses t j * k := by
  induction t generalizing ρ i j with
  | var n => exact h n
  | app _ _ x y => simp only [rename,walk,uses,Nat.add_mul] at *; rw [x h,y h]
  | lam t ih =>
    apply ih (ρ:=liftIndex ρ) (i:=i+1) (j:=j+1)
    intro n
    cases n with
    | zero => simp [uses,liftIndex]
    | succ n => simpa [uses,liftIndex] using h n
  | _ => simp [uses,rename,walk]

theorem fresh_use (t : Term) (ρ : Nat → Nat) :
    uses (rename (liftIndex ρ) t) 0 = uses t 0 := by
  simpa using rename_uses t (ρ:=liftIndex ρ) (i:=0) (j:=0) (k:=1)
    (by intro n; cases n <;> simp [uses,liftIndex])

theorem shifted (t : Term) (i : Nat) : uses (shift t) (i+1) = uses t i := by
  simpa [shift,rename] using rename_uses t (ρ:=Nat.succ) (i:=i+1) (j:=i) (k:=1)
    (by simp [uses])

theorem shift_fresh (t : Term) : uses (shift t) 0 = 0 := by
  simpa [shift,rename] using rename_uses t (ρ:=Nat.succ) (i:=0) (j:=0) (k:=0)
    (by simp [uses])

-- Count one untouched variable j and add the demand transferred through
-- variable k. Both are shifted when crossing another lambda.
theorem replace_uses (t : Term) {σ : Nat → Term} {i j k n : Nat}
    (h : ∀ x, uses (σ x) i = uses (.var x) j + uses (.var x) k * n) :
    uses (replace σ t) i = uses t j + uses t k * n := by
  induction t generalizing σ i j k with
  | var x => exact h x
  | app _ _ l r =>
    simp only [replace,walk,uses,Nat.add_mul] at *
    rw [l h,r h]; omega
  | lam t ih =>
    apply ih (σ:=liftTerm σ) (i:=i+1) (j:=j+1) (k:=k+1)
    intro x
    cases x with
    | zero => simp [uses,liftTerm]
    | succ x => simpa [uses,liftTerm,shifted] using h x
  | _ => simp [uses,replace,walk]

theorem substitution_uses (t v : Term) (i : Nat) :
    uses (subst v t) i = uses t (i+1) + uses t 0 * uses v i := by
  unfold subst
  apply replace_uses
  intro x
  cases x <;> simp [uses]

theorem renamed_linear {t} (h : Linear t) (ρ : Nat → Nat) : Linear (rename ρ t) := by
  induction t generalizing ρ with
  | var | num => trivial
  | app _ _ l r => exact ⟨l h.1 _,r h.2 _⟩
  | lam t ih => exact ⟨ih h.1 _, (fresh_use t ρ).trans h.2⟩
  | _ => contradiction

theorem replaced_linear {t σ} (h : Linear t) (ok : ∀ i, Linear (σ i)) :
    Linear (replace σ t) := by
  induction t generalizing σ with
  | var i => exact ok i
  | num => trivial
  | app _ _ l r => exact ⟨l h.1 ok,r h.2 ok⟩
  | lam t ih =>
    have valid : ∀ i, Linear (liftTerm σ i) := by
      intro i
      cases i with
      | zero => trivial
      | succ i => exact renamed_linear (ok i) Nat.succ
    have fresh : uses (replace (liftTerm σ) t) 0 = uses t 0 := by
      simpa using replace_uses t (σ:=liftTerm σ) (i:=0) (j:=0) (k:=0) (n:=0)
        (by intro x; cases x <;> simp [liftTerm,uses,shift_fresh])
    exact ⟨ih h.1 valid,fresh.trans h.2⟩
  | _ => contradiction

theorem open_subst {t v} (body : Linear t) (arg : Linear v) : Linear (subst v t) := by
  unfold subst
  apply replaced_linear body
  intro i
  cases i with
  | zero => exact arg
  | succ => trivial

theorem EvalAt.linear {dest m v} (e : EvalAt dest m v) (h : Linear m) : Linear v := by
  induction e with
  | hyp => trivial
  | lit | lam => exact h
  | app _ _ _ first second third =>
    exact third (open_subst (first h.1).1 (second h.2))

-- Counts survive at every index whose sole preimage is itself.
-- Reusable hypotheses may redirect to each other at other indices.
theorem EvalAt.atIndex {dest m v} (e : EvalAt dest m v) (h : Linear m)
    (k : Nat) (same : ∀ i, dest i = k ↔ i = k) :
    uses v k = uses m k := by
  induction e with
  | hyp => simp [uses,same]
  | lit | lam => rfl
  | app ef ex _ first second third =>
    have linF := ef.linear h.1
    have linV := ex.linear h.2
    rw [third (open_subst linF.1 linV),substitution_uses,linF.2,Nat.one_mul,
      second h.2,uses,← first h.1]
    rfl

theorem EvalAt.resources {m v} (e : Eval m v) (h : Linear m) :
    Linear v ∧ ∀ i, uses v i = uses m i :=
  ⟨e.linear h,fun k => e.atIndex h k (fun _ => Iff.rfl)⟩

theorem total_linear {Γ m v a} (e : Eval m v) (d : Of Γ m a) (h : Linear m) :
    ∃ out, Pres e d out ∧ Linear v := by
  obtain ⟨out,p⟩ := total e d
  exact ⟨out,p,(e.resources h).1⟩

-- Preservation is functional on the two input derivations. This is
-- stronger than uniqueness of the result term of evaluation.
theorem Pres.functional {Γ dest m v a} {e : EvalAt dest m v} {d : Of Γ m a}
    {x y : Of Γ v a} (p : Pres e d x) (q : Pres e d y) : x = y := by
  induction p with
  | hyp | lit | lam => cases q; rfl
  | app _ _ _ ih1 ih2 ih3 =>
    cases q with
    | app f u b =>
      cases Of.lam.inj (ih1 f)
      cases ih2 u
      exact ih3 b

-- Determinism concerns the result syntax, independently of typing.
theorem unique {dest m v w} (e : EvalAt dest m v) (other : EvalAt dest m w) : v = w := by
  induction e generalizing w with
  | hyp | lit | lam => cases other; rfl
  | app _ _ _ first second third =>
    cases other with
    | app a b c =>
      cases Term.lam.inj (first a)
      cases second b
      exact third c

#print axioms EvalAt.Licensed.mono
#print axioms EvalAt.scoped
#print axioms EvalAt.closed
#print axioms Pres.functional
#print axioms unique
#print axioms total_linear
#print axioms total
#print axioms substitution_uses
#print axioms open_subst
#print axioms EvalAt.linear
#print axioms EvalAt.atIndex
#print axioms EvalAt.resources
end No.Stlc
