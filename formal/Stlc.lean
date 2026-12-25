import Scope

/- A de Bruijn model of examples/stlc.no. The proof family is indexed by
   derivations, so its output gives both the result typing and the tree
   made by the three preservation clauses. The model assumes the closed
   object signature below. It does not parse or translate LF files. -/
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

inductive Eval : Term → Term → Type where
  | lit : Eval (.num n) (.num n)
  | lam : Eval (.lam f) (.lam f)
  | app : Eval m (.lam f) → Eval n v → Eval (subst v f) w → Eval (.app m n) w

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

def Of.apply {a b t v} (db : Of [a] t b) (dv : Of [] v a) :
    Of [] (subst v t) b := by
  unfold subst
  apply db.replace
  intro i c h
  cases i with
  | zero => simp at h; subst c; exact dv
  | succ i => simp at h

inductive Pres : {m v : Term} → {a : Tp} → Eval m v → Of [] m a → Of [] v a → Prop where
  | lit : Pres (.lit (n:=n)) .lit .lit
  | lam : Pres .lam (.lam d) (.lam d)
  | app : Pres e1 d1 (.lam db) → Pres e2 d2 dv → Pres e3 (db.apply dv) dw →
      Pres (.app e1 e2 e3) (.app d1 d2) dw

def preserve {m v} (e : Eval m v) {a} (d : Of [] m a) :
    {out : Of [] v a // Pres e d out} :=
  match e, d with
  | .lit, .lit => ⟨.lit, .lit⟩
  | .lam, .lam d => ⟨.lam d, .lam⟩
  | .app first second third, .app d1 d2 =>
    match preserve first d1 with
    | ⟨.lam db,pf⟩ =>
      let ⟨dv,pv⟩ := preserve second d2
      let ⟨dw,pw⟩ := preserve third (db.apply dv)
      ⟨dw,.app pf pv pw⟩
termination_by structural e

theorem total {m v a} (e : Eval m v) (d : Of [] m a) :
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

private def Safe (σ : Nat → Term) (d : Nat) :=
  (∀ j, j < d → σ j = .var j) ∧
  (∀ j, d ≤ j → (∃ k, d ≤ k ∧ σ j = .var k) ∨ (Linear (σ j) ∧ loose (σ j) = 0))

private theorem Safe.lift {σ d} (h : Safe σ d) : Safe (liftTerm σ) (d+1) := by
  constructor
  · intro j hj
    cases j with
    | zero => rfl
    | succ j => rw [liftTerm,h.1 j (by omega)]; rfl
  · intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [liftTerm]
      rcases h.2 j (by omega) with ⟨k,lt,eq⟩ | ⟨lin,empty⟩
      · rw [eq]
        exact .inl ⟨k+1,by omega,rfl⟩
      · have stable : shift (σ j) = σ j :=
          rename_fixed (d:=0) (by intro i hi; omega) (by omega)
        rw [stable]
        exact .inr ⟨lin,empty⟩

private theorem transform {t σ d} (h : Linear t) (ok : Safe σ d) :
    let body := walk (fun f i => f i) liftTerm σ t
    Linear body ∧ ∀ i, i < d → uses body i = uses t i := by
  induction t generalizing σ d with
  | var j =>
    change Linear (σ j) ∧ ∀ i, i < d → uses (σ j) i = uses (.var j) i
    by_cases younger : j < d
    · rw [ok.1 j younger]
      exact ⟨trivial,fun _ _ => rfl⟩
    rcases ok.2 j (by omega) with ⟨k,lt,eq⟩ | ⟨lin,empty⟩
    · rw [eq]
      exact ⟨trivial,fun i hi => by simp [uses,show k ≠ i by omega,show j ≠ i by omega]⟩
    · refine ⟨lin,?_⟩
      intro i hi
      rw [no_use (by omega : loose (σ j) ≤ i)]
      simp [uses,show j ≠ i by omega]
  | num => exact ⟨trivial,fun _ _ => rfl⟩
  | app m n x y =>
    obtain ⟨left,right⟩ := (show Linear m ∧ Linear n from h)
    obtain ⟨a,ia⟩ := x left ok
    obtain ⟨b,ib⟩ := y right ok
    refine ⟨⟨a,b⟩,?_⟩
    intro i hi
    simp only [walk,uses,ia i hi,ib i hi]
  | lam m ih =>
    obtain ⟨body,one⟩ := (show Linear m ∧ uses m 0 = 1 from h)
    obtain ⟨valid,counts⟩ := ih body ok.lift
    exact ⟨⟨valid,(counts 0 (by omega)).trans one⟩,fun i hi => counts (i+1) (by omega)⟩
  | _ => contradiction

theorem substitution {t v} (body : Linear t) (arg : Linear v) (closed : loose v = 0) :
    Linear (subst v t) := by
  apply (transform (d:=0) body _).1
  constructor
  · intro i hi; omega
  · intro j _
    cases j with
    | zero => exact .inr ⟨arg,closed⟩
    | succ i => exact .inl ⟨i,Nat.zero_le _,rfl⟩

theorem linear {m v a} {e : Eval m v} {d : Of [] m a} {out : Of [] v a}
    (p : Pres e d out) (h : Linear m) : Linear v := by
  induction p with
  | lit | lam => exact h
  | @app _ _ _ _ _ _ _ _ _ _ _ dv _ _ _ _ _ _ first second third =>
    have df := first h.1
    have arg := second h.2
    exact third (substitution df.1 arg (Nat.eq_zero_of_le_zero (dv.core .one).scoped))

theorem total_linear {m v a} (e : Eval m v) (d : Of [] m a) (h : Linear m) :
    ∃ out, Pres e d out ∧ Linear v := by
  obtain ⟨out,p⟩ := total e d
  exact ⟨out,p,linear p h⟩

-- Determinism concerns the result syntax, independently of typing.
theorem unique {m v w} (e : Eval m v) (other : Eval m w) : v = w := by
  induction e generalizing w with
  | lit => cases other; rfl
  | lam => cases other; rfl
  | app _ _ _ first second third =>
    cases other with
    | app a b c =>
      cases Term.lam.inj (first a)
      cases second b
      exact third c

#print axioms unique
#print axioms total_linear
#print axioms total
#print axioms substitution
#print axioms linear
end No.Stlc
