import Stlc
import Lexical

/- Connect the occurrence side condition of Stlc.lean to the executable
   checker. The resulting certificate describes the object term itself,
   independently of its LF encoding as an argument of 'of'. -/
namespace No.Stlc
open No.Core No.Usage No.Quantitative
open No.Kernel (Grade)

def Of.cert (q : Grade) {Γ t a} : Of Γ t a → Evidence
  | .hyp (i:=i) _ => .var i
  | .lit (n:=n) => .num n
  | .lam body => .lam (cert q body)
  | .app (a:=dom) f x => .app q (translate q dom) (cert q f) (cert q x)

theorem Of.erases {Γ t a} (d : Of Γ t a) (q : Grade) : erase (d.cert q) = t := by
  induction d <;> simp_all [cert,erase]

theorem Of.typed {Γ t a} (d : Of Γ t a) (q : Grade) :
    check (Γ.map (translate q)) (translate q a) (d.cert q) = true := by
  induction d with
  | hyp h => simp [cert,check,h]
  | lit => rfl
  | lam _ ih => exact ih
  | app _ _ f x => exact Bool.and_eq_true_iff.mpr ⟨f,x⟩

def actions : Term → Flow
  | .var i => .read i
  | .num _ => .skip
  | .app f x => .seq (actions f) (actions x)
  | .lam b => .bind (actions b)
  | _ => .blocked

private theorem slots (n : Nat) :
    (List.replicate n Grade.one).countP Quantitative.linear = n := by
  induction n <;> simp_all [List.replicate_succ,Quantitative.linear]

theorem Of.actions_eq {Γ t a} (d : Of Γ t a) :
    flow (List.replicate Γ.length .one) (translate .one a) (d.cert .one) = actions t := by
  induction d with
  | @hyp _ i _ h =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp [cert,flow,lookup,actions,lt,List.take_replicate,
      Nat.min_eq_left (Nat.le_of_lt lt),slots]
  | lit => rfl
  | lam _ ih => exact congrArg Flow.bind ih
  | app _ _ f x =>
    have both := congr (congrArg Flow.seq f) x
    exact both

theorem Of.path {Γ t a} (d : Of Γ t a) : Path (actions t) (uses t) := by
  induction d with
  | @hyp _ i _ _ =>
    have eq : uses (.var i) = (fun j => if j = i then 1 else 0) := by
      funext j; simp [uses,eq_comm]
    rw [eq]; exact .read
  | lit => exact .skip
  | lam _ ih => exact .bind ih
  | app _ _ f x => exact .seq f x

theorem Of.necessary {Γ t a s r} (d : Of Γ t a) (ok : run (actions t) s = some r) :
    Linear t := by
  induction d generalizing s r with
  | hyp | lit => trivial
  | app _ _ f x =>
    obtain ⟨_,l,h⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨f l,x h⟩
  | lam body ih =>
    have one := binder_once ok body.path
    obtain ⟨cs,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    cases cs with
    | nil => contradiction
    | cons b bs =>
      cases b
      · exact ⟨ih h,one⟩
      · contradiction

theorem Of.sufficient {Γ t a s} (d : Of Γ t a) (lin : Linear t)
    (available : ∀ i, uses t i ≤ units s i) : ∃ r, run (actions t) s = some r := by
  induction d generalizing s with
  | @hyp _ i _ _ =>
    have live : s[i]? = some true := by
      have h := available i
      simp [uses,units] at h
      split at h <;> simp_all
    exact ⟨s.set i false,by simp [actions,run,live]⟩
  | lit => exact ⟨s,rfl⟩
  | app f _ l r =>
    simp only [uses] at available
    obtain ⟨next,first⟩ := l lin.1 (s:=s) (fun i => by have := available i; omega)
    have transfer := balance first f.path
    obtain ⟨out,second⟩ := r lin.2 (s:=next) (fun i => by
      have := available i; have := transfer i; omega)
    exact ⟨out,Option.bind_eq_some_iff.mpr ⟨next,first,second⟩⟩
  | lam body ih =>
    have one := lin.2
    obtain ⟨out,h⟩ := ih lin.1 (s:=true::s) (by
      intro i
      cases i with
      | zero => simp [one,units]
      | succ i => exact available i)
    have len := Levels.length_run h
    have gone := balance h body.path 0
    cases out with
    | nil => simp at len
    | cons b bs =>
      cases b with
      | false => exact ⟨bs,Option.bind_eq_some_iff.mpr ⟨_,h,rfl⟩⟩
      | true => simp [one,units] at gone


-- An open derivation can borrow precisely the slots it actually reads.
-- The result retains every other input, even when two premises compete.
theorem Of.open_iff {Γ t a} (d : Of Γ t a) (s : Env) :
    (∃ r, run (flow (List.replicate Γ.length .one) (translate .one a)
      (d.cert .one)) s = some r ∧ ∀ i, uses t i + units r i = units s i) ↔
    Linear t ∧ ∀ i, uses t i ≤ units s i := by
  rw [d.actions_eq]
  constructor
  · rintro ⟨r,ok,counts⟩
    exact ⟨d.necessary ok,fun i => by have := counts i; omega⟩
  · rintro ⟨lin,available⟩
    obtain ⟨r,ok⟩ := d.sufficient lin available
    exact ⟨r,ok,balance ok d.path⟩

theorem Of.linear_iff {t a} (d : Of [] t a) :
    Levels.accepts (translate .one a) (d.cert .one) = true ↔ Linear t := by
  have eq : flow [] (translate .one a) (d.cert .one) = actions t := d.actions_eq
  have typed : check [] (translate .one a) (d.cert .one) = true := d.typed _
  rw [Levels.accepts_eq]
  simp only [closed,verify,typed,eq,decide_eq_true_eq]
  change run (actions t) [] = some [] ↔ Linear t
  refine ⟨fun h => d.necessary h, fun h => ?_⟩
  have scope := (d.core .one).scoped
  obtain ⟨r,ok⟩ := d.sufficient h (s:=[]) (fun i => by
    rw [no_use (by simpa using Nat.le_trans scope (Nat.zero_le i) : loose t ≤ i)]
    exact Nat.zero_le _)
  have empty : r = [] := List.eq_nil_of_length_eq_zero (Levels.length_run ok)
  exact empty ▸ ok

theorem Of.unrestricted {Γ t a} (d : Of Γ t a) :
    run (flow (List.replicate Γ.length .many) (translate .many a) (d.cert .many)) [] = some [] := by
  induction d with
  | hyp h =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp [cert,flow,lookup,lt,run]
  | lit => rfl
  | lam _ ih => exact ih
  | app _ _ f x =>
    simp only [translate] at f
    simp only [cert,flow,arg,run,f,x,if_true,Option.bind_some]

theorem Of.accepted {t a} (d : Of [] t a) :
    Levels.accepts (translate .many a) (d.cert .many) = true := by
  have typed : check [] (translate .many a) (d.cert .many) = true := d.typed _
  have use : run (flow [] (translate .many a) (d.cert .many)) [] = some [] := d.unrestricted
  rw [Levels.accepts_eq]
  simp [closed,verify,typed,use]

theorem checked_preservation {m v a} (e : Eval m v) (d : Of [] m a)
    (checked : Levels.accepts (translate .one a) (d.cert .one) = true) :
    ∃ out, Pres e d out ∧ Levels.accepts (translate .one a) (out.cert .one) = true := by
  obtain ⟨out,p,l⟩ := total_linear e d (d.linear_iff.mp checked)
  exact ⟨out,p,out.linear_iff.mpr l⟩

private theorem ext {x y : Env} (len : x.length = y.length)
    (counts : ∀ i, units x i = units y i) : x = y := by
  apply List.ext_getElem len
  intro i hi hj
  have eq := counts i
  simp only [units,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at eq
  cases hx : x[i] <;> cases hy : y[i] <;> simp_all

-- For any supplied collection of live assumptions, including ones
-- reserved for later premises, the computed typing returns precisely
-- the incoming derivation's residual, slot for slot.
theorem preserve_residual {Γ m v a s r} (e : Eval m v) (d : Of Γ m a) (out : Of Γ v a)
    (ok : run (flow (List.replicate Γ.length .one) (translate .one a)
      (d.cert .one)) s = some r) :
    run (flow (List.replicate Γ.length .one) (translate .one a)
      (out.cert .one)) s = some r := by
  rw [d.actions_eq] at ok
  have before := balance ok d.path
  obtain ⟨lin,same⟩ := e.resources (d.necessary ok)
  obtain ⟨r',after⟩ := out.sufficient lin (s:=s) (fun i => by
    rw [same i]; have := before i; omega)
  have eq : r' = r := by
    refine ext ((Levels.length_run after).trans (Levels.length_run ok).symm) ?_
    intro i
    have used := balance after out.path i
    rw [same i] at used
    exact Nat.add_left_cancel (used.trans (before i).symm)
  rw [out.actions_eq,← eq]
  exact after

theorem output_checked {Γ m v a s r} (e : Eval m v) (d : Of Γ m a) (out : Of Γ v a)
    (ok : verify (Γ.map (translate .one)) (List.replicate Γ.length .one)
      (translate .one a) (d.cert .one) s = some r) :
    verify (Γ.map (translate .one)) (List.replicate Γ.length .one)
      (translate .one a) (out.cert .one) s = some r := by
  unfold verify at ok ⊢
  split at ok
  · rename_i valid
    rw [if_pos ⟨valid.1,valid.2.1,out.typed .one⟩]
    exact preserve_residual e d out ok
  · contradiction

theorem open_preservation {Γ m v a s r} (e : Eval m v) (d : Of Γ m a)
    (ok : verify (Γ.map (translate .one)) (List.replicate Γ.length .one)
      (translate .one a) (d.cert .one) s = some r) :
    ∃ out, Pres e d out ∧ verify (Γ.map (translate .one)) (List.replicate Γ.length .one)
      (translate .one a) (out.cert .one) s = some r := by
  exact ⟨(preserve e d).val,(preserve e d).property,output_checked e d _ ok⟩

-- (λz.z) (λx.f x) in the context [f : base → base, y : base].
-- Evaluation uses f and leaves y available to the next premise.
private def fnType := Tp.arr .base .base
private def closure := Term.lam (.app (.var 1) (.var 0))
private def program := Term.app (.lam (.var 0)) closure
private def typing : Of [fnType,.base] program fnType :=
  .app (a:=fnType) (.lam (.hyp rfl)) (.lam (.app (.hyp rfl) (.hyp rfl)))
private def evaluation : Eval program closure := .app .lam .lam .lam

example : verify ([fnType,.base].map (translate .one)) [.one,.one]
    (translate .one fnType) ((preserve evaluation typing).val.cert .one)
    [true,true] = some [false,true] := by decide

example : verify ([fnType,.base].map (translate .one)) [.one,.one]
    (translate .one fnType) ((preserve evaluation typing).val.cert .one)
    [false,true] = none := by decide

#print axioms open_preservation
#print axioms preserve_residual
#print axioms Of.erases
#print axioms Of.typed
#print axioms Of.accepted
#print axioms Of.open_iff
#print axioms Of.linear_iff
#print axioms checked_preservation
end No.Stlc
