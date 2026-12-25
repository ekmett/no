import Totality

/- The resource projection of 'of' evidence in the two STLC signatures.
   Each object assumption introduces the pair x : tm and h : of x A.
   Constructor heads are closed. Omitted parameters are erased. -/
namespace No.Stlc.Hoas
open No.Usage No.Levels No.Quantitative
open No.Kernel (Grade)

def blocks (q : Grade) : Context → List Grade
  | [] => []
  | _::Γ => q :: .zero :: blocks q Γ

def evidence (q : Grade) {Γ m a} : Of Γ m a → Steps
  | .hyp (i:=i) _ => .ref (i*2)
  | .lit => .skip
  | .lam d => argument q (.lam .zero (.lam q (evidence q d)))
  | .app f x => .seq (argument q (evidence q f)) (argument q (evidence q x))

theorem position {Γ : Context} {i} (h : i < Γ.length) (q) :
    (blocks q Γ)[i*2]? = some q ∧ (blocks q Γ)[i*2+1]? = some .zero := by
  induction Γ generalizing i with
  | nil => simp at h
  | cons _ Γ ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      simpa [blocks,Nat.succ_mul,Nat.add_assoc] using ih (i:=i) (by simpa using h)

theorem rank {Γ : Context} {i} (h : i < Γ.length) :
    ((blocks .one Γ).take (i*2)).countP Quantitative.linear = i := by
  induction Γ generalizing i with
  | nil => simp at h
  | cons _ Γ ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have e := ih (i:=i) (by simpa using h)
      simp [blocks,Nat.succ_mul,Quantitative.linear] at e ⊢
      exact e

theorem length_keys (Γ) : (keys (blocks .one Γ)).length = Γ.length := by
  induction Γ <;> simp_all [keys,blocks]

theorem compact_linear {Γ m a} (d : Of Γ m a) :
    compact (blocks .one Γ) (evidence .one d) = actions m := by
  induction d with
  | hyp h =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp only [evidence,compact,lookup,(position lt .one).1,rank lt,actions]
  | lit => rfl
  | lam _ ih => exact congrArg Flow.bind ih
  | app _ _ ih1 ih2 =>
    have eq := congr (congrArg Flow.seq ih1) ih2
    exact eq

theorem unlimited {Γ m a} (d : Of Γ m a) :
    run (compact (blocks .many Γ) (evidence .many d)) [] = some [] := by
  induction d with
  | hyp h =>
    have lt := (List.getElem?_eq_some_iff.mp h).choose
    simp only [evidence,compact,lookup,(position lt .many).1,run]
  | lit => rfl
  | @lam a Γ m b _ ih =>
    have ok : run (compact (.many :: .zero :: blocks .many Γ)
        (evidence .many _)) [] = some [] := ih
    simp [evidence,compact,argument,run,scope,ok]
  | app _ _ f x => simp [evidence,compact,argument,run,f,x]

def liveSet (Γ : Context) := live (keys (blocks .one Γ))

theorem residual {Γ m a} (d : Of Γ m a) {s : Env} (fit : s.length ≤ Γ.length) :
    exec (blocks .one Γ) (evidence .one d) (liveSet Γ s) =
    (run (actions m) s).map (liveSet Γ) := by
  unfold liveSet
  rw [same _ _ _ (by rwa [length_keys]),compact_linear]

-- No closed-world assumption: input and output may both refer to
-- ambient variables. Every unused level must remain available.
theorem verified {Γ m v a s r} (e : Eval m v) (d : Of Γ m a)
    (fit : List.length s ≤ Γ.length)
    (start : exec (blocks .one Γ) (evidence .one d) (liveSet Γ s) = some r) :
    ∃ out : Of Γ v a,
      Totality.run Schedule.rules (Schedule.rank (Schedule.goal e d) + 1)
        (Schedule.goal e d) = some out ∧ Pres e d out ∧
      exec (blocks .one Γ) (evidence .one out) (liveSet Γ s) = some r := by
  obtain ⟨out,execution,claim⟩ := Schedule.complete (Schedule.goal e d)
  change Of Γ v a at out
  refine ⟨out,execution,claim,?_⟩
  rw [residual d fit] at start
  obtain ⟨after,ok,rfl⟩ := Option.map_eq_some_iff.mp start
  rw [residual out fit]
  have result := preserve_residual (s:=s) (r:=after) e d out (by rw [d.actions_eq]; exact ok)
  rw [out.actions_eq] at result
  rw [result]
  rfl

#print axioms position
#print axioms rank
#print axioms compact_linear
#print axioms unlimited
#print axioms verified
end No.Stlc.Hoas
