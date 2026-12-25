import Find

/- A claim is supplied independently of the evidence. A named witness
   need only lie in the interval and refute the stated instance. -/
namespace No.Index
open No.Kernel (Grade)

structure Query where
  name : String
  grade : Grade
  body : Ty
  bound : Nat

structure Answer where
  name : String
  witness : Nat

def accept (q : Query) (a : Answer) : Bool :=
  decide (a.name = q.name ∧ a.witness ≤ q.bound) &&
    verify [] (.neg (.pi q.grade q.body)) (.counter q.grade (.lit a.witness) .decide)

theorem accept_sound {q a} (h : accept q a = true) :
    a.name = q.name ∧ a.witness ≤ q.bound ∧
    ∀ v R ρ, ¬ holds v R (Core.cons a.witness ρ) q.body := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,refutes_fiber h.2⟩

theorem accept_iff {q a} :
    accept q a = true ↔
    a.name = q.name ∧ a.witness ≤ q.bound ∧ q.body.fits 1 = true ∧
      instanceAt q.body a.witness = some false := by
  obtain ⟨name,grade,body,bound⟩ := q
  obtain ⟨label,w⟩ := a
  unfold instanceAt
  cases grade <;> cases h : truth (inst body (.lit w)) with
  | none =>
    simp [accept,verify,check,arithmetic,Ty.fits,Ty.fitsAt,Ty.fitsIn,
      Proof.fits,Proof.fitsAt,Proof.fitsIn,Ix.fits,truth,h]
  | some b =>
    cases b <;> simp [accept,verify,check,arithmetic,Ty.fits,Ty.fitsAt,Ty.fitsIn,
      Proof.fits,Proof.fitsAt,Proof.fitsIn,Ix.fits,truth,h,
      Proof.flow,Ix.flow,Quantitative.arg,Usage.run,and_assoc]

theorem accepts_first {q : Query} {n} (scopedBody : q.body.fits 1 = true)
    (found : find q.body q.bound = .found n) : accept q ⟨q.name,n⟩ = true := by
  obtain ⟨_,hi,hit,_⟩ := first.mp found
  exact accept_iff.mpr ⟨rfl, by simp only; omega, scopedBody,hit⟩

theorem no_answer {q : Query} (done : find q.body q.bound = .exhausted) (a : Answer) :
    accept q a = false := by
  cases eq : accept q a with
  | false => rfl
  | true =>
    obtain ⟨_,le,_,hit⟩ := accept_iff.mp eq
    have yes := through.mp done a.witness (by omega) (by omega)
    rw [hit] at yes
    contradiction

#print axioms accept_sound
#print axioms accept_iff
#print axioms accepts_first
#print axioms no_answer
end No.Index
