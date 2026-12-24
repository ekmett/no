import Quantitative
import Judgment

/- End the arithmetic proof chain at the executable LF evidence check.
   Atomic decision evidence is closed, so its usage flow is empty. -/
namespace No.Certification

theorem decide_iff (w : Values) (p : Scalar.Formula) :
    Quantitative.closed (Scalar.claim w p) .decide = true ↔
    ∃ t, Core.Has [] t (Scalar.claim w p) := by
  constructor
  · exact fun h => ⟨_, Quantitative.derives h⟩
  · rintro ⟨t, typed⟩
    have evidence := Scalar.evidence (typed.sound (fun _ => False) (by simp [Core.Valid]))
    have arithmetic := (Core.arithmetic_iff _).1.mpr evidence
    simp [Quantitative.closed,Quantitative.verify,Core.check,arithmetic,Quantitative.flow,Usage.run]

theorem checked_iff {plan : Record.Plan} {p : Scalar.Formula} {inputs xs}
    (ready : Record.prepare plan inputs = some xs) (valid : Scalar.validate plan p = true) :
    Record.check plan inputs = true ↔
      Scalar.intermediates (Record.values xs) p ∧
      Quantitative.closed (Scalar.claim (Record.values xs) p) .decide = true := by
  rw [decide_iff, Scalar.validated_iff ready valid]

theorem frequent {plan : Record.Plan} {p : Scalar.Formula} {inputs xs qs}
    (ready : Record.prepare plan inputs = some xs)
    (valid : Scalar.validate plan p = true)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, SampledTrace.FrequentAt plan.gates (Record.values xs) q)
    (many : (Bridge.bits plan.width plan.gates - 1) / 253 < qs.length) :
    Quantitative.closed (Scalar.claim (Record.values xs) p) .decide = true := by
  obtain ⟨alloc,cover⟩ := (Scalar.validate_iff plan p).mp valid
  exact (decide_iff _ _).mpr ⟨_,Scalar.frequent_decide ready alloc cover sep large passes many⟩

example : Quantitative.closed (Judgment.triple 7 24 25) .decide = true := by decide
example : Quantitative.closed (Judgment.triple 15 20 25) .decide = true := by decide
example : Quantitative.closed (Judgment.triple 8 24 25) .decide = false := by decide
example : Quantitative.closed (Judgment.triple 24 7 25) .decide = false := by decide

#print axioms decide_iff
#print axioms checked_iff
#print axioms frequent
end No.Certification
