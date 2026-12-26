import ResidualCore
import SourceText

/- Connect the scalar source reader to the residual run. The shared
   run theorems in ResidualCore depend only on the decoded plan. -/
namespace No.ResidualRun
open Record SingleRun WireOpening

variable {Ω : Type} {out : Ω → Bool} {s : List Ω} {A n : Nat}

/-- The compiled plan keeps the original inputs followed by comparison
    scratch cells. The source and annotation checks refer to the original
    plan. A false grounded query rules out every checked scratch suffix. -/
theorem compiled {source planText inputs d xs scratch}
    (decoded : SourceText.problemWith source planText inputs = some d)
    (certified : Source.certified d.query d.plan d.formula = true)
    (ready : prepare d.plan d.inputs = some xs) (positive : 0 < d.plan.width)
    (r : Fixed (Compare.compile d.plan)) (same : r.inputs = inputs ++ scratch)
    (wrong : ¬∀ v R, Source.statement d.query (values xs) v R)
    (room : 0 < 2^253 - 1 - 5*n)
    (game : Run n (Boundary.residuals (Compare.compile d.plan)) (values r.words) out A s) :
    Bound n A (divisorCap (plan (Compare.compile d.plan))) out s := by
  apply fixed r _ room game
  rw [same,← SourceText.problemWith_inputs decoded]
  cases h : check (Compare.compile d.plan) (d.inputs ++ scratch) with
  | false => rfl
  | true =>
    have accepted := ((Compare.compile_iff ready positive scratch).mp h).1
    exact False.elim (wrong fun v R => ((Source.exact certified ready v R).mp accepted).2)

#print axioms compiled
end No.ResidualRun
