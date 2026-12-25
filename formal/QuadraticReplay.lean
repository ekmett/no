import QuadraticProfiles
import ComputedReplay

/- One schedule across several nonlinear fields. Preserve public
   positions, private input order and all extra literal visits. -/
namespace No.QuadraticProfiles
open SignedText SpanRows
open AffineLine (Line)
open CellProfiles (shape)

def cells (d : Application) (p : Line) (extra : Row) : List Cell :=
  (p.fields.toList.take d.arity).map (·,false) ++
  (p.fields.toList.drop d.arity).map (·,true) ++ extra.toList.map (·,false)

private theorem sign {f input x y} (h : observe f input x = observe f input y) :
    0 ≤ SpanCheck.eval f x ↔ 0 ≤ SpanCheck.eval f y := by
  have neg : SpanCheck.eval f x < 0 ↔ SpanCheck.eval f y < 0 := by
    simpa only [observe,shape,Function.comp_apply,decide_eq_decide] using congrArg Prod.fst h
  omega

theorem preserves {d p extra x y}
    (same : ∀ c ∈ cells d p extra, observe c.1 c.2 x = observe c.1 c.2 y) :
    ComputedLine.profile d p extra x = ComputedLine.profile d p extra y := by
  rw [ComputedLine.profile_iff]
  simp only [cells,List.forall_mem_append,List.forall_mem_map] at same
  constructor
  · intro f h
    rcases Array.mem_append.mp h with row | more
    · have slot : f ∈ p.fields.toList.take d.arity ++ p.fields.toList.drop d.arity := by
        simpa using row
      rcases List.mem_append.mp slot with shown | hidden
      · exact sign (same.1.1 f shown)
      · exact sign (same.1.2 f hidden)
    · exact sign (same.2 f (Array.mem_toList_iff.mpr more))
  · exact fun f h => congrArg Prod.snd (same.1.2 f h)

theorem coverage {p : Line} {x} (normal : RankedRuns.Normal p.runs)
    (legal : x ∈ RankedRuns.values p.runs) (d extra) :
    ∃ y ∈ probes p.runs (cells d p extra), y ≤ x ∧
      ComputedLine.profile d p extra x = ComputedLine.profile d p extra y := by
  obtain ⟨y,test,before,same⟩ := representative normal legal (cells d p extra)
  exact ⟨y,test,before,preserves same⟩

theorem replay_iff {src all d p s b} (parsed : Application.parse src all = some d)
    (built : AnswerPhases.compile d s = some b) (normal : RankedRuns.Normal p.runs)
    (valid : ∀ x ∈ RankedRuns.values p.runs, d.Realizes (values p.fields x)) (limit) :
    (probes p.runs (cells d p #[])).all (fun x =>
      (ComputedReplay.replay d s limit (values p.fields x)).result.isSome) = true ↔
      ∀ x ∈ RankedRuns.values p.runs,
        (ComputedReplay.replay d s limit (values p.fields x)).result.isSome = true := by
  rw [List.all_eq_true]
  constructor
  · intro tested x legalX
    obtain ⟨y,hit,_,profile⟩ := coverage (p:=p) normal legalX d #[]
    have ok := tested _ hit
    have eq := ComputedReplay.paid_eq parsed built profile (valid x legalX)
      (valid y (legal hit)) limit
    cases a : ComputedReplay.replay d s limit (values p.fields x) <;>
      cases b : ComputedReplay.replay d s limit (values p.fields y) <;>
      simp [a,b,ComputedReplay.paid,ReplayTrace.Report.result] at ok eq ⊢
  · exact fun accepted x hit => accepted x (legal hit)

-- The certificate can be checked one span at a time. This gives
-- source validity on the supplied runs without enumerating them.
def validates (d : Application) (p : Line) :=
  p.runs.all fun span => SpanRows.validates span d.query p.fields

theorem certified {src all d p} (parsed : Application.parse src all = some d)
    (checks : validates d p = true) {x} (legal : x ∈ RankedRuns.values p.runs) :
    d.Realizes (values p.fields x) := by
  obtain ⟨s,member,live⟩ := (RankedRuns.mem_values ..).mp legal
  exact (Application.realizes_iff parsed).mp
    (validates_ok (List.all_eq_true.mp checks s member) live)

theorem text_iff {width source problem p s b}
    (src : SignedText.problem width source = some problem)
    (built : AnswerPhases.compile problem.call s = some b)
    (normal : RankedRuns.Normal p.runs)
    (checks : validates problem.call p = true) (limit) :
    (probes p.runs (cells problem.call p #[])).all (fun x =>
      (ComputedReplay.replay problem.call s limit (values p.fields x)).result.isSome) = true ↔
      ∀ x ∈ RankedRuns.values p.runs, (ComputedReplay.read problem.call s limit
        (certificate problem (values p.fields x))).result.isSome = true := by
  have parsed := (problem_ok src).1
  rw [replay_iff parsed built normal (fun _ h => certified parsed checks h)]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro mem
  rw [ComputedReplay.serialized src (certified parsed checks mem)]

-- The visible signs and both endpoint widths agree. Only the
-- interior maximum gives the second input a third digit.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> type = x y => lt 11 x & lt x 31 & " ++
    "not (ne y (int_mul x (sub 42 x))). %query p (int_add X 1) (int_add Y 341).")
    | return false
  let p : Line := ⟨[⟨12,30⟩],#[⟨1,0,0⟩,⟨42,-1,0⟩,⟨1,0,-1⟩,⟨42,-1,-341⟩],false⟩
  unless validates d p do return false
  if validates d {p with fields := p.fields.set! 3 ⟨42,-1,-340⟩} then return false
  let tests := probes p.runs (cells d p #[])
  let s : AnswerPhases.Shape := ⟨[],[],[],[],fun _ _ _ => []⟩
  let read := fun x => (ComputedReplay.replay d s 100 (values p.fields x)).result
  let some (_,low) := read 12 | return false
  let some (_,high) := read 30 | return false
  let some (_,peak) := read 21 | return false
  return low == high && peak == low + 1 && tests.contains 21 &&
    tests.any (fun x => (ComputedReplay.replay d s peak (values p.fields x)).result.isNone)

#print axioms preserves
#print axioms coverage
#print axioms replay_iff
#print axioms certified
#print axioms text_iff
end No.QuadraticProfiles
