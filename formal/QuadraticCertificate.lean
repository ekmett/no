import SpanRows
import ComputedSupport

/- The checker reads a polynomial row and its proposed runs. Rank
   direction depends on the displayed fields. Validation checks every
   field of the original application, including its hidden inputs. -/
namespace No.AffineLine
open SpanRows RankedRuns

structure Line where
  runs : List Span
  fields : Row
  reverse : Bool

-- Constant slots cannot be the first difference. Stop at the first
-- nonconstant visible one, regardless of its position in the heap.
def direction : List Poly → Option Bool
  | [] => none
  | p :: ps =>
    if p.y ≠ 0 then none
    else if p.x = 0 then direction ps else some (decide (p.x < 0))

def Line.image (p : Line) (vs : Array Int) :=
  ∃ x ∈ RankedRuns.values p.runs, SpanRows.values p.fields x = vs

end No.AffineLine

namespace No.QuadraticProfiles
open SignedText
open AffineLine (Line)
open SpanRows (values validates_ok)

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

#print axioms certified
end No.QuadraticProfiles

namespace No.QuadraticRanks
open SignedText
open AffineLine (Line)
open QuadraticProfiles (validates)

private instance (rs) : Decidable (RankedRuns.Normal rs) := by
  unfold RankedRuns.Normal
  infer_instance

def certify (d : Application) (runs : List RankedRuns.Span) (fs : SpanRows.Row) :
    Option Line := do
  guard (d.args.size = fs.size ∧ RankedRuns.Normal runs)
  let rev ← AffineLine.direction (AnswerSupport.select (AnswerSupport.display d) fs.toList)
  let p := AffineLine.Line.mk runs fs rev
  guard (validates d p)
  return p

structure Checked (d : Application) (p : Line) : Prop where
  normal : RankedRuns.Normal p.runs
  oriented : AffineLine.direction (AnswerSupport.select (AnswerSupport.display d) p.fields.toList) =
    some p.reverse
  spans : validates d p = true

theorem certified {d runs fs p} (ok : certify d runs fs = some p) :
    p.runs = runs ∧ p.fields = fs ∧ Checked d p := by
  simp only [certify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,guard] at ok
  obtain ⟨_,valid,rev,way,_,pass,rfl⟩ := ok
  refine ⟨rfl,rfl,?_,way,?_⟩
  · split at valid
    · next h => exact h.2
    · contradiction
  · split at pass <;> first | assumption | contradiction

variable {src : String} {all : Bool} {d : Application} {p : Line}

theorem source (parsed : Application.parse src all = some d) (ok : Checked d p)
    {vs} (member : p.image vs) : d.Realizes vs := by
  obtain ⟨_,mem,rfl⟩ := member
  exact QuadraticProfiles.certified parsed ok.spans mem

#print axioms certified
#print axioms source
end No.QuadraticRanks
