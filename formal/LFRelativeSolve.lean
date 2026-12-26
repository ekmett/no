import LFRelativeTape
import LFExactDispatch

/- Search only the layout already selected by the public source.
   The checked encoder for that layout supplies the private words. -/
namespace No.LFRelative
set_option autoImplicit false

inductive SolveFailure where
  | absent
  | exhausted
  deriving DecidableEq, Repr

def SolveFailure.message : SolveFailure → String
  | .absent => "no permitted relative LF application satisfies the linear usage constraints"
  | .exhausted => "relative LF application search budget exhausted"

namespace Target
variable {source path : String} (t : Target source path)

def solve (fuel : Nat := allowance) : Except SolveFailure (List Nat) :=
  match ExactCover.Dispatch.solve t.s.linear (layout t.bs) fuel with
  | .absent => .error .absent
  | .exhausted => .error .exhausted
  | .found p =>
    -- Select.complete guarantees that every successful pick encodes.
    match t.block.encode p with
    | some words => .ok words
    | none => .error .exhausted

#print axioms solve
end Target
end No.LFRelative
