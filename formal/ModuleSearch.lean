import ClassAssignment
import RefinedSourceSolve

/- One public target chooses the producer. An ordinary module plan
   still needs a graph, and a failed observation search stays failed. -/
namespace No.ModuleSearch
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
open RefinedSourceSolve (Failure)
variable {snap : Snapshot}

structure Solution (snap : Snapshot) where
  t : Target snap
  compiled : target snap = some t
  words : List Nat
  origin : ClassAssignment.words t = some words ∨
    ∃ r, t.front = .refined r ∧ RefinedAssignment.solve r = some words

def Solution.text (s : Solution snap) := Compare.words s.words ++ "\n"

def ofRefined (s : RefinedSourceSolve.Solution snap) : Solution snap :=
  ⟨s.t,s.compiled,s.words,.inr ⟨s.r,s.front,s.solved⟩⟩

def solve (snap : Snapshot) : Except Failure (Solution snap) :=
  match (target snap).attach with
  | none => .error .unsupported
  | some ⟨t,built⟩ =>
    match (ClassAssignment.words t).attach with
    | some ⟨ws,ok⟩ => .ok ⟨t,built,ws,.inl ok⟩
    | none => (RefinedSourceSolve.solveAt t built).map ofRefined

#print axioms solve
end No.ModuleSearch
