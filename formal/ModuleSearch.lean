import MixedAssignment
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
    (∃ r, t.front = .refined r ∧ RefinedAssignment.solve r = some words) ∨
    (∃ m, t.front = .mixed m ∧ MixedAssignment.solve m = some words)

def Solution.text (s : Solution snap) := Compare.words s.words ++ "\n"

def ofRefined (s : RefinedSourceSolve.Solution snap) : Solution snap :=
  ⟨s.t,s.compiled,s.words,.inr (.inl ⟨s.r,s.front,s.solved⟩)⟩

def solveAt (t : Target snap) (built : target snap = some t) : Except Failure (Solution snap) :=
  match (ClassAssignment.words t).attach with
  | some ⟨ws,ok⟩ => .ok ⟨t,built,ws,.inl ok⟩
  | none =>
    match front : t.front with
    | .mixed m =>
      match (MixedAssignment.solve m).attach with
      | none => .error .unreachable
      | some ⟨ws,ok⟩ => .ok ⟨t,built,ws,.inr (.inr ⟨m,front,ok⟩)⟩
    | _ => (RefinedSourceSolve.solveAt t built).map ofRefined

def solve (snap : Snapshot) : Except Failure (Solution snap) :=
  match (target snap).attach with
  | none => .error .unsupported
  | some ⟨t,built⟩ => solveAt t built

theorem solve_at {t : Target snap} (built : target snap = some t) :
    solve snap = solveAt t built := by
  rw [solve,Option.attach_eq_some _ ⟨t,built⟩]

#print axioms solve_at
#print axioms solve
end No.ModuleSearch
