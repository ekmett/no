import RefinedSolve

/- Search only the refinement selected by the public module compiler.
   The resulting words belong to that same tagged plan. -/
namespace No.RefinedSourceSolve
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram target)

inductive Failure where
  | unsupported
  | unreachable

def Failure.message : Failure → String
  | .unsupported => "unsupported source for class dispatch or refinement search"
  | .unreachable => "no permitted nonempty class-function path matches the observations"

structure Solution (snap : Snapshot) where
  t : Target snap
  compiled : target snap = some t
  r : RefinedProgram snap t.src
  front : t.front = .refined r
  words : List Nat
  solved : RefinedAssignment.solve r = some words

def Solution.text {snap : Snapshot} (s : Solution snap) := Compare.words s.words ++ "\n"

def solveAt {snap : Snapshot} (t : Target snap) (built : target snap = some t) :
    Except Failure (Solution snap) :=
    match front : t.front with
    | .refined r =>
      match (RefinedAssignment.solve r).attach with
      | none => .error .unreachable
      | some ⟨words,ok⟩ => .ok ⟨t,built,r,front,words,ok⟩
    | _ => .error .unsupported

def solve (snap : Snapshot) : Except Failure (Solution snap) :=
  match (target snap).attach with
  | none => .error .unsupported
  | some ⟨t,built⟩ => solveAt t built

#print axioms solve
end No.RefinedSourceSolve
