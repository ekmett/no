import ModuleClassReachability

/- Execute one caller's sequence on the whole constructor domain.
   Use the transition lookup from the reachability proof. Coverage
   rules out its missing-key default for every valid input. -/
namespace No.ModuleClassPath
open EventText.ModuleClassAssembly (Assembly)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (Inventory state)
open PathTape (Path)
set_option autoImplicit false

variable {a : Assembly} {c : Certificate a.probe}

def run (inv : Inventory a c) (js : List Nat) (i : Nat) : Nat :=
  js.foldl (ObservationHorizon.next inv.edges) i

variable {inv : Inventory a c} {js : List Nat} {i j : Nat}

theorem run_eq (path : Path inv.edges i js j) : run inv js i = j :=
  ObservationHorizon.run_eq (fun _ _ => inv.deterministic) path

private theorem stays (path : Path inv.edges i js j) (hi : i < inv.d.ctors.length) :
    j < inv.d.ctors.length := by
  induction path with
  | nil => exact hi
  | cons edge _ ih => exact ih (inv.bounds _ edge).2

theorem run_path (h : Paths inv js) (hi : i < inv.d.ctors.length) :
    run inv js i < inv.d.ctors.length ∧ Path inv.edges i js (run inv js i) := by
  have path := ObservationHorizon.path_of_run (fun _ _ => inv.deterministic)
    (fun _ hit => (inv.bounds _ hit).2) (covers h) hi
  exact ⟨stays path hi,path⟩

theorem run_forward (h : Paths inv js) (short : Bool) (hi : i < inv.d.ctors.length) :
    Eliminators.Forward (ClassEvaluation.environment c.registration)
      (.app (raw inv js short) (state inv.d i)) (state inv.d (run inv js i)) :=
  path_forward (run_path h hi).2 short

#print axioms run_eq
#print axioms run_path
#print axioms run_forward
end No.ModuleClassPath
