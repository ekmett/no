import ChoiceInvariant

/- One unit per initial assignment. Each first visit schedules every
   outgoing edge once and each edge can enqueue one assignment. -/
namespace No.ChoiceRelation.Propagation
set_option autoImplicit false

variable {ns : List Nat} {ts : List Observation}
def rowCost (g : Graph ns ts) (i : Nat) := 1 + 2 * (g[i]?.getD []).length

def seedCost (g : Graph ns ts) :=
  1 + ((List.range ns.length).map (rowCost g)).sum

def Paid {P : List Nat → Prop} {α : Type} (fuel work : Nat) :
    Except (Stop P) (α × Nat) → Prop
  | .ok (_,left) | .error (.conflict left _) => fuel ≤ left + work
  | _ => False

#print axioms seedCost
#print axioms Paid
end No.ChoiceRelation.Propagation
