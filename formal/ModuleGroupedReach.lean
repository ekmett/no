import ClassBundle
import ModuleClassHeads

/- A grouped helper can call a method through earlier helpers. A
   helper that only returns its input cannot establish dispatch. -/
namespace No.ModuleGroupedReach
set_option autoImplicit false
open EventText.Classes.Grouped
open Eliminators (Ref refs)

inductive Invokes (b : Bundle) : Nat → Prop where
  | method {f : Action} : f ∈ b.methods → Invokes b f.slot
  | through {f : Action} {j : Nat} : f ∈ b.helpers →
      Ref.global (EventText.objectKey j) ∈ refs 0 f.body → j < f.slot →
      Invokes b j → Invokes b f.slot

structure Active (b : Bundle) where
  slots : Std.HashSet Nat
  invokes : ∀ j ∈ slots, Invokes b j

def reachable (b : Bundle) : Active b :=
  let active := ClassReach.scan b.methods b.helpers Action.slot Action.body (Invokes b)
    (fun _ mem => .method mem) (fun _ mem _ => .through mem)
  ⟨active.slots,active.invokes⟩

#print axioms reachable
end No.ModuleGroupedReach
