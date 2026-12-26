import CaseConversion
import LFRelativeSignature

/- A call fixes its global head and has one row per operand. Each choice
   records its linear reads, empty for an erased operand. A dependent
   row fixes one term, except that an erased family may share its row
   with its eta expansion when every use supplies all arguments. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (telescope apps)

structure Operand where
  term : Raw
  reads : List Nat
  deriving DecidableEq

structure Branch where
  head : Nat
  ports : List (List Operand)
  deriving DecidableEq

def Source.arity (s : Source) := (telescope s.goal).1.length
def Source.linear (s : Source) :=
  (telescope s.goal).1.countP fun x => x.1 == .one

namespace Select

structure Pick where
  branch : Nat
  choices : List Nat
  deriving DecidableEq, Repr

abbrev Layout := List (List (List (List Nat)))

def selected {α : Type} : List (List α) → List Nat → Option (List α)
  | [],[] => some []
  | xs::rows,j::js => return (← xs[j]?) :: (← selected rows js)
  | _,_ => none

def Valid (n : Nat) (layout : Layout) (p : Pick) : Prop :=
  ∃ ports reads, layout[p.branch]? = some ports ∧
    selected ports p.choices = some reads ∧ reads.flatten.Perm (List.range n)

end Select

def layout (bs : List Branch) : Select.Layout :=
  bs.map fun b => b.ports.map fun port => port.map Operand.reads

def instantiatePick (s : Source) (bs : List Branch) (p : Select.Pick) : Option Raw := do
  let b ← bs[p.branch]?
  let xs ← Select.selected b.ports p.choices
  return EventText.closeLams s.arity (apps (.atom b.head) (xs.map Operand.term))

#print axioms instantiatePick
end No.LFRelative
