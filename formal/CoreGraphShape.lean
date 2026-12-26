import EventText
import RawBounds

/- Observable syntax of a Core caller in the event table. -/
namespace No.CoreGraph
set_option autoImplicit false
open Explicit (Raw)
open EventText (Header objectKey)
open Core (Evidence)

inductive Plain (h : Header) : Nat → Raw → Prop where
  | var {d j} : j < d → Plain h d (.var j)
  | global {d i} : i < h.objects.length → Plain h d (.atom (objectKey i))
  | lam {d x} : Plain h (d+1) x → Plain h d (.lam x)
  | app {d f x} : Plain h d f → Plain h d x → Plain h d (.app f x)
  | pair {d x y} : Plain h d x → Plain h d y → Plain h d (.pair x y)
  | proj {d side x} : Plain h d x → Plain h d (.proj side x)

inductive Code (code : Nat → Option CheckEvents.Node) : Nat → Raw → Prop where
  | var {k j} : code k = some (.var j) → Code code k (.var j)
  | global {k i} : code k = some (.global i) → Code code k (.atom (objectKey i))
  | lam {k i x} : code k = some (.lam i) → Code code i x → Code code k (.lam x)
  | app {k i j f x} : code k = some (.app i j) → Code code i f → Code code j x →
      Code code k (.app f x)
  | pair {k i j x y} : code k = some (.pair i j) → Code code i x → Code code j y →
      Code code k (.pair x y)
  | proj {k side i x} : code k = some (.proj side i) → Code code i x → Code code k (.proj side x)

def Head : Evidence → Prop
  | .var _ | .app .. | .fst .. | .snd .. => True
  | _ => False

def Normal : Evidence → Prop
  | .var _ => True
  | .lam x => Normal x
  | .app _ _ f x => Head f ∧ Normal f ∧ Normal x
  | .pair x y => Normal x ∧ Normal y
  | .fst _ p | .snd _ p => Head p ∧ Normal p
  | _ => False
#print axioms Plain
#print axioms Code
#print axioms Normal
end No.CoreGraph
