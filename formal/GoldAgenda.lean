import LinkedRetry
import NativeJournal

/- A verifier read names its serialized stream, scalar coordinate,
   fixed semantic request and actual answer. A batch of path indices
   is one request, in original order. -/
namespace No.GoldAgenda
open LinkedRetry

structure Key where
  engine : NativeJoint.Engine
  message : Encoding.Bytes
  lane : Nat

inductive Draw (p : Parameters) : Type 1 where
  | issued {α : Type} {j : Stage} (key : Key) (request : Query p α j) (answer : α)

variable {p : Parameters}

def Draw.key : Draw p → Key
  | .issued k _ _ => k

def Draw.seen (h : History p) : Draw p → Prop
  | .issued _ request answer => Seen h request answer

def Recorded (h : History p) (ds : List (Draw p)) :=
  ∀ d ∈ ds, d.seen h

theorem append {h : History p} {xs ys : List (Draw p)} :
    Recorded h (xs ++ ys) ↔ Recorded h xs ∧ Recorded h ys :=
  List.forall_mem_append

#print axioms append
end No.GoldAgenda
