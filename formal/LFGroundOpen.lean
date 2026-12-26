import LFGround
import RawBounds

namespace No.LFRelative.Ground.Open
set_option autoImplicit false
open Explicit (Raw)
open Kernel (Grade)

-- A goal input is a linear resource. An atomic input is the case
-- with no arguments. Each argument has its own declared grade.
structure Domain where
  args : List (Grade × Nat)
  out : Nat
  deriving DecidableEq

def Domain.rule (d : Domain) (head : Nat) : Rule := ⟨head,d.args,d.out⟩

-- Original global keys lie below cut. The outer binders are indexed
-- from the innermost outward, like the linear slots in Usage.run.
structure Spec where
  rules : List Rule
  locals : List Domain
  goal : Nat
  cut : Nat

-- Each nominal family has three contexts. A live child uses its
-- binder grade. Erasure suppresses the whole argument and a reusable
-- context forbids a linear head except within an erased argument.
def key (mode : Grade) (k : Nat) : Nat :=
  3*k + match mode with | .one => 0 | .zero => 1 | .many => 2

def descend : Grade → Grade → Grade
  | .zero,_ | _,.zero => .zero
  | .many,_ | _,.many => .many
  | .one,.one => .one

def charge (cut k head : Nat) : List Nat :=
  if cut ≤ head ∧ k % 3 = 0 then [head-cut] else []

mutual
inductive Paid (rs : List Rule) (cut : Nat) : Nat → Nat → Raw → List Nat → Prop where
  | node {r : Rule} {h : Nat} {ts : List Raw} {xs : List Nat} :
      r ∈ rs → PaidArgs rs cut h r.needs ts xs →
      Paid rs cut r.out (h+1) (Eliminators.apps (.atom r.head) ts)
        (charge cut r.out r.head ++ xs)
inductive PaidArgs (rs : List Rule) (cut : Nat) : Nat → List Nat → List Raw → List Nat → Prop where
  | nil {h : Nat} : PaidArgs rs cut h [] [] []
  | cons {h k : Nat} {t : Raw} {ks : List Nat} {ts : List Raw} {xs ys : List Nat} :
      Paid rs cut k h t xs → PaidArgs rs cut h ks ts ys →
      PaidArgs rs cut h (k::ks) (t::ts) (xs++ys)
end

def bound (rs : List Rule) (n : Nat) :=
  (n+1) * (Std.HashSet.ofList (rs.map Rule.out)).size

-- Only the body of a ground tree uses the temporary names cut+j.
-- Actual LF terms bind those leaves as variables at de Bruijn index j.
def relabel (cut : Nat) : Raw → Raw
  | .atom i => if cut ≤ i then .var (i-cut) else .atom i
  | .app f x => .app (relabel cut f) (relabel cut x)
  | t => t

def close (p : Spec) (t : Raw) :=
  EventText.closeLams p.locals.length (relabel p.cut t)

private def unlabel (cut : Nat) : Raw → Option Raw
  | .atom i => if i < cut then some (.atom i) else none
  | .var j => some (.atom (cut+j))
  | .app f x => return .app (← unlabel cut f) (← unlabel cut x)
  | _ => none

def unclose (p : Spec) (t : Raw) : Option Raw :=
  (EventText.strip p.locals.length t).bind (unlabel p.cut)

private def Recovers (cut : Nat) (t : Raw) := unlabel cut (relabel cut t) = some t

private theorem atom (cut i : Nat) : Recovers cut (.atom i) := by
  unfold Recovers
  by_cases le : cut ≤ i
  · simp [relabel,le,unlabel,Nat.add_sub_of_le le]
  · simp [relabel,le,unlabel,Nat.lt_of_not_ge le]

private theorem recovers {rs : List Rule} {g h : Nat} {t : Raw}
    (cut : Nat) (tree : Derives rs g h t) : Recovers cut t := by
  refine Derives.rec (motive_1 := fun _ _ e _ => Recovers cut e)
    (motive_2 := fun _ _ ts _ => ∀ f, Recovers cut f → Recovers cut (Eliminators.apps f ts))
    (fun _ _ args => args _ (atom cut _)) (fun _ ok => ok) ?_ tree
  intro _ _ x _ _ _ _ valid tail f fn
  apply tail
  simp only [Recovers] at *
  simp [relabel,unlabel,valid,fn]

theorem unclose_close {rs : List Rule} {g h : Nat} {t : Raw} (p : Spec)
    (tree : Derives rs g h t) : unclose p (close p t) = some t := by
  have strip (n : Nat) (x : Raw) :
      EventText.strip n (EventText.closeLams n x) = some x := by
    induction n <;> simp_all [EventText.strip,EventText.closeLams]
  rw [unclose,close,strip,Option.bind_some]
  exact recovers _ tree

#print axioms charge
#print axioms unclose_close
end No.LFRelative.Ground.Open
