import Stlc

/- Structural descent for one known input in direct recursive clauses.
   A rigid application can be inverted into its argument trees. Treat
   arbitrary computations as opaque: a syntactic occurrence beneath
   one gives no comparison with the size of its normal form. -/
namespace No.Descent

inductive Tree where
  | leaf (name : Nat)
  | branch (left right : Tree)

def size : Tree → Nat
  | .leaf _ => 1
  | .branch l r => size l + size r + 1

inductive Pattern where
  | var (level : Nat)
  | rigid (p q : Pattern)
  | computed (compute : (Nat → Tree) → Tree)

def instantiate (s : Nat → Tree) : Pattern → Tree
  | .var i => s i
  | .rigid a b => .branch (instantiate s a) (instantiate s b)
  | .computed f => f s

def contains (i : Nat) : Pattern → Bool
  | .var j => i == j
  | .rigid a b => contains i a || contains i b
  | .computed _ => false

def smaller (parent child : Pattern) :=
  match parent,child with
  | .rigid a b, .var i => contains i a || contains i b
  | _,_ => false

theorem bound (s : Nat → Tree) {i p} (occ : contains i p = true) :
    size (s i) ≤ size (instantiate s p) := by
  induction p with
  | var j => simp [contains] at occ; subst j; exact Nat.le_refl _
  | computed => contradiction
  | rigid a b l r =>
    rw [instantiate,size]
    rcases Bool.or_eq_true_iff.mp occ with x | y
    · have := l x; omega
    · have := r y; omega

theorem strict (s : Nat → Tree) {parent child} (ok : smaller parent child = true) :
    size (instantiate s child) < size (instantiate s parent) := by
  cases parent with
  | rigid a b =>
    cases child with
    | var i =>
      rw [instantiate,instantiate,size]
      rcases Bool.or_eq_true_iff.mp ok with x | y
      · have := bound s (p:=a) (i:=i) x; omega
      · have := bound s (p:=b) (i:=i) y; omega
    | _ => contradiction
  | _ => contradiction

structure Clause where
  head : Pattern
  calls : List Pattern

def validate (rules : List Clause) :=
  rules.all fun c => c.calls.all (smaller c.head)

def Calls (rules : List Clause) (child parent : Tree) :=
  ∃ c ∈ rules, ∃ p ∈ c.calls, ∃ s, parent = instantiate s c.head ∧ child = instantiate s p

-- Each edge may instantiate a different clause at a different substitution.
theorem terminating {rules} (ok : validate rules = true) : WellFounded (Calls rules) := by
  simp only [validate,List.all_eq_true] at ok
  apply Subrelation.wf (r := InvImage (· < ·) size) _ (measure size).wf
  rintro _ _ ⟨c,hc,p,hp,s,rfl,rfl⟩
  exact strict s (ok c hc p hp)

open No.Stlc

-- The selected input of pres is the evaluation derivation. Keep only
-- its direct evaluation subtrees, omitting the other LF indices.
def shape {dest m v} : EvalAt dest m v → Tree
  | .hyp (i:=i) => .leaf (i+2)
  | .lit => .leaf 0
  | .lam => .leaf 1
  | .app f x b => .branch (shape f) (.branch (shape x) (shape b))

theorem application {dest m n f v w} (e1 : EvalAt dest m (.lam f)) (e2 : EvalAt dest n v)
    (e3 : EvalAt dest (Core.subst v f) w) :
    let root := size (shape (.app e1 e2 e3))
    size (shape e1) < root ∧ size (shape e2) < root ∧ size (shape e3) < root := by
  simp only [shape,size]
  omega

#print axioms strict
#print axioms terminating
#print axioms application
end No.Descent
