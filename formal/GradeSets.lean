import Multiplicity

/- Explicit zero, polymorphic live grades. A variable ranges over 1,w.
   Each product records the variables that all have to be linear for
   that product to be 1. The empty product is 1. -/
namespace No.GradeSets
open No.Kernel (Grade)
open No.Kernel.Grade
open No.Multiplicity (allows)

abbrev Assignment := Nat → Bool
inductive Normal where
  | erased
  | unrestricted
  | product (vars : List Nat)

open Normal

def eval (v : Assignment) : Normal → Grade
  | erased => zero
  | unrestricted => many
  | product xs => if xs.all v then one else many

-- Union by insertion keeps shared products from doubling their support.
def union : List Nat → List Nat → List Nat
  | [], ys => ys
  | x::xs, ys => (union xs ys).insert x

theorem mem_union (i : Nat) (xs ys : List Nat) :
    i ∈ union xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  induction xs <;> simp_all [union,or_assoc]

def mul : Normal → Normal → Normal
  | erased, _ | _, erased => erased
  | product xs, product ys => product (union xs ys)
  | _, _ => unrestricted

def add : Normal → Normal → Normal
  | erased, y => y
  | x, erased => x
  | _, _ => unrestricted

def choice : Normal → Normal → Normal
  | erased, erased => erased
  | product xs, product ys => product (union xs ys)
  | _, _ => unrestricted

theorem eval_mul (v : Assignment) (a b : Normal) :
    eval v (mul a b) = Multiplicity.scale (eval v a) (eval v b) := by
  cases a <;> cases b <;> simp [eval,mul] <;> grind [mem_union,Multiplicity.scale]

theorem eval_add (v : Assignment) (a b : Normal) :
    eval v (add a b) = Multiplicity.plus (eval v a) (eval v b) := by
  cases a <;> cases b <;> simp [eval,add] <;> grind [Multiplicity.plus]

theorem eval_choice (v : Assignment) (a b : Normal) :
    eval v (choice a b) = Multiplicity.join (eval v a) (eval v b) := by
  cases a <;> cases b <;> simp [eval,choice] <;> grind [mem_union,Multiplicity.join]

def covers : Normal → Normal → Bool
  | unrestricted, _ => true
  | erased, erased => true
  | product budget, product demand => demand.all (budget.contains ·)
  | _, _ => false

-- Set precisely the budget variables to 1 and everything else to w.
-- This is the assignment most likely to overload that budget.
def critical : Normal → Assignment
  | product xs => fun i => xs.contains i
  | _ => fun _ => false

theorem critical_iff (a b : Normal) :
    covers a b = true ↔ allows (eval (critical a) a) (eval (critical a) b) := by
  cases a <;> cases b <;> simp [covers,eval,critical,allows,List.all_eq_true] <;>
    grind

theorem covers_iff (a b : Normal) :
    covers a b = true ↔ ∀ v, allows (eval v a) (eval v b) := by
  refine ⟨?_,fun h => (critical_iff a b).mpr (h _)⟩
  intro h v
  cases a <;> cases b <;> simp [covers,eval,allows,List.all_eq_true] at h ⊢
  grind

-- No pointwise traversal of a truth table. Each connective only
-- combines the summaries of its two immediate children.
inductive Expr where
  | var (i : Nat)
  | lit (q : Grade)
  | times (a b : Expr)
  | plus (a b : Expr)
  | alt (a b : Expr)

def demand (v : Assignment) : Expr → Grade
  | .var i => if v i then one else many
  | .lit q => q
  | .times a b => Multiplicity.scale (demand v a) (demand v b)
  | .plus a b => Multiplicity.plus (demand v a) (demand v b)
  | .alt a b => Multiplicity.join (demand v a) (demand v b)

def summary : Expr → Normal
  | .var i => product [i]
  | .lit zero => erased
  | .lit one => product []
  | .lit many => unrestricted
  | .times a b => mul (summary a) (summary b)
  | .plus a b => add (summary a) (summary b)
  | .alt a b => choice (summary a) (summary b)

theorem summary_ok (v : Assignment) (e : Expr) : eval v (summary e) = demand v e := by
  induction e with
  | lit q => cases q <;> rfl
  | var => simp [eval,demand,summary]
  | _ => simp_all [summary,demand,eval_mul,eval_add,eval_choice]

theorem check_iff (budget used : Expr) :
    covers (summary budget) (summary used) = true ↔
    ∀ v, allows (demand v budget) (demand v used) := by
  simp only [covers_iff,summary_ok]

theorem witness (budget used : Expr)
    (h : covers (summary budget) (summary used) = false) :
    let v := critical (summary budget)
    ¬ allows (demand v budget) (demand v used) := by
  dsimp
  rw [← summary_ok,← summary_ok,← critical_iff,h]
  decide

#print axioms check_iff
#print axioms witness
#print axioms eval_mul
#print axioms eval_add
#print axioms eval_choice
#print axioms critical_iff
#print axioms covers_iff
end No.GradeSets
