import Explicit
import Index

/- The common source/graph type syntax records binder visibility,
   lexical slots and ordered family arguments before conversion. -/
namespace No.EventText
open Core
open Kernel (Grade)

-- Retain binder form while comparing the source with the graph. The
-- quantitative model then forgets the distinction between named and
-- anonymous products, but retains their grade.
inductive Parameter where
  | nat | ty
  deriving DecidableEq

abbrev Families := List (String × List Parameter)

inductive Form where
  | atom (n : Nat)
  | bound (i : Nat)
  | all (hidden : Bool) (body : Form)
  | allMotive (hidden : Bool) (arity : Nat) (body : Form)
  | motive (i : Nat) (xs : List Index.Ix)
  | implicitNat (body : Form)
  | head (key : Nat)
  | natArg (f : Form) (arg : Index.Ix)
  | tyArg (f arg : Form)
  | arr (named : Bool) (g : Grade) (a b : Form)
  | both (a b : Form)
  | neg (a : Form)
  deriving DecidableEq

-- Keep the LF index in the mixed telescope until the occurrence is
-- interpreted. Explicit.readTy only accepts a variable at a type slot.
def Form.raw : Form → Option Explicit.Raw
  | .atom n => some (.atom n)
  | .bound i => some (.var i)
  | .all _ b => return .pi .zero .universe (← b.raw)
  | .allMotive .. | .motive .. | .arr _ .zero .. | .implicitNat _ | .head _ | .natArg .. | .tyArg .. => none
  | .arr _ g a b => return .pi g (← a.raw) (← b.raw)
  | .both a b => return .both (← a.raw) (← b.raw)
  | .neg a => return .neg (← a.raw)

def Form.indexed : Form → Bool
  | .allMotive .. | .motive .. | .implicitNat _ | .head _ | .natArg .. | .tyArg ..
  | .arr _ .zero .. => true
  | .all _ b | .neg b => b.indexed
  | .arr _ _ a b | .both a b => a.indexed || b.indexed
  | _ => false

-- The graph uses negations to spell a sum. Arbitrary negative types
-- have no event type constructor, even as unused erased arguments.
def Form.supported : Form → Bool
  | .neg (.both (.neg a) (.neg b)) => a.supported && b.supported
  | .neg _ => false
  | .implicitNat a | .all _ a | .allMotive _ _ a | .natArg a _ => a.supported
  | .tyArg a b | .arr _ _ a b | .both a b => a.supported && b.supported
  | .atom _ | .bound _ | .head _ | .motive .. => true

-- Each preceding name in a grouped object binder shifts the raw domain.
def Form.lift (byN : Nat) (cut : Nat) : Form → Form
  | .atom n => .atom n
  | .bound i => .bound (if i < cut then i else i+byN)
  | .all h b => .all h (b.lift byN (cut+1))
  | .allMotive h n b => .allMotive h n (b.lift byN (cut+1))
  | .motive i xs => .motive (if i < cut then i else i+byN)
      (xs.map (Index.replace (fun j => .var (if j < cut then j else j+byN))))
  | .implicitNat b => .implicitNat (b.lift byN (cut+1))
  | .head p => .head p
  | .natArg f x => .natArg (f.lift byN cut)
      (Index.replace (fun i => .var (if i < cut then i else i+byN)) x)
  | .tyArg f a => .tyArg (f.lift byN cut) (a.lift byN cut)
  | .arr p g a b => .arr p g (a.lift byN cut) (b.lift byN (cut+1))
  | .both a b => .both (a.lift byN cut) (b.lift byN cut)
  | .neg a => .neg (a.lift byN cut)

structure Checked where
  form : Form
  ty : Ty
  read : form.raw.bind (Explicit.readTy []) = some ty

def ixBudget : Nat → Index.Ix → Nat → Option Nat
  | 0,_,_ | _,_,0 => none
  | _+1,.lit _,k+1 | _+1,.var _,k+1 => some k
  | n+1,.add a b,k+1 | n+1,.mul a b,k+1 => do
    ixBudget n b (← ixBudget n a k)

-- A grouped binder repeats its domain once per name. Charge expanded
-- occurrences against one signature budget before converting to Core.
def remaining : Nat → Form → Nat → Option Nat
  | 0, _, _ | _, _, 0 => none
  | _+1, .atom _, k+1 | _+1, .bound _, k+1 => some k
  | n+1, .all _ a, k+1 | n+1, .implicitNat a, k+1 => remaining n a k
  -- Count each argument domain, with one cell for a nullary binder.
  | n+1, .allMotive _ arity a, k+1 =>
    if arity ≤ n+1 then remaining n a (k - (arity-1)) else none
  | n+1, .motive _ xs, k+1 =>
    if xs.length ≤ n+1 then xs.foldlM (fun m x => ixBudget n x m) k else none
  | _+1, .head _, k+1 => some k
  | n+1, .natArg f x, k+1 => do ixBudget n x (← remaining n f k)
  | n+1, .tyArg f x, k+1 => do remaining n x (← remaining n f k)
  | n+1, .neg a, k+1 => remaining n a k
  | n+1, .arr _ _ a b, k+1 | n+1, .both a b, k+1 => do
    remaining n b (← remaining n a k)

theorem ixBudget_lt {d x n left} (ok : ixBudget d x n = some left) : left < n := by
  induction d generalizing x n left with
  | zero => cases n <;> cases x <;> contradiction
  | succ d ih =>
    cases n with
    | zero => cases x <;> contradiction
    | succ n =>
      cases x with
      | var | lit => exact (Option.some.inj ok) ▸ Nat.lt_succ_self n
      | add | mul =>
        obtain ⟨m,l,r⟩ := Option.bind_eq_some_iff.mp ok
        exact Nat.lt_succ_of_le (Nat.le_of_lt (Nat.lt_trans (ih r) (ih l)))

private theorem indices_le {d k left : Nat} {xs : List Index.Ix}
    (ok : xs.foldlM (fun m x => ixBudget d x m) k = some left) : left ≤ k := by
  induction xs generalizing k with
  | nil => cases ok; exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨m,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    exact Nat.le_trans (ih tail) (Nat.le_of_lt (ixBudget_lt h))

theorem remaining_lt {d a n left} (ok : remaining d a n = some left) : left < n := by
  induction d generalizing a n left with
  | zero => cases n <;> cases a <;> contradiction
  | succ d ih =>
    cases n with
    | zero => cases a <;> contradiction
    | succ n =>
      apply Nat.lt_succ_of_le
      cases a with
      | atom | bound | head => exact Nat.le_of_eq (Option.some.inj ok).symm
      | all | implicitNat | neg => exact Nat.le_of_lt (ih ok)
      | allMotive =>
        rw [remaining] at ok
        split at ok <;> try contradiction
        exact Nat.le_trans (Nat.le_of_lt (ih ok)) (Nat.sub_le ..)
      | motive =>
        rw [remaining] at ok
        split at ok <;> try contradiction
        exact indices_le ok
      | natArg =>
        obtain ⟨m,l,r⟩ := Option.bind_eq_some_iff.mp ok
        exact Nat.le_of_lt (Nat.lt_trans (ixBudget_lt r) (ih l))
      | arr | tyArg | both =>
        obtain ⟨m,l,r⟩ := Option.bind_eq_some_iff.mp ok
        exact Nat.le_of_lt (Nat.lt_trans (ih r) (ih l))

#print axioms remaining_lt
end No.EventText
