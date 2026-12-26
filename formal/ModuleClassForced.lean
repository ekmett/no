import ClassCheck

/- Compare the declarations as written. A surrounding explicit operand
   can force an inner call's erased carrier where that very binder
   occurs in the result. No substitution or unfolding is involved. -/
namespace No.EventText.ModuleClassClosed.Forcing
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (refs Ref)

-- Some means aligned rigid family heads and arities. The Boolean
-- records whether a corresponding type argument supplies the index.
def aligned (binder carrier : Nat) : Form → Form → Option Bool
  | .head i,.head j => if i == j then some false else none
  | .natArg f _,.natArg g _ => aligned binder carrier f g
  | .tyArg f x,.tyArg g y => do
    return (← aligned binder carrier f g) ||
      (x == .bound binder && y == .atom carrier) || (aligned binder carrier x y).getD false
  | _,_ => none

def after : Nat → Form → Option Form
  | 0,f => some f
  | n+1,.arr _ _ _ b | n+1,.all _ b | n+1,.allMotive _ _ b | n+1,.implicitNat b => after n b
  | _,_ => none

-- An action has one carrier followed by its entire evidence telescope.
-- No visible operand may stand in for one of these hidden binders.
def dictionaries : Nat → Form → Option Form
  | 0,f => some f
  | n+1,.arr true .many _ b => dictionaries n b
  | _,_ => none

def atArg (parent child : Form) (given extra carrier : Nat) (arity : Nat := 1) : Bool :=
  match after given parent,child with
  | some (.arr _ _ domain _),.all true rest =>
    match (dictionaries arity rest).bind (after extra) with
    | some result => (result == .bound (extra+arity) && domain == .atom carrier) ||
        (aligned (extra+arity) carrier result domain).getD false
    | none => false
  | _,_ => false

-- The number of supplied arguments belongs to this precise occurrence.
def outer : Raw → Option (Nat × Nat)
  | .atom key => some (key,0)
  | .app f _ => (outer f).map fun (key,n) => (key,n+1)
  | _ => none

def inner : Raw → Option (Nat × Nat × Nat × Nat)
  | .app (.app (.atom k) (.atom c)) (.atom d) => some (k,c,d,0)
  | .app f _ => (inner f).map fun (k,c,d,n) => (k,c,d,n+1)
  | _ => none

structure Table where
  decls : Array (String × Form)
  atoms : Array String
  names : Std.HashSet String
  ordinary : Nat → Bool
  arity : Nat → Option Nat

-- A constrained parent must already have all its hidden operands.
def parentAllowed (t : Table) (slot n : Nat) : Bool :=
  t.ordinary slot || (t.arity slot).any fun q => decide (q + 1 ≤ n)

def permitted (t : Table) (f x : Raw) : Bool :=
  match outer f,inner x with
  | some (p,n),some (k,c,_,m) =>
    match t.decls[p/3]?,t.decls[k/3]?,t.atoms[c/3]?,t.arity (k/3) with
    | some (parent,a),some (child,b),some carrier,some (q+1) =>
      p % 3 == 2 && k % 3 == 2 && c % 3 == 0 && 2 ≤ c/3 &&
      parentAllowed t (p/3) n && q ≤ m &&
      t.names.contains parent && t.names.contains child && !t.names.contains carrier &&
      atArg a b n (m-q) (c/3) (q+1)
    | _,_,_,_ => false
  | _,_ => false

-- The exemption follows the left spine to the carrier. A head whose
-- own carrier needs this exception cannot authorize another exception
-- in its operands. Every operand still starts its own scope check.
def required (t : Table) (d : Nat) (skip : Bool) : Raw → List Ref
  | .app (.atom k) (.atom c) =>
    if skip then [.global k] else [.global k,.global c]
  | .app f x =>
    required t d skip f ++ required t d (!skip && permitted t f x) x
  | .lam b => required t (d+1) false b
  | .pair x y => required t d false x ++ required t d false y
  | .proj _ x => required t d false x
  | x => refs d x

-- Only the aligned occurrence counts. In the result, the carrier
-- binder lies beyond the dictionary and the explicit argument.
#guard
  let family := fun i t => Form.tyArg (.head i) t
  let nominal := fun t => family 0 (family 1 t)
  let parent := fun d => Form.arr false .one d (.atom 2)
  let child := fun x => Form.all true (.arr true .many (family 2 (.bound 0))
    (.arr false .one (.atom 2) (nominal x)))
  let ok := fun a b => atArg (parent a) (child b) 0 1 3
  ok (nominal (.atom 3)) (.bound 2) &&
    !ok (nominal (.atom 3)) (.bound 1) &&
    !ok (nominal (.atom 4)) (.bound 2) &&
    !ok (family 0 (family 0 (.atom 3))) (.bound 2) &&
    !ok (family 0 (.atom 3)) (.bound 2)

#print axioms atArg
#print axioms permitted
#print axioms required
end No.EventText.ModuleClassClosed.Forcing
