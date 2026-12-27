import LFSequenceSpine

/- An applied comparison can bound a natural operand earlier in
   the same spine. Its variable counts binders from the use site. -/
namespace No.LFSequencePlan.Numerals
set_option autoImplicit false
open Explicit (Raw)
open LFRelative (Entry)
open Eliminators (Telescope)

def boundAt (slot j : Nat) : Raw → Option Nat
  | .app (.app .lt (.var k)) (.num h) =>
    if slot + k + 1 = j ∧ h < 2^256 then some h else none
  | _ => none

def upper (inputs : Telescope) (slot : Nat) : Option Nat := do
  let (_,.nat) ← inputs[slot]? | failure
  (inputs.zipIdx.filterMap fun (p,j) => boundAt slot j p.2).min?

-- Read only products consumed by the application. Do not use a
-- residual comparison that still awaits an argument.
def applied : Nat → Raw → Telescope
  | n+1,.pi q a b => (q,a)::applied n b
  | _,_ => []

def unroll : Raw → List Raw → Raw × List Raw
  | .app f x, xs => unroll f (x::xs)
  | t,xs => (t,xs)

def absent (n : Nat) : Raw → Bool
  | .num m => n != m
  | .lam t | .neg t | .inj _ t | .proj _ t => absent n t
  | .app a b | .pi _ a b | .both a b | .pair a b | .ann a b
  | .cut a b | .counter a b | .unpack a b => absent n a && absent n b
  | .cases t a b => absent n t && absent n a && absent n b
  | _ => true

def permitted (inputs : Telescope) (n slot : Nat) (x : Raw) :=
  if x = .num n then (upper inputs slot).any (n < ·) else absent n x

-- Every use of this value must be a direct, bounded argument.
-- An unrelated position cannot borrow another operand's permission.
def guarded (ds : Array Entry) (stop : Nat) (term : Raw) (n : Nat) : Bool := Id.run do
  let (.atom (i+3),xs) := unroll term [] | return false
  unless i < stop do return false
  let some d := ds[i]? | return false
  let inputs := applied xs.length d.ty
  return inputs.length == xs.length && xs.contains (.num n) &&
    xs.zipIdx.all fun (x,j) => permitted inputs n j x

#print axioms upper
#print axioms guarded
end No.LFSequencePlan.Numerals
