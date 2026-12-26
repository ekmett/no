import LFGroundActive

/- Assemble the selected LF application at each site. Distinct
   occurrences of the same premise receive distinct positions, even
   when they have identical goals or choose the same declaration. -/
namespace No.LFRelative.Ground
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (apps)
open Select (Pick)

inductive Build (ss : Table) (p : Pick) : Nat → Raw → Prop where
  | node {i : Nat} {a : Arm} {ts : List Raw}
      (chosen : decision ss p i = some a)
      (arity : a.kids.length = ts.length)
      (sub : ∀ j x, (j,x) ∈ a.kids.zip ts → Build ss p j x) :
      Build ss p i (apps (.atom a.head) ts)

def pickAt (ss : Array Site) (choices : Array Nat) (i : Nat) : Option Arm := do
  let s ← ss[i]?
  let some (j+1) := choices[i+1]? | failure
  s.arms[j]?

def assemble (ss : Array Site) (choices : Array Nat) : Nat → Nat → Option Raw
  | 0,_ => failure
  | n+1,i => do
    let a ← pickAt ss choices i
    return apps (.atom a.head) (← a.kids.mapM (assemble ss choices n))

def decode (ss : Table) (p : Pick) : Option Raw :=
  assemble ss.toArray p.choices.toArray ss.length 0

-- Read the application spine once, with the innermost argument first.
def peel : Raw → List Raw → Option (Nat × List Raw)
  | .atom i,xs => some (i,xs)
  | .app f x,xs => peel f (x::xs)
  | _,_ => none

-- Start with every site off. Each visited occurrence updates its
-- own cell, addressed by site number, even for repeated premises.
def visit (ss : Array Site) : Nat → Array Nat → Nat × Raw → Option (Array Nat)
  | 0,_,_ => failure
  | fuel+1,choices,(i,t) => do
    let s ← ss[i]?
    let (head,ts) ← peel t []
    let j ← (s.arms.map Arm.head).idxOf? head
    let a ← s.arms[j]?
    guard (a.kids.length = ts.length)
    (a.kids.zip ts).foldlM (visit ss fuel) (choices.setIfInBounds (i+1) (j+1))

def encode (ss : Table) (t : Raw) : Option Pick := do
  let choices ← visit ss.toArray ss.length (Array.replicate (ss.length+1) 0) (0,t)
  return ⟨0,choices.toList⟩

#print axioms decode
#print axioms encode
end No.LFRelative.Ground
