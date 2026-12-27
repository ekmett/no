import LFSequenceRows

/- Index visible operand candidates in declaration order. The menu
   builder and its retrieval proofs share this paid lookup. -/
namespace No.LFSequencePlan
set_option autoImplicit false
open LFRelative (Entry)
open Explicit (Raw)

namespace Applications

-- Exact type matches and potential aliases. A mismatch can request a
-- conversion only through one of the live earlier declaration slots.
def variableIn (start count : Nat) : Raw → Bool
  | .atom i => decide (start+3 ≤ i ∧ i < start+3+count)
  | .app a b | .pi _ a b => variableIn start count a || variableIn start count b
  | _ => false

def keyable : Raw → Bool
  | .atom _ | .nat => true
  | .app f (.atom _) | .app f (.num _) => keyable f
  | .pi _ a b => keyable a && keyable b
  | _ => false

def family : Raw → Nat
  | .atom i => i+1
  | .app f _ => family f
  | _ => 0

-- A family declaration by itself is not a source of applications.
def consumesNat : Raw → Bool
  | .pi _ .nat b => (Eliminators.telescope b).2 != .universe
  | .pi _ _ b => consumesNat b
  | _ => false

structure Index where
  natural : Bool := false
  fixed : Std.HashMap Raw (List Nat) := {}
  varying : Std.HashMap Nat (List Nat) := {}
  all : Std.HashMap Nat (List Nat) := {}

abbrev Work := StateT Nat Option

def pay (n : Nat) : Work Unit := do
  let fuel ← get
  guard (n ≤ fuel)
  set (fuel-n)

def index (ds : Array Entry) (start count : Nat) : Work Index := do
  let mut m : Index := {}
  for j in [:ds.size] do
    let i := ds.size-1-j
    let some d := ds[i]? | failure
    pay (1 + 4*weight d.ty)
    if !m.natural && consumesNat d.ty then m := {m with natural := true}
    unless keyable d.ty do continue
    let k := family d.ty
    let push := fun is : Option (List Nat) => some ((i+3)::is.getD [])
    m := {m with all := m.all.alter k push}
    if variableIn start count d.ty then
      m := {m with varying := m.varying.alter k push}
    else
      m := {m with fixed := m.fixed.alter d.ty push}
  return m

-- Borrow the buckets and charge each pair before visiting the next one.
-- Keep every original ID even when two terms share an exact type.
def options (m : Index) (start count : Nat) (dom : Raw) : List (List Nat) :=
  let k := family dom
  if variableIn start count dom then [m.all.getD k []]
  else [m.fixed.getD dom [], m.varying.getD k []]

-- Rigid and varying buckets are disjoint and individually ordered.
-- Merge their visible prefixes to recover declaration order exactly.
def arguments (m : Index) (start count stop : Nat) (dom : Raw) : List Nat :=
  (options m start count dom).foldr (fun ids rest =>
    (ids.takeWhile (· < stop+3)).merge rest) []

#print axioms index
#print axioms arguments

end Applications

end No.LFSequencePlan
