import ChoicePartial

/- Activate an equality of two selected positions. The extra row
   records zero when disabled, or one plus their common position.
   A single local record suffices no matter how many other tests
   read the same endpoints. -/
namespace No.ChoiceRelation.Switch
set_option autoImplicit false
open Partial (Link Reduction)
open ChoiceTape (Within)

structure Rule where
  row : Nat
  active : List Bool
  x : Nat
  y : Nat
  n : Nat

def Rule.Fits (r : Rule) (ns : List Nat) :=
  ns[r.row]? = some r.active.length ∧ ns[r.x]? = some r.n ∧ ns[r.y]? = some r.n

def Rule.Agrees (r : Rule) (js : List Nat) :=
  ∀ j, js[r.row]? = some j → r.active[j]? = some true → js[r.x]? = js[r.y]?

def Rule.pick (r : Rule) (js : Array Nat) :=
  if r.active[js[r.row]?.getD 0]?.getD false then js[r.x]?.getD 0 + 1 else 0

def Rule.enable (r : Rule) (slot : Nat) : Link :=
  ⟨r.row,r.active.map (fun b => some b.toNat),⟨slot,0 :: List.replicate r.n 1⟩⟩

def gate (n slot side : Nat) : Link :=
  let keys := List.range n
  ⟨slot,none :: keys.map some,⟨side,keys⟩⟩

def tests (start : Nat) (rules : List Rule) :=
  (rules.zipIdx start).flatMap fun (r,i) => [r.enable i,gate r.n i r.x,gate r.n i r.y]

def extras (rules : List Rule) := rules.map (fun r => r.n+1)

def append (rules : List Rule) (js : List Nat) :=
  let table := js.toArray
  js ++ rules.map fun r => r.pick table

def Valid (ns : List Nat) (ls : List Link) (rules : List Rule) (js : List Nat) :=
  Partial.Valid ns ls js ∧ ∀ r ∈ rules, r.Agrees js

def lower (ns : List Nat) (ls : List Link) (rules : List Rule) : Option Reduction := do
  guard (ns.length ≤ 4095 ∧ ls.length ≤ 16384 ∧ rules.length ≤ 4095)
  let sizes := ns.toArray
  guard (ls.all fun l => sizes[l.row]? == some l.labels.length &&
    sizes[l.right.row]? == some l.right.labels.length)
  guard (rules.all fun r => sizes[r.row]? == some r.active.length &&
    sizes[r.x]? == some r.n && sizes[r.y]? == some r.n)
  let added := extras rules
  guard (ns.sum + added.sum ≤ 4095 ∧ ls.length + 3*rules.length ≤ 16384)
  guard (Partial.references ns ls +
    rules.foldl (fun n r => n + r.active.length + 5*r.n + 3) 0 ≤ 3 * 16384)
  let p ← Partial.lower (ns ++ added) (ls ++ tests ns.length rules)
  return ⟨p.sizes,p.tests,fun js => p.lift (append rules js)⟩

#print axioms lower
end No.ChoiceRelation.Switch
