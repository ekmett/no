import ChoicePartial

/- A direct value is an opaque name or an earlier result. A term
   without a direct label uses the identity of its own source slot,
   never a shared sentinel. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open ChoiceTape (Within)

abbrev Requests := List (Nat × Nat)

structure Data where
  values : List Nat
  needs : List Requests

def key (base : Nat) (keys : List Nat) (v : Nat) : Nat :=
  if v < base then v else keys[v-base]?.getD 0

def result (base : Nat) (keys : List Nat) (i v : Nat) : Nat :=
  if v = 0 then base+i else key base keys v

def widths (rows : List Data) := rows.map (fun r => r.values.length)

structure Realizes (base : Nat) (rows : List Data) (js keys : List Nat) : Prop where
  within : Within (widths rows) js
  length : keys.length = rows.length
  values : ∀ (i : Nat) (r : Data) (j v : Nat), rows[i]? = some r → js[i]? = some j →
    r.values[j]? = some v → keys[i]? = some (result base keys i v)
  requests : ∀ (i : Nat) (r : Data) (j : Nat) (xs : Requests), rows[i]? = some r → js[i]? = some j →
    r.needs[j]? = some xs → ∀ t ∈ xs, keys[t.1]? = some (key base keys t.2)

def Valid (base : Nat) (rows : List Data) (js : List Nat) :=
  ∃ keys, Realizes base rows js keys

def sane (base : Nat) (rows : List Data) :=
  0 < base && rows.zipIdx.all fun (r,i) =>
    r.needs.length == r.values.length &&
    r.values.all (fun v => decide (v < base+i)) &&
    r.needs.all fun xs => xs.all fun (x,v) => decide (x < i ∧ 0 < v ∧ v < base+i)

#print axioms Valid
end No.ChoiceRelation.Resolved
