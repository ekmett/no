import ChoiceResolvedDirect
import ChoiceResolvedCodes
import ChoiceSwitch

namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Partial (Link Reduction)
open ChoiceTape (Within)

-- A single occurrence of a requirement. At position j of row i
-- the source value at x must agree with v. Zero denotes x's own
-- stopping key, and can occur only in an assignment constraint.
structure Arc where
  i : Nat
  n : Nat
  j : Nat
  x : Nat
  v : Nat

def assignments (rows : List Data) : List Arc :=
  rows.zipIdx.flatMap fun (r,i) =>
    let n := r.values.length
    r.values.zipIdx.map fun (v,j) => ⟨i,n,j,i,v⟩

def requests (rows : List Data) : List Arc :=
  rows.zipIdx.flatMap fun (r,i) =>
    let n := r.values.length
    r.needs.zipIdx.flatMap fun (xs,j) => xs.map fun (x,v) => ⟨i,n,j,x,v⟩

def Arc.label (e : Arc) (base : Nat) (right : Endpoint) : Link :=
  let v := if e.v = 0 then base+e.x else e.v
  ⟨e.i,(List.range e.n).map (fun k => if e.j = k then some v else none),right⟩

def Arc.rule (e : Arc) (base shift count : Nat) : Switch.Rule :=
  ⟨e.i,(List.range e.n).map (fun k => decide (e.j = k)),shift+e.x,shift+(e.v-base),count⟩

def literals (base shift : Nat) (vs : List Nat) (es : List Arc) :=
  (es.filter fun e => decide (e.v < base)).map fun e => e.label base ⟨shift+e.x,vs⟩

def copies (base shift n : Nat) (es : List Arc) :=
  (es.filter fun e => decide (base ≤ e.v)).map fun e => e.rule base shift n

-- Encode all terminal alternatives of one value row together. A
-- reference activates a separate equality to its earlier row.
def terminal (base i v : Nat) : Option Nat :=
  if v < base then some (if v = 0 then base+i else v) else none

def valueLinks (base : Nat) (rows : List Data) (vs : List Nat) :=
  let shift := rows.length
  rows.zipIdx.map fun (r,i) =>
    (⟨i,r.values.map (terminal base i),⟨shift+i,vs⟩⟩ : Link)

def links (base : Nat) (rows : List Data) (vs : List Nat) :=
  valueLinks base rows vs ++ literals base rows.length vs (requests rows)

def numbered (base : Nat) (rows : List Data) (js : List Nat) :=
  js ++ rank base rows (computed base rows js)

def coupled (base : Nat) (rows : List Data) : Option Reduction := do
  let vs := vocabulary base rows
  let m := vs.length
  let n := rows.length
  guard ((widths rows).sum + n*m ≤ 4095)
  let es := assignments rows ++ requests rows
  let work := (widths rows).sum + n*m
  let work := (requests rows).foldl (fun z e => z + if e.v < base then e.n + m else 0) work
  guard (es.foldl (fun z e => z + if e.v < base then 0 else e.n + 5*m + 3) work ≤ 3 * 16384)
  let p ← Switch.lower (widths rows ++ List.replicate n m) (links base rows vs) (copies base n m es)
  return ⟨p.sizes,p.tests,fun js => p.lift (numbered base rows js)⟩

-- Count every endpoint before constructing selectors. Repeated
-- references consume the same budget as separate requests.
def lower (base : Nat) (rows : List Data) : Option Reduction := do
  guard (rows.length ≤ 4095 ∧ (widths rows).sum ≤ 4095)
  guard ((rows.map fun r => r.needs.length).sum ≤ 4095)
  guard ((rows.map fun r => (r.needs.map List.length).sum).sum ≤ 16384)
  guard (sane base rows)
  match directLinks base rows with
  | some grouped => Partial.lower (widths rows) grouped
  | none => coupled base rows

#print axioms lower
end No.ChoiceRelation.Resolved
