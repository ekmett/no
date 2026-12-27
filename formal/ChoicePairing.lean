import ChoiceLower

/- Factor one original row of selectors through pairs of positions
   that agree at every observation. One extra ternary selector is
   inactive for singletons and chooses left or right for pairs. -/
namespace No.ChoiceRelation.Pairing
set_option autoImplicit false

structure View where
  sizes : List Nat
  tests : List Observation

def View.accepted (v : View) := Valid v.sizes v.tests
def View.price (v : View) := ChoiceRelation.price v.sizes (clauses v.sizes v.tests)
def View.paid (v : View) := preflight v.sizes v.tests

structure Code where
  row : Nat
  heads : List Nat
  tags : List Nat
  -- Group and local digit for each old position.
  address : Array (Nat × Nat)
  -- Original positions of singleton or left and right.
  entries : Array (Nat × Nat)

namespace Code
def width (c : Code) := c.heads.length
def put (c : Code) (j : Nat) := c.address[j]?.getD (0,0)
def get (c : Code) (k d : Nat) :=
  let xy := c.entries[k]?.getD (0,0)
  if d = 2 then xy.2 else xy.1

def active (c : Code) (k d : Nat) :=
  c.tags.toArray[k]? == some (if d = 0 then 0 else 1)

-- All legal pairs, including the inactive digit, have a unique
-- preimage. No hypothesis on the candidate generator is necessary.
def verify (c : Code) (n : Nat) : Bool :=
  let m := c.width
  let tags := c.tags.toArray
  let on := fun k d => tags[k]? == some (if d = 0 then 0 else 1)
  ((List.range n).all fun j =>
    let (k,d) := c.put j
    k < m && d < 3 && on k d && c.get k d == j) &&
  (List.range m).all fun k => (List.range 3).all fun d =>
    !on k d || (c.get k d < n && c.put (c.get k d) == (k,d))

def reduce (c : Code) (e : Endpoint) : Endpoint :=
  if e.row = c.row then
    let labels := e.labels.toArray
    ⟨e.row,c.heads.map fun j => labels[j]?.getD 0⟩
  else e

def consistent (c : Code) (n : Nat) (e : Endpoint) : Bool :=
  if e.row = c.row then
    let original := e.labels.toArray
    let fresh := (c.reduce e).labels.toArray
    (List.range n).all fun j => fresh[(c.put j).1]? == original[j]?
  else true

def link (c : Code) (tail : Nat) : Observation :=
  ⟨⟨c.row,c.tags⟩,⟨tail,[0,1,1]⟩⟩

def table (c : Code) (v : View) : View :=
  ⟨v.sizes.set c.row c.width ++ [3],
   c.link v.sizes.length :: v.tests.map fun t => ⟨c.reduce t.left,c.reduce t.right⟩⟩

def up (c : Code) (js : List Nat) :=
  let (k,d) := c.put (js[c.row]?.getD 0)
  js.set c.row k ++ [d]

def down (c : Code) (tail : Nat) (xs : List Nat) :=
  (xs.take tail).set c.row (c.get (xs[c.row]?.getD 0) (xs[tail]?.getD 0))
end Code

-- Compare every incident label, including both ends of self links.
-- The old preflight bounds the total number of references.
def group (v : View) (i n : Nat) : Code := Id.run do
  let labels := v.tests.flatMap fun t => [t.left,t.right].filterMap fun e =>
    if e.row = i then some e.labels.toArray else none
  let mut seen : Std.TreeMap (List Nat) Nat := {}
  let mut entries : Array (Nat × Nat) := #[]
  let mut address := Array.replicate n (0,0)
  for j in [:n] do
    let sig := labels.map fun ls => ls[j]?.getD 0
    if let some k := seen[sig]? then
      let first := (entries[k]?.getD (j,j)).1
      entries := entries.setIfInBounds k (first,j)
      address := (address.setIfInBounds first (k,1)).setIfInBounds j (k,2)
      seen := seen.erase sig
    else
      let k := entries.size
      entries := entries.push (j,j)
      address := address.setIfInBounds j (k,0)
      seen := seen.insert sig k
  return ⟨i,entries.toList.map Prod.fst,
    entries.toList.map (fun xy => if xy.1 = xy.2 then 0 else 1),address,entries⟩

def check (v : View) (c : Code) : Bool :=
  v.paid && match v.sizes[c.row]? with
  | none => false
  | some n => c.verify n &&
    (v.tests.all fun t => c.consistent n t.left && c.consistent n t.right) &&
    (c.table v).paid

def step (v : View) (i : Nat) : Option Code := do
  guard v.paid
  let n ← v.sizes[i]?
  let c := group v i n
  guard (c.width + 3 ≤ n && check v c)
  return c

structure Codebook where
  physical : View
  encode : List Nat → List Nat
  decode : List Nat → List Nat

def skip (v : View) : Codebook := ⟨v,id,id⟩

def prepend (v : View) (c : Code) (next : Codebook) : Codebook :=
  ⟨next.physical,next.encode ∘ c.up,c.down v.sizes.length ∘ next.decode⟩

def cheaper (v w : View) : Bool :=
  let a := v.price
  let b := w.price
  b.1 ≤ a.1 && b.2 ≤ a.2 && b != a

-- Six is the smallest width where replacing pairs and appending a
-- ternary selector can avoid increasing the total selector count.
def widest (v : View) (tried : List Nat) : Option Nat :=
  let (_,result) := v.sizes.zipIdx.foldl (fun (best,k) (n,i) =>
    if n > best && !tried.contains i then (n,some i) else (best,k)) (5,none)
  result

-- One structural pass counts positions, tests and both endpoint
-- widths per test. Ordered grouping and pricing can add logarithmic
-- comparisons per entry. A newly inserted link references at most n
-- positions when replacing a row of width n.
def work (v : View) :=
  1 + v.sizes.sum + v.tests.length + budget v.sizes v.tests

def seek : Nat → Nat → View → List Nat → Codebook
  | 0,_,v,_ => skip v
  | r+1,credit,v,tried =>
    let fee := work v
    if fee > credit then skip v else
    match widest v tried with
    | none => skip v
    | some i =>
      match step v i with
      | none => seek r (credit-fee) v (i::tried)
      | some c =>
        if cheaper v (c.table v) then prepend v c (seek r (credit-fee) (c.table v) tried)
        else seek r (credit-fee) v (i::tried)

-- At most one inspection per bit of the largest original width
-- (at most twelve). Each attempted table must independently pass the
-- same checks on selector width, tests and all endpoint references.
def pack (v : View) : Codebook :=
  if v.paid then
    let bits := (v.sizes.max?.getD 0).log2 + 1
    seek bits (bits * work v) v []
  else skip v

#print axioms pack
end No.ChoiceRelation.Pairing
