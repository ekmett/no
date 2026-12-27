import ChoiceDemand
import ChoiceRelay

/- A live key is either readable at an existing position or uses a
   single extra choice local to its own row. All original ordinals
   remain in front, including choices between equal values. -/
namespace No.ChoiceRelation.Resolved.Local
set_option autoImplicit false

structure Node where
  row : Nat
  cells : List (Nat × Nat)
  links : List Partial.Link

def Node.digit (js ks : Array Nat) (c : Node) :=
  c.cells.idxOf (js[c.row]?.getD 0,ks[c.row]?.getD 0)

structure Plan where
  views : Array (Option Endpoint) := #[]
  nodes : Array Node := #[]
  room : Nat
  refs : Nat := 3*16384

def Plan.sizes (p : Plan) := p.nodes.toList.map (fun c => c.cells.length)
def Plan.links (p : Plan) := p.nodes.toList.flatMap Node.links
def Plan.draw (p : Plan) (js ks : List Nat) :=
  p.nodes.toList.map (Node.digit js.toArray ks.toArray)

def Plan.bind (p : Plan) (e : Option Endpoint) : Plan :=
  {p with views := p.views.push e}

def Plan.input (p : Plan) (base v : Nat) : Option Relay.Input :=
  if v < base then some (.inl (result base [] p.views.size v))
  else (p.views[v-base]?.join).map Sum.inr

-- Reserve the full endpoint before deduplicating it. A repeated
-- parent reference pays again even if the keys are shared.
private def allowance (xs : List Relay.Input) (fuel : Nat) : Option Nat := do
  let mut left := fuel
  for x in xs do
    let cost := match x with
      | .inl _ => 1
      | .inr e => e.labels.length
    guard (cost ≤ left)
    left := left-cost
  return left

def Plan.add (p : Plan) (shift : Nat) (xs : List Relay.Input)
    (cs : List (Nat × Nat)) (refs : Nat) : Plan :=
  let slot := shift+p.nodes.size
  let links := Relay.links p.views.size slot xs cs
  ⟨p.views.push (some ⟨slot,cs.map Prod.snd⟩),
    p.nodes.push ⟨p.views.size,cs,links⟩,p.room-cs.length,refs⟩

def step (base shift : Nat) (live : Std.HashSet Nat) (p : Plan) (r : Data) : Option Plan := do
  if !live.contains p.views.size then return p.bind none
  if r.values.all (fun v => decide (v < base)) then
    return p.bind (some ⟨p.views.size,r.values.map (result base [] p.views.size)⟩)
  if let [v] := r.values then
    let e ← p.views[v-base]?.join
    return p.bind (some e)
  let xs ← r.values.mapM (p.input base)
  let remaining ← allowance xs p.refs
  let cs := Relay.cells xs
  guard (cs.length ≤ p.room)
  let cost := xs.length + (1 + xs.countP Sum.isRight)*cs.length
  guard (cost ≤ remaining)
  return p.add shift xs cs (remaining-cost)

def build (base : Nat) (rows : List Data) (roots : List Nat) : Option Plan := do
  guard (rows.length ≤ 4095 ∧ (widths rows).sum ≤ 4095)
  let live := demand base rows roots
  rows.foldlM (step base rows.length live) {room:=4095-(widths rows).sum}

#print axioms build
end No.ChoiceRelation.Resolved.Local
