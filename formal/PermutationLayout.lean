import PermutationWires

/- Lay out each row once. Observations can name arbitrary earlier or
   later rows, repeatedly, without expanding a product of choices. -/
namespace No.PermutationRelation
set_option autoImplicit false

abbrev Ports := List (Nat → Nat)

structure Layout where
  slots : Record.Slots
  gates : List Gate
  wires : Ports
  decode : Values → List (List Nat)
  inputs : List (List Nat) → Option (List Nat)

def empty : Layout :=
  ⟨[],[],[],fun _ => [],fun _ => some []⟩

def prepend (b : Slice) (p : Layout) : Layout :=
  ⟨b.slots ++ p.slots,b.gates ++ p.gates,b.wire :: p.wires,
    fun v => b.order v :: p.decode v,
    fun js => do
      let j::rest := js | failure
      let head ← b.inputs j
      return head ++ (← p.inputs rest)⟩

variable {α : Type}

def place [DecidableEq α] : Nat → List (Row α) → Option Layout
  | _,[] => some empty
  | i,r::rs => do
    let b ← slice i r
    return prepend b (← place (i+b.slots.length) rs)

def port (ws : Array (Nat → Nat)) (n : Nat) := ws[n]?.getD (fun _ => 0)

def joins (ws : Ports) (ts : List Observation) :=
  let table := ws.toArray
  ts.flatMap fun t =>
    links t.left.labels t.right.labels (port table t.left.row) (port table t.right.row)

def widths (rs : List (Row α)) := rs.map (fun r => r.supply.length)

def Endpoint.fits (sizes : Array Nat) (e : Endpoint) :=
  sizes[e.row]? == some e.labels.length && decide e.labels.Nodup

-- Charge repeated references before checking or grouping their labels.
def budget (rs : List (Row α)) (ts : List Observation) :=
  let ns := (widths rs).toArray
  ts.foldl (fun z t => z + ns[t.left.row]?.getD 0 + ns[t.right.row]?.getD 0) 0

def preflight (rs : List (Row α)) (ts : List Observation) :=
  rs.length ≤ 4096 && ts.length ≤ 16384 && (widths rs).sum ≤ 4096 &&
  rs.all (fun r => decide (r.supply.length ≤ 256)) && budget rs ts ≤ 32768 &&
  let ns := (widths rs).toArray
  ts.all fun t => t.left.fits ns && t.right.fits ns

structure Tape where
  plan : Record.Plan
  decode : Values → List (List Nat)
  encode : List (List Nat) → Option (List Nat)

def tape [DecidableEq α] (rs : List (Row α)) (ts : List Observation) (p : Layout)
    (gs : List Gate) : Tape :=
  ⟨⟨256,p.slots,gs⟩,p.decode,fun js => do
    guard (check rs ts js)
    p.inputs js⟩

def build [DecidableEq α] (rs : List (Row α)) (ts : List Observation) : Option Tape := do
  guard (preflight rs ts)
  let p ← place 0 rs
  let gs := p.gates ++ joins p.wires ts
  guard (gs.length ≤ 16384)
  return tape rs ts p gs

def framed (p : Tape) (post : List Nat) : Record.Plan :=
  { p.plan with slots := p.plan.slots ++ post.map some }

#print axioms build
#print axioms framed
end No.PermutationRelation
