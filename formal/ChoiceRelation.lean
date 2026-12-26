import ChoiceRows

/- A label is an opaque natural key. Group actual occurrences on each
   side, then emit once per key in increasing order. No range depends
   on the numerical magnitude of any key. -/
namespace No.ChoiceRelation
set_option autoImplicit false

abbrev Clause := List Nat × List Nat

def Same (v : Values) (c : Clause) := (c.1.map v).sum = (c.2.map v).sum

def Small (v : Values) (c : Clause) := (c.1.map v).sum ≤ 1 ∧ (c.2.map v).sum ≤ 1

def Before (i : Nat) (c : Clause) := (∀ k ∈ c.1, k < i) ∧ (∀ k ∈ c.2, k < i)

def Endpoint.buckets (e : Endpoint) (offsets : Array Nat) : Nat → List Nat :=
  let groups := e.labels.zipIdx.groupByKey Prod.fst
  let start := offsets[e.row]?.getD 0
  fun k => (groups[k]?.getD []).map fun p => start+p.2

def Observation.keys (t : Observation) :=
  ((t.left.labels ++ t.right.labels).groupByKey id).keys.mergeSort

def Observation.clauses (t : Observation) (offsets : Array Nat) : List Clause :=
  let l := t.left.buckets offsets
  let r := t.right.buckets offsets
  t.keys.map fun k => (l k,r k)

-- A partially applied buckets can compile to a fresh groupByKey on
-- every lookup. Bind the tables themselves outside the key traversal.
private def indexedClauses (t : Observation) (offsets : Array Nat) : List Clause :=
  let left := t.left.labels.zipIdx.groupByKey Prod.fst
  let right := t.right.labels.zipIdx.groupByKey Prod.fst
  let i := offsets[t.left.row]?.getD 0
  let j := offsets[t.right.row]?.getD 0
  t.keys.map fun k =>
    ((left[k]?.getD []).map fun p => i+p.2,
     (right[k]?.getD []).map fun p => j+p.2)

@[csimp] private theorem indexed_eq : Observation.clauses = indexedClauses := rfl

def clauses (ns : List Nat) (tests : List Observation) : List Clause :=
  let positions := (starts 1 ns).toArray
  tests.flatMap fun t => t.clauses positions

-- Account for every reference to a row before expanding any groups.
-- Each addition or equality gate can cover at most three occurrences.
def Observation.width (ns : Array Nat) (t : Observation) :=
  ns[t.left.row]?.getD 0 + ns[t.right.row]?.getD 0

def budget (ns : List Nat) (tests : List Observation) :=
  let sizes := ns.toArray
  tests.foldl (fun n t => n + t.width sizes) 0

def preflight (ns : List Nat) (tests : List Observation) : Bool :=
  ns.length ≤ 4095 && tests.length ≤ 16384 && ns.sum ≤ 4095 &&
  ns.all (fun n => decide (0 < n)) && budget ns tests ≤ 3 * 16384 &&
  let sizes := ns.toArray
  tests.all fun t =>
    sizes[t.left.row]? == some t.left.labels.length &&
    sizes[t.right.row]? == some t.right.labels.length

#print axioms indexed_eq
#print axioms preflight
#print axioms clauses
end No.ChoiceRelation
