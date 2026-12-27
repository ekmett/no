import ChoiceRelation

/- One row for each independent operand position at a site.
   A branch owns a contiguous interval of that row. The observation
   ties the interval to the original site selector. -/
namespace No.ChoiceRelation.Port
set_option autoImplicit false

structure Slot where
  row : Nat
  widths : List Nat

def Fits (ns : List Nat) (ps : List Slot) :=
  ∀ p ∈ ps, ns[p.row]? = some p.widths.length

def Valid (ps : List Slot) (js digits : List Nat) :=
  match ps,digits with
  | [],[] => True
  | p::rest,d::ds => (∃ j n, js[p.row]? = some j ∧ p.widths[j]? = some n ∧ d < n) ∧
      Valid rest js ds
  | _,_ => False

def tags (start : Nat) (widths : List Nat) :=
  (widths.zipIdx start).flatMap fun (n,i) => List.replicate n i

def Slot.test (p : Slot) (i : Nat) : Observation :=
  ⟨⟨p.row,List.range p.widths.length⟩,⟨i,tags 0 p.widths⟩⟩

def sizes (ps : List Slot) := ps.map (fun p => p.widths.sum)

def tests (start : Nat) (ps : List Slot) :=
  (ps.zipIdx start).map fun (p,i) => p.test i

def Slot.offset (p : Slot) (js : Array Nat) := (p.widths.take (js[p.row]?.getD 0)).sum

def encode (ps : List Slot) (js ds : List Nat) :=
  let digits := js.toArray
  List.zipWith (fun (p : Slot) d => p.offset digits + d) ps ds

def decode (ps : List Slot) (js ws : List Nat) :=
  let digits := js.toArray
  List.zipWith (fun (p : Slot) w => w - p.offset digits) ps ws

#print axioms encode
#print axioms decode
#print axioms tests

end No.ChoiceRelation.Port
