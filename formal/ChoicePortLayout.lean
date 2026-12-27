import ChoicePort

/- Each site retains its candidate selector. Its operand positions
   are shared across alternatives. An inactive position has width
   one and hence the unique digit zero. -/
namespace No.ChoiceRelation.Port
set_option autoImplicit false
open ChoiceTape (Within)

abbrev Shape := List (List (List Nat))

def arity (row : List (List Nat)) :=
  row.foldr (fun ns n => max ns.length n) 0

-- Indexing a list for every column would rescan every candidate's
-- prefix. Convert once and read each cell of the rectangle once.
def columns (i : Nat) (row : List (List Nat)) : List Slot :=
  let matrix := row.map List.toArray
  (List.range (arity row)).map fun k =>
    ⟨i,matrix.map (fun ns => ns[k]?.getD 1)⟩

def layout (s : Shape) : List Slot :=
  s.zipIdx.flatMap fun (row,i) => columns i row

def layoutCost (s : Shape) := (s.map fun row => arity row * row.length).sum

def checkedLayout (s : Shape) : Option (List Slot) := do
  guard (layoutCost s ≤ 4095)
  return layout s

def Rows : Shape → List Nat → List (List Nat) → Prop
  | [],[],[] => True
  | row::s,j::js,d::ds =>
    ∃ ns, row[j]? = some ns ∧ Within ns d ∧ Rows s js ds
  | _,_,_ => False

def pack : Shape → List (List Nat) → List Nat
  | row::s,d::ds => d ++ List.replicate (arity row - d.length) 0 ++ pack s ds
  | _,_ => []

def unpack : Shape → List Nat → List Nat → List (List Nat)
  | row::s,j::js,digits =>
    digits.take (row[j]?.getD []).length :: unpack s js (digits.drop (arity row))
  | _,_,_ => []

#print axioms layout
#print axioms checkedLayout
#print axioms pack
#print axioms unpack
end No.ChoiceRelation.Port
