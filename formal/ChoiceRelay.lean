import ChoicePartial

/- A local row records the selected source ordinal and the key it
   denotes. An endpoint can have many positions for one key. Those
   positions stay distinct in the original row. -/
namespace No.ChoiceRelation.Relay
set_option autoImplicit false

abbrev Input := Sum Nat Endpoint

def value (t : Input) (full : List Nat) : Option Nat :=
  match t with
  | .inl k => some k
  | .inr e => e.lookup full

def support : Input → List Nat
  | .inl k => [k]
  | .inr e => (Std.TreeSet.ofList e.labels).toList

def cells (ins : List Input) : List (Nat × Nat) :=
  ins.zipIdx.flatMap fun (t,j) => (support t).map (j,·)

-- The first link always checks the source choice. Every subsequent
-- link checks only the keys of cells for its own ordinal.
def links (row slot : Nat) (ins : List Input) (cs : List (Nat × Nat)) : List Partial.Link :=
  ⟨slot,cs.map (some ∘ Prod.fst),⟨row,List.range ins.length⟩⟩ ::
    ins.zipIdx.filterMap fun (t,i) =>
      match t with
      | .inl _ => none
      | .inr e => some ⟨slot,cs.map (fun (j,k) => if i = j then some k else none),e⟩

#print axioms cells
#print axioms links
end No.ChoiceRelation.Relay
