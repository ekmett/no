import IndexEvents

/- The constructor and the private unpacker exchange the same payload
   and the same family index after decoding the mixed telescope. -/
namespace No.EventText.Classes
open Index IndexEvents

def validUnpack (h : Header) (d : DataBlock) (j : Nat) : Bool :=
  match d.ctors, h.objects[j]? with
  | [(_, c)], some (_, u) =>
    match readTy [] c with
    | some (.allTy (.arr .one fields (.family k (.ty (.tvar 0) .nil)))) =>
      decide (j = d.first+2 ∧
        readTy [] u = some (.allTy (.arr .one (.family k (.ty (.tvar 0) .nil)) fields))) &&
      h.data.any fun e => decide (e.first = d.first ∧ e.ctors = d.ctors ∧
        e.family.id = d.family.id ∧ 3*k+1 = e.family.id)
    | _ => false
  | _, _ => false

#print axioms validUnpack
end No.EventText.Classes
