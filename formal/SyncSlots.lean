import SyncBankSize
namespace No.SyncPath
set_option autoImplicit false
open UnitFlow (Edge)
open PathTape (Lane FormBlock)
variable {n H i : Nat} {pairs : Points} {rows : List Edge} {labels : List Nat}
  {f : FormBlock} {ls : List Lane}

private theorem counted (xs : List Nat) (k : Nat) :
    (((xs.groupByKey id).map fun _ ys => ys.length)[k]?.getD 0) = xs.count k := by
  simp only [Std.HashMap.getElem?_map]
  have hh : ((xs.groupByKey id)[k]?.getD []).length = xs.count k := by
    simp [Grouped.lookup,List.count_eq_length_filter]
  rw [← hh]
  cases (xs.groupByKey id)[k]? <;> rfl

private def perLane (n H : Nat) (rows : List Edge) (p : Nat × Nat) : Nat :=
  (H+2)*(n+1) + H*(rows.length + 2 + UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.src)) +
    UnitFlow.cost (UnitFlow.rows (n+1) (rows.map Edge.dst))) +
    (if 2 ≤ (rows.map Edge.src).count p.2 then H-1 else 0)

private theorem lanes_exact (made : buildLanes n H rows pairs i = some ls) :
    (pairs.map (perLane n H rows)).sum = (slots ls).length := by
  induction pairs generalizing i ls with
  | nil => cases made; rfl
  | cons p ps ih =>
    simp [buildLanes,Option.bind_eq_some_iff] at made
    obtain ⟨l,head,ls,tail,rfl⟩ := made
    rw [List.map_cons,List.sum_cons,ih tail]
    simp [slots,perLane,PathTape.exactLane head]

theorem slots_exact (hit : buildForm n H pairs rows labels 0 = some f) :
    exactSlots n H pairs rows labels = f.slots.length := by
  simp only [exactSlots,collect_eq,counted,← PathTape.cost_counts]
  rcases built hit with ⟨pt,single,rfl,path⟩|⟨two,_,_,l,ls,b,lanes,bank,rfl,_⟩
  · simp [single,PathTape.exactForm path]
  rw [if_neg (by omega)]
  simp only [finish,PathTape.form,bundle,List.length_append,List.length_cons,List.length_nil]
  rw [bankSlots lanes bank,← lanes_exact lanes]
  rfl

#print axioms slots_exact
end No.SyncPath
