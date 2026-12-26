import ChoiceCompact

/- Equality on a graph of positions is not a product of independent
   choices. Neither compilation nor the width checks need a witness. -/
namespace No.ChoiceRelation.Examples
set_option autoImplicit false

private def edge (i j : Nat) (a b : List Nat) : Observation := ⟨⟨i,a⟩,⟨j,b⟩⟩

private def identity (i j : Nat) := edge i j [0,1] [0,1]

private def swap (i j : Nat) := edge i j [0,1] [1,0]

private def cycle := [identity 0 1,identity 1 2,swap 2 0]

-- Two identity edges propagate the label back to its opposite.
-- This argument uses only the three observations, even if the rows
-- occur inside a longer list of supplied positions.
private theorem impossible {ns js} (ok : Valid ns cycle js) : False := by
  have all := ok.2
  simp only [cycle,List.forall_mem_cons] at all
  obtain ⟨x,first,second⟩ := all.1
  obtain ⟨y,second',third⟩ := all.2.1
  obtain ⟨z,third',last⟩ := all.2.2.1
  cases Option.some.inj (second.symm.trans second')
  cases Option.some.inj (third.symm.trans third')
  change Endpoint.lookup ⟨0,[0,1]⟩ js = some x at first
  change Endpoint.lookup ⟨0,[1,0]⟩ js = some x at last
  cases pick : js[0]? with
  | none => simp [Endpoint.lookup,pick] at first
  | some j =>
    rcases j with _|_|j <;> simp [Endpoint.lookup,pick] at first last <;> omega

theorem odd_cycle : ∃ p, build [2,2,2] cycle = some p ∧
    ∀ ws, Record.check p.plan ws = false := by
  have ok : WellFormed [2,2,2] cycle := by
    simp [WellFormed,cycle,Endpoint.Fits,identity,swap,edge]
  have distinct : ∀ t ∈ cycle, t.left.labels.Nodup ∧ t.right.labels.Nodup := by
    simp [cycle,identity,swap,edge]
  have cap (t : Observation) (mem : t ∈ cycle) : t.keys.length ≤ 4 := by
    rw [Observation.keys,List.length_mergeSort,Std.HashMap.length_keys]
    apply Nat.le_trans (Grouped.size ..)
    simp [cycle,identity,swap,edge] at mem
    rcases mem with rfl|rfl|rfl <;> decide
  have room : Room [2,2,2] cycle := by
    rw [Room,direct_price _ distinct]
    have a := cap (identity 0 1) (by simp [cycle])
    have b := cap (identity 1 2) (by simp [cycle])
    have c := cap (swap 2 0) (by simp [cycle])
    simp [cycle,offset,rows,UnitFlow.cost]
    omega
  obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp (build_iff.mpr ⟨ok,room⟩)
  refine ⟨p,hit,fun ws => Bool.eq_false_iff.mpr ?_⟩
  intro accepted
  obtain ⟨_,valid⟩ := (satisfiable_iff hit).mp ⟨ws,accepted⟩
  exact impossible valid

-- Each of the two orders has a canonical, different record.
private def roundtrip (p : Tape) (js : List Nat) : Option (List Nat) := do
  let ws ← p.encode js
  let xs ← Record.prepare p.plan ws
  guard (Record.check p.plan ws && p.decode (Record.values xs) == js)
  return ws

#guard Id.run do
  let some p := build [2,2] [swap 0 1] | return false
  let some x := roundtrip p [0,1] | return false
  let some y := roundtrip p [1,0] | return false
  return x != y && (p.encode [0,0]).isNone && (p.encode [1,1]).isNone

-- Repeated labels, sparse keys, a missing key on each side, a
-- non-adjacent test, and two readings of the same position.
#guard Id.run do
  let key := 2^200
  let t := edge 0 2 [key,key,1,2] [3,key,1]
  let same := edge 0 0 [1,1,0,0] [1,1,0,1]
  let some p := build [4,1,3] [t,same] | return false
  let some a := roundtrip p [0,0,1] | return false
  let some b := roundtrip p [1,0,1] | return false
  return a != b && (p.encode [2,0,2]).isSome &&
    (p.encode [3,0,1]).isNone && (p.encode [1,0,0]).isNone &&
    (p.encode [1,1,1]).isNone && (build [4,1,2] [t]).isNone

#print axioms odd_cycle
end No.ChoiceRelation.Examples
