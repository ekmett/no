import PermutationExact

/- A change of variable names acts on the original supply positions.
   The solver is not used by these checks. -/
namespace No.PermutationRelation.Examples
set_option autoImplicit false

private def edge (i j : Nat) (l r : List Nat) : Observation := ⟨⟨i,l⟩,⟨j,r⟩⟩

private def row : Row Nat := ⟨[3,3],[3,3],none⟩
private def conflict := [edge 0 1 [5,7] [5,7],edge 1 0 [5,7] [7,5]]

private theorem impossible {js} (ok : Valid [row,row] conflict js) : False := by
  have tests := ok.2
  simp only [conflict,List.forall_mem_cons,Observation.Agrees,edge] at tests
  obtain ⟨x,y,atX,atY,h⟩ := tests.1
  obtain ⟨y',x',atY',atX',k⟩ := tests.2.1
  cases Option.some.inj (atX.symm.trans atX')
  cases Option.some.inj (atY.symm.trans atY')
  have first : row.Allows x := by
    cases ok.1 with
    | cons a _ => cases atX; exact a
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (first.1.2.mem_iff.mpr
    (show 0 ∈ List.range row.supply.length by decide))
  have eq := congrArg (fun l => l[i]?) (h.trans k)
  simp [Permutation.addresses,hi] at eq

theorem conflicting_cycle : ∃ p, build [row,row] conflict = some p ∧
    ∀ ws, Record.check p.plan ws = false := by
  have ready : (build [row,row] conflict).isSome := by
    apply build_iff.mpr
    refine ⟨by decide,?_,by decide,?_⟩
    · simp [Row.WellFormed,row]
    intro p hit
    have count := (place_limits hit (by decide)).2.1
    rw [joins_length ((preflight_iff.mp (by decide : preflight [row,row] conflict)).2.2.2.2.2)]
    have cost : (widths [row,row]).sum = 4 := rfl
    rw [cost] at count
    simp [conflict,edge]
    split <;> split <;> omega
  obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp ready
  refine ⟨p,hit,fun ws => Bool.eq_false_iff.mpr ?_⟩
  intro accepted
  obtain ⟨_,bind,range,_⟩ := Record.check_iff.mp accepted
  exact impossible (sound hit (Record.prepare_iff.mpr ⟨bind,range⟩) accepted).1

private def replay (p : Tape) (js : List (List Nat)) : Option (List Nat) := do
  let ws ← p.encode js
  let xs ← Record.prepare p.plan ws
  guard (Record.check p.plan ws && p.decode (Record.values xs) == js)
  return ws

-- Non-involutive rotation on sparse addresses, with two different
-- callers on the same tape. A crossing fails both ways.
#guard Id.run do
  let flat : Row Nat := ⟨[1,1,1],[1,1,1],none⟩
  let t := edge 0 1 [2^200,41,3] [3,2^200,41]
  let some p := build [flat,flat] [t] | return false
  let some a := replay p [[0,1,2],[1,2,0]] | return false
  let some b := replay p [[2,1,0],[0,2,1]] | return false
  return a != b && (p.encode [[0,1,2],[0,2,1]]).isNone &&
    (p.encode [[2,1,0],[1,2,0]]).isNone

-- Mixed labels, a pin, and an incompatible address set. Reuse the
-- original private words to exercise the observation gates directly.
#guard Id.run do
  let rs : List (Row Nat) :=
    [⟨[5,5,9],[5,9,5],some [1,2,0]⟩,⟨[9,5,5],[5,9,5],none⟩]
  let some p := build rs [edge 0 1 [7,23,5] [5,7,23]] | return false
  let some q := build rs [edge 0 1 [7,23,5] [3,7,23]] | return false
  let some ws := replay p [[1,2,0],[2,0,1]] | return false
  return !Record.check q.plan ws && (p.encode [[0,2,1],[1,0,2]]).isNone

#print axioms conflicting_cycle
end No.PermutationRelation.Examples
