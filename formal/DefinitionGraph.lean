import EventText

/- A linked body may disappear when its last use reduces. A surviving
   occurrence must still point to the unique earlier declaration. -/
namespace No.EventText
open Core CheckEvents

private def residualNode (rows : DeclarationRows) : Option (Option Nat) := do
  match rows.positions with
  | [] => return none
  | [i] =>
    let [_,body] ← rows.refs i | failure
    guard (0 < body ∧ body ≤ i)
    return some body
  | _ => failure

-- A preserved occurrence requires the definition and both its prior
-- references. A graph after reduction may omit the declaration exactly
-- when no occurrence remains. Addresses are local to this graph.
def readResidual (s : Header) (name : String) (slot : Nat) (text : String) :
    Option (Graph × Option Nat) := do
  let rows ← readDeclarationRows s name slot text
  return (rows.graph,← residualNode rows)

private theorem residual_parsed {s name slot dag g node}
    (ok : readResidual s name slot dag = some (g,node)) :
    ∃ rows, readDeclarationRows s name slot dag = some rows ∧
      g = rows.graph ∧ residualNode rows = some node := by
  simp only [readResidual,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨rows,read,_,hit,eq⟩ := ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨rows,read,rfl,hit⟩

def readDefinition (s : Header) (name : String) (slot : Nat) (text : String) :
    Option (Graph × Nat) := do
  let (g,some k) ← readResidual s name slot text | failure
  return (g,k)

theorem readDefinition_iff {s name slot dag g body} :
    readDefinition s name slot dag = some (g,body) ↔
      readResidual s name slot dag = some (g,some body) := by
  unfold readDefinition
  cases readResidual s name slot dag with
  | none => simp
  | some x =>
    obtain ⟨g',_|k⟩ := x <;> simp

theorem readResidual_absent {s name slot dag g}
    (ok : readResidual s name slot dag = some (g,none)) :
    ∀ j, g.code j ≠ some (.global slot) := by
  obtain ⟨rows,read,rfl,rest⟩ := residual_parsed ok
  obtain ⟨_,first,atSlot⟩ := declaration_positions read
  unfold residualNode at rest
  split at rest <;> try contradiction
  · rename_i empty
    rintro (_|i) hit
    · simp [first] at hit
    · have mem := (atSlot i).mpr hit
      simp [empty] at mem
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    split at eq <;> try contradiction
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    simp at eq

theorem readDefinition_unique {s name slot dag g body}
    (ok : readDefinition s name slot dag = some (g,body)) :
    (∃ ty, s.objects[slot]? = some (name,ty)) ∧
    ∃ i, g.code i = some (.global slot) ∧ 0 < body ∧ body < i ∧
      ∀ j, g.code j = some (.global slot) → j = i := by
  obtain ⟨rows,read,rfl,rest⟩ := residual_parsed (readDefinition_iff.mp ok)
  obtain ⟨declared,first,atSlot⟩ := declaration_positions read
  refine ⟨declared,?_⟩
  unfold residualNode at rest
  split at rest <;> try contradiction
  next => simp at rest
  next i one =>
    obtain ⟨c,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest <;> try contradiction
    next a b refs =>
      obtain ⟨_,prior,done⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj (Option.some.inj done)
      have bounds : 0 < b ∧ b ≤ i := by simpa [guard] using prior
      refine ⟨i+1,(atSlot i).mp (by simp [one]),bounds.1,Nat.lt_succ_of_le bounds.2,?_⟩
      intro j hit
      cases j with
      | zero => simp [first] at hit
      | succ j =>
        have found := (atSlot j).mpr hit
        rw [one,List.mem_singleton] at found
        exact congrArg Nat.succ found

theorem readDefinition_slot {s name slot dag g body}
    (ok : readDefinition s name slot dag = some (g,body)) :
    (∃ ty, s.objects[slot]? = some (name,ty)) ∧
    ∃ i, g.code i = some (.global slot) ∧ 0 < body ∧ body < i := by
  obtain ⟨declared,i,code,pos,earlier,_⟩ := readDefinition_unique ok
  exact ⟨declared,i,code,pos,earlier⟩

#print axioms readDefinition_unique
#print axioms readDefinition_slot

-- Separate readings of one signature cannot disagree at the same
-- projected slot, even if the graph addresses differ.
theorem same_residual_projection {s text g i p name slot dag out node j q}
    (input : readGraph s text = some g) (lhs : g.projection i = some p)
    (output : readResidual s name slot dag = some (out,node))
    (rhs : out.projection j = some q) (same : p.slot = q.slot) : p = q := by
  obtain ⟨rows,read,rfl,_⟩ := residual_parsed output
  exact (declaration_projection read rhs).2 input lhs same

#print axioms same_residual_projection

theorem residual_projection {s name slot dag g node i p}
    (ok : readResidual s name slot dag = some (g,node))
    (hit : g.projection i = some p) :
    s.objects.length ≤ p.slot ∧
      (s.objects ++ s.projections)[p.slot]? = some (p.owner.operatorName p.mode,p.form) := by
  obtain ⟨rows,read,rfl,_⟩ := residual_parsed ok
  exact (declaration_projection read hit).1

#print axioms readResidual_absent
#print axioms residual_projection

end No.EventText
