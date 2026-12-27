import ChoiceResolvedArcs

/- The expanded rows are canonical functions of the original ordinals.
   A selected reference is never replaced by the body it denotes. -/
namespace No.ChoiceRelation.Resolved
set_option autoImplicit false
open Partial (Reduction)
open ChoiceTape (Within)

variable {base : Nat} {rows : List Data} {js vs full : List Nat} {q : Reduction}

theorem restore (ok : Within (widths rows) js) (sound : Sound base rows)
    (codes : Within (slots base rows) vs) :
    constraints base rows (js ++ vs) ↔
      Valid base rows js ∧ numbered base rows js = js ++ vs := by
  rw [constraints_iff sound ok codes]
  constructor
  · intro valid
    have same := unique sound.prior ok ⟨valid.length,valid.values⟩
    exact ⟨⟨_,valid⟩,by rw [numbered,same,(decode codes).1]⟩
  · rintro ⟨⟨ks,valid⟩,same⟩
    have spec : Values base rows js ks := ⟨valid.length,valid.values⟩
    rw [numbered,unique sound.prior ok spec] at same
    rw [← List.append_cancel_left same,(encode sound.prior ok spec).2]
    exact valid

private theorem lifted (sound : Sound base rows) (ok : Valid base rows js) :
    constraints base rows (numbered base rows js) := by
  obtain ⟨ks,h⟩ := ok
  have spec : Values base rows js ks := ⟨h.length,h.values⟩
  have codes := (encode sound.prior h.within spec).1
  rw [← unique sound.prior h.within spec] at codes
  exact (restore h.within sound codes).mpr ⟨⟨ks,h⟩,rfl⟩

def connected (base : Nat) (rows : List Data) :=
  let vs := vocabulary base rows
  Switch.lower (widths rows ++ slots base rows)
    (links base rows vs)
    (copies base rows.length vs.length (assignments rows ++ requests rows))

theorem routes (hit : lower base rows = some q) :
    sane base rows ∧
    ((∃ ls, directLinks base rows = some ls ∧ Partial.lower (widths rows) ls = some q) ∨
      ∃ p, connected base rows = some p ∧
        q = ⟨p.sizes,p.tests,fun js => p.lift (numbered base rows js)⟩) := by
  simp [lower,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,sane,run⟩ := hit
  refine ⟨sane,?_⟩
  split at run
  · rename_i ls links
    exact .inl ⟨ls,links,run⟩
  simp [coupled,guard,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,p,h,rfl⟩ := run
  exact .inr ⟨p,h,rfl⟩

theorem lower_prefix (hit : lower base rows = some q) (len : js.length = rows.length) :
    (q.lift js).take rows.length = js := by
  rcases (routes hit).2 with ⟨_,_,placed⟩ | ⟨p,placed,rfl⟩
  · obtain ⟨_,rfl⟩ := Partial.lowered placed
    rw [← len]; simp [Partial.reduce]
  have retained := Switch.lower_prefix (js:=numbered base rows js) placed
  have room : rows.length ≤ (numbered base rows js).length := by simp [numbered,len]
  change (p.lift (numbered base rows js)).take _ = _
  rw [←Nat.min_eq_left room,←List.take_take,retained,← len]
  simp [numbered]

theorem lower_complete (hit : lower base rows = some q) (ok : Valid base rows js) :
    ChoiceRelation.Valid q.sizes q.tests (q.lift js) ∧ (q.lift js).take rows.length = js := by
  have len : js.length = rows.length := by
    obtain ⟨_,h⟩ := ok
    simpa [widths] using h.within.length_eq
  refine ⟨?_,lower_prefix hit len⟩
  obtain ⟨valid,direct | coupled⟩ := routes hit
  · obtain ⟨_,links,placed⟩ := direct
    exact (Partial.lower_complete placed
      ((direct_iff links (sane_ok valid).prior valid).mpr ok)).1
  · obtain ⟨_,placed,rfl⟩ := coupled
    exact (Switch.lower_complete placed (lifted (sane_ok valid) ok)).1

theorem lower_exact (hit : lower base rows = some q) :
    ChoiceRelation.Valid q.sizes q.tests full ↔
      Valid base rows (full.take rows.length) ∧ q.lift (full.take rows.length) = full := by
  constructor
  · intro ok
    obtain ⟨valid,direct | coupled⟩ := routes hit
    · obtain ⟨_,links,placed⟩ := direct
      have pair := (Partial.lower_exact placed).mp ok
      rw [direct_iff links (sane_ok valid).prior valid] at pair
      simpa only [widths,List.length_map] using pair
    · obtain ⟨_,placed,rfl⟩ := coupled
      obtain ⟨constraints,unpack⟩ := (Switch.lower_exact placed).mp ok
      obtain ⟨original,extra,split,within,codes⟩ := Within.append_iff.mp constraints.1.1
      rw [split] at constraints unpack
      obtain ⟨proved,same⟩ := (restore within (sane_ok valid) codes).mp constraints
      have len : original.length = rows.length := by simpa [widths] using within.length_eq
      have left := congrArg (List.take rows.length) split
      have bound : rows.length ≤ (widths rows ++ slots base rows).length := by simp [widths]
      rw [List.take_take,Nat.min_eq_left bound,← len,List.take_left] at left
      rw [←len,left]
      exact ⟨proved,by simp only [same,unpack]⟩
  rintro ⟨ok,eq⟩
  rw [←eq]
  exact (lower_complete hit ok).1

theorem lower_budget (hit : lower base rows = some q) :
    q.sizes.sum ≤ 4095 ∧ q.tests.length ≤ 16384 ∧
    (q.tests.map fun t => t.left.labels.length + t.right.labels.length).sum ≤ 3 * 16384 := by
  rcases (routes hit).2 with ⟨_,_,placed⟩ | ⟨p,placed,rfl⟩
  · exact Partial.lower_budget placed
  have budget := Switch.lower_budget placed
  exact budget

#print axioms lower_budget

#print axioms lower_exact
#print axioms lower_complete
#print axioms lower_prefix
end No.ChoiceRelation.Resolved
