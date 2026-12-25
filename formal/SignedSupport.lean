import AnswerShuffle
import SignedText

/- Enumeration uses exact integers and may admit a larger support than
   the selected word width. Apply the bound before forgetting witnesses. -/
namespace No.SignedText
open AnswerSupport

theorem enumerated {d : Problem} {rows} (ok : enumerate d.query = some rows) (row : List Int) :
    (build d row.toArray).isSome = true ↔ row ∈ rows ∧ Fits d.plan.k d.query row.toArray := by
  rw [succeeds,(exact ok).2]

-- This is a property of the chosen full witness. Another hidden
-- completion of this same key can have a different intermediate range.
theorem selected {d : Problem} {mask p draws key row} (ok : visible d.query mask = some p)
    (hit : (key,row) ∈ (AnswerShuffle.run p (AnswerShuffle.resolved p) draws).entries) :
    select mask row = key ∧
      ((∃ full, build d row.toArray = some full) ↔ Fits d.plan.k d.query row.toArray) := by
  obtain ⟨stmt,shown⟩ := AnswerShuffle.checked ok hit
  refine ⟨shown,?_⟩
  rw [← Option.isSome_iff_exists,succeeds,and_iff_right stmt]

-- Adequacy can be established on the finite unprojected census. No
-- assumption that the sampled key has only one completion is needed.
theorem sufficient {d : Problem} {rows} (ok : enumerate d.query = some rows)
    (bound : ∀ row ∈ rows, Fits d.plan.k d.query row.toArray)
    {mask p} (shown : visible d.query mask = some p) (key : List Int) :
    (∃ i, p.key? i = some key ∧ p.accepts key = true) ↔
      ∃ row full, build d row.toArray = some full ∧ select mask row = key := by
  rw [rank_exact shown]
  constructor
  · rintro ⟨row,stmt,eq⟩
    obtain ⟨full,built⟩ := complete (d:=d) stmt (bound row (((exact ok).2 row).mpr stmt))
    exact ⟨_,full,built,eq⟩
  · rintro ⟨row,_,built,eq⟩
    exact ⟨row,(build_ok built).1,eq⟩

#print axioms enumerated
#print axioms selected
#print axioms sufficient
end No.SignedText
