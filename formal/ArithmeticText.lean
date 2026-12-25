import SourceText
import ArithmeticLink
import CompareLink
import BoundaryText

namespace No.ArithmeticLink

def validateText (graph source plan record : String) :=
  match Explicit.decode graph, SourceText.problem source plan record with
  | some (a,t), some d => link d.query d.plan d.formula d.inputs a t
  | _,_ => false

theorem text_sound {graph source plan record}
    (ok : validateText graph source plan record = true) :
    ∃ a t d xs c, Explicit.decode graph = some (a,t) ∧
      SourceText.problem source plan record = some d ∧
      Record.prepare d.plan d.inputs = some xs ∧
      Explicit.verify a t = some c ∧ c.ty = Scalar.claim (Record.values xs) d.formula ∧
      Core.Has [] (Core.erase c.term) c.ty ∧
      ∀ v R, Source.statement d.query (Record.values xs) v R := by
  unfold validateText at ok
  split at ok
  · rename_i a t d ha hd
    obtain ⟨xs,c,h⟩ := evidence ok
    exact ⟨a,t,d,xs,c,ha,hd,h⟩
  · contradiction

#print axioms text_sound
end No.ArithmeticLink

namespace No.Compare
open No.Record No.TextRecord

-- Both representations decode into the same private vector. The linker
-- checks that the supplied plan is the original query's ring expansion.
def linkText (graph source original expanded record : String) : Bool :=
  let result : Option Bool := do
    let (a,t) ← Explicit.decode graph
    let p ← decodePlan expanded
    let full ← Boundary.record p record
    let d ← SourceText.problemWith source original full
    return linked d.query d.plan d.formula p full a t
  result == some true

theorem text_evidence {graph source original expanded record}
    (h : linkText graph source original expanded record = true) :
    ∃ a t d xs c, Explicit.decode graph = some (a,t) ∧
      SourceText.problemWith source original d.inputs = some d ∧
      decodePlan expanded = some (compile d.plan) ∧
      Boundary.record (compile d.plan) record = some d.inputs ∧
      check (compile d.plan) d.inputs = true ∧
      expand d.plan (d.inputs.take (d.plan.slots.count none)) = some d.inputs ∧
      prepare d.plan (d.inputs.take (d.plan.slots.count none)) = some xs ∧
      Explicit.verify a t = some c ∧ Core.Has [] (Core.erase c.term) c.ty ∧
      ∀ v R, Source.statement d.query (values xs) v R := by
  simp [linkText, Option.bind_eq_some_iff] at h
  obtain ⟨a,t,ha,p,hp,full,recorded,d,hd,pass⟩ := h
  have checked : check p full = true := by
    unfold linked at pass
    dsimp only at pass
    split at pass
    · contradiction
    · simp only [Bool.and_eq_true] at pass
      exact pass.1.2
  obtain ⟨rfl,ext,ok⟩ := recover pass
  rw [← SourceText.problemWith_inputs hd] at ext ok recorded checked hd
  obtain ⟨xs,c,prepared,verified,_,typed,truth⟩ := ArithmeticLink.evidence ok
  exact ⟨a,t,d,xs,c,ha,hd,hp,recorded,checked,ext,prepared,verified,typed,truth⟩

#print axioms text_evidence
end No.Compare
