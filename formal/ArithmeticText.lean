import SourceText
import ArithmeticLink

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
