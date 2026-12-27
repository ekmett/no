import LFSequenceCaller
import LFSequenceDispatch

namespace No.LFSequencePlan.Dispatch.Selected
set_option autoImplicit false
variable {source path : String} (t : Selected source path)

def display (words : List Nat) : Option String := do
  guard (Record.check t.tape words)
  let (goals,terms) ← t.decodePair words
  renderPair t.s source.utf8ByteSize goals terms

def values := writeValues t.tape (fun _ => t.solve) t.project
def proof := writeProof t.tape (fun _ => t.solve) t.display

theorem displayed {ws : List Nat} {out : String} (shown : t.display ws = some out) :
    Record.check t.tape ws = true ∧ ∃ gs ts,
      t.decodePair ws = some (gs,ts) ∧ interpretPair t.s out = some (gs,ts) := by
  simp [display,Option.bind_eq_some_iff,guard] at shown
  obtain ⟨checked,gs,ts,decoded,shown⟩ := shown
  exact ⟨checked,gs,ts,decoded,renderPair_ok shown⟩

#print axioms displayed
#print axioms proof
#print axioms values
end No.LFSequencePlan.Dispatch.Selected
