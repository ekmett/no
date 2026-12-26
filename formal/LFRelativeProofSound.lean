import LFRelativeSearchSound
import LFRelativeProof
import LFRelativeReadbackSound
import LFRelativeRouteSound

/- A record may be well typed even when its caller cannot be displayed.
   Rejection at the display step does not reject the assignment. -/
namespace No.LFRelativeProof
set_option autoImplicit false
open LFRelativeRoute (select linkFile)
open LFRelativeSearch (lookup lookup_iff Target)

variable {source path output record : String} {t : Target source path}

theorem prepared {showRecord : String → Except Failure String}
    (ok : prepare path source = .ok showRecord) :
    fromRecord path source record = showRecord record := by
  rw [fromRecord,ok]
  rfl

private theorem read_at (selected : select path source = some t.selection) :
    fromRecord path source record =
      match Boundary.record t.tape record with
      | some words =>
        if Record.check t.tape words then showWords t words else .error .invalid
      | none => .error .invalid := by
  rw [fromRecord,prepare,lookup_iff.mpr selected]
  cases parsed : Boundary.record t.tape record
  · simp [bind,Except.bind,parsed]; rfl
  · rename_i words
    cases checked : Record.check t.tape words <;>
      simp [bind,Except.bind,parsed,checked] <;> rfl

theorem record_iff (selected : select path source = some t.selection) :
    fromRecord path source record = .ok output ↔
      ∃ words, Boundary.record t.tape record = some words ∧ t.render words = some output := by
  rw [read_at selected]
  cases Boundary.record t.tape record with
  | none => simp
  | some words =>
    cases h : Record.check t.tape words <;>
      cases d : t.display words <;> simp [showWords,Target.render,h,d]

theorem invalid_iff (selected : select path source = some t.selection) :
    fromRecord path source record = .error .invalid ↔
      linkFile path source t.text record = false := by
  rw [read_at selected,Bool.eq_false_iff,ne_eq,LFRelativeRoute.checked selected]
  cases Boundary.record t.tape record with
  | none => simp
  | some words =>
    cases h : Record.check t.tape words <;> cases d : t.display words <;>
      simp [showWords,h,d]

theorem display_iff (selected : select path source = some t.selection) :
    fromRecord path source record = .error .display ↔
      ∃ words, Boundary.record t.tape record = some words ∧
        Record.check t.tape words = true ∧ t.render words = none := by
  rw [read_at selected]
  cases Boundary.record t.tape record with
  | none => simp
  | some words =>
    cases h : Record.check t.tape words <;>
      cases d : t.display words <;> simp [showWords,Target.render,h,d]

theorem same_record {other : String} (selected : select path source = some t.selection)
    (same : Boundary.record t.tape record = Boundary.record t.tape other) :
    fromRecord path source record = fromRecord path source other := by
  rw [read_at selected,read_at selected,same]

theorem printed (selected : select path source = some t.selection)
    (ok : fromRecord path source record = .ok output) :
    linkFile path source t.text record = true ∧
    ∃ words term, Boundary.record t.tape record = some words ∧
      t.read words = some term ∧ t.Solution term ∧
      LFRelative.Readback.readProof t.s output = some term ∧
      output.utf8ByteSize ≤ 262144 ∧ LFRelative.Readback.Sized t.s output := by
  obtain ⟨words,read,hit⟩ := (record_iff selected).mp ok
  have checked : Record.check t.tape words = true := by
    unfold Target.render at hit
    split at hit <;> first | assumption | contradiction
  refine ⟨(LFRelativeRoute.checked selected).mpr ⟨rfl,words,read,checked⟩,?_⟩
  cases t with
  | relative t | ground t =>
    change t.render words = some output at hit
    obtain ⟨term,raw,sol,rest⟩ := t.renderedCaller hit
    exact ⟨words,term,read,raw,sol,rest⟩

theorem graph_iff {dag : String} (selected : select path source = some t.selection)
    (ok : fromRecord path source record = .ok output) :
    linkFile path source t.text record (some dag) = true ↔
      LFRelative.verify t.code dag = true ∧
        ∃ g, LFRelative.read t.s dag = some g ∧ LFRelative.Readback.readProof t.s output = some g.term := by
  obtain ⟨words,read,hit⟩ := (record_iff selected).mp ok
  cases t with
  | relative t | ground t =>
    change t.render words = some output at hit
    change Boundary.record t.tape record = some words at read
    rw [linkFile,selected]
    simp only [Target.code,Target.s]
    rw [← t.rendered_graph hit]
    change t.link t.text record (some dag) = true ↔ _
    change (t.text == t.text && (Boundary.record t.tape record).any
      (fun ws => t.inputs dag == some ws)) = true ↔ _
    simp [read]

theorem source_record (s : LFRelativeSearch.Solution path source) :
    fromSource path source = fromRecord path source s.text := by
  rw [fromSource,s.chosen,read_at s.selected,s.record]
  simp [s.checked]

theorem legacy {a : Applications.Target source path} (old : Applications.target source path = some a) :
    fromSource path source = .error (.source .legacy) ∧
    fromRecord path source record = .error (.source .legacy) := by
  obtain ⟨fixed,no⟩ := LFRelativeSearch.legacy old
  rw [fromSource,no,fromRecord,prepare,fixed]
  exact ⟨rfl,rfl⟩

#print axioms prepared
#print axioms record_iff
#print axioms invalid_iff
#print axioms display_iff
#print axioms same_record
#print axioms printed
#print axioms graph_iff
#print axioms source_record
#print axioms legacy
end No.LFRelativeProof
