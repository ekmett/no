import RefinedProof
import RefinedReadbackSound
import RefinedSourceSolveSound

/- Read a submitted record with the same full and compact decoder as
   the spine link. Source-only search uses its exact selected record. -/
namespace No.RefinedProof
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram target linkText)
open RefinedReadback (render checked complete)
open RefinedSourceSolve (Solution solve)

variable {snap : Snapshot} {record text : String} {t : Target snap}
    {r : RefinedProgram snap t.src}

private theorem result (o : Option String) (e : Failure) :
    o.elim (.error e) Except.ok = .ok text ↔ o = some text := by
  cases o <;> simp

theorem fromSource_iff :
    fromSource snap = .ok text ↔
      ∃ s : Solution snap, solve snap = .ok s ∧ render s.t s.r s.front s.words = some text := by
  unfold fromSource
  cases solve snap <;> simp [result]

theorem source_error {failure : Failure} :
    fromSource snap = .error failure ↔
      ∃ reason, solve snap = .error reason ∧ failure = .source reason := by
  unfold fromSource
  cases solve snap with
  | error e => simp [eq_comm]
  | ok s =>
    obtain ⟨text,ok⟩ := complete s.front s.checked
    simp [ok]

theorem fromRecord_iff (built : target snap = some t) (front : t.front = .refined r) :
    fromRecord snap record = .ok text ↔
      ∃ words, Boundary.record t.tape record = some words ∧
        render t r front words = some text := by
  simp only [fromRecord,built]
  split
  · rename_i other h
    cases ModuleApplications.Front.refined.inj (front.symm.trans h)
    rw [result,Option.bind_eq_some_iff]
  · rename_i absent
    exact (absent r front).elim

theorem linked_iff (built : target snap = some t) (front : t.front = .refined r) :
    (∃ output, fromRecord snap record = .ok output) ↔ linkText snap t.text record = true := by
  simp [fromRecord_iff built front,linkText,Target.link,built,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,words,read,printed⟩
    exact ⟨words,read,checked printed⟩
  · rintro ⟨words,read,ok⟩
    obtain ⟨out,printed⟩ := complete front ok
    exact ⟨out,words,read,printed⟩

-- Decoding the supplied words recovers the caller, the short form bit
-- and the original observation tree. No minimality premise applies.
theorem record_exact :
    fromRecord snap record = .ok text ↔
      ∃ t : Target snap, target snap = some t ∧
        ∃ r : RefinedProgram snap t.src, ∃ words js short script,
          Boundary.record t.tape record = some words ∧
          RefinedAssignment.Exact t r js short words ∧
          RefinedReadback.Matches r js short script ∧ script.text = text := by
  constructor
  · intro ok
    unfold fromRecord at ok
    split at ok <;> try contradiction
    rename_i t built
    split at ok <;> try contradiction
    rename_i r front
    obtain ⟨words,read,rendered⟩ := Option.bind_eq_some_iff.mp ((result ..).mp ok)
    obtain ⟨js,short,s,exact,matched,eq⟩ := RefinedReadback.render_iff.mp rendered
    exact ⟨t,built,r,words,js,short,s,read,exact,matched,eq⟩
  · rintro ⟨t,built,r,words,js,short,s,read,exact,matched,eq⟩
    exact (fromRecord_iff built exact.front).mpr ⟨words,read,
      RefinedReadback.render_iff.mpr ⟨js,short,s,exact,matched,eq⟩⟩

-- In particular a compact opening that reconstructs the same words
-- produces byte-for-byte the same proof as the full assignment.
theorem same_record {other : String} (built : target snap = some t)
    (same : Boundary.record t.tape record = Boundary.record t.tape other) :
    fromRecord snap record = fromRecord snap other := by
  simp only [fromRecord,built]
  split <;> simp [same]

theorem source_record (s : Solution snap) : fromSource snap = fromRecord snap s.text := by
  obtain ⟨proof,printed⟩ := complete s.front s.checked
  exact (fromSource_iff.mpr ⟨s,s.chosen,printed⟩).trans
    ((fromRecord_iff s.compiled s.front).mpr ⟨s.words,s.record,printed⟩).symm

theorem source_exists (built : target snap = some t) (front : t.front = .refined r) :
    (∃ output, fromSource snap = .ok output) ↔ RefinedCorrect.Reachable r := by
  rw [← RefinedSourceSolve.solved_iff built front]
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨s,chosen,_⟩ := fromSource_iff.mp ok
    exact ⟨s,chosen⟩
  · rintro ⟨s,_⟩
    rw [source_record s]
    exact (linked_iff s.compiled s.front).mpr s.linked

-- When the record came from a graph, the displayed caller uses
-- precisely the opening from that graph, even if a shorter path exists.
theorem graph {dag : String} (built : target snap = some t) (front : t.front = .refined r)
    (linked : linkText snap t.text record (some dag) = true) :
    ∃ g, t.readGraph dag = some g ∧
      ∃ opening, t.program.openGraph g = some opening ∧
        Boundary.record t.tape record = some opening.words ∧
        ∃ text, fromRecord snap record = .ok text ∧
          render t r front opening.words = some text := by
  obtain ⟨u,same,_,g,read,o,opened,values⟩ := ModuleApplications.graph_iff.mp linked
  cases Option.some.inj (same.symm.trans built)
  obtain ⟨text,printed⟩ := complete front (t.checked.mpr o.checked)
  exact ⟨g,read,o,opened,values,text,
    (fromRecord_iff built front).mpr ⟨_,values,printed⟩,printed⟩

theorem invalid_iff (built : target snap = some t) (front : t.front = .refined r) :
    fromRecord snap record = .error .invalid ↔ linkText snap t.text record = false := by
  rw [Bool.eq_false_iff,ne_eq,← linked_iff built front]
  simp only [fromRecord,built]
  split
  · rename_i other h
    cases ModuleApplications.Front.refined.inj (front.symm.trans h)
    cases (Boundary.record t.tape record).bind (render t r front) <;> simp
  · rename_i absent
    exact (absent r front).elim

#print axioms graph
#print axioms invalid_iff
#print axioms fromSource_iff
#print axioms source_error
#print axioms fromRecord_iff
#print axioms linked_iff
#print axioms record_exact
#print axioms same_record
#print axioms source_record
#print axioms source_exists
end No.RefinedProof
