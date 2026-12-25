import RevisionOffsets
import RevisionParsed

/- Carry the published slot map, tokens and flat limb array across
   records. A rejected input returns the very same memory. The next
   input consults the actual retained slots before either tape sweep. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape Wiring ResidualSweep SlotSweep

structure Retained (p : Plan) (h : Snapshot) (m : Memory) : Prop where
  valid : Session p (p.width/16) h
  exact : m = image (packed p h)

variable {p : Plan} {h : Snapshot} {m : Memory} {s : Overlay} {source text : String}

theorem initial_memory (p : Plan) : Retained p none (image (packed p none)) :=
  ⟨empty p _,rfl⟩

-- The physical evaluator has no logical edit list. A candidate
-- starts with a reader for exactly the arrays returned last time.
def Memory.base (m : Memory) (n : Nat) : Reader := ⟨!m.1.isEmpty,m.read n⟩

def Memory.attempt (m : Memory) (p : Plan) := (m.base (p.width/16)).attempt p

def revisions (p : Plan) (m : Memory) (trials : List (String × Verify)) :=
  trials.foldl (fun old trial =>
    finishStorage p old (old.attempt p trial.1).output trial.2) m

theorem Retained.reader (saved : Retained p h m) :
    m.read (p.width/16) = (packed p h).read := by
  rw [saved.exact,saved.valid.read_image]

theorem Retained.base_eq (saved : Retained p h m) : m.base (p.width/16) = TapeRevision.reader p h := by
  rw [Memory.base,saved.reader,saved.exact]
  rfl

-- Include every event and the first failure, even if nothing can
-- be published and a following attempt must reuse the same state.
theorem Retained.attempt_eq (saved : Retained p h m) : m.attempt p = attempt p h := by
  rw [Memory.attempt,saved.base_eq]
  rfl

theorem Retained.next (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (text : String) (verify : Verify) :
    Retained p (step p (p.width/16) h (editsFor p text) verify)
      (finishStorage p m (m.attempt p text).output verify) := by
  refine ⟨saved.valid.step (layout_of_plan plan)
    (fun _ read => edits_complete plan read) verify,?_⟩
  rw [saved.attempt_eq,saved.exact,saved.valid.finish_storage plan,saved.valid.submit_eq plan]

theorem Retained.history (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (trials : List (String × Verify)) :
    Retained p (run p (p.width/16) (editsFor p) h trials) (revisions p m trials) := by
  induction trials generalizing h m with
  | nil => exact saved
  | cons t ts ih => exact ih (saved.next plan t.1 t.2)

theorem Retained.parses (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (passed : (m.attempt p text).output = some s) :
    TapeRevision.parses p (m.read (p.width/16)) text =
      some ((inputIds p text).filter (writesTo p (m.read (p.width/16)) s).contains) := by
  rw [saved.reader]
  rw [saved.attempt_eq] at passed
  exact saved.valid.parsed_eq plan passed

theorem Retained.reads (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (passed : (m.attempt p text).output = some s) :
    let n := p.width/16
    let fresh := image s.index
    let data := m.staged fresh n
    Addressed n m ∧ Addressed n fresh ∧ Ready p n data ∧
      ∀ i, (sourceAt p m.slot fresh.slot i).bind (fetchAt p n i m.2.limbs fresh.2.limbs) =
          word p n data i ∧
        (fresh.slot i = 65535 ↔ contents (m.read n) i = data i) := by
  rw [saved.exact]
  rw [saved.attempt_eq] at passed
  obtain ⟨old,new⟩ := saved.valid.offsets plan passed
  rw [saved.valid.attempt_eq plan] at passed
  obtain ⟨mapped,_⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp mapped
  obtain ⟨built,ready⟩ := saved.valid.conditions plan read
  simp only [overlay,staged_eq,saved.valid.read_image]
  refine ⟨old,new,ready,fun i => ⟨located ..,?_⟩⟩
  rw [built.data]
  exact built.unmodified i

-- Recover the original, independently decoded full assignment, even
-- where a skipped generated destination kept a supplied spelling.
theorem Retained.reconstructed (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (passed : (m.attempt p text).output = some s) :
    let n := p.width/16
    ∃ xs, editsFor p text = some xs ∧
      word p n (m.staged (image s.index) n) = word p n (contents (fun i => xs.lookup i)) := by
  intro n
  rw [saved.attempt_eq,saved.valid.attempt_eq plan] at passed
  obtain ⟨mapped,_⟩ := Option.filter_eq_some_iff.mp passed
  obtain ⟨xs,read,rfl⟩ := Option.map_eq_some_iff.mp mapped
  have input := edits_complete plan read
  refine ⟨xs,read,?_⟩
  rw [saved.exact,staged_eq]
  simp only [overlay,n,(saved.valid.prepared input).data]
  funext i
  simp only [word]
  cases slot : p.slots[i]? with
  | none => rfl
  | some a =>
    cases a with
    | some => rfl
    | none =>
      obtain ⟨w,hit,_⟩ := input.private_word slot
      simp only [contents,requested,hit]
      split
      · next same => exact same.1
      · rfl

-- The physical overlay supplies the bytes of all declarations and
-- the cast of each live input in both sweep directions. Neither the
-- field nor the reverse weights are part of the retained state.
theorem Retained.tape {F : Type} [Lean.Grind.Field F] (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (passed : (m.attempt p text).output = some s) :
    let n := p.width/16
    let data := m.staged (image s.index) n
    ∃ xs, editsFor p text = some xs ∧
    let words := declarations p n (contents (fun i => xs.lookup i))
    body p n data = Encoding.cells n words ∧
    ∃ table, Inputs.build .affine n p (Inputs.buffer .affine p words) = some table ∧
      ∀ (cast : Words → F) c mode j,
        let old := cast ∘ load p n data
        let new := cast ∘ table.read
        forward p c mode j old = forward p c mode j new ∧
        ∀ ws, reverse p c mode j ws old = reverse p c mode j ws new := by
  intro n data
  have ready := (saved.reads plan passed).2.2.1
  obtain ⟨xs,read,same⟩ := saved.reconstructed plan passed
  have equal : declarations p n data = declarations p n (contents (fun i => xs.lookup i)) := by
    change word p n data = _ at same
    unfold declarations view
    rw [same]
  refine ⟨xs,read,?_⟩
  rw [← equal]
  exact ⟨ready.body,borrowed ready⟩

#print axioms Retained.attempt_eq
#print axioms Retained.next
#print axioms Retained.history
#print axioms Retained.reader
#print axioms Retained.parses
#print axioms Retained.reads
#print axioms Retained.reconstructed
#print axioms Retained.tape
end No.TapeRevision
