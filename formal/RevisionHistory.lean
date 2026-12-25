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

theorem Retained.next (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (text : String) (verify : Verify) :
    let output := (attempt p h text).output
    Retained p (finish p h output verify) (finishStorage p m output verify) := by
  intro output
  constructor
  · unfold output
    rw [saved.valid.submit_eq plan]
    exact saved.valid.step (layout_of_plan plan) (fun _ read => edits_complete plan read) verify
  · rw [saved.exact]
    exact saved.valid.finish_storage plan text verify

-- The first component is the specification used by the gate walker.
-- Publication operates directly on the second component each time.
def revisions (p : Plan) (h : Snapshot) (m : Memory) (trials : List (String × Verify)) :=
  trials.foldl (fun state trial =>
    let output := (attempt p state.1 trial.1).output
    (finish p state.1 output trial.2,finishStorage p state.2 output trial.2)) (h,m)

theorem Retained.history (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (trials : List (String × Verify)) :
    let state := revisions p h m trials
    state.1 = run p (p.width/16) (editsFor p) h trials ∧ Retained p state.1 state.2 := by
  induction trials generalizing h m with
  | nil => exact ⟨rfl,saved⟩
  | cons t ts ih =>
    obtain ⟨same,last⟩ := ih (saved.next plan t.1 t.2)
    refine ⟨same.trans ?_,last⟩
    rw [saved.valid.submit_eq plan]
    rfl

theorem Retained.reader (saved : Retained p h m) :
    m.read (p.width/16) = (packed p h).read := by
  rw [saved.exact,saved.valid.read_image]

theorem Retained.parses (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some s) :
    TapeRevision.parses p (m.read (p.width/16)) text =
      some ((inputIds p text).filter (writesTo p (m.read (p.width/16)) s).contains) := by
  rw [saved.reader]
  exact saved.valid.parsed_eq plan passed

theorem Retained.reads (saved : Retained p h m)
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some s) :
    let n := p.width/16
    let fresh := image s.index
    let data := m.staged fresh n
    Addressed n m ∧ Addressed n fresh ∧ Ready p n data ∧
      ∀ i, (sourceAt p m.slot fresh.slot i).bind (fetchAt p n i m.2.limbs fresh.2.limbs) =
          word p n data i ∧
        (fresh.slot i = 65535 ↔ contents (m.read n) i = data i) := by
  rw [saved.exact]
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
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some s) :
    let n := p.width/16
    ∃ xs, editsFor p text = some xs ∧
      word p n (m.staged (image s.index) n) = word p n (contents (fun i => xs.lookup i)) := by
  intro n
  rw [saved.valid.attempt_eq plan] at passed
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
    (plan : TextRecord.decodePlan source = some p) (passed : (attempt p h text).output = some s) :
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

#print axioms Retained.next
#print axioms Retained.history
#print axioms Retained.reader
#print axioms Retained.parses
#print axioms Retained.reads
#print axioms Retained.reconstructed
#print axioms Retained.tape
end No.TapeRevision
