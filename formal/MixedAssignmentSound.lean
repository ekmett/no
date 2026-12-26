import MixedAssignment
import PlanTreeFrame
import GoldModulesSound

namespace No.MixedAssignment
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target MixedProgram)
open MixedPath (Paths typed raw decode)
variable {snap : Snapshot} {t : Target snap} {m : MixedProgram snap t.src}
    {js words : List Nat} {short : Bool}

structure Exact (t : Target snap) (m : MixedProgram snap t.src) (js : List Nat)
    (short : Bool) (words : List Nat) : Prop where
  front : t.front = .mixed m
  path : m.inventory.Reaches js
  length : js.length ≤ m.inventory.horizon
  form : short = true → js.length = 1
  input : m.program.tree.inputs (typed m.inventory js short) = some words
  checked : Record.check t.tape words = true
  decoded : decode m.inventory (typed m.inventory js short) = some (js,short)
  evidence : GoldModules.MixedEvidence m.request m.certificate m.inventory
    (typed m.inventory js short) (raw m.inventory js short)
  cells : ∃ xs, Record.prepare t.program.tape words = some xs ∧
    Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
    m.program.evidence (Record.values xs) = typed m.inventory js short ∧
    m.typed.rawF (Record.values xs) = raw m.inventory js short

theorem complete (front : t.front = .mixed m) (path : m.inventory.Reaches js)
    (small : js.length ≤ m.inventory.horizon)
    (short : Bool) (one : short = true → js.length = 1) :
    ∃ words, Exact t m js short words := by
  obtain ⟨words,body,back,bind,bits,read⟩ := MixedPath.complete m.built path.2 path.1 small short one
  obtain ⟨b,built,slots,gates,_,_⟩ := MixedPath.compile_ok m.built
  have address : ∀ g ∈ m.program.tree.gates, ∀ j ∈ g.reads, j < m.program.tree.slots.length := by
    unfold MixedProgram.program
    rw [slots,gates]
    exact SyncPath.addressesForm built
  obtain ⟨ready,pass⟩ := PlanTree.frame_ok m.program bind
    (fun x h => Nat.lt_of_le_of_lt (bits x h) (by decide)) address
    (fun v store => (read v store).1) (ModuleFrame.frame snap)
  obtain ⟨_,term,expression⟩ := read _
    (PermutationTape.stored [] body (Compare.publicData (ModuleFrame.frame snap)))
  have evidence := GoldModules.mixed_evidence m ready pass
  have same : t.program.tape = m.program.plan (ModuleFrame.frame snap) := by
    rw [Target.program,front]; rfl
  rw [← same] at ready pass
  refine ⟨words,front,path,small,one,back,t.checked.mpr pass,
    (MixedPath.realize path.2 path.1 small short one).2.2,?_,_,ready,?_,term,expression⟩
  · rwa [← term,← expression]
  rw [t.tagged]
  exact ModuleTag.prepared t.valid ready

theorem solved (front : t.front = .mixed m) (hit : solve m = some words) :
    ∃ js, Exact t m js (js.length == 1) words ∧
      ∀ ys, m.inventory.Reaches ys → js.length ≤ ys.length := by
  obtain ⟨r,search,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨xs,found,inputs⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨path,size,least⟩ := m.inventory.shortest search found
  obtain ⟨_,valid⟩ := complete front path size (xs.length == 1) (fun h => eq_of_beq h)
  cases Option.some.inj (valid.input.symm.trans inputs)
  exact ⟨_,valid,least⟩

-- The absence of a word is definitive even beyond the encoder's
-- horizon. A conflicting observation pair is one possible cause.
theorem none_iff (front : t.front = .mixed m) :
    solve m = none ↔ ¬∃ js, m.inventory.Reaches js := by
  constructor
  · intro miss
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp m.inventory.admitted
    cases found : r.word with
    | none =>
      have h := (m.inventory.checked hit).1
      rw [PartialProduct.Correct,found] at h
      exact h
    | some xs =>
      obtain ⟨path,size,_⟩ := m.inventory.shortest hit found
      obtain ⟨_,valid⟩ := complete front path size (xs.length == 1) (fun h => eq_of_beq h)
      simp only [solve,hit,found,Option.bind_eq_bind,Option.bind_some,valid.input] at miss
      contradiction
  · intro absent
    cases yes : solve m with
    | none => rfl
    | some ws =>
      obtain ⟨_,valid,_⟩ := solved front yes
      exact (absent ⟨_,valid.path⟩).elim

theorem record_iff (front : t.front = .mixed m) :
    (∃ ws, Record.check t.tape ws = true) ↔ ∃ js, m.inventory.Reaches js := by
  constructor
  · rintro ⟨ws,pass⟩
    obtain ⟨cells,ready,_⟩ := t.sound pass
    have checked := t.checked.mp pass
    rw [Target.program,front] at ready checked
    obtain ⟨xs,_,paths,ne,_⟩ := (m.typed.replay (frame:=ModuleFrame.frame snap) ready checked).path
    exact ⟨xs,ne,paths⟩
  · rintro ⟨xs,hit⟩
    obtain ⟨_,path,small⟩ := m.inventory.shorter hit
    obtain ⟨ws,valid⟩ := complete front path small false (by simp)
    exact ⟨ws,valid.checked⟩

#print axioms complete
#print axioms solved
#print axioms none_iff
#print axioms record_iff
end No.MixedAssignment
