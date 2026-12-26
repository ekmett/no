import GoldModules
import GoldSpineSound

/- The LF conclusion is relative to the assembled declaration context.
   Only the public snapshot and the observer are fixed. No proof graph
   or assignment is supplied to the reader. -/
namespace No.GoldModules
open EventText
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target)
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldFinish (Observer)
open GoldRawRate (error maxWindows)
open GoldRawSound (world)
open Distance (count)

variable {snap : Snapshot} {t : Target snap} {mode : Mode} {obs : Observer} {ω : Tape}

theorem read_eq (built : target snap = some t)
    (mode : Mode) (hash : Suite) (proof : Bytes) :
    read snap mode hash proof = GoldWire.read t.text.toUTF8 none mode hash proof :=
  (verify_eq built hash 256 mode proof).trans
    (GoldWire.verdict (rel:=none) (q:=none) (GoldWire.canonical t.decoded).1 trivial
      hash mode proof).symm

-- Keep the framed arithmetic tape distinct from the application
-- program whose typed evidence is recovered from the same words.
def Established (snap : Snapshot) :=
  ∃ t : Target snap, target snap = some t ∧
    ∃ words xs, Record.check t.tape words = true ∧
      Record.prepare t.program.tape words = some xs ∧ t.program.Valid (Record.values xs)

theorem established_iff (built : target snap = some t) :
    Established snap ↔ ∃ words, Record.check t.tape words = true := by
  constructor
  · rintro ⟨result,replayed,words,_,checked,_⟩
    cases Option.some.inj (replayed.symm.trans built)
    exact ⟨words,checked⟩
  · rintro ⟨words,checked⟩
    obtain ⟨xs,ready,valid⟩ := t.sound checked
    exact ⟨t,built,words,xs,checked,ready,valid⟩

theorem public_words {text} (chosen : plan snap = some text) :
    ∃ tape, TextRecord.decodePlan text = some tape ∧ ModuleFrame.recover tape.slots = some snap := by
  obtain ⟨t,_,rfl⟩ := plan_iff.mp chosen
  exact ⟨t.tape,t.decoded,t.recovered⟩

theorem same_snapshot {other text} (left : plan snap = some text) (right : plan other = some text) :
    snap = other := ModuleApplications.plan_unique left right

-- Every declaration available to the planner must be in scope at the
-- entry, including projections and declarations it never uses.
def Admissible (snap : Snapshot) (src : ModuleSource.Source) (a : ModuleAssembly.Assembly) :=
  ModuleSnapshot.resolve snap = some src ∧ ModuleSnapshot.Resolved snap src ∧
  src.entry.imports ≠ [] ∧ ModuleAssembly.assemble src = some a ∧ a.defs = [] ∧
  ∀ x ∈ ModuleApplications.names a.header, ModuleAssembly.Visible src x

theorem admissible (t : Target snap) : Admissible snap t.src t.assembly :=
  ⟨t.resolved,ModuleSnapshot.resolved t.resolved,t.imported,t.assembled,t.permitted.1,t.visible⟩

-- Replay the bounded public reader on the canonical plan. These source
-- and packet guarantees hold independently of the ideal-model bound.
theorem verified {hash fuel proof} (pass : verify hash fuel mode snap proof = true) :
    ∃ t : Target snap, target snap = some t ∧ Admissible snap t.src t.assembly ∧
      ModuleFrame.recover t.tape.slots = some snap ∧
      GoldVerifierInput.verify hash fuel mode t.text.toUTF8 none ⟨proof.toArray⟩ = true ∧
      (GoldTrial.cap t.tape = 0 ∧ proof.length ≤ GoldCRTReader.limit ∨
       mode = .plain ∧ 0 < GoldTrial.cap t.tape ∧
         proof.length ≤ (GoldTrial.cap t.tape+1)*(4+GoldCRTReader.limit) ∧
         GoldTrial.cap t.tape+1 ≤ 5) := by
  obtain ⟨text,chosen,ok⟩ := verify_iff.mp pass
  obtain ⟨t,built,rfl⟩ := plan_iff.mp chosen
  have replay := (GoldVerifierInput.plain_plan (hash:=hash) (fuel:=fuel) (mode:=mode)
    (GoldValues.plan_size t.decoded) proof).trans ok
  obtain ⟨_,_,_,bounded,_,decoded,_,_,size⟩ := GoldVerifierInput.verified replay
  cases Option.some.inj (bounded.2.symm.trans (Utf8.roundtrip t.text))
  cases Option.some.inj (decoded.symm.trans t.decoded)
  exact ⟨t,built,admissible t,t.recovered,replay,by simpa [ByteArray.size] using size⟩

theorem unsupported (no : ¬∃ src a, Admissible snap src a) (hash : Suite) (fuel : Nat) (mode : Mode) :
    (prepare hash fuel mode snap).toOption = none ∧
    ∀ proof, verify hash fuel mode snap proof = false := by
  have absent : target snap = none := by
    cases target snap with
    | none => rfl
    | some t => exact False.elim (no ⟨_,_,admissible t⟩)
  exact ⟨by simp [prepare,plan,ModuleApplications.planText,absent,Except.toOption],fun _ => invalid absent⟩

def InhabitedSource (snap : Snapshot) : Prop :=
  ∃ src a, Admissible snap src a ∧ GoldSpine.Evidence a.header

theorem Established.inhabited (ok : Established snap) : InhabitedSource snap := by
  obtain ⟨t,_,_,_,_,_,valid⟩ := ok
  exact ⟨t.src,t.assembly,admissible t,GoldSpine.evidence valid⟩

def monitor (snap : Snapshot) (mode : Mode) (obs : Observer) :=
  match target snap with
  | none => obs
  | some t => GoldCorrect.completed t.tape mode 256 t.text obs

def Accepts (snap : Snapshot) (mode : Mode) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), read snap mode (hashes ω) b = true

private theorem rejected (built : target snap = some t)
    (bad : Accepts snap mode obs ω ∧ ¬Established snap) :
    GoldCorrect.Accepts t.text mode 256 obs ω ∧ ∀ xs, Record.check t.tape xs = false := by
  obtain ⟨⟨b,sent,pass⟩,no⟩ := bad
  rw [read,verify_eq built] at pass
  exact ⟨⟨b,sent,pass⟩,fun xs => Bool.eq_false_iff.mpr fun yes =>
    no ((established_iff built).mpr ⟨xs,yes⟩)⟩

theorem sound (snap : Snapshot) (mode : Mode) (obs : Observer) :
    let prog := monitor snap mode obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog 256
    0 < tapes.length ∧
    2^256 * count tapes (fun ω => Accepts snap mode obs ω ∧ ¬Established snap) ≤
      error q (q*maxWindows prog) * tapes.length := by
  refine ⟨GoldRawSound.live ..,?_⟩
  cases built : target snap with
  | none =>
    rw [Distance.count_zero,Nat.mul_zero]
    · exact Nat.zero_le _
    rintro _ _ ⟨⟨b,_,pass⟩,_⟩
    rw [read,invalid built] at pass
    contradiction
  | some t =>
    rw [show monitor snap mode obs = GoldCorrect.completed t.tape mode 256 t.text obs by
      rw [monitor,built]]
    exact GoldRelation.transfer (rejected built) fun no =>
      (GoldCorrect.every_observer t.decoded no mode 256 obs).2

theorem inhabitation (snap : Snapshot) (mode : Mode) (obs : Observer)
    (empty : ¬InhabitedSource snap) :
    let prog := monitor snap mode obs
    let q := (NativeManifest.plan prog).queries
    let tapes := world prog 256
    0 < tapes.length ∧
    2^256 * count tapes (Accepts snap mode obs) ≤
      error q (q*maxWindows prog) * tapes.length := by
  have no : ¬Established snap := fun yes => empty yes.inhabited
  simpa only [no,not_false_eq_true,and_true] using sound snap mode obs

-- The shared reader law charges the unchanged monitor for this exact
-- public plan. The source interpretation adds no oracle calls.
theorem wire {s : NativeRaw.Support} {h Q G : Nat}
    (built : target snap = some t)
    (law : GoldWire.Sound t.tape t.text t.text.toUTF8 obs mode s h)
    (budget : NativeIdeal.Budget (GoldCorrect.completed t.tape mode 256 t.text obs) Q)
    (spent : ∀ ω ∈ pool s h,
      GoldRawWindows.charge ((GoldCorrect.completed t.tape mode 256 t.text obs).run (hashes ω)).1 ≤ G) :
    2^256 * count (pool s h) (fun ω => Accepts snap mode obs ω ∧ ¬InhabitedSource snap) ≤
      error Q G * (pool s h).length := by
  apply Nat.le_trans _ (law Q G budget spent)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨⟨b,sent,ok⟩,no⟩
  refine ⟨b,sent,none,(read_eq built mode (hashes ω) b) ▸ ok,?_⟩
  rintro ⟨_|_,decode,yes⟩
  · exact no ((established_iff built).mpr yes).inhabited
  · contradiction

#print axioms read_eq
#print axioms established_iff
#print axioms public_words
#print axioms same_snapshot
#print axioms verified
#print axioms unsupported
#print axioms Established.inhabited
#print axioms sound
#print axioms inhabitation
#print axioms wire
end No.GoldModules
