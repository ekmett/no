import GoldRegistry

/- The release interface sees only required descriptors and the
   verifier's root declarations and digest traffic. Descriptors
   resolve to semantic answers at issue, never at submission. -/
namespace No.GoldRelease
open Classical GoldRegistry GoldJournal GoldScript GoldLink
open GoldProtocol (Mode)
open NativeWorld (Tape pool hashes xof)
open NativeRaw (Support)
open LinkedRetry (Stage)
open Encoding (Bytes)

variable {I : Type} {P : Record.Plan} {m : Mode} {fuel : Nat} {source : String}
  {hash : NativeFri.Suite} {proof : Bytes} {v : View}

-- This part of replay involves only bytes: for a given verifier
-- result it records the same calls at every stage of the journal.
noncomputable def traffic (proper : NativeMerkle.Proper hash) (m : Mode) (v : View) :=
  let late := match m with
    | .plain => GoldLate.events proper v.frame.late v.run.late
    | .padded => GoldRotatedLate.events proper v.frame.nonce v.frame.late (GoldReplay.rotated v)
  late ++ GoldTableHistory.events v.keys v.packet

theorem calls (proper : NativeMerkle.Proper hash) (tree : Tree)
    (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v) :
    (GoldReplay.required proper fuel m P source proof tree).roots = traffic proper m v := by
  rw [GoldReplay.required_eq proper tree parsed read]
  cases m <;> rfl

-- The concrete instance proves that replay's challenge requests
-- are exactly served by the registered readers at the current roots.
structure Parser (I : Type) (m : Mode) (P : Record.Plan) where
  reg : Registry (params m P) I
  requests : ∀ {hash : NativeFri.Suite} {fuel source proof v},
    TextRecord.decodePlan source = some P → Decoded hash fuel m source proof v → List I
  serves : ∀ {hash : NativeFri.Suite} {fuel source proof v}
    (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v)
    (proper : NativeMerkle.Proper hash) (tree : Tree),
    ∀ a ∈ (GoldReplay.assemble proper tree parsed read).draws,
      ∃ id ∈ requests parsed read,
        a ∈ reg.added id tree (observe (fun _ : Unit => hash) (reg.inputs id) ())

variable (driver : Parser I m P) (script : Script I)
  {support : Support} {horizon D R : Nat} {z : List Stage}

def code := GoldRegistry.compile driver.reg script (start (params m P))

def Issued (parsed : TextRecord.decodePlan source = some P) (fuel : Nat) (ω : Tape) :=
  Ordered driver.reg ω script [] ∧
  ∀ b ∈ files (code driver script) ω, ∀ v, ∀ read : Decoded (hashes ω) fuel m source b v,
    traffic (NativeJoint.proper xof ω) m v ⊆ events driver.reg ω script [] ∧
    driver.requests parsed read ⊆ registered driver.reg ω script

theorem submit (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (schedule : ∀ ω ∈ pool support horizon, GoldReaders.Scheduled fuel support ω
      (code driver script) (start _) D R z)
    (ω : Tape) (mem : ω ∈ pool support horizon) (issued : Issued driver script parsed fuel ω) :
    GoldFiles.submit xof fuel m P source (files (code driver script)) ω
      (state (code driver script) ω) := by
  apply List.all_eq_true.mpr
  intro b sent
  let tree := (state (code driver script) ω).tree
  let proper := NativeJoint.proper xof ω
  cases result : GoldReplay.replay (hashes ω) fuel m source b with
  | none =>
    have empty : GoldReplay.required proper fuel m P source b tree = ⟨[],[]⟩ := by
      rw [GoldReplay.required,dif_pos parsed]
      split
      · rfl
      · rename_i ok
        rw [result] at ok
        contradiction
    change GoldFiles.replay _ (GoldReplay.required proper fuel m P source b tree) = true
    rw [empty]
    rfl
  | some v =>
    have read := GoldReplay.replay_iff.mp result
    obtain ⟨trafficOk,registered⟩ := issued.2 b sent v read
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro event present
      apply decide_eq_true
      have same : tree = events driver.reg ω script [] :=
        (persistent driver.reg (x:=start _) issued.1).1
      rw [calls proper tree parsed read] at present
      change event ∈ tree
      rw [same]
      exact trafficOk present
    · apply List.all_eq_true.mpr
      intro draw present
      apply decide_eq_true
      rw [GoldReplay.required_eq proper tree parsed read] at present
      obtain ⟨id,wanted,hit⟩ := driver.serves parsed read proper tree draw present
      exact GoldRegistry.fetch driver.reg fit room rfl schedule mem issued.1 id
        (registered wanted) draw hit

theorem sound (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (schedule : ∀ ω ∈ pool support horizon, GoldReaders.Scheduled fuel support ω
      (code driver script) (start _) D R z)
    (issued : ∀ ω ∈ pool support horizon, Issued driver script parsed fuel ω) :
    GoldFiles.Bound hashes fuel m P source (files (code driver script))
      (state (code driver script)) (pool support horizon) D R z :=
  GoldReaders.sound _ parsed fit room schedule
    (fun ω mem => submit driver script parsed fit room schedule ω mem (issued ω mem))

#print axioms calls
#print axioms submit
#print axioms sound
end No.GoldRelease
