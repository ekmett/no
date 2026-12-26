import GoldCRTReader
import GoldReaders

/- Replay each plain member at the same journal state. Selection is
   certified by the reader. The CRT bound uses only the verified
   characteristics, with no sampling charge for the candidate stream. -/
namespace No.GoldCRTFiles
open Classical Encoding GoldLink GoldCRTPlain GoldCRTReader GoldJournal
open NativeJoint (Xof)
open LinkedRetry (Stage)
open GoldScript (Program files state)
open NativeWorld (Tape pool hashes xof)

variable {hash : NativeFri.Suite} {P : Record.Plan} {fuel : Nat} {source : String}
  {proof stream : Bytes} {v : View} {root : MerklePrefix.Pin} {es : List Entry}
  {proper : NativeMerkle.Proper hash} {x : State (params .plain P)}

theorem routed (mem : Member hash fuel P source proof v) :
    GoldReplay.Routed hash fuel .plain P source v := by
  unfold GoldReplay.Routed
  rw [congrArg GoldProtocol.Result.pin mem.assembled]
  exact mem.late

noncomputable def inspect (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (x : State (params .plain P)) (v : View) : Bool :=
  if fit : Fit .plain P then
    if call : GoldReplay.Routed hash fuel .plain P source v then
      GoldFiles.replay x (GoldReplay.layers proper x.tree fit call [])
    else false
  else false

theorem inspected (mem : Member hash fuel P source proof v)
    (hit : inspect proper fuel source x v = true) :
    ∃ pre, Logged proper fuel source pre x.tree (log x) v := by
  have fit := (EarlyGeometry.fits _).mpr mem.bounds.2.1
  rw [inspect,dif_pos fit,dif_pos (routed mem)] at hit
  obtain ⟨roots,draws⟩ := GoldFiles.replayed hit
  obtain ⟨_,early,calls,issued⟩ :=
    GoldReplay.layers_issued proper fit (routed mem) [] mem.opening roots draws
  exact ⟨_,early,calls,issued⟩

-- Keep the member views for the ideal replay only. The streaming
-- verifier can discard them, retaining the root and characteristics.
def members (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan) (source : String) :
    Nat → Bytes → Option (List Entry)
  | 0, b => if b.isEmpty then some [] else none
  | n+1, b => do
    let (raw,tail) ← GoldCRTReader.split b
    let v ← readOne hash fuel P source raw
    return ⟨raw,v⟩ :: (← members hash fuel P source n tail)

theorem members_pack (checked : ∀ e ∈ es, Member hash fuel P source e.raw e.view) (n : Nat) :
    members hash fuel P source n (pack es) = if n = es.length then some es else none := by
  induction es generalizing n with
  | nil => cases n <;> rfl
  | cons e tail ih =>
    have mem := checked e List.mem_cons_self
    cases n with
    | zero =>
      have len := little_length 4 e.raw.length
      have ne : pack (e :: tail) ≠ [] := by
        simp [pack]
        intro h
        rw [h] at len
        contradiction
      simp [members,ne]
    | succ n =>
      rw [members,split_pack e tail (GoldProtocol.canonical mem.frame).2.1]
      simp only [Option.bind_eq_bind,Option.bind_some,one_eq mem,
        ih (fun e seen => checked e (.tail _ seen)),List.length_cons,Nat.succ.injEq]
      split <;> rfl

noncomputable def replay (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (x : State (params .plain P)) (n : Nat) (b : Bytes) :=
  match members hash fuel P source n b with
  | none => false
  | some entries => entries.all (fun e => inspect proper fuel source x e.view)

theorem covered {n : Nat}
    (checked : ∀ e ∈ es, Member hash fuel P source e.raw e.view)
    (hit : replay proper fuel source x n (pack es) = true) :
    GoldCRTPlain.Covered proper fuel source x.tree (log x) es := by
  rw [replay,members_pack checked] at hit
  by_cases size : n = es.length
  · rw [if_pos size] at hit
    exact fun e mem => inspected (checked e mem) (List.all_eq_true.mp hit e mem)
  · rw [if_neg size] at hit
    contradiction

theorem coherent (parsed : TextRecord.decodePlan source = some P)
    (ok : readChecked hash fuel source stream = some root)
    (checked : replay proper fuel source x (GoldTrial.cap P + 1) stream = true)
    (roots : MerklePrefix.Safe x.tree) (draws : LinkedRetry.Safe (log x)) :
    GoldCRTPlain.Meaning P x.tree root := by
  obtain ⟨entries,batch⟩ := GoldCRTReader.accepted parsed ok
  apply GoldCRTPlain.coherent batch roots draws
  rw [batch.framing] at checked
  exact covered (fun e seen => (batch.checked e seen).1) checked

-- Filter the list of claims, never the population of oracle tapes.
-- An invalid stream cannot witness false acceptance.
def claims (hash : NativeFri.Suite) (fuel : Nat) (source : String) (out : List Bytes) :=
  out.filter fun b => (readChecked hash fuel source b).isSome

noncomputable def submit (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (out : List Bytes) (x : State (params .plain P)) :=
  (claims hash fuel source out).all (fun b => replay proper fuel source x (GoldTrial.cap P + 1) b) = true

variable {Ω : Type} {suite : Ω → NativeFri.Suite} {tapes : List Ω} {out : Ω → List Bytes}
  {final : Ω → State (params .plain P)} {D R horizon : Nat}
  {support : NativeRaw.Support} {z : List Stage}

-- At positive cap the file event is exactly a Boolean acceptance
-- without a source assignment for the root returned by that read.
theorem false_iff (parsed : TextRecord.decodePlan source = some P)
    (wide : 0 < GoldTrial.cap P) (tree : MerklePrefix.History) :
    (∃ key, readChecked hash fuel source stream = some key ∧
      ¬GoldCRTPlain.Meaning P tree key) ↔
    GoldCRTReader.verify hash fuel .plain source stream = true ∧
      ¬∃ key, readChecked hash fuel source stream = some key ∧ GoldCRTPlain.Meaning P tree key := by
  rw [GoldCRTReader.positive parsed wide]
  cases readChecked hash fuel source stream <;> simp

def Bound (suite : Ω → NativeFri.Suite) (fuel : Nat) (source : String) (out : Ω → List Bytes)
    (final : Ω → State (params .plain P)) (tapes : List Ω) (D R : Nat) (z : List Stage) :=
  let p := params .plain P
  let bad := fun ω => ∃ b ∈ out ω, ∃ key, readChecked (suite ω) fuel source b = some key ∧
    ¬GoldCRTPlain.Meaning P (final ω).tree key
  2^256 * p.den * Distance.count tapes bad ≤
    (p.den * (D*R + 3*(D*(D-1)/2)) + 2^256 * GoldCRT.cost p z) * tapes.length

theorem joint {law : ∀ ω, Xof (suite ω)}
    (parsed : TextRecord.decodePlan source = some P)
    (noDraw : Stage.candidate ∉ z)
    (uniform : PrefixLaw law tapes support)
    (trace : Run suite support final
      (fun ω => submit (NativeJoint.proper law ω) fuel source (out ω))
      tapes (start _) D R z) :
    Bound suite fuel source out final tapes D R z := by
  obtain ⟨roots,draws⟩ := histories uniform trace
  let sent := fun ω => claims (suite ω) fuel source (out ω)
  have logs : ∀ ω ∈ tapes, ∀ b ∈ sent ω, ∀ key entries,
      Batch (suite ω) fuel P source b key entries →
      GoldCRTPlain.Covered (NativeJoint.proper law ω) fuel source
        (final ω).tree (log (final ω)) entries := by
    intro ω mem b hit key entries batch
    have done := (released trace (by simp [start]) mem).1
    have check := List.all_eq_true.mp done b hit
    rw [batch.framing] at check
    exact covered (fun e seen => (batch.checked e seen).1) check
  apply Nat.le_trans _ (GoldCRTPlain.sound (NativeJoint.proper law) logs roots noDraw draws)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro ω _ ⟨b,hit,key,ok,bad⟩
  obtain ⟨entries,batch⟩ := GoldCRTReader.accepted parsed ok
  exact ⟨b,List.mem_filter.mpr ⟨hit,by simp [ok]⟩,key,entries,batch,bad⟩

-- The same scheduled readers cover all members and attempts.
theorem sound (code : Program (params .plain P))
    (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (noDraw : Stage.candidate ∉ z)
    (schedule : ∀ ω ∈ pool support horizon,
      GoldReaders.Scheduled fuel support ω code (start _) D R z)
    (checked : ∀ ω ∈ pool support horizon,
      submit (NativeJoint.proper xof ω) fuel source (files code ω) (state code ω)) :
    Bound hashes fuel source (files code) (state code) (pool support horizon) D R z :=
  joint parsed noDraw (native support horizon)
    (GoldScript.realize code (GoldBlind.Scoped.start _ _)
      (fun ω mem => GoldReaders.legal fit room rfl (schedule ω mem)) (fun _ _ => rfl) checked)

#print axioms inspected
#print axioms members_pack
#print axioms covered
#print axioms coherent
#print axioms false_iff
#print axioms joint
#print axioms sound
end No.GoldCRTFiles
