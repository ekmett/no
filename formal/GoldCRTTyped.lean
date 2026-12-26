import GoldCRTFiles
import GoldTyped

/- Public release checks for the unblinded CRT reader. Each descriptor
   is derived from a verified member. All members use the same journal
   of declared roots, physical digest events and typed registrations. -/
namespace No.GoldCRTTyped
open GoldLink GoldCRTPlain GoldCRTReader GoldJournal GoldRegistry
open GoldTyped (Plan offers program rules registry requestsFor)
open NativeWorld (Tape hashes pool xof)
open GoldPolicy (Ready script)
open LinkedRetry (Stage)
open Encoding (Bytes)

variable {P : Record.Plan} {hash : NativeFri.Suite} {fuel horizon D R : Nat}
  {source : String} {b : Bytes} {root : MerklePrefix.Pin}
  {cmd : Plan .plain P} {z : List Stage} {support : NativeRaw.Support}

def views (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan) (source : String)
    (b : Bytes) : List Entry :=
  if (readChecked hash fuel source b).isSome then
    (GoldCRTFiles.members hash fuel P source (GoldTrial.cap P + 1) b).getD []
  else []

theorem accepted (parsed : TextRecord.decodePlan source = some P)
    (ok : readChecked hash fuel source b = some root) :
    let es := views hash fuel P source b
    GoldCRTFiles.members hash fuel P source (GoldTrial.cap P + 1) b = some es ∧
    Batch hash fuel P source b root es := by
  obtain ⟨_,es,len,batch⟩ := exact_count parsed ok
  have hit : GoldCRTFiles.members hash fuel P source (GoldTrial.cap P + 1) b = some es := by
    rw [batch.framing,GoldCRTFiles.members_pack (fun e mem => (batch.checked e mem).1),
      if_pos len.symm]
  simp only [views,ok,Option.isSome_some,if_true,hit,Option.getD_some]
  exact ⟨trivial,batch⟩

theorem member (parsed : TextRecord.decodePlan source = some P) {e : Entry}
    (hit : e ∈ views hash fuel P source b) : Member hash fuel P source e.raw e.view := by
  cases ok : readChecked hash fuel source b with
  | none => simp [views,ok] at hit
  | some root => exact ((accepted parsed ok).2.checked e hit).1

def manifest (parsed : TextRecord.decodePlan source = some P)
    (hash : NativeFri.Suite) (fuel : Nat) (b : Bytes) : List (GoldTyped.Request .plain P) :=
  (views hash fuel P source b).attach.flatMap fun e =>
    let ok := member parsed e.property
    requestsFor ((EarlyGeometry.fits _).mpr ok.bounds.2.1) (GoldCRTFiles.routed ok)

noncomputable def traffic (proper : NativeMerkle.Proper hash) (fuel : Nat) (P : Record.Plan)
    (source : String) (b : Bytes) :=
  (views hash fuel P source b).flatMap fun e => GoldRelease.traffic proper .plain e.view

def Registered (parsed : TextRecord.decodePlan source = some P) (cmd : Plan .plain P)
    (fuel : Nat) (z : List Stage) (ω : Tape) :=
  let route := script (rules .plain P) cmd z
  ∀ b ∈ offers ω cmd,
    traffic (NativeJoint.proper xof ω) fuel P source b ⊆ events (registry .plain P) ω route [] ∧
    manifest parsed (hashes ω) fuel b ⊆ registered (registry .plain P) ω route

theorem prepared (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules .plain P) fuel support ω cmd [] [] D R z)
    (ω : Tape) (hit : ω ∈ pool support horizon) :
    GoldReaders.Scheduled fuel support ω (program cmd z) (start _) D R z ∧
    Ordered (registry .plain P) ω (script (rules .plain P) cmd z) [] :=
  GoldPolicy.schedule (rules .plain P) (x:=start _) fit room rfl hit
    (by simp [GoldPolicy.Owns,start]) (by simp) (ready ω hit)

theorem submit (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules .plain P) fuel support ω cmd [] [] D R z)
    (ω : Tape) (hit : ω ∈ pool support horizon) (sent : Registered parsed cmd fuel z ω) :
    GoldCRTFiles.submit (NativeJoint.proper xof ω) fuel source (offers ω cmd)
      (GoldScript.state (program cmd z) ω) := by
  classical
  let proper := NativeJoint.proper xof ω
  let reg := registry .plain P
  let x := GoldScript.state (program cmd z) ω
  have order := (prepared fit room ready ω hit).2
  apply List.all_eq_true.mpr
  intro stream claim
  obtain ⟨offered,someKey⟩ := List.mem_filter.mp claim
  obtain ⟨key,ok⟩ := Option.isSome_iff_exists.mp someKey
  obtain ⟨eventsOk,wanted⟩ := sent stream offered
  rw [GoldCRTFiles.replay,(accepted parsed ok).1]
  apply List.all_eq_true.mpr
  intro e present
  have read := member parsed present
  have small := (EarlyGeometry.fits _).mpr read.bounds.2.1
  have call := GoldCRTFiles.routed read
  rw [GoldCRTFiles.inspect,dif_pos small,dif_pos call]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro event seen
    apply decide_eq_true
    have same := (persistent reg (x:=start _) order).1
    change event ∈ x.tree
    rw [show x.tree = _ from same]
    exact eventsOk (List.mem_flatMap.mpr ⟨e,present,seen⟩)
  · apply List.all_eq_true.mpr
    intro draw seen
    apply decide_eq_true
    obtain ⟨id,req,issued⟩ := GoldTyped.servesFor small call read.opening proper x.tree draw seen
    have needed : id ∈ manifest parsed (hashes ω) fuel stream :=
      List.mem_flatMap.mpr ⟨⟨e,present⟩,List.mem_attach _ _,req⟩
    exact GoldRegistry.fetch reg fit room rfl
      (fun a h => (prepared fit room ready a h).1) hit order id (wanted needed) draw issued

theorem sound (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon) (noDraw : Stage.candidate ∉ z)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules .plain P) fuel support ω cmd [] [] D R z)
    (sent : ∀ ω ∈ pool support horizon, Registered parsed cmd fuel z ω) :
    GoldCRTFiles.Bound hashes fuel source (offers · cmd) (GoldScript.state (program cmd z))
      (pool support horizon) D R z := by
  have files : GoldScript.files (program cmd z) = (offers · cmd) :=
    funext fun ω => GoldTyped.files_eq ω cmd z
  rw [← files]
  apply GoldCRTFiles.sound _ parsed fit room noDraw (fun a h => (prepared fit room ready a h).1)
  rw [files]
  exact fun ω mem => submit parsed fit room ready ω mem (sent ω mem)

#print axioms accepted
#print axioms member
#print axioms prepared
#print axioms submit
#print axioms sound
end No.GoldCRTTyped
