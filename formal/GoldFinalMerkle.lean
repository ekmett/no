import GoldRaw
import NativeBatchCalls

/- Re-issue exactly the digest traffic used by the release audit.
   The late trace is recovered from openings using the ordinary Merkle
   interpreter. The early reader already retains its digest events. -/
namespace No.GoldFinalMerkle
open Encoding MerklePrefix Merkle.Batch
open GoldProtocol (Mode)
open GoldLink (View)
open PrimeField (encoding Residue)
open NativeMerkle (Proper digest)
open NativeBatchCalls (convert)
open GoldLateReplay (batch)
variable {hash : NativeFri.Suite}

def chain (a b : MerkleCalls.Program Unit) : MerkleCalls.Program Unit := a.bind fun _ => b

def one {A : Type} (fmt : Schema A) (ids : List Nat) (op : BatchBytes.Batch A) :=
  (MerkleCalls.program fmt .raw ids op).bind fun _ => .done ()

def rounds (sel : NativeProjection.Selection) (ids : List Nat) :
    BatchBytes.Layers (Residue sel.field) → MerkleCalls.Program Unit
  | .last _ => .done ()
  | .step _ _ cells tail =>
    chain (one (NativeMerkle.scalar sel.passed (tail.rounds+2))
      (paired (tail.rounds+1) ids) cells) (rounds sel ids tail)

theorem one_eq (proper : Proper hash) {A : Type} (fmt : Schema A)
    (ids : List Nat) (op : BatchBytes.Batch A) :
    ((one fmt ids op).run (digest proper)).1 = batch proper fmt ids op := by
  rw [one,MerkleCalls.Program.sequence]
  simp only [MerkleCalls.Program.run,List.append_nil]
  rfl

theorem rounds_eq (proper : Proper hash) (sel : NativeProjection.Selection) (ids : List Nat)
    (ls : BatchBytes.Layers (Residue sel.field)) :
    ((rounds sel ids ls).run (digest proper)).1 = GoldLateReplay.layers proper sel ids ls := by
  induction ls with
  | last => rfl
  | step _ _ cells tail ih =>
    rw [rounds,chain,MerkleCalls.Program.sequence,GoldLateReplay.layers]
    dsimp only
    rw [one_eq,ih]

def plain (packet : GoldLate.Packet) (r : GoldLate.Result) : MerkleCalls.Program Unit :=
  let t := r.transcript
  let p := r.sel.field
  match BatchBytes.proof p.q (encoding p).cast packet.initial t.betas t.ids packet.proof with
  | none => .done ()
  | some (opened,tail) =>
    let k := opened.layers.rounds
    let ids := paired k t.ids
    match BatchBytes.exactRead (BatchBytes.readBatch (BatchBytes.readCell p.q (encoding p).cast)
        (k+1) ids) tail with
    | none => .done ()
    | some aux => chain (rounds r.sel t.ids opened.layers) <|
      chain (one (NativeMerkle.trace r.sel.passed t.header.size.log2) ids opened.table)
        (one (NativeMerkle.scalar r.sel.passed t.header.size.log2) ids aux)

def padded (nonce : Bytes) (packet : GoldLate.Packet) (r : GoldRotatedLate.Result) :
    MerkleCalls.Program Unit :=
  match GoldRotatedLate.transmitted packet r with
  | none => .done ()
  | some opened =>
    let t := r.late.transcript
    let signs := paired opened.layers.rounds t.ids
    chain (rounds r.late.sel t.ids opened.layers) <|
      chain (one (GoldRotatedLate.traceSchema nonce r.late.sel t.header.size.log2) signs opened.table)
        (one (GoldRotatedLate.auxSchema nonce r.late.sel t.header.size.log2) signs opened.blind)

def replay (m : Mode) (v : View) :=
  match m with
  | .plain => plain v.frame.late v.run.late
  | .padded => padded v.frame.nonce v.frame.late (GoldReplay.rotated v)

def digests (proper : Proper hash) (m : Mode) (v : View) :=
  match m with
  | .plain => GoldLate.digests proper v.frame.late v.run.late
  | .padded => GoldRotatedLate.digests proper v.frame.nonce v.frame.late (GoldReplay.rotated v)

theorem replay_eq (proper : Proper hash) (m : Mode) (v : View) :
    ((replay m v).run (digest proper)).1 = digests proper m v := by
  cases m with
  | plain =>
    simp only [replay,plain,digests,GoldLate.digests,GoldLateReplay.collect]
    split <;> rename_i eq <;> rw [eq] <;> try rfl
    dsimp only
    split <;> rename_i eq <;> rw [eq] <;> try rfl
    simp only [chain,MerkleCalls.Program.sequence,rounds_eq,one_eq]
  | padded =>
    simp only [replay,padded,digests,GoldRotatedLate.digests]
    split <;> rename_i eq <;> rw [eq] <;> try rfl
    simp only [chain,MerkleCalls.Program.sequence,rounds_eq,one_eq]

def early : History → NativeCalls.Program Unit
  | [] => .done ()
  | .declare _ :: es => early es
  | .digest msg _ :: es => .ask ⟨.blake,msg,32⟩ fun _ => early es

theorem early_eq (v : View) {m fuel source proof}
    (read : GoldLink.General hash fuel m source proof v) (proper : Proper hash) :
    ((early (GoldTableHistory.calls v.packet)).run hash).1 =
      (GoldTableHistory.calls v.packet).filterMap convert := by
  have issued := GoldTableHistory.emitted read.2.2.2.2
  generalize GoldTableHistory.calls v.packet = es at *
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨msg,rfl⟩ := issued e List.mem_cons_self
    have eq := ih (fun d h => issued d (.tail _ h))
    simp [early,NativeCalls.Program.run,NativeCalls.Request.answer,NativeJoint.stream,eq,convert,
      NativeBatchCalls.emitted,NativeMerkle.pin,proper msg]

def audit (m : Mode) (v : View) : NativeCalls.Program Unit := do
  let _ ← NativeBatchCalls.lift (replay m v)
  early (GoldTableHistory.calls v.packet)

private theorem declarations {X : Type} (ds : List X) (tag : X → Pin) :
    ((ds.map (fun d => Event.declare (tag d))).filterMap convert) = [] := by
  induction ds <;> simp_all [convert]

theorem digest_calls (proper : Proper hash) (m : Mode) (v : View) :
    (GoldRelease.traffic proper m v).filterMap convert =
      (digests proper m v).filterMap convert ++
      (GoldTableHistory.calls v.packet).filterMap convert := by
  cases m <;> simp only [digests,GoldRelease.traffic,GoldLate.events,GoldLate.declarations,
    GoldRotatedLate.events,GoldRotatedLate.declarations,GoldTableHistory.events,
    List.filterMap_append,declarations,List.nil_append]
  all_goals rw [show ∀ ds : List Pin, (ds.map Event.declare).filterMap convert = [] from
    fun ds => declarations ds id,List.nil_append]

theorem audit_eq (proper : Proper hash) {m fuel source proof v}
    (read : GoldLink.General hash fuel m source proof v) :
    ((audit m v).run hash).1 = (GoldRelease.traffic proper m v).filterMap convert := by
  rw [audit,NativeCalls.Program.run_bind,NativeBatchCalls.simulation proper]
  dsimp only
  rw [replay_eq,early_eq v read proper]
  exact (digest_calls proper m v).symm

#print axioms replay_eq
#print axioms audit_eq
end No.GoldFinalMerkle
