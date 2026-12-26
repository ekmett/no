import SeriesRelease
import SimulationSlotArray
import GoldLFAdaptive
import ModuleFiles
import RuntimeHash

/- One deterministic run of the public simulator. The theorem compares
   distributions under ideal sampling. The bytes below are public test
   inputs and the simulated frames stay inside the interpreter. -/
open No LinkedBatch SeriesSimulator
open Encoding (Bytes)
open NativeCalls (Program Request)
set_option autoImplicit false

namespace SeriesSample

def query (n : Nat) : Request := ⟨.blake,"receipt and seating".toUTF8.data.toList,n⟩
def pre : Program Bytes := .ask (query 16) .done

-- Continue only after approval and a consistent longer oracle reply.
def caller : Caller Bytes Bool := fun first =>
  .attempt fun _ ok =>
    if ok then .ask (query 32) fun reply =>
      if reply.take 16 = first.2 then .attempt fun _ verified => .stop verified
      else .stop false
    else .stop false

private theorem early : NativeIdeal.Budget pre 1 := by
  intro h _
  simp [pre,Program.run]

private theorem later (h : NativeFri.Suite) (_ : NativeJoint.Xof h) :
    Calls (caller (pre.run h)) 2 1 := by
  simp [caller,Calls]
  intro reply
  split <;> simp [Calls]

theorem audited (c d : Link) :
    Release.Guarantee [c,d] pre caller [] (Series.priced [c,d] early later) 256 :=
  (Release.audited [c,d] pre caller [] early later).2

private def budget := 1 + (1 + 2 * GoldFinish.perFile 256)

private def slot (h : NativeFri.Suite) (c : Link) (a : ByteArray) : Tagged :=
  (c.P,SimulationSlotArray.replay c.src.val h a)

private def sample (h : NativeFri.Suite) (c d : Link) (first second : Tagged) :=
  SeriesSimulator.run h budget pre (Series.strategy [c,d] caller) [first,second] (fun _ => 0)

-- Keep the background implicit. A callback returning zero has exactly
-- the effect of appending the full allowance of zero words.
theorem replay_sample (h : NativeFri.Suite) (c d : Link) (a b : ByteArray)
    (ha : a.size = SimulationSlotBytes.size c.P 256)
    (hb : b.size = SimulationSlotBytes.size d.P 256) :
    let bg := ProtectedBytes.encode 32 (List.replicate budget (0 : SaltedBatch.Word))
    let raw := a.data.toList ++ (b.data.toList ++ bg)
    raw.length = size [c,d] budget 256 ∧
      replay [c,d] h budget 256 pre (Series.strategy [c,d] caller) raw =
        sample h c d (slot h c a) (slot h d b) := by
  intro bg raw
  have la : a.data.toList.length = SimulationSlotBytes.size c.P 256 := ha
  have lb : b.data.toList.length = SimulationSlotBytes.size d.P 256 := hb
  have len : bg.length = 32*budget := by
    simp [bg,ProtectedBytes.encode,List.length_flatMap,Encoding.little_length,
      List.sum_replicate_nat,Nat.mul_comm]
  have zero : SimulationWords.stream ⟨bg.toArray⟩ = (fun _ => 0) := by
    rw [SimulationWords.stream_eq]
    funext i
    by_cases inside : i < budget <;> simp [SimulationWords.value,inside]
  constructor
  · simp only [raw,List.length_append,la,lb,len,size,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]
  · simp only [raw,replay,SeriesSimulator.split,List.take_left' la,List.drop_left' la,
      List.take_left' lb,List.drop_left' lb,zero,sample,slot,SimulationSlotArray.replay_eq]

#print axioms audited
#print axioms replay_sample

-- The third pattern feeds out-of-range words to the first scan.
private def tape (c : Link) (tag : UInt8) : ByteArray := Id.run do
  let n := SimulationSlotBytes.size c.P 256
  let mut bytes := ByteArray.emptyWithCapacity n
  for i in [:n] do
    let body := if tag == 3 then 255 else UInt8.ofNat ((i/32 + i%32) % 97)
    bytes := bytes.push (if i < 32 then tag else body)
  return bytes

private def prepare (h : NativeFri.Suite) (c : Link) (tag : UInt8) : IO Tagged := do
  let bytes := tape c tag
  unless bytes.size == SimulationSlotBytes.size c.P 256 do
    throw (IO.userError "wrong slot length")
  return slot h c bytes

def check (c d : Link) : IO Unit := do
  let suite : NativeFri.Suite := ⟨RuntimeHash.blake3,RuntimeHash.shake256⟩
  IO.println "Deterministic public simulation. No proof files are read or written."
  (← IO.getStdout).flush
  let first ← prepare suite c 1
  let second ← prepare suite d 2
  let out := sample suite c d first second
  let releases := released out.2.1
  IO.println s!"Prelude reads {out.1.1.length}, events {out.2.1.length}, releases {releases.length}"
  IO.println s!"Model decisions {repr out.2.2}"
  unless out.2.2 == some ([true,true],some true) do
    throw (IO.userError "the fixed test inputs did not produce two approvals")
  let stopped := sample suite c d (← prepare suite c 3) second
  unless released stopped.2.1 == [none] && stopped.2.2 == some ([false],some false) do
    throw (IO.userError "expected the first refusal to stop the caller")
  IO.println "A first refusal stopped the caller before the second release."

end SeriesSample

def main (args : List String) : IO Unit := do
  let [lf,nat,plan] := args | throw (IO.userError "usage: series-sample LF_SOURCE NAT_SOURCE PLAN")
  let read := fun path => EventText.ModuleFiles.bounded path GoldWriterInput.planLimit
  let some first := GoldLFAdaptive.Case.fromSource (.file lf (← read lf).toUTF8)
    | throw (IO.userError "unsupported LF source")
  let .ok code := Literate.source nat (← read nat) | throw (IO.userError "invalid arithmetic source")
  let some second := GoldAdmissionBatch.Case.fromFiles (← read plan).toUTF8 (some (.natural code.toUTF8))
    | throw (IO.userError "invalid arithmetic source or plan")
  SeriesSample.check first.link second.source.link
