import GoldPlainCarry
import GoldPlainEarlySize

/- One byte-column commitment serves every selected field of a plain
   or CRT proof. Helpers can be committed only after the late reply.
   Neither tree uses salt and no additive mask tree is opened. -/
namespace No.GoldPlainEarly
open Encoding (Bytes)
open NativeProjection (Selection)
open LinkedComplete (Field)
open GoldMixHonest (Trace bits helpers)
open GoldPlain (Data)
open Goldilocks (F)
noncomputable section

variable {P : Record.Plan} (hash : NativeFri.Suite) (d : Data P)

def width (P : Record.Plan) := EarlyMasked.width (GoldRequest.payload P) 0

def first : MerklePrefix.Pin :=
  GoldPlainMix.first hash (width P)
    (fun i j => d.first j (ProtectedBatch.goldPoint (width P) i))

variable (sel : Selection) (u : Field sel)

theorem room : GoldMix.width 0 (d.spec sel u) < 2^18 := by
  change max (d.spec sel u).bytes 231 + 0 < _
  rw [d.spec_bytes]
  have := d.small
  omega

def trace (_away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) : Trace :=
  GoldPlainCarry.trace d.bytes (d.spec sel u)

theorem trace_bits (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) :
    bits (width P) (trace d sel u away) =
      fun i j => d.first j (ProtectedBatch.goldPoint (width P) i) := by
  funext i j
  exact congrFun (GoldPlainCarry.bit d.bytes (d.spec sel u) d.length j) _

theorem columns (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) :
    let t := trace d sel u away
    Valid (d.spec sel u) t ∧
      GoldPlainMix.keys hash (GoldMix.width 0 (d.spec sel u)) t =
        ⟨first hash d,GoldPlainMix.last hash (width P) (helpers (width P) t),none,none⟩ := by
  intro t
  refine ⟨(GoldPlainCarry.answers d sel u away).valid (room d sel u),?_⟩
  change GoldPlainMix.keys hash (width P) t = _
  rw [GoldPlainMix.keys,trace_bits]
  rfl

-- Only the challenge inputs reached for this field and point need
-- to succeed. The honest columns are determined without these draws.
def Success (late : Bytes) :=
  ∀ away : u^(GoldRequest.schedule P 0 sel).n ≠ 1,
    Drawn hash (d.spec sel u) (trace d sel u away) late

theorem success_of (late : Bytes)
    (weights : ∀ msg, ∃ ws, GoldSampler.challenges 177 (hash.b3 msg (8*1024)) = some ws)
    (folds : ∀ msg, ∃ b, GoldSampler.challenge (hash.b3 msg (8*256)) = some b) :
    Success hash d sel u late := fun _ => drawn weights folds

def Produced (late helper opening : Bytes) : Prop :=
  ∃ away : u^(GoldRequest.schedule P 0 sel).n ≠ 1,
    let t := trace d sel u away
    let w := width P
    let keys := GoldPlainMix.keys hash w t
    ∃ ws out, GoldMix.weights hash.b3 late keys = some ws ∧
      GoldFriBuild.build hash.b3 (2^EarlyGeometry.depth w) (GoldMix.context hash.b3 late keys)
        (GoldMixHonest.vectorAt 0 (d.spec sel u) ws t (fun _ => 0)) = some out ∧
      helper = keys.last.val ∧ opening = GoldPlainMix.opening hash w t out

theorem complete (late : Bytes) (law : NativeJoint.Xof hash)
    (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1)
    (len : late.length = 32) (ok : Success hash d sel u late) :
    let spec := d.spec sel u
    ∃ helper : MerklePrefix.Pin, ∃ opening pkt,
      GoldMix.readChecked hash.b3 0 spec late ⟨first hash d,helper,none,none⟩ opening =
        some pkt ∧
      0 < opening.length ∧ opening.length ≤ 5*2^20-249 ∧ opening.length%8 = 0 ∧
      Produced hash d sel u late helper.val opening := by
  let t := trace d sel u away
  obtain ⟨valid,keys⟩ := columns hash d sel u away
  have small := room d sel u
  obtain ⟨ws,out,weights,hit⟩ := built law small valid (ok away)
  have proper : NativeMerkle.Proper hash := fun m => law.size .blake m 32
  obtain ⟨pkt,read⟩ := GoldPlainMix.accepted proper len small weights hit
  rw [keys] at read
  obtain ⟨pos,size,aligned⟩ := GoldPlainEarlySize.bound (hash:=hash) t (depths small).2 hit
  exact ⟨_,_,pkt,read,pos,size,aligned,away,ws,out,weights,hit,rfl,rfl⟩

#print axioms room
#print axioms columns
#print axioms success_of
#print axioms complete
end
end No.GoldPlainEarly
