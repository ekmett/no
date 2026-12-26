import GoldMixHonest
import FriSize

/- Plain and CRT members use two unsalted Goldilocks tables. Neither
   the 8-column root nor its opening depends on any late challenge
   except through the public choice of which rows to disclose. -/
namespace No.GoldPlainMix
open Encoding HonestFri
open EarlyGeometry (depth)
open GoldMixHonest (Trace bits helpers vectorAt)
open GoldMerkle (Code indices)
open MerklePrefix (Pin)
open GoldFriBuild (Output digest)
open GoldCubic (E)

variable {A : Type}

def digests (hash : NativeFri.Suite) (w : Nat) (k : Code A) :=
  (k.format (min (depth w+2) 32) (Nat.min_le_right ..)).hashes (digest hash.b3)

theorem sized (hash : NativeFri.Suite) (w : Nat) (k : Code A) : Sized (digests hash w k) := by
  constructor
  · intro i x
    exact (digest hash.b3 _).property
  · intro x y hx hy
    simp only [digests,MerklePrefix.Format.hashes,MerklePrefix.Schema.hashes,
      hx,hy,and_self,if_true]
    exact (digest hash.b3 _).property

def pin (hash : NativeFri.Suite) (w : Nat) (k : Code A) (row : Nat → A) : Pin :=
  ⟨root (digests hash w k) row (depth w+2),FriSize.node_width (sized hash w k) row _ _⟩

def first (hash : NativeFri.Suite) (w : Nat) (bits : Nat → GoldTables.First) :=
  pin hash w GoldMerkle.early bits

def last (hash : NativeFri.Suite) (w : Nat) (helpers : Nat → GoldTables.Last) :=
  pin hash w GoldMerkle.late helpers

def keys (hash : NativeFri.Suite) (w : Nat) (t : Trace) : GoldTables.Roots :=
  ⟨first hash w (bits w t),last hash w (helpers w t),none,none⟩

def batch (hash : NativeFri.Suite) (w : Nat) (k : Code A) (row : Nat → A)
    (draws : List Nat) : Bytes :=
  payload k.emit (opened (digests hash w k) row (depth w+2) (indices (depth w) draws))

def opening (hash : NativeFri.Suite) (w : Nat) (t : Trace) (out : Output) : Bytes :=
  GoldFriRead.stream hash.b3 (2^depth w) out ++
    (batch hash w GoldMerkle.early (bits w t) out.ids ++
      batch hash w GoldMerkle.late (helpers w t) out.ids)

variable {hash : NativeFri.Suite} {w : Nat} {draws : List Nat}

private theorem read (k : Code A) (row : Nat → A) (tree : SaltedMerkle.Tree)
    (fit : depth w+2 ≤ 32) (live : ∃ i, i ∈ indices (depth w) draws) (tail : Bytes) :
    ∃ opened, GoldTables.table hash.b3 none tree k (depth w) (pin hash w k row)
        (indices (depth w) draws) (batch hash w k row draws ++ tail) = some (opened,tail) ∧
      CheckedPaths.Matches (indices (depth w) draws) opened.rows row := by
  let ids := indices (depth w) draws
  let nodes := digests hash w k
  let pkt := opened nodes row (depth w+2) ids
  let schema := (k.format (depth w+2) fit).schema
  let calls := MerkleCalls.collect schema (digest hash.b3) .raw ids pkt
  have parsed : BatchBytes.readBatch k.read schema.height ids (batch hash w k row draws ++ tail) =
      some (pkt,tail) := decode_batch (sized hash w k) (GoldMerkle.roundtrip k) row _ _ tail
  have rootEq : calls.2 = some (pin hash w k row).val := by
    have same : schema.hashes (digest hash.b3) = nodes := by
      simp only [nodes,digests,Nat.min_eq_left fit,schema,MerklePrefix.Format.hashes]
    unfold calls
    rw [MerkleCalls.erase,same]
    have check : pkt.root nodes schema.height ids = some (root nodes row (depth w+2)) :=
      recovers row (GoldMerkle.range _ _) live
    rw [check]
    rfl
  refine ⟨⟨calls.1,pkt.index ids⟩,?_,HonestFri.indexed⟩
  rw [GoldTables.table,dif_pos fit]
  unfold calls schema ids digest at rootEq
  unfold schema ids at parsed
  simp only [SaltedMerkle.receive,MerkleCalls.receive,parsed,rootEq,if_true]
  rfl

variable {s : GoldMix.Spec} {late : Bytes} {ws : List E} {t : Trace} {out : Output}

theorem accepted (proper : NativeMerkle.Proper hash) (length : late.length = 32)
    (room : GoldMix.width 0 s < 2^18)
    (weights : GoldMix.weights hash.b3 late (keys hash (GoldMix.width 0 s) t) = some ws)
    (built : GoldFriBuild.build hash.b3 (2^depth (GoldMix.width 0 s))
      (GoldMix.context hash.b3 late (keys hash (GoldMix.width 0 s) t))
      (vectorAt 0 s ws t (fun _ => 0)) = some out) :
    ∃ pkt, GoldMix.readChecked hash.b3 0 s late (keys hash (GoldMix.width 0 s) t)
      (opening hash (GoldMix.width 0 s) t out) = some pkt := by
  let w := GoldMix.width 0 s
  have fit : depth w+2 ≤ 32 := by
    have : depth w ≤ 30 := (EarlyGeometry.fits w).mpr (by unfold w; omega)
    omega
  have live : ∃ i, i ∈ indices (depth w) out.ids := by
    have count := (GoldFriBuild.dimensions built).2
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil out.ids (by intro empty; simp [empty] at count)
    exact ⟨i%2^(depth w+1),List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨i,hi,List.mem_cons_self⟩)⟩
  obtain ⟨a,ha,ma⟩ := read (hash:=hash) GoldMerkle.early (bits w t) .bits fit live
    (batch hash w GoldMerkle.late (helpers w t) out.ids)
  obtain ⟨b,hb,mb⟩ := read (hash:=hash) GoldMerkle.late (helpers w t) .helper fit live []
  rw [List.append_nil] at hb
  unfold opening
  apply GoldMixHonest.acceptedAt 0 proper length room rfl rfl weights built
  exact ⟨a,b,⟨[],[]⟩,_,[],ha,hb,rfl,ma,mb,fun _ _ => rfl⟩

#print axioms sized
#print axioms accepted
end No.GoldPlainMix
