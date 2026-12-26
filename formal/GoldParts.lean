import ProtectedWire
import GoldSizes

/- Bounds for the five protected v3 openings. Leaf addresses are
   coalesced per tree. Count one 32-byte salt per transmitted row
   and one 32-byte digest per missing sibling. -/
namespace No.GoldParts
open Encoding SaltedBatch SaltedMerkle Merkle.Batch
open ProtectedWire (Shape)
open ProtectedWire.Shape (Parts payloadBytes serialize assemble)
open GoldSizes (batch)
noncomputable section

def Bounded (parts : Parts) :=
  parts.native.length ≤ 884672 ∧ parts.native.length % 32 = 0 ∧
  parts.gold.length ≤ 2432928 ∧ parts.gold.length % 8 = 0

private def packed (t : Tree) (c : Coins) (w : SaltedBatch.Rows) (height : Nat) (ids : List Nat) :=
  let labels : Digests (Word × Bytes) Word := ⟨fun a => c.labels (t.tag,a.1),c.node t.tag⟩
  let leaf := fun i => (c.opened (t.tag,i),w (t.tag,i))
  (produce labels leaf height 2 ids).map fun pkt =>
    (little 32 pkt.commitment.val,
      encode (fun cell => little 32 cell.1.val ++ cell.2) (fun d => little 32 d.val) pkt)

private theorem sequence {X : Type} {n : Nat} (f : X → Bytes)
    (xs : List X) (size : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at size
    rw [List.flatMap_cons,List.length_append,ih size.2,size.1,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

private theorem emit {height limit k align : Nat} (t : Tree)
    (c : Coins) (w : SaltedBatch.Rows) (ids : List Nat)
    (width : ∀ i ∈ ids, (w (t.tag,i)).length = payloadBytes t)
    (range : InRange height ids) (count : ids.length ≤ k)
    (depth : height ≤ limit) (room : k ≤ 2^limit)
    (row : (32 + payloadBytes t)%align = 0) (node : 32%align = 0) :
    ∃ root b, packed t c w height ids = some (root,b) ∧
      b.length ≤ batch limit k (32 + payloadBytes t) ∧ b.length % align = 0 := by
  unfold packed
  dsimp only
  rw [packet _ _ _ _ range]
  refine ⟨_,_,rfl,?_⟩
  have sib := GoldSizes.batch_mono (k:=k) (w:=0) depth
  simp only [batch,Nat.mul_zero,Nat.zero_add] at sib
  have le := Nat.le_trans (Nat.mul_le_mul_left 32 (GoldSizes.route_le range count)) sib
  have live : (ordered ids).length ≤ k := Nat.le_trans (GoldSizes.ordered_le _) count
  simp only [encode,List.length_append,List.flatMap_map]
  rw [sequence _ _ (n:=32+payloadBytes t) (by
    intro i hi
    simp only [List.length_append,little_length,width i (mem_ordered.mp hi)]),
    sequence _ _ (n:=32) (fun _ _ => little_length ..),Nat.mul_comm _ 32]
  constructor
  · rw [batch,Nat.min_eq_left room]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ live) le
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero row) _)
      (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero node) _))

variable (p : Shape) (late early : List Nat) (c : Coins) (w : SaltedBatch.Rows)

private theorem layout :
    serialize ((p.batch late early).simulate c w) =
      assemble [
        packed .bits c w (p.g+2) (GoldMerkle.indices p.g early),
        packed .trace c w (p.l+2) (paired (p.l+1) late),
        packed .aux c w (p.l+2) (paired (p.l+1) late),
        packed .helper c w (p.g+2) (GoldMerkle.indices p.g early),
        packed .mask c w (p.g+2) (paired (p.g+1) early)] := by
  simp only [serialize,Schedule.simulate,List.map_map,Function.comp_def,Option.map_map]
  rfl

theorem simulated (ln : late.length ≤ 512) (en : early.length ≤ 512)
    (width : ∀ (t : Tree) i, (w (t.tag,i)).length = payloadBytes t)
    {parts : Parts} (hit : serialize ((p.batch late early).simulate c w) = some parts) :
    Bounded parts := by
  have native : (paired (p.l+1) late).length ≤ 1024 := by
    rw [GoldSizes.paired_length]; omega
  have mask : (paired (p.g+1) early).length ≤ 1024 := by
    rw [GoldSizes.paired_length]; omega
  have gold : (GoldMerkle.indices p.g early).length ≤ 2048 := by
    rw [GoldMerkle.indices,List.length_append,List.length_map]; omega
  obtain ⟨_,b,bEq,bLe,bMod⟩ := emit (align:=8) .bits c w _ (fun i _ => width _ i)
    (GoldMerkle.range p.g early) gold p.gold (by decide) (by decide) (by decide)
  obtain ⟨_,t,tEq,tLe,tMod⟩ := emit (align:=32) .trace c w _ (fun i _ => width _ i)
    (paired_range _ _) native p.native (by decide) (by decide) (by decide)
  obtain ⟨_,a,aEq,aLe,aMod⟩ := emit (align:=32) .aux c w _ (fun i _ => width _ i)
    (paired_range _ _) native p.native (by decide) (by decide) (by decide)
  obtain ⟨_,h,hEq,hLe,hMod⟩ := emit (align:=8) .helper c w _ (fun i _ => width _ i)
    (GoldMerkle.range p.g early) gold p.gold (by decide) (by decide) (by decide)
  obtain ⟨_,m,mEq,mLe,mMod⟩ := emit (align:=8) .mask c w _ (fun i _ => width _ i)
    (paired_range _ _) mask p.gold (by decide) (by decide) (by decide)
  rw [layout,bEq,tEq,aEq,hEq,mEq,assemble] at hit
  cases hit
  change b.length ≤ 851936 at bLe
  change t.length ≤ 458720 at tLe
  change a.length ≤ 425952 at aLe
  change h.length ≤ 1163232 at hLe
  change m.length ≤ 417760 at mLe
  simp only [Bounded,List.length_append]
  omega

theorem actual (salts : Salts) (ln : late.length ≤ 512) (en : early.length ≤ 512)
    (width : ∀ (t : Tree) i, (w (t.tag,i)).length = payloadBytes t)
    {parts : Parts} (hit : serialize ((p.batch late early).packets c w salts) = some parts) :
    Bounded parts := by
  rw [Schedule.packets_eq _ c w w salts (fun _ _ _ => rfl)] at hit
  exact simulated p late early c w ln en width hit

#print axioms simulated
#print axioms actual
end
end No.GoldParts
