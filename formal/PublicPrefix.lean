import PublicSupport
import ProtectedStreams

/- A single public byte bound covers plan digests, all selector attempts,
   the paired commitment, and the full outside-point rejection stream.
   It applies to every set of prior roots, including failed draws. -/
namespace No.PublicSupport
open Encoding ProtectedPrefix
open ProtectedSuite (tag)
open NativeProjection (Selection)
open SaltedBatch (Word)
open SaltedBatch.Schedule (Roots)

-- The selector inserts four 32-byte values into its public frame.
-- All other fixed-width addresses here use at most 156 bytes.
def prefixSize (P : Record.Plan) (source : String) (fuel : Nat) :=
  max (max (tag source).length (tag (Compare.render (GoldRequest.ring P))).length)
    (max ((GoldProtocol.preimage .padded P [] [] [] []).length + 128) (max 160 (32*fuel)))

namespace Agree
variable {L : Nat} {p : Prefix} {full : NativeFri.Suite} {P : Record.Plan}
    (eq : Agree L p.hash full) (le : prefixSize P p.source p.fuel ≤ L)
include eq le

theorem raw : ProtectedPrefix.raw {p with hash := full} = ProtectedPrefix.raw p := by
  unfold prefixSize at le
  apply eq.b3
  · change (tag p.source).length ≤ L
    omega
  · omega

theorem compiled :
    ProtectedPrefix.compiled {p with hash := full} P = ProtectedPrefix.compiled p P := by
  unfold prefixSize at le
  apply eq.b3
  · change (tag (Compare.render (GoldRequest.ring P))).length ≤ L
    omega
  · omega

theorem pin (nonce : p.nonce.length = 32) {bits : Bytes} (hb : bits.length = 32) :
    ProtectedPrefix.pin {p with hash := full} P bits = ProtectedPrefix.pin p P bits := by
  unfold ProtectedPrefix.pin
  rw [eq.raw le,eq.compiled le]
  have a : (ProtectedPrefix.raw p).length = 32 := eq.left.size .blake _ _
  have b : (ProtectedPrefix.compiled p P).length = 32 := eq.left.size .blake _ _
  unfold prefixSize at le
  apply eq.b3
  · simp only [GoldProtocol.preimage,List.length_append,List.length_nil,a,b,nonce,hb] at le ⊢
    omega
  · omega

theorem startEq (nonce : p.nonce.length = 32) (roots : Roots) :
    ProtectedDraws.start {p with hash := full} P roots = ProtectedDraws.start p P roots :=
  eq.pin le nonce (little_length ..)

theorem selector {root : Bytes} (hr : root.length = 32) :
    NativeProjection.select full root = NativeProjection.select p.hash root := by
  unfold NativeProjection.select
  suffices NativeProjection.candidate full root = NativeProjection.candidate p.hash root by
    rw [this]
  funext i
  unfold NativeProjection.candidate
  unfold prefixSize at le
  rw [eq.shake _ _ (by simp only [List.length_append,little_length,hr,
    show "No/projection/254/v1".toUTF8.data.toList.length = 20 by decide]; omega) (by omega)]

theorem field (nonce : p.nonce.length = 32) (bits : Word) :
    ProtectedPrefix.field {p with hash := full} P bits = ProtectedPrefix.field p P bits := by
  rw [ProtectedPrefix.field,ProtectedPrefix.field,eq.pin le nonce (bits:=word bits) (little_length ..)]
  exact eq.selector le (root:=ProtectedPrefix.pin p P (word bits)) (eq.left.size .blake _ _)

omit eq le in
private theorem chain (h : NativeFri.Suite) (law : NativeJoint.Xof h)
    (a b c d e : Bytes) (n r size : Nat) :
    GoldRotatedLate.binding h a b c n r size ⟨d,e,[],[]⟩ =
      some (h.b3 (tag "No/gold/masked-pair/v3" ++
        h.b3 (tag "No/gold/late-profile/v3" ++ a ++ b ++ little 8 size) 32 ++
        h.b3 (tag "No/trace/residual/v1" ++ c ++ little 8 n ++ d) 32 ++
        little 8 r ++ e) 32) := by
  let block (msg : Bytes) : Option Bytes := do
    let x := h.b3 msg 32
    guard (x.length = 32)
    return x
  have yes (msg) : block msg = some (h.b3 msg 32) := by
    have len : (h.b3 msg 32).length = 32 := law.size .blake _ _
    simp [block,guard,len]
  change (do
    let x ← block (tag "No/gold/late-profile/v3" ++ a ++ b ++ little 8 size)
    let y ← block (tag "No/trace/residual/v1" ++ c ++ little 8 n ++ d)
    block (tag "No/gold/masked-pair/v3" ++ x ++ y ++ little 8 r ++ e)) = _
  simp only [yes,Option.bind_eq_bind,Option.bind_some]

theorem binding {root trace aux : Bytes} (hr : root.length = 32) (ht : trace.length = 32)
    (ha : aux.length = 32) :
    ProtectedPrefix.binding {p with hash := full} P root trace aux =
      ProtectedPrefix.binding p P root trace aux := by
  have h : 160 ≤ L := by unfold prefixSize at le; omega
  have size : 32 ≤ L := by omega
  have digest (msg : Bytes) : (p.hash.b3 msg 32).length = 32 := eq.left.size .blake _ _
  have a : (ProtectedPrefix.raw p).length = 32 := eq.left.size .blake _ _
  have b : (ProtectedPrefix.compiled p P).length = 32 := eq.left.size .blake _ _
  unfold ProtectedPrefix.binding
  rw [eq.raw le,eq.compiled le,chain full eq.right,chain p.hash eq.left]
  congr 1
  have profile := eq.b3 (tag "No/gold/late-profile/v3" ++ ProtectedPrefix.raw p ++
    ProtectedPrefix.compiled p P ++ little 8 (GoldRequest.scalarBytes P)) 32
    (by simp only [List.length_append,a,b,little_length,
      show (tag "No/gold/late-profile/v3").length = 23 by decide]; omega) size
  have tr := eq.b3 (tag "No/trace/residual/v1" ++ root ++ little 8 (GoldRequest.active P) ++ trace)
    32 (by simp only [List.length_append,hr,ht,little_length,
      show (tag "No/trace/residual/v1").length = 20 by decide]; omega) size
  rw [profile,tr]
  exact eq.b3 _ _ (by simp only [List.length_append,digest,ha,little_length,
    show (tag "No/gold/masked-pair/v3").length = 22 by decide]; omega) size

theorem outsidePoint (M : PrimeField.Modulus) (root : Bytes) (head : NativeFri.Public)
    (s : PrimeField.Residue M) (hr : root.length = 32) (ht : head.table.length = 32) :
    NativeFri.outsidePoint full p.fuel M root head s =
      NativeFri.outsidePoint p.hash p.fuel M root head s := by
  unfold NativeFri.outsidePoint
  dsimp only
  congr 2
  funext i _
  congr 1
  unfold prefixSize at le
  apply eq.challenge
  · change (tag "No/trace/open/v1" ++ root ++ little 32 M.q ++
      little 32 (PrimeField.val M s) ++ little 8 head.size ++ head.table ++ little 4 i).length ≤ L
    simp only [List.length_append,little_length,hr,ht,
      show (tag "No/trace/open/v1").length = 16 by decide]
    omega
  · omega

theorem outsideDraw (sel : Selection) {root table : Bytes}
    (hr : root.length = 32) (ht : table.length = 32) :
    ProtectedPrefix.draw {p with hash := full} P sel root table =
      ProtectedPrefix.draw p P sel root table := by
  have same (s) := eq.outsidePoint le sel.field root ⟨none,4*rows P,table,[]⟩ s hr ht
  simp only [ProtectedPrefix.draw,same]

theorem outside (nonce : p.nonce.length = 32) (sel : Selection) (bits trace aux : Word) :
    ProtectedPrefix.outside {p with hash := full} P sel bits trace aux =
      ProtectedPrefix.outside p P sel bits trace aux := by
  have len (x : Word) : (word x).length = 32 := little_length ..
  have hr : (ProtectedPrefix.pin p P (word bits)).length = 32 := eq.left.size .blake _ _
  unfold ProtectedPrefix.outside
  dsimp only
  rw [eq.pin le nonce (len bits),eq.binding le hr (len trace) (len aux)]
  unfold ProtectedPrefix.binding
  rw [chain p.hash eq.left]
  simp only [Option.bind_eq_bind,Option.bind_some]
  exact eq.outsideDraw le sel hr (eq.left.size .blake _ _)
end Agree

theorem prefix_bound (P : Record.Plan) (source : String) (fuel : Nat)
    (_parsed : TextRecord.decodePlan source = some P) :
    ∃ L, ∀ (p : Prefix) (full : NativeFri.Suite),
      p.source = source → p.fuel = fuel → p.nonce.length = 32 → Agree L p.hash full →
      (∀ bits, field {p with hash := full} P bits = field p P bits) ∧
      (∀ sel bits trace aux, outside {p with hash := full} P sel bits trace aux =
        outside p P sel bits trace aux) := by
  refine ⟨prefixSize P source fuel,?_⟩
  intro p full src rounds nonce eq
  have le : prefixSize P p.source p.fuel ≤ prefixSize P source fuel := by
    rw [src,rounds]; exact Nat.le_refl _
  exact ⟨eq.field le nonce,eq.outside le nonce⟩

#print axioms Agree.field
#print axioms Agree.binding
#print axioms Agree.outside
#print axioms prefix_bound
end No.PublicSupport
