import GoldPlainStable
import GoldLateSuite
import NativeCalls

/- Holding every other public stream fixed, replacing an early
   agreement or cubic fold input cannot change the already produced
   native packet, its outside response or its context digest. -/
namespace No.GoldPlainLateStable
open Encoding (Bytes little)
open NativeFri (Suite)
open PrimeField (Modulus Residue)
open NativeProjection (Selection)
open GoldRoleSeparation (Issued tags tag)
open GoldPlainLate (Reached)
open GoldPlain (Source Data)

variable {x y : Suite} {m : Bytes} {P : Record.Plan} {fuel : Nat}
    {key raw compiled ctx : Bytes} {d : Data P} {sel : Selection}
    {u : LinkedComplete.Field sel}

theorem length (hit : Reached x fuel key raw compiled d sel u ctx) : ctx.length = 32 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,read⟩ := hit
  unfold GoldLate.Packet.context at read
  obtain ⟨_,size,done⟩ := Option.bind_eq_some_iff.mp read
  cases done
  simpa [guard] using size

variable (role : Issued .early m) (same : NativeRaw.Agree x y .blake m 0)
include role same

-- These tags separate the native stream even before parsing its
-- length. In particular a path seed is still covered on refusal.
private theorem preserve (t : String)
    (safe : ∀ a ∈ tags .early, ¬ tag t <+: a ∧ ¬ a <+: tag t)
    {msg : Bytes} (starts : tag t <+: msg) (n : Nat) : x.b3 msg n = y.b3 msg n := by
  apply same .blake msg n
  left
  intro eq
  obtain rfl := (Prod.mk.inj eq).2
  obtain ⟨a,ha,pre,_⟩ := role
  exact (List.prefix_or_prefix_of_prefix starts pre).elim (safe a ha).1 (safe a ha).2

private theorem fixed : ProtectedSuite.Agrees.FixedFRI y x :=
  fun _ => preserve role same "No/fri/radix2/half/v4" (by unfold tags; decide)

private theorem outside (p : Modulus) (fuel : Nat) (pin : Bytes)
    (head : NativeFri.Public) (z : Residue p) :
    NativeFri.outsidePoint x fuel p pin head z = NativeFri.outsidePoint y fuel p pin head z := by
  rw [← NativeCalls.point_eq,← NativeCalls.point_eq]
  generalize List.range' 0 128 = ids
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have eq : NativeFri.challenge x fuel p
        (NativeAddress.Address.outside (NativeAddress.scope pin head z) i).bytes =
        NativeFri.challenge y fuel p
          (NativeAddress.Address.outside (NativeAddress.scope pin head z) i).bytes := by
      apply NativeFri.challenge_eq
      apply preserve role same "No/trace/open/v1" (by unfold tags; decide)
      simp only [NativeAddress.Address.bytes,List.append_assoc]
      exact List.prefix_append _ _
    unfold NativeFri.challenge at eq
    rw [NativeCalls.point]
    simp [NativeCalls.blocks_eq,eq]
    congr 1
    funext a
    split
    · rfl
    · exact ih

private theorem mix (p : Modulus) (fuel : Nat) (pin : Bytes)
    (head : NativeFri.Public) (z : Residue p) (claim : Air.Row (Residue p)) :
    NativeFri.mix x fuel p pin head z claim = NativeFri.mix y fuel p pin head z claim := by
  unfold NativeFri.mix
  dsimp only
  apply congrArg (fun f => (List.range 15).mapM f)
  funext i
  apply NativeFri.challenge_eq
  apply preserve role same "No/quotient/mix/v2" (by unfold tags; decide)
  simp only [List.append_assoc]
  exact List.prefix_append _ _

private theorem quotient {p : Modulus} (fuel : Nat) (t : NativeFri.Transcript p) :
    GoldLate.quotientWeight x fuel t = GoldLate.quotientWeight y fuel t := by
  unfold GoldLate.quotientWeight
  apply congrArg Except.toOption
  apply NativeFri.challenge_eq
  apply preserve role same "No/audit/masked-quotient/v1" (by unfold tags; decide)
  simp only [List.append_assoc]
  exact List.prefix_append _ _

private theorem query {p : Modulus} (pin : Bytes) (t : NativeFri.Transcript p) :
    GoldLateHonest.query x pin t = GoldLateHonest.query y pin t := by
  have eq := ProtectedSuite.Agrees.draw_message_of (fixed role same) pin t [] (512*4)
  rw [List.append_nil] at eq
  rw [GoldLateHonest.query,GoldLateHonest.query,eq]

theorem stable (hit : Reached x fuel key raw compiled d sel u ctx) :
    Reached y fuel key raw compiled d sel u ctx := by
  have tree := fun p pin table l => GoldPlainStable.scheme p pin table l (.inr role) same
  have run := ProtectedSuite.Agrees.draw_of (fixed role same) tree
  obtain ⟨table,ws,c,tape,bind,pt,draw,weight,fold,packet⟩ := hit
  rw [GoldPlainStable.initial d sel key (.inr role) same,
    GoldPlainStable.table _ _ _ _ _ _ _ (.inr role) same] at bind
  rw [outside role same] at pt
  rw [mix role same] at draw
  rw [quotient role same] at weight
  rw [run] at fold
  refine ⟨table,ws,c,tape,bind,pt,draw,weight,fold,?_⟩
  dsimp only at packet ⊢
  rw [GoldPlainStable.context _ _ (.inr role) same] at packet
  simp only [GoldLateHonest.transcript,query role same,tree] at packet ⊢
  simp only [GoldPlainTables.make,CausalFri.hashes,NativeFri.commitments,GoldLateHonest.header,
    GoldPlainStable.digests _ _ _ _ (.inr role) same] at packet ⊢
  exact packet

theorem transfer {src : Source P} {nonce : MerklePrefix.Pin}
    (hit : Reached x fuel (GoldPlain.start x src (GoldPlainEarly.first x d) nonce)
      (GoldPlain.raw x src) (GoldPlain.compiled x P) d sel u ctx) :
    Reached y fuel (GoldPlain.start y src (GoldPlainEarly.first y d) nonce)
      (GoldPlain.raw y src) (GoldPlain.compiled y P) d sel u ctx := by
  rw [GoldPlainStable.start src d nonce (.inr role) same,
    GoldPlainStable.raw src (.inr role) same,GoldPlainStable.compiled src (.inr role) same] at hit
  exact stable role same hit

#print axioms length
#print axioms stable
#print axioms transfer
end No.GoldPlainLateStable
