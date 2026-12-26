import GoldPlainComplete
import GoldCell
import ProtectedInputs
import PublicSupport
import GoldMerkleRoles

/- Plain members share the first eight committed columns and differ
   by nonce. Their selector preimages may depend on the underlying
   suite through the two public digests and this shared Merkle root. -/
namespace No.GoldPlainPins
open Encoding (Bytes)
open NativeWorld (Tape pool hashes)
open NativeRaw (Support Agree part)
open GoldPlain (Source Data)
open MerklePrefix (Pin)
open GoldRoleSeparation (tag Issued)
open Distance (count)
variable {P : Record.Plan} (src : Source P) (d : Data P)

def msg (b : Pin) (x : Tape) :=
  GoldProtocol.preimage .plain P (GoldPlain.raw (hashes x) src)
    (GoldPlain.compiled (hashes x) P) b.val (GoldPlainEarly.first (hashes x) d).val

def value (b : Pin) (x : Tape) :=
  GoldPlain.start (hashes x) src (GoldPlainEarly.first (hashes x) d) b

def pins (ns : List Pin) (x : Tape) := ns.map fun b => value src d b x

def Good (ns : List Pin) (x : Tape) := (pins src d ns x).Nodup

theorem stable (ns : List Pin) {x y : Tape} (same : (hashes x).b3 = (hashes y).b3) :
    pins src d ns x = pins src d ns y := by
  simp only [pins,value,GoldPlain.start,GoldPlain.raw,GoldPlain.compiled,NativeProjection.digest,
    GoldPlainEarly.first,GoldPlainMix.first,GoldPlainMix.pin,GoldPlainMix.digests,same]

theorem distinct {a b : Pin} (ne : a ≠ b) (x : Tape) : msg src d a x ≠ msg src d b x := by
  intro equal
  apply ne
  apply Subtype.ext
  simpa only [msg,GoldProtocol.preimage,List.append_cancel_right_eq,
    List.append_cancel_left_eq] using equal

private theorem tagged (b : Pin) (x : Tape) :
    tag "No/gold/early-masked/v1" <+: msg src d b x := by
  unfold msg GoldProtocol.preimage
  simp only [List.append_assoc]
  exact List.prefix_append ..

private theorem outer (b : Pin) (x : Tape) : Issued .outer (msg src d b x) :=
  ⟨tag "No/gold/early-masked/v1",by decide,tagged src d b x,trivial⟩

private theorem distinct_plan {s : String} {Q : Record.Plan} (b : Pin) (x : Tape)
    (ok : TextRecord.decodePlan s = some Q) : s.toUTF8.data.toList ≠ msg src d b x := by
  have head : tag "NO-NAT-1" <+: s.toUTF8.data.toList := by
    obtain ⟨more,h⟩ := ProtectedSuite.plan_start ok
    change _ <+: s.data.flatMap String.utf8EncodeChar
    rw [← h,List.flatMap_append]
    exact List.prefix_append ..
  intro same
  rw [same] at head
  exact (by decide : ¬(tag "NO-NAT-1" <+: tag "No/gold/early-masked/v1" ∨
    tag "No/gold/early-masked/v1" <+: tag "NO-NAT-1"))
    (List.prefix_or_prefix_of_prefix head (tagged src d b x))

private theorem early_width (x : GoldTables.First) : (GoldMerkle.early.emit x).length = 64 := by
  simp only [GoldMerkle.Code.emit,Encoding.cells,List.length_flatMap,
    Encoding.two_bytes,Encoding.little_length,List.map_const',List.sum_replicate_nat,
    GoldMerkle.Code.repr,List.length_map,List.length_ofFn]
  rfl

private theorem tree {x y : Tape} (same : ∀ m : Bytes, Issued .merkle m → m.length ≤ 160 →
    (hashes x).b3 m 32 = (hashes y).b3 m 32) :
    GoldPlainEarly.first (hashes x) d = GoldPlainEarly.first (hashes y) d := by
  have framed := GoldMerkleRoles.gold GoldMerkle.early
    (min (EarlyGeometry.depth (GoldPlainEarly.width P)+2) 32) (Nat.min_le_right ..)
  have early : GoldPlainMix.digests (hashes x) (GoldPlainEarly.width P) GoldMerkle.early =
      GoldPlainMix.digests (hashes y) (GoldPlainEarly.width P) GoldMerkle.early := by
    unfold GoldPlainMix.digests MerklePrefix.Format.hashes MerklePrefix.Schema.hashes
    rw [Merkle.Hash.mk.injEq]
    constructor
    · funext row
      unfold GoldFriBuild.digest
      rw [same _ (framed.leaf ..)]
      simp only [MerklePrefix.Format.schema,GoldMerkle.Code.leaf,List.length_append,Encoding.little_length,early_width]
      decide
    · funext l r
      unfold GoldFriBuild.digest
      split
      · rename_i h
        rw [same _ (framed.node ..)]
        simp only [MerklePrefix.Format.schema,MerklePrefix.node,List.length_append,h.1,h.2]
        decide
      · rfl
  apply Subtype.ext
  simp only [GoldPlainEarly.first,GoldPlainMix.first,GoldPlainMix.pin,early]

-- Neither the public digests nor any leaf or parent in the common
-- early tree consults the selector address whose reply is being varied.
theorem unchanged (a b : Pin) (x : Tape) {y z : Tape}
    (eq : Agree (hashes y) (hashes z) .blake (msg src d b x) 0) :
    msg src d a y = msg src d a z := by
  have fixed {s : String} {Q : Record.Plan} (ok : TextRecord.decodePlan s = some Q) :
      NativeProjection.digest (hashes y) s = NativeProjection.digest (hashes z) s :=
    eq .blake s.toUTF8.data.toList 32
      (.inl (fun bad => distinct_plan src d b x ok (Prod.mk.inj bad).2))
  have compiled : TextRecord.decodePlan (Compare.render (GoldRequest.ring P)) =
      some (GoldRequest.ring P) := by
    have ok := src.supported
    simp [Compare.supported] at ok
    exact ok.2
  rw [msg,msg,GoldPlain.raw,GoldPlain.raw,GoldPlain.compiled,GoldPlain.compiled,
    fixed src.parsed,fixed compiled]
  rw [tree d (x:=y) (y:=z) (fun m role _ => eq .blake m 32 (.inl (fun bad =>
    GoldRoleSeparation.distinct role (outer src d b x) (by decide) (Prod.mk.inj bad).2)))]

variable {support : Support} {horizon : Nat}

private def fixed (a b : Pin) (x : Tape) := (msg src d a x, value src d b x)

private theorem unseen {a b : Pin} (ne : a ≠ b) (x : Tape) :
    NativeRaw.Blind hashes (pool support horizon)
      (part (pool support horizon) (fixed src d a b) (fixed src d a b x))
      .blake (msg src d a x) 0 := by
  classical
  refine ⟨_,rfl,?_⟩
  intro y z eq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,fixed,Prod.mk.injEq,← unchanged src d a a x eq]
  apply and_congr_right
  intro same
  have other : msg src d b y ≠ msg src d a x :=
    same ▸ distinct src d ne.symm y
  have matched : (hashes y).b3 (msg src d b y) 32 = (hashes z).b3 (msg src d b y) 32 :=
    eq .blake _ _ (.inl fun bad => other (Prod.mk.inj bad).2)
  have v : value src d b y = value src d b z :=
    matched.trans (congrArg (fun m => (hashes z).b3 m 32) (unchanged src d b a x eq))
  rw [v]

-- Freeze the first address and the other reply. Even on that branch
-- every possible equality target has mass at most 2^(-256).
theorem pair {a b : Pin} (ne : a ≠ b)
    (allowed : ∀ x ∈ pool support horizon, (.blake,msg src d a x) ∈ support) :
    2^256 * count (pool support horizon) (fun x => value src d a x = value src d b x)
      ≤ (pool support horizon).length := by
  rw [← Nat.one_mul (pool support horizon).length]
  apply GoldCell.aggregate (fixed src d a b) ([],[])
  intro x mem _
  have law := NativeWorld.independent (fuel:=horizon) (allowed x mem) (by omega) (unseen src d ne x)
  rw [Nat.one_mul]
  apply Nat.le_trans _ (law (value src d b x))
  apply Nat.mul_le_mul_left
  apply Distance.mono
  intro y hit same
  obtain ⟨address,other⟩ := Prod.mk.inj (NativeRaw.member.mp hit).2
  change (hashes y).b3 (msg src d a x) 32 = value src d b x
  rw [← address]
  exact same.trans other

private theorem meet (a : Pin) (bs : List Pin) (absent : a ∉ bs)
    (allowed : ∀ x ∈ pool support horizon, (.blake,msg src d a x) ∈ support) :
    2^256 * count (pool support horizon) (fun x => value src d a x ∈ pins src d bs x)
      ≤ bs.length * (pool support horizon).length := by
  induction bs with
  | nil =>
    rw [Distance.count_zero (by simp [pins]),Nat.mul_zero]
    exact Nat.zero_le _
  | cons b bs ih =>
    have ne : a ≠ b := fun h => absent (List.mem_cons.mpr (.inl h))
    have prev := ih (fun h => absent (List.mem_cons_of_mem _ h))
    simp only [pins,List.map_cons,List.mem_cons]
    rw [List.length_cons,Nat.succ_mul bs.length,Nat.add_comm (bs.length*_)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.union _))
    rw [Nat.mul_add]
    exact Nat.add_le_add (pair src d ne allowed) prev

theorem pairs (n : Nat) :
    (n+1)*(n+1-1)/2 = n + n*(n-1)/2 := by
  rw [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_sub_left_distrib,Nat.mul_one]
  have h : n ≤ n*n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem bound (ns : List Pin) (nd : ns.Nodup)
    (allowed : ∀ x ∈ pool support horizon, ∀ b ∈ ns, (.blake,msg src d b x) ∈ support) :
    2^256 * count (pool support horizon) (fun x => ¬Good src d ns x) ≤
      ns.length*(ns.length-1)/2 * (pool support horizon).length := by
  induction ns with
  | nil =>
    rw [Distance.count_zero (by simp [Good,pins]),Nat.mul_zero]
    exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nd
    have step := meet src d b bs absent (fun x h => allowed x h _ List.mem_cons_self)
    have old := ih distinct (fun x h a m => allowed x h a (.tail _ m))
    rw [List.length_cons,pairs,Nat.add_mul]
    apply Nat.le_trans _ (Nat.add_le_add step old)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Distance.union _)
    apply Distance.mono
    intro x _ no
    exact Classical.or_iff_not_imp_left.mpr fun fresh valid =>
      no (List.nodup_cons.mpr ⟨fresh,valid⟩)

-- A symbolic finite manifest chosen solely from the public plan.
-- All four inserted digests or nonce words are exactly 32 bytes.
def width :=
  max (max src.text.toUTF8.data.size (Compare.render (GoldRequest.ring P)).toUTF8.data.size)
    (max 160 ((GoldProtocol.preimage .plain P [] [] [] []).length + 128))

noncomputable def manifest : Support := PublicSupport.addresses (width src)

theorem included (b : Pin) (x : Tape) : (.blake,msg src d b x) ∈ manifest src := by
  apply PublicSupport.mem
  have raw : (GoldPlain.raw (hashes x) src).length = 32 :=
    (NativeWorld.xof x).size .blake _ _
  have compiled : (GoldPlain.compiled (hashes x) P).length = 32 :=
    (NativeWorld.xof x).size .blake _ _
  simp only [msg,width,GoldProtocol.preimage,List.length_append,List.length_nil,
    raw,compiled,b.property,(GoldPlainEarly.first (hashes x) d).property]
  omega

theorem shake {pin : Bytes} (len : pin.length = 32) (i : Nat) :
    (.shake,"No/projection/254/v1".toUTF8.data.toList ++ (pin ++ Encoding.little 4 i))
      ∈ manifest src := by
  apply PublicSupport.mem
  refine Nat.le_trans (m:=160) ?_ (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  rw [List.length_append,List.length_append,len,Encoding.little_length]
  decide

theorem supported (ns : List Pin) (nd : ns.Nodup) (horizon : Nat) :
    2^256 * count (pool (manifest src) horizon) (fun x => ¬Good src d ns x) ≤
      ns.length*(ns.length-1)/2 * (pool (manifest src) horizon).length :=
  bound src d ns nd fun x _ b _ => included src d b x

-- Supplying the manifest at block zero suffices for the actual early
-- root as well as both public digests and every subsequent selector.
theorem determined {x y : Tape} (same : ∀ e m, (e,m) ∈ manifest src →
    NativeJoint.stream (hashes x) e m 32 = NativeJoint.stream (hashes y) e m 32)
    (b : Pin) : value src d b x = value src d b y := by
  have short (m : Bytes) (le : m.length ≤ width src) :
      (hashes x).b3 m 32 = (hashes y).b3 m 32 :=
    same _ _ (PublicSupport.mem .blake m le)
  have room : 160 ≤ width src := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have early := tree d (fun m _ sz => short m (Nat.le_trans sz room))
  have raw : GoldPlain.raw (hashes x) src = GoldPlain.raw (hashes y) src :=
    short _ (by simp [width]; omega)
  have comp : GoldPlain.compiled (hashes x) P = GoldPlain.compiled (hashes y) P :=
    short _ (by simp [width]; omega)
  have addr : msg src d b x = msg src d b y := by
    simp only [msg,raw,comp,early]
  change (hashes x).b3 (msg src d b x) 32 = (hashes y).b3 (msg src d b y) 32
  rw [← addr]
  exact same _ _ (included src d b x)

theorem selection_eq {x y : Tape} (same : ∀ e m, (e,m) ∈ manifest src →
    NativeJoint.stream (hashes x) e m 32 = NativeJoint.stream (hashes y) e m 32)
    (b : Pin) :
    NativeProjection.select (hashes x) (value src d b x) =
      NativeProjection.select (hashes y) (value src d b y) := by
  rw [determined src d same b]
  have len : (value src d b y).length = 32 := (NativeWorld.xof y).size .blake _ _
  suffices eq : NativeProjection.candidate (hashes x) (value src d b y) =
      NativeProjection.candidate (hashes y) (value src d b y) from
    congrArg (fun f => NativeProjection.search f NativeProjection.limit 0) eq
  funext i
  unfold NativeProjection.candidate
  have eq := same _ _ (shake src len i)
  simp only [NativeJoint.stream] at eq
  rw [eq]

-- The public reader admits at most five members. A single plain
-- member has zero collision charge by the exact formula above.
theorem runtime (ns : List Pin) (nd : ns.Nodup) (size : ns.length = GoldTrial.cap P + 1)
    (horizon : Nat) :
    2^256 * count (pool (manifest src) horizon) (fun x => ¬Good src d ns x) ≤
      10 * (pool (manifest src) horizon).length := by
  apply Nat.le_trans (supported src d ns nd horizon)
  apply Nat.mul_le_mul_right
  have small : ns.length ≤ 5 := by have := GoldCRTReader.cap_le src.parsed; omega
  exact Nat.div_le_div_right (Nat.mul_le_mul small (by omega : ns.length - 1 ≤ 4))

#print axioms stable
#print axioms distinct
#print axioms unchanged
#print axioms pair
#print axioms bound
#print axioms supported
#print axioms determined
#print axioms selection_eq
#print axioms runtime
end No.GoldPlainPins
