import GoldNativeCost
import GoldCubicCost
import GoldPlainAvailability
import GoldLocal
import BatchNonce

/- Availability for the executable plain receipt, including CRT files.
   All members share a single public XOF table. We charge a stopped
   member whether or not any earlier member reached its last draw. -/
namespace No.GoldPlainRate
open Encoding (Bytes)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldPlain (Source Data)
open GoldPlainAvailability (LocalStop Issued Written)
open GoldPlainReceipt (Input parse)
open GoldLocal (Space Native Cubic)
open MerklePrefix (Pin)
open Distance (count)
open Classical
noncomputable section

def pairs (r : Nat) := r*(r-1)/2

-- Charge 35 native and 20 cubic units per member at 2⁻²⁵⁶,
-- one pin comparison per pair, and a 124-bit slot per candidate.
def memberLoss (r : Nat) := 55*r + pairs r + pairs r*NativeProjection.limit*2^132

variable {support : Support} {horizon : Nat} {P : Record.Plan} (space : Space support horizon)
  (src : Source P) (d : Data P) (ns : List Pin)

include space in
theorem refusal :
    let s := pool support horizon
    2^256 * count s (LocalStop src d ns 256) ≤ 55*ns.length*s.length := by
  intro s
  let hazard := fun b w => Native src d b w ∨ Cubic src d b w
  have one (b : Pin) (_ : b ∈ ns) : 2^256 * count s (hazard b) ≤ 55*s.length := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.union _))
    rw [Nat.mul_add,show 55*s.length = 35*s.length + 20*s.length by omega]
    exact Nat.add_le_add (GoldNativeCost.bound space src d b) (GoldCubicCost.bound space src d b)
  rw [Nat.mul_comm 55 ns.length,Nat.mul_assoc]
  apply Nat.le_trans _ (GoldSelection.union ns one)
  apply Nat.mul_le_mul_left
  apply Distance.mono
  rintro w _ ⟨past,a,rest,order,_,sel,stop⟩
  refine ⟨a.nonce,by rw [order]; exact List.mem_append_right _ List.mem_cons_self,?_⟩
  rcases stop with late | early
  · exact Or.inl ⟨a.sel,sel,late⟩
  · exact Or.inr ⟨a.sel,sel,early⟩

variable {i : Input} {plan values : String} {tape : Bytes}

private theorem scale {n r stops retry same total : Nat}
    (cover : total ≤ stops + same + retry)
    (first : 2^256*stops ≤ 55*r*n)
    (second : 2^256*same ≤ r*(r-1)/2*n)
    (third : 2^124*retry ≤ r*(r-1)/2*NativeProjection.limit*n) :
    2^256*total ≤ memberLoss r*n := by
  have amount : 2^256*retry ≤ r*(r-1)/2*NativeProjection.limit*2^132*n := by
    rw [show 256 = 124 + 132 by decide,Nat.pow_add,Nat.mul_right_comm,
      Nat.mul_right_comm _ (2^132) n]
    exact Nat.mul_le_mul_right _ third
  apply Nat.le_trans (Nat.mul_le_mul_left _ cover)
  rw [Nat.mul_add,Nat.mul_add,memberLoss,pairs,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add first second) amount

def exhausted (src : Source P) (d : Data P) (ns : List Pin) (w : Tape) :=
  GoldSelection.Exhausted (GoldPlainPins.pins src d ns w) w

include space in
private theorem fixed_writer {xs : List Nat} (size : ns.length = GoldTrial.cap P + 1)
    (distinct : ns.Nodup) (sub : GoldPlainPins.manifest src ⊆ support)
    (expanded : Compare.expand P xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack P d.x.record.words []) :
    let s := pool support horizon
    2^256 * count s (fun w => ¬Written src ns xs 256 w ∧ ¬exhausted src d ns w) ≤
      memberLoss ns.length * s.length := by
  intro s
  have first := refusal space src d ns
  have second := GoldPlainPins.bound src d ns (support:=support) (horizon:=horizon)
    distinct (fun x _ b _ => sub (GoldPlainPins.included src d b x))
  have third := GoldPlainAvailability.repeats src d ns sub horizon
  refine scale ?_ first second third
  apply Nat.le_trans _ (Nat.add_le_add_right (Distance.union _) _)
  apply Nat.le_trans _ (Distance.union _)
  apply Distance.mono
  intro w _ h
  have e := GoldPlainAvailability.explain_writer src d ns 256 size expanded packed w
  unfold exhausted at h
  dsimp only at e
  grind

include space in
theorem fixed (read : parse plan values tape = some i)
    (distinct : i.ns.Nodup) (sub : GoldPlainPins.manifest i.src ⊆ support)
    (d : Data i.plan) (expanded : Compare.expand i.plan i.xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack i.plan d.x.record.words []) :
    let s := pool support horizon
    2^256 * count s (fun w => ¬Issued plan values tape 256 w ∧ ¬exhausted i.src d i.ns w) ≤
      memberLoss i.ns.length * s.length := by
  simp only [GoldPlainAvailability.issued_iff read 256]
  exact fixed_writer space i.src d i.ns (GoldPlainReceipt.parse_iff.mp read).2.2.1
    distinct sub expanded packed

private theorem small {r : Nat} (le : r ≤ 5) : pairs r + memberLoss r < 2^152 := by
  have pair : pairs r ≤ 10 :=
    Nat.div_le_div_right (Nat.mul_le_mul le (by omega : r-1 ≤ 4))
  unfold memberLoss NativeProjection.limit
  omega

def worlds (r : Nat) (s : List Tape) :=
  (BatchNonce.draws r).flatMap fun bs => s.map (bs,·)

def names (bs : List Bytes) := bs.map NativeMerkle.pin

def IssuedAt (xs : List Nat) (z : List Bytes × Tape) :=
  Written src (names z.1) xs 256 z.2

private theorem names_eq {r : Nat} {bs : List Bytes} (mem : bs ∈ BatchNonce.draws r) :
    (names bs).map Subtype.val = bs := by
  rw [names,List.map_map]
  conv => rhs; rw [← List.map_id bs]
  apply List.map_congr_left
  intro b h
  have width : b.length = 32 := LateMask.draw_length (BatchNonce.inside mem h)
  simp [NativeMerkle.pin,width]

private theorem parsed {r : Nat} (cnt : r = GoldTrial.cap P + 1)
    {bs : List Bytes} (mem : bs ∈ BatchNonce.draws r)
    {values : String} {xs : List Nat} (ok : GoldPlainReceipt.assignment values = some xs) :
    parse src.text values bs.flatten = some ⟨P,src,xs,names bs⟩ := by
  apply GoldPlainReceipt.parse_iff.mpr
  refine ⟨rfl,ok,?_,?_⟩
  · rw [names,List.length_map,BatchNonce.draws_length mem,cnt]
  · exact congrArg List.flatten (names_eq mem).symm

-- Sample the entire ordered nonce list before the first attempt.
-- Count every branch with a repeated nonce at full cost.
include space in
private theorem after {xs : List Nat}
    (expanded : Compare.expand P xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack P d.x.record.words [])
    (sub : GoldPlainPins.manifest src ⊆ support) :
    let r := GoldTrial.cap P + 1
    let all := worlds r (pool support horizon)
    2^256 * count all (fun w => ¬IssuedAt src xs w ∧
      ¬exhausted src d (names w.1) w.2) ≤ (pairs r + memberLoss r) * all.length := by
  intro r all
  have nonce : 2^256 * count (BatchNonce.draws r) (fun bs => ¬BatchNonce.Good [] [] bs) ≤
      pairs r * (BatchNonce.draws r).length := by
    simpa only [pairs,List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
      using BatchNonce.fixed [] [] r
  apply BatchNonce.extend (f:=Prod.mk) (ys:=pool support horizon) nonce
  intro bs mem good
  have nd := (Classical.byContradiction good).1
  have no : (names bs).Nodup :=
    (List.pairwise_map.mp (show ((names bs).map Subtype.val).Nodup by rw [names_eq mem]; exact nd)).imp
      (fun h e => h (congrArg Subtype.val e))
  have len : (names bs).length = r := by
    rw [names,List.length_map,BatchNonce.draws_length mem]
  have cost := fixed_writer space src d (names bs) (xs:=xs) len no sub expanded packed
  rw [len] at cost
  exact cost

private theorem before (r : Nat) (horizon : Nat) (sub : GoldPlainPins.manifest src ⊆ support) :
    let all := worlds r (pool support horizon)
    (2^256)^NativeProjection.limit *
      count all (fun w => exhausted src d (names w.1) w.2) ≤
      r * GoldSelection.misses^NativeProjection.limit * all.length := by
  intro all
  rw [← Nat.zero_add (r * GoldSelection.misses^NativeProjection.limit)]
  apply BatchNonce.extend (xs:=BatchNonce.draws r) (f:=Prod.mk) (ys:=pool support horizon)
    (P:=fun _ => False)
  · rw [Distance.count_zero (by simp),Nat.mul_zero,Nat.zero_mul]
    exact Nat.le_refl _
  intro bs mem _
  have cost := GoldPlainAvailability.exhaustion src d (names bs) sub horizon
  rw [show (names bs).length = r by rw [names,List.length_map,BatchNonce.draws_length mem]] at cost
  exact cost

-- The experiment supplies 32 nonce bytes per attempted member. Check
-- both the raw byte writer and the public verifier, on the same suite.
def Verified (plan values : ByteArray) (text : String) (z : List Bytes × Tape) :=
  ∃ b, GoldPlainReceipt.raw (hashes z.2) 256 plan values z.1.flatten = some b ∧
    GoldCRTReader.verify (hashes z.2) 256 .plain text b = true

private theorem divide {n k d : Nat} (pos : 0 < d) (le : d*n ≤ k) : n ≤ k/d :=
  (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact le)

-- No record-text premise is needed at the executable writer boundary.
include space in
theorem honest {xs : List Nat} (valid : Record.check P xs = true)
    (sub : GoldPlainPins.manifest src ⊆ support) :
    let r := GoldTrial.cap P + 1
    let all := worlds r (pool support horizon)
    count all (fun z => ¬IssuedAt src xs z) ≤
      r * GoldSelection.misses^NativeProjection.limit * all.length /
        (2^256)^NativeProjection.limit + (pairs r + memberLoss r) * all.length / 2^256 := by
  intro r all
  obtain ⟨d,expanded,packed⟩ := GoldPlain.prepare src xs valid
  have noField := before src d r horizon sub
  have rest := after space src d (xs:=xs) expanded packed sub
  apply Nat.le_trans _ (Nat.add_le_add
    (divide (Nat.pow_pos (by decide)) noField) (divide (by decide) rest))
  apply Nat.le_trans _ (Distance.union _)
  exact Distance.mono fun _ _ fail => Classical.or_iff_not_imp_left.mpr fun seen => ⟨fail,seen⟩

include space in
theorem bound {planBytes valueBytes : ByteArray} {xs : List Nat}
    (planLimit : planBytes.size ≤ 2^18) (valueLimit : valueBytes.size ≤ 2^20)
    (planText : String.fromUTF8? planBytes = some src.text)
    (valueText : String.fromUTF8? valueBytes = some values)
    (assignment : GoldPlainReceipt.assignment values = some xs)
    (valid : Record.check P xs = true) (sub : GoldPlainPins.manifest src ⊆ support) :
    let r := GoldTrial.cap P + 1
    let all := worlds r (pool support horizon)
    count all (fun z => ¬Verified planBytes valueBytes src.text z) ≤
      r * GoldSelection.misses^NativeProjection.limit * all.length /
        (2^256)^NativeProjection.limit + (pairs r + memberLoss r) * all.length / 2^256 := by
  intro r all
  apply Nat.le_trans _ (honest space src valid sub)
  apply Distance.mono
  intro z mem fail written
  obtain ⟨bs,inside,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
  have read := parsed src (r:=r) rfl inside assignment
  obtain ⟨bytes,issued,verified⟩ := (GoldPlainAvailability.issued_iff read 256 w).mpr written
  exact fail ⟨bytes,GoldPlainReceipt.raw_iff.mpr
    ⟨planLimit,valueLimit,src.text,values,planText,valueText,issued⟩,verified⟩

include src in
theorem remainder : pairs (GoldTrial.cap P + 1) + memberLoss (GoldTrial.cap P + 1) < 2^152 := by
  apply small
  have := GoldCRTReader.cap_le src.parsed
  omega

-- One finite experiment fixed solely by the public plan, with a
-- single 8192-byte prefix per supported stream. The address bound
-- also covers the maximum size of an entire member. Never enumerate
-- this product in the executable writer.
def supportFor := GoldPlainPins.manifest src ++ PublicSupport.addresses (8*2^20)

def experiment := worlds (GoldTrial.cap P + 1) (pool (supportFor src) 256)

theorem live : 0 < (experiment src).length := by
  apply SaltedBatch.Schedule.positive_flat (BatchNonce.positive _)
  intro _
  rw [List.length_map]
  exact NativeWorld.live ..

-- An explicit lower bound on successful verifiable files, counted
-- across every nonce tape and every world. There is no hypothesis
-- about the density of certifiable candidate pairs.
theorem complete {planBytes valueBytes : ByteArray} {xs : List Nat}
    (planLimit : planBytes.size ≤ 2^18) (valueLimit : valueBytes.size ≤ 2^20)
    (planText : String.fromUTF8? planBytes = some src.text)
    (valueText : String.fromUTF8? valueBytes = some values)
    (assignment : GoldPlainReceipt.assignment values = some xs)
    (valid : Record.check P xs = true) :
    let r := GoldTrial.cap P + 1
    let all := experiment src
    all.length ≤ count all (Verified planBytes valueBytes src.text) +
      (r * GoldSelection.misses^NativeProjection.limit * all.length /
        (2^256)^NativeProjection.limit + (pairs r + memberLoss r) * all.length / 2^256) := by
  intro r all
  have room : Space (supportFor src) 256 :=
    ⟨Nat.le_refl _,fun m h => List.mem_append_right _
      (PublicSupport.mem .blake m (Nat.le_trans h (by decide)))⟩
  have sub : GoldPlainPins.manifest src ⊆ supportFor src := fun _ mem =>
    List.mem_append_left _ mem
  apply Nat.le_trans (Nat.le_of_eq (Distance.complement all _).symm)
  exact Nat.add_le_add_left (bound room src planLimit valueLimit planText valueText
    assignment valid sub) _

#print axioms refusal
#print axioms fixed
#print axioms honest
#print axioms bound
#print axioms remainder
#print axioms live
#print axioms complete
end
end No.GoldPlainRate
