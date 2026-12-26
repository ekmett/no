import PublicSupport
import GoldWriterPrivacy
import GoldPaddedOutside
import GoldPaddedCover
import GoldWriterPool
import GoldPaddedReceipt

/- Honest padded availability. First count the public losses for
   each possible realization of the private draws. Then compare the
   complete distribution, including refusals, with the finite private
   byte tape. The public table is shared across all calls of one run. -/
namespace No.GoldPaddedRate
open Encoding (Bytes)
open SingleRelease (Source Original)
open OrdinaryPrivacy (RecordInput)
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldWriterSpace (Supply Table bits tail)
open GoldWriterHeader (Keys Salts)
open GoldWriterScan (drawsAt issue budget)
open GoldPaddedTape (Prior)
open Distance (count)
open MerklePrefix (Pin)
open Classical
noncomputable section

-- Count an exhausted selector as an ordinary outcome, leaving its exact
-- one-block rejection count unevaluated.
def misses (n : Nat) :=
  GoldSelection.misses ^ NativeProjection.limit * n / (2^256)^NativeProjection.limit

def price (n : Nat) (k : Nat) := 2^256 * misses n + k*n

private def Loss (n k : Nat) (ys : List (Option Bytes)) :=
  2^256 * n * count ys (· = none) ≤ price n k * ys.length

variable {P : Record.Plan} {support : Support} {horizon : Nat}
  (space : GoldLocal.Space support horizon)
  (shake : ∀ m : Bytes, m.length ≤ 8192 → (.shake,m) ∈ support)
  (src : Source P) (fuel : src.fuel = 256)
  (w : RecordInput P) (s : Supply P)

include space shake fuel in
theorem public_draws (t : Prior) (f : Table) (pads : List Goldilocks.F)
    (keys : t.keys.length = 3) (size : t.bits.length = ProtectedBytes.firstCount P)
    (mem : f ∈ s.tables) :
    let xs := pool support horizon
    2^256 * count xs (fun x => GoldPaddedWriter.ideal (hashes x) src w.r.words t f pads = none) ≤
      price xs.length (2^20+65) := by
  intro xs
  have sel := GoldPaddedStable.exhaustion src w.r.words t horizon shake
  have miss : count xs (GoldPaddedScope.Miss src w.r.words t) ≤ misses xs.length :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by rw [Nat.mul_comm]; exact sel)
  have point := GoldPaddedOutside.bound src w.r.words t f space fuel
  have late := GoldPaddedNativeCost.bound space src fuel w.r.words t f
  have early := GoldPaddedCubicCost.bound space src fuel w.r.words t f (fun _ => pads)
  rw [price,show 2^20+65 = (2^20+4)+(41+20) by decide,Nat.add_mul,Nat.add_mul 41]
  apply Nat.le_trans _ (Nat.add_le_add (Nat.mul_le_mul_left _ miss)
    (Nat.add_le_add point (Nat.add_le_add late early)))
  rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans _ (Nat.add_le_add_left (Nat.add_le_add_left (Distance.union _) _) _)
  apply Nat.le_trans _ (Nat.add_le_add_left (Distance.union _) _)
  apply Nat.le_trans _ (Distance.union _)
  apply Distance.mono
  intro x _ bad
  apply (GoldPaddedCover.cover_const src w t f pads x fuel keys size ?_).resolve_left
  · rintro ⟨b,hit,_⟩
    rw [bad] at hit
    cases hit
  · intro a ha
    exact LateMask.draw_length (s.present a ⟨_,_,NativeProjection.first ha⟩ f mem)

private theorem Loss.flat {A : Type} {n k : Nat} {xs : List A} {g : A → List (Option Bytes)}
    (each : ∀ a ∈ xs, Loss n k (g a)) : Loss n k (xs.flatMap g) := by
  induction xs with
  | nil => simp [Loss,count,Distance.total]
  | cons a as ih =>
    obtain ⟨ha,rest⟩ := List.forall_mem_cons.mp each
    rw [Loss,List.flatMap_cons,Proximity.count_append,List.length_append,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add ha (ih rest)

private theorem Loss.perm {n k : Nat} {a b : List (Option Bytes)}
    (eq : a.Perm b) (ha : Loss n k a) : Loss n k b := by
  unfold Loss at *
  rw [← Distance.filter_count,← (eq.filter _).length_eq,Distance.filter_count,← eq.length_eq]
  exact ha

private theorem Loss.cross {A B : Type} {n k : Nat} {xs : List A} {ys : List B}
    {g : A → B → List (Option Bytes)}
    (each : ∀ b ∈ ys, Loss n k (xs.flatMap fun a => g a b)) :
    Loss n k (xs.flatMap fun a => ys.flatMap (g a)) :=
  Loss.perm (GoldWriterPool.commute xs ys g).symm (Loss.flat each)

variable (b : Pin) (ks : Keys) (ss : Salts P)

include space shake fuel in
private theorem drawn :
    let xs := pool support horizon
    Loss xs.length (2^20+65) (xs.flatMap fun x =>
      drawsAt (hashes x) src w.r.words s b ks (SimulationStep.table P ss.val)) := by
  intro xs
  unfold drawsAt GoldWriterScan.laterIdeal
  apply Loss.cross
  intro head h
  apply Loss.cross
  intro pads _
  simp only [List.map_eq_flatMap]
  apply Loss.cross
  intro f hit
  let t : Prior := ⟨ks.val,b,SimulationStep.table P ss.val,head⟩
  have len : head.length = ProtectedBytes.firstCount P := LateMask.draw_length
    (C:=Goldilocks.F) (xs:=List.finRange Goldilocks.p) h
  have keys : ks.val.length = 3 := LateMask.draw_length ks.property
  have one := public_draws space shake src fuel w s t f pads keys len hit
  rw [Loss,← List.map_eq_flatMap,Proximity.count_map,List.length_map,Nat.mul_comm (2^256),
    Nat.mul_assoc,Nat.mul_comm (price _ _)]
  exact Nat.mul_le_mul_left _ one

private theorem shift_price {n k r l m y v : Nat} (pos : 0 < r) (live : 0 < l)
    (ideal : r*n*y ≤ k*l)
    (real : r*r*(l*v) ≤ r*r*(m*y) + 3*r*m*l) :
    r*n*v ≤ (k+3*n)*m := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos live)
  calc
    _ = n * (r*r*(l*v)) := by ac_rfl
    _ ≤ n * (r*r*(m*y) + 3*r*m*l) := Nat.mul_le_mul_left _ real
    _ = r*m*(r*n*y) + n*(3*r*m*l) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ r*m*(k*l) + n*(3*r*m*l) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ideal) _
    _ = r*l*((k+3*n)*m) := by rw [Nat.add_mul,Nat.mul_add]; ac_rfl

-- The three private rejection scans add at most 3·2⁻²⁵⁶ when the
-- finite tape has the prescribed budget. Its cursor includes rejects.
set_option exponentiation.threshold 520 in
private theorem transfer {n k : Nat} {a b : List (Option Bytes)}
    (pos : 0 < a.length) (law : Loss n k a)
    (gap : LateMask.Close 1 (3*GoldWriterScan.overhead 256) a b) :
    Loss n (k+3) b := by
  have bad := gap.symm (· = none)
  rw [Nat.one_mul] at bad
  have eq : price n (k+3) = price n k + 3*n := by simp [price,Nat.add_mul,Nat.add_assoc]
  rw [Loss,eq]
  exact shift_price (by decide) pos law bad

variable {xs : List Nat} (valid : Record.check P xs = true) (orig : Original w xs)
  {m : Nat} (room : budget P 256 ≤ m)

include space shake fuel valid orig room in
private theorem fixed :
    let worlds := pool support horizon
    Loss worlds.length (2^20+68)
      (worlds.flatMap fun x => (ProverBytes.tape m).map (issue (hashes x) src b ks ss xs)) := by
  intro worlds
  obtain ⟨s⟩ := GoldWriterSpace.supply P
  let left (x : Tape) := drawsAt (hashes x) src w.r.words s b ks (SimulationStep.table P ss.val)
  let right (x : Tape) := (ProverBytes.tape m).map (issue (hashes x) src b ks ss xs)
  have len (x : Tape) :
      (left x).length = (bits P).length * ((tail P).length * s.tables.length) := by
    simp only [left,drawsAt,GoldWriterScan.laterIdeal,List.length_flatMap,List.length_map,
      List.map_const',List.sum_replicate_nat]
  have live : 0 < (worlds.flatMap left).length := by
    apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
    intro x
    rw [len,bits,tail,LateMask.ideal,LateMask.ideal,Sampling.total,Sampling.total,
      List.length_finRange]
    have p : 0 < Goldilocks.modulus.q := by decide
    exact Nat.mul_pos (Nat.pow_pos p) (Nat.mul_pos (Nat.pow_pos p) s.live)
  have gap := GoldWriterPool.average worlds left right (fun x _ => len x)
    (M:=(ProverBytes.tape m).length) (fun _ _ => List.length_map _)
    (fun x _ => GoldWriterScan.issued (hashes x) src s b ks ss (L:=256) (by decide) valid orig m room)
  exact transfer live (drawn space shake src fuel w s b ks ss) gap

def run (src : Source P) (xs : List Nat) (x : Tape) (tape : Bytes) : Option Bytes :=
  (GoldPaddedWriter.prove (hashes x) src.fuel src.text xs tape).map Prod.fst

include space shake fuel valid orig room in
private theorem allTapes :
    let worlds := pool support horizon
    let tapes := ProverBytes.tape (GoldWriterHeader.size P + m)
    Loss worlds.length (2^20+68)
      (worlds.flatMap fun x => tapes.map (run src xs x)) := by
  intro worlds tapes
  let zs := SingleRelease.nonces.flatMap fun n => (LateMask.raw 3).attach.flatMap fun keys =>
    (GoldWriterHeader.salts P).flatMap fun ss =>
      (ProverBytes.tape m).map (GoldWriterHeader.join n keys ss)
  have same : zs.Perm tapes := GoldWriterHeader.tape P m
  have perm : (worlds.flatMap fun x => zs.map (run src xs x)).Perm
      (worlds.flatMap fun x => tapes.map (run src xs x)) :=
    GoldView.Script.groups _ _ _ (fun x _ => same.map _)
  apply Loss.perm perm
  simp only [zs,List.map_flatMap,List.map_map,Function.comp_def]
  apply Loss.cross
  intro n hit
  apply Loss.cross
  intro keys _
  apply Loss.cross
  intro salt _
  have len : n.length = 32 := LateMask.draw_length hit
  exact fixed space shake src fuel w ⟨n,len⟩ keys salt valid orig room

def population (P : Record.Plan) (worlds : List Tape) :=
  worlds.flatMap fun x => (ProverBytes.tape (GoldPaddedStream.limit P)).map (x,·)

def Verified (src : Source P) (xs : List Nat) (z : Tape × Bytes) :=
  ∃ proof rest,
    GoldPaddedStream.replay (GoldPaddedStream.program (hashes z.1) src xs) z.2 =
      some (proof,rest) ∧ GoldCRTReader.verify (hashes z.1) 256 .padded src.text proof = true

include fuel in
private theorem rejected (z : Tape × Bytes) (xs : List Nat) (fail : ¬ Verified src xs z) :
    run src xs z.1 z.2 = none := by
  unfold run
  cases hit : GoldPaddedWriter.prove (hashes z.1) src.fuel src.text xs z.2 with
  | none => rfl
  | some pair =>
    obtain ⟨proof,rest⟩ := pair
    have checked := (GoldPaddedWriter.sound (NativeWorld.xof _) hit).2.1
    rw [fuel] at checked
    exact False.elim (fail ⟨proof,rest,(GoldPaddedStream.exact ..).trans hit,checked⟩)

include space shake fuel valid in
theorem bound :
    let worlds := pool support horizon
    let all := population P worlds
    2^256 * worlds.length * count all (fun z => ¬Verified src xs z) ≤
      price worlds.length (2^20+68) * all.length := by
  obtain ⟨_,ready⟩ := GoldPaddedPrior.ready src.parsed valid
  obtain ⟨_,w,_,original⟩ := GoldPaddedWriter.checked src ready
  intro worlds all
  have law := allTapes space shake src fuel w valid original (Nat.le_refl _)
  let read := fun z : Tape × Bytes => run src xs z.1 z.2
  have real : Loss worlds.length (2^20+68) (all.map read) := by
    dsimp only [all,population]
    rw [← GoldWriterRelease.allowance,GoldWriterRelease.required]
    simp only [List.map_flatMap,List.map_map,read,Function.comp_def]
    exact law
  rw [Loss,Proximity.count_map,List.length_map] at real
  apply Nat.le_trans _ real
  exact Nat.mul_le_mul_left _ (Distance.mono fun z _ => rejected src fuel z xs)

-- A symbolic finite population covering both engines, source digests
-- and all bounded public sampler requests. The writer never builds it.
def width :=
  max (8*2^20) (max src.text.toUTF8.data.size
    (Compare.render (GoldRequest.ring P)).toUTF8.data.size)

def worlds := pool (PublicSupport.addresses (width src)) 256

theorem live : 0 < (worlds src).length ∧ 0 < (population P (worlds src)).length := by
  refine ⟨NativeWorld.live ..,?_⟩
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map,ProverBytes.size]
  exact Nat.pow_pos (by decide)

theorem remainder : 2^20+68 < 2^21 := by decide

-- On the driver's actual byte allowance, count verifiable successes
-- against all pairs of private tapes and shared public tables.
include fuel valid in
theorem complete :
    let n := (worlds src).length
    let all := population P (worlds src)
    2^256 * n * all.length ≤
      2^256 * n * count all (Verified src xs) + price n (2^20+68) * all.length := by
  intro n all
  have small : 8192 ≤ width src :=
    Nat.le_trans (by decide : 8192 ≤ 8*2^20) (Nat.le_max_left ..)
  have room : GoldLocal.Space (PublicSupport.addresses (width src)) 256 :=
    ⟨Nat.le_refl _,fun m le => PublicSupport.mem .blake m (Nat.le_trans le small)⟩
  have law : 2^256 * n * count all (fun z => ¬Verified src xs z) ≤
      price n (2^20+68) * all.length :=
    bound room (fun m le => PublicSupport.mem .shake m (Nat.le_trans le small))
      src fuel valid
  apply Nat.le_trans _ (Nat.add_le_add_left law _)
  rw [← Nat.mul_add,Distance.complement]
  exact Nat.le_refl _

#print axioms public_draws
#print axioms bound
#print axioms live
#print axioms remainder
#print axioms complete
end
end No.GoldPaddedRate
