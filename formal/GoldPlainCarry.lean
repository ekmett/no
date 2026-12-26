import GoldPlain
import GoldPlainFits

/- A plain helper table has one quotient, seven internal biased carries
   and eight running sums per answer. Compute their bits from the same
   retained bytes as the prior commitment. -/
namespace No.GoldPlainCarry
open Encoding (Bytes)
open DigitAgreement BoundedCarry
open DigitRequests (byte)
open Goldilocks (F encoding)
open GoldMix (Spec)
open GoldRate (Axis)
open EarlyGeometry (depth)
open EarlyRows (Column)

def packed (b : Bytes) (s : Spec) (a : Axis) : Nat → F :=
  let x := byte b
  let c := s.coeff a
  let n := b.length
  let k := total x c n / s.q
  let d := witness B C (partialSum B x c n) (rhs s.q (s.reply a) k)
  CarryBits.unpack (EarlyTrace.carryWitness encoding (fun _ _ => 0) k d)

def input (b : Bytes) (i : Nat) := encoding.cast (PayloadBits.bits b i)

def rows (b : Bytes) (s : Spec) := EarlyRows.table encoding s (input b) (packed b s)

def cells (b : Bytes) (s : Spec) :=
  EarlyMasked.fill s.bytes (rows b s) (fun _ _ => 0)

def trace (b : Bytes) (s : Spec) : GoldMixHonest.Trace :=
  let w := GoldMix.width 0 s
  let t := EarlyRows.interpolate (depth w) (EarlyGeometry.h encoding w) (cells b s)
  fun x c => t c x

structure Answers (b : Bytes) (s : Spec) : Prop where
  len : b.length = s.bytes
  short : b.length ≤ 2^20
  pos : 0 < s.q
  size : s.q < 2^254
  coeff : ∀ a i, i < b.length → s.coeff a i < s.q
  reply : ∀ a, total (byte b) (s.coeff a) b.length % s.q = s.reply a

variable {b : Bytes} {s : Spec}

theorem Answers.carry (yes : Answers b s) (a : Axis) :
    (∀ i < 231, Selector.bit (packed b s a i)) ∧
      ∀ j < 8, GoldTrace.accumulate encoding (input b) (s.coeff a) s.bytes j +
        FFT.sum 231 (fun i => packed b s a i * CarryBits.correction encoding s.q j i) +
        CarryBits.bias encoding s.q (s.reply a) j = 0 := by
  let x := byte b
  let c := s.coeff a
  let k := total x c b.length / s.q
  let left := partialSum B x c b.length
  let right := rhs s.q (s.reply a) k
  let d := witness B C left right
  let T := GoldTrace.accumulate encoding (input b) c
  have small := DigitRequests.small b yes.short
  have bound : k < C := quotient_lt yes.pos (yes.coeff a) small
  have agree : pack B left 8 = pack B right 8 := by
    have limit : s.reply a < s.q := by rw [← yes.reply]; exact Nat.mod_lt _ yes.pos
    rw [rhs_pack yes.size limit, DigitAgreement.packed _ _ (fun i hi =>
      Nat.lt_trans (yes.coeff a i hi) (Nat.lt_trans yes.size (by decide : 2^254 < B^8)))]
    rw [← yes.reply a,Nat.mul_comm k s.q]
    exact (Nat.mod_add_div _ _).symm
  have eq : BoundedCarry.Check B C gold 8 left right d := BoundedCarry.complete
    (by decide) (by decide) (fun i _ => partial_bound x c _ i small)
    (fun i _ => rhs_bound _ _ bound i) agree
  have terms : ∀ j < 8, T s.bytes j = encoding.cast (left j) := by
    rw [← yes.len]
    exact fun _ hi => GoldTrace.partial_eq (e:=encoding) (b:=b) (fun _ _ => rfl)
      (GoldTrace.run_accumulate encoding b.length (input b) c) (Nat.le_refl _) hi
  let w := EarlyTrace.carryWitness encoding T k d
  have checked : EarlyTrace.Constraint encoding (w.T s.bytes) s.q (s.reply a) w :=
    EarlyTrace.carry_bits terms T bound eq
  exact CarryBits.unpacked encoding s.q (s.reply a) (P:=s.bytes) (w:=w) checked

theorem Answers.row (yes : Answers b s) (i : Nat) :
    EarlyRows.Row encoding s i (rows b s i) (rows b s (i+1)) := by
  have reads : GoldTrace.Reads encoding b (input b) := fun _ _ => rfl
  apply EarlyRows.honest_row encoding s _ (fun a => (yes.carry a).1)
  rw [← yes.len]
  exact reads.early

theorem Answers.wrap (yes : Answers b s) {n : Nat} (space : max s.bytes 231 ≤ n)
    (a : Axis) (j : Fin 8) : rows b s n (.acc a j) = rows b s 0 (.acc a j) := by
  rw [rows,EarlyRows.table,EarlyRows.finish encoding s space,EarlyRows.table,EarlyRows.start]
  exact (yes.carry a).2 _ j.isLt

theorem Answers.padded (yes : Answers b s) (reserve : Nat)
    (pad : Nat → Column Axis → F) (fit : depth (GoldMix.width reserve s) ≤ 30) :
    let w := GoldMix.width reserve s
    let k := depth w
    let h := EarlyGeometry.h encoding w
    EarlyAgreement.Valid (2^k) (EarlyGeometry.g encoding w)
      (EarlyMasked.residual encoding s k h)
      (EarlyRows.interpolate k h (EarlyMasked.fill s.bytes (rows b s) pad)) := by
  intro w
  let k := depth w
  let n : Nat := 2^k
  have space : max s.bytes 231 ≤ n := by
    have pad := EarlyGeometry.padded w
    change max s.bytes 231 ≤ 2^depth w
    unfold w GoldMix.width EarlyMasked.width at *
    omega
  let z := fun i => if i < n then rows b s i else rows b s 0
  have wrap : z n = z 0 := by simp [z]
  have good : ∀ i < n, EarlyRows.Row encoding s i (z i) (z (i+1)) := by
    intro i hi
    have nxt (a : Axis) (j : Fin 8) : z (i+1) (.acc a j) = rows b s (i+1) (.acc a j) := by
      unfold z
      split
      · rfl
      · exact (yes.wrap (n:=i+1) (by omega) a j).symm
    rw [show z i = rows b s i from if_pos hi]
    obtain ⟨a,b1,c,d⟩ := yes.row i
    exact ⟨a,b1,c,fun l j => (nxt l j).trans (d l j)⟩
  have same : EarlyMasked.fill s.bytes (rows b s) pad = EarlyMasked.fill s.bytes z pad := by
    funext i c
    simp only [EarlyMasked.fill,z]
    split
    · next live =>
        have : i < n := by cases c <;> simp only [EarlyMasked.count] at live <;> omega
        rw [if_pos this]
    · rfl
  rw [same]
  exact EarlyMasked.lift encoding s (EarlyGeometry.root encoding w fit)
    (EarlyGeometry.inv encoding w fit) (EarlyGeometry.odd encoding) space z _ good wrap

theorem Answers.valid (yes : Answers b s) (room : GoldMix.width 0 s < 2^18) :
    GoldPlainEarly.Valid s (trace b s) :=
  ⟨fun _ => FFT.polynomial_degree ..,
    yes.padded 0 (fun _ _ => 0) (Nat.le_trans (GoldPlainEarly.depths room).2 (by decide))⟩

theorem bit (b : Bytes) (s : Spec) (len : b.length = s.bytes) (j : Fin 8) :
    (fun x => trace b s x (.bit j)) =
      GoldSample.inputs encoding (.masked 0) b (fun _ _ => 0) j := by
  simp only [trace,EarlyRows.interpolate,cells,EarlyMasked.fill,EarlyMasked.count,rows,
    EarlyRows.table,input,GoldSample.inputs,GoldSample.Mode.width,EarlyMasked.first,len,GoldMix.width]
  apply congrArg (FFT.polynomial _ _)
  funext i
  split <;> simp [*]

theorem answers {P : Record.Plan} (d : GoldPlain.Data P) (sel : NativeProjection.Selection)
    (u : LinkedComplete.Field sel) (away : u^(GoldRequest.schedule P 0 sel).n ≠ 1) :
    Answers d.bytes (d.spec sel u) := by
  have short : sel.field.q < 2^254 := (PrimeCheck.range (PrimeCheck.test_iff.mp sel.passed).1).2.1
  refine ⟨d.length,by rw [d.length]; have := d.small; omega,
    Nat.lt_trans (by decide) sel.field.prime.1,short,fun a i _ => DigitRequests.coeff_lt _ _ _,?_⟩
  intro a
  have size : (d.weights sel u a).length = d.bytes.length :=
    (GoldOpening.shape _ _ (d.count sel) (PrimeField.encoding sel.field).cast u a).1.trans d.length.symm
  exact (DigitRequests.linear sel.field d.bytes _ size).trans
    (congrArg (PrimeField.val sel.field) (d.linear sel u (by rwa [d.sized sel] at away) a))

#print axioms Answers.valid
#print axioms answers
#print axioms bit
end No.GoldPlainCarry
