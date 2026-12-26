import EarlyView

/- Compute each quotient, biased carry and accumulator directly from
   the retained bytes. The same active rows support arbitrary padding. -/
namespace No.CarryRows
open Encoding (Bytes)
open DigitAgreement BoundedCarry
open DigitRequests (byte)
open EarlyGeometry (depth)
open EarlyRows (Column)
variable {F : Type} [Lean.Grind.Field F] (e : Air.Encoding F gold)

abbrev Spec := EarlyRows.Statement PaddingMask.Column

def packed (b : Bytes) (s : Spec) (a : PaddingMask.Column) : Nat → F :=
  let x := byte b
  let c := s.coeff a
  let n := b.length
  let k := total x c n / s.q
  let d := witness B C (partialSum B x c n) (rhs s.q (s.reply a) k)
  CarryBits.unpack (EarlyTrace.carryWitness e (fun _ _ => 0) k d)

def input (b : Bytes) (i : Nat) := e.cast (PayloadBits.bits b i)

def rows (b : Bytes) (s : Spec) := EarlyRows.table e s (input e b) (packed e b s)

structure Answers (b : Bytes) (s : Spec) : Prop where
  len : b.length = s.bytes
  short : b.length ≤ 2^20
  pos : 0 < s.q
  size : s.q < 2^254
  coeff : ∀ a i, i < b.length → s.coeff a i < s.q
  reply : ∀ a, total (byte b) (s.coeff a) b.length % s.q = s.reply a

variable {b : Bytes} {s : Spec}

theorem Answers.carry (yes : Answers b s) (a : PaddingMask.Column) :
    (∀ i < 231, Selector.bit (packed e b s a i)) ∧
      ∀ j < 8, GoldTrace.accumulate e (input e b) (s.coeff a) s.bytes j +
        FFT.sum 231 (fun i => packed e b s a i * CarryBits.correction e s.q j i) +
        CarryBits.bias e s.q (s.reply a) j = 0 := by
  let x := byte b
  let c := s.coeff a
  let k := total x c b.length / s.q
  let left := partialSum B x c b.length
  let right := rhs s.q (s.reply a) k
  let d := witness B C left right
  let T := GoldTrace.accumulate e (input e b) c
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
  have terms : ∀ j < 8, T s.bytes j = e.cast (left j) := by
    rw [← yes.len]
    exact fun _ hi => GoldTrace.partial_eq (e:=e) (b:=b) (fun _ _ => rfl)
      (GoldTrace.run_accumulate e b.length (input e b) c) (Nat.le_refl _) hi
  let w := EarlyTrace.carryWitness e T k d
  have checked : EarlyTrace.Constraint e (w.T s.bytes) s.q (s.reply a) w :=
    EarlyTrace.carry_bits terms T bound eq
  exact CarryBits.unpacked e s.q (s.reply a) (P:=s.bytes) (w:=w) checked

theorem Answers.row (yes : Answers b s) (i : Nat) :
    EarlyRows.Row e s i (rows e b s i) (rows e b s (i+1)) := by
  have reads : GoldTrace.Reads e b (input e b) := fun _ _ => rfl
  apply EarlyRows.honest_row e s _ (fun a => (yes.carry e a).1)
  rw [← yes.len]
  exact reads.early

theorem Answers.wrap (yes : Answers b s) {n : Nat} (space : max s.bytes 231 ≤ n)
    (a : PaddingMask.Column) (j : Fin 8) : rows e b s n (.acc a j) = rows e b s 0 (.acc a j) := by
  rw [rows,EarlyRows.table,EarlyRows.finish e s space,EarlyRows.table,EarlyRows.start]
  exact (yes.carry e a).2 _ j.isLt

theorem Answers.padded (yes : Answers b s) (reserve : Nat)
    (pad : Nat → Column PaddingMask.Column → F) (fit : depth (EarlyMasked.width s.bytes reserve) ≤ 30) :
    let w := EarlyMasked.width s.bytes reserve
    let k := depth w
    let h := EarlyGeometry.h e w
    EarlyAgreement.Valid (2^k) (EarlyGeometry.g e w)
      (EarlyMasked.residual e s k h)
      (EarlyRows.interpolate k h (EarlyMasked.fill s.bytes (rows e b s) pad)) := by
  intro w
  let k := depth w
  let n : Nat := 2^k
  have space : max s.bytes 231 ≤ n := by
    have pad := EarlyGeometry.padded w
    change max s.bytes 231 ≤ 2^depth w
    unfold w EarlyMasked.width at *
    omega
  let z := fun i => if i < n then rows e b s i else rows e b s 0
  have wrap : z n = z 0 := by simp [z]
  have good : ∀ i < n, EarlyRows.Row e s i (z i) (z (i+1)) := by
    intro i hi
    have nxt (a : PaddingMask.Column) (j : Fin 8) : z (i+1) (.acc a j) = rows e b s (i+1) (.acc a j) := by
      unfold z
      split
      · rfl
      · exact (yes.wrap e (n:=i+1) (by omega) a j).symm
    rw [show z i = rows e b s i from if_pos hi]
    obtain ⟨a,b1,c,d⟩ := yes.row e i
    exact ⟨a,b1,c,fun l j => (nxt l j).trans (d l j)⟩
  have same : EarlyMasked.fill s.bytes (rows e b s) pad = EarlyMasked.fill s.bytes z pad := by
    funext i c
    simp only [EarlyMasked.fill,z]
    split
    · next live =>
        have : i < n := by cases c <;> simp only [EarlyMasked.count] at live <;> omega
        rw [if_pos this]
    · rfl
  rw [same]
  exact EarlyMasked.lift e s (EarlyGeometry.root e w fit)
    (EarlyGeometry.inv e w fit) (EarlyGeometry.odd e) space z _ good wrap

theorem bit (b : Bytes) (s : Spec) (len : b.length = s.bytes)
    (k : Nat) (h : F) (pad : EarlyView.Data F PaddingMask.Column) (j : Fin 8) :
    EarlyRows.interpolate k h (EarlyMasked.fill s.bytes (rows e b s) pad) (.bit j) =
      EarlyMasked.first e k h b (fun i t => pad i (.bit t)) j := by
  simp only [EarlyRows.interpolate,EarlyMasked.fill,EarlyMasked.count,rows,
    EarlyRows.table,input,EarlyMasked.first,len]
  apply congrArg (FFT.polynomial _ _)
  funext i
  split <;> simp [*]

#print axioms Answers.padded
#print axioms bit
end No.CarryRows
