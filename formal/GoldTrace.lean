import BoundedCarry
import Goldilocks
import DigitRequests
import PayloadBits

/- One early-field byte table, shared by all later coefficient columns.
   Each column owns eight field accumulators. No running sum, quotient
   or carry is supplied as a public answer. -/
namespace No.GoldTrace
open DigitAgreement DigitRequests Encoding BoundedCarry

abbrev Trace (F : Type) := Nat → Nat → F

variable {F : Type} [Lean.Grind.Field F]
  {e : Air.Encoding F gold} {n i j : Nat} {b : Bytes} {v : Nat → F}
  {c : Nat → Nat} {T : Trace F}

-- Byte i occupies 8*i through 8*i+7, low bit first.
def Early (e : Air.Encoding F gold) (n : Nat) (v : Nat → F) :=
  ∀ i < 8*n, ByteCheck.factors e.cast (v i) 1 2 = 0

def Reads (e : Air.Encoding F gold) (b : Bytes) (v : Nat → F) :=
  ∀ i < 8*b.length, v i = e.cast (PayloadBits.bits b i)

theorem Reads.early (read : Reads e b v) : Early e b.length v := by
  intro i hi
  apply (ByteCheck.vanishes _ _ _ _).mpr
  exact ⟨_,PayloadBits.bits_small b i,by rw [read i hi,Lean.Grind.Semiring.mul_one]⟩

theorem early_iff (e : Air.Encoding F gold) (n : Nat) (v : Nat → F) :
    Early e n v ↔ ∃ b : Bytes, b.length = n ∧ Reads e b v := by
  constructor
  · intro ok
    obtain ⟨b,rfl,raw⟩ := PayloadBits.recover e (P:=n) (v:=v) (Nat.le_refl _) (by
      intro i hi
      rw [ByteRound.prefixFor_gate,PayloadBits.support,if_pos hi,ok i hi,
        Lean.Grind.Semiring.mul_zero])
    exact ⟨b,rfl,raw⟩
  · rintro ⟨b,rfl,read⟩
    exact read.early

theorem Reads.unique {other : Bytes} (left : Reads e b v) (right : Reads e other v)
    (len : b.length = other.length) : b = other :=
  PayloadBits.unique e (by decide) len fun i hi =>
    (left i hi).symm.trans (right i (by rwa [← len]))

theorem Reads.byte_eq (read : Reads e b v) (hi : i < b.length) :
    PayloadBits.group v (8*i) 8 = e.cast (byte b i) := by
  have eq := PayloadBits.collapse_prefix e 0 read hi
  simpa only [PayloadBits.collapse,if_pos hi,byte,List.getElem?_toArray,
    List.getElem?_eq_getElem hi,Option.getD_some] using eq

-- Row zero is fixed. Row n is the output consumed by the carry
-- equations. The public coefficient digits are taken after selection.
def Run (e : Air.Encoding F gold) (n : Nat) (v : Nat → F) (c : Nat → Nat) (T : Trace F) :=
  ∀ j < 8, T 0 j = 0 ∧ ∀ i < n,
    T (i+1) j = T i j + PayloadBits.group v (8*i) 8 * e.cast (digit B (c i) j)

theorem partial_eq (read : Reads e b v) (run : Run e b.length v c T)
    (hi : i ≤ b.length) (hj : j < 8) :
    T i j = e.cast (partialSum B (byte b) c i j) := by
  induction i with
  | zero =>
    rw [(run j hj).1]
    exact (WireOpening.zero_cast e).symm
  | succ i ih =>
    rw [(run j hj).2 i hi,ih (by omega),read.byte_eq hi,partial_succ,e.add,e.mul]

theorem run_iff (read : Reads e b v) :
    Run e b.length v c T ↔
      ∀ i ≤ b.length, ∀ j < 8, T i j = e.cast (partialSum B (byte b) c i j) := by
  constructor
  · exact fun run _ hi _ hj => partial_eq read run hi hj
  · intro agree j hj
    refine ⟨(agree 0 (Nat.zero_le _) j hj).trans (WireOpening.zero_cast e),?_⟩
    intro i hi
    rw [agree _ hi _ hj,agree _ (Nat.le_of_lt hi) _ hj,
      partial_succ,e.add,e.mul,read.byte_eq hi]

theorem sum_succ (u : Nat → F) (n : Nat) : FFT.sum (n+1) u = FFT.sum n u + u n := by
  induction n generalizing u with
  | zero => simp [FFT.sum]; grind
  | succ n ih =>
    rw [FFT.sum,ih,FFT.sum]
    grind

def accumulate (e : Air.Encoding F gold) (v : Nat → F) (c : Nat → Nat) : Trace F :=
  fun i j => FFT.sum i (fun k => PayloadBits.group v (8*k) 8 * e.cast (digit B (c k) j))

theorem run_accumulate (e : Air.Encoding F gold) (n : Nat) (v : Nat → F) (c : Nat → Nat) :
    Run e n v c (accumulate e v c) :=
  fun _ _ => ⟨rfl,fun _ _ => sum_succ ..⟩

theorem run_unique {U : Trace F} (left : Run e n v c T) (right : Run e n v c U)
    (hi : i ≤ n) (hj : j < 8) : T i j = U i j := by
  induction i with
  | zero => exact (left j hj).1.trans (right j hj).1.symm
  | succ i ih => rw [(left j hj).2 i hi,(right j hj).2 i hi,ih (by omega)]

-- A bound on the number of *bytes*, before selection, suffices for
-- every prefix. The digits are at most B-1 even for a large weight.
theorem no_wrap (b : Bytes) (c : Nat → Nat) (i j : Nat) (cap : i ≤ 2^20) :
    partialSum B (byte b) c i j ≤ C * (B-1) ∧ C * (B-1) < gold := by
  have mass_bound := mass_le (n:=i) (x:=byte b) (limit:=255)
    (fun k _ => Nat.le_pred_of_lt (byte_lt b k))
  exact ⟨partial_bound _ _ _ _ (by omega),by decide⟩

open Goldilocks (modulus encoding)
open PrimeField (val Residue)

theorem exact_iff {v : Nat → Goldilocks.F} {T : Trace Goldilocks.F}
    (read : Reads encoding b v) (short : b.length ≤ 2^20) :
    Run encoding b.length v c T ↔
      ∀ i ≤ b.length, ∀ j < 8, val modulus (T i j) = partialSum B (byte b) c i j := by
  rw [run_iff read]
  constructor
  · intro rows i hi j hj
    have bound := no_wrap b c i j (Nat.le_trans hi short)
    rw [rows i hi j hj,Goldilocks.encoding,PrimeField.val_cast]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound.1 bound.2)
  · intro rows i hi j hj
    rw [← rows i hi j hj]
    exact (PrimeField.cast_val _ _).symm

-- The public column index is positional, so equal or repeated
-- requests still have their own traces. The early table v is shared.
def Ordered (n : Nat) (v : Nat → Goldilocks.F) {Q : PrimeField.Modulus}
    (cs : List (List (Residue Q))) (ts : Fin cs.length → Trace Goldilocks.F) :=
  ∀ k : Fin cs.length, cs[k].length = n ∧ Run encoding n v (coeff Q cs[k]) (ts k)

variable {Q : PrimeField.Modulus} (cs : List (List (Residue Q)))

theorem ordered_iff {v : Nat → Goldilocks.F} (read : Reads encoding b v)
    (short : b.length ≤ 2^20) (ts : Fin cs.length → Trace Goldilocks.F) :
    Ordered b.length v cs ts ↔
      ∀ k : Fin cs.length, cs[k].length = b.length ∧
        ∀ i ≤ b.length, ∀ j < 8, val modulus (ts k i j) =
          partialSum B (byte b) (coeff Q cs[k]) i j := by
  unfold Ordered
  exact forall_congr' fun _ => and_congr_right fun _ => exact_iff read short

/-- Fix the bytes before quantifying over any later field or requests.
    The premise specifies the early openings. Binding those openings
    to one table is a separate obligation. -/
theorem fixed {v : Nat → Goldilocks.F} (short : n ≤ 2^20) (early : Early encoding n v) :
    ∃ b : Bytes, b.length = n ∧ Reads encoding b v ∧
      ∀ (Q : PrimeField.Modulus) (requests : List (List (Residue Q)))
        (ts : Fin requests.length → Trace Goldilocks.F),
        Ordered n v requests ts ↔ ∀ k : Fin requests.length, requests[k].length = n ∧
          ∀ i ≤ n, ∀ j < 8, val modulus (ts k i j) =
            partialSum B (byte b) (coeff Q requests[k]) i j := by
  obtain ⟨b,rfl,read⟩ := (early_iff ..).mp early
  exact ⟨b,rfl,read,fun _ rs => ordered_iff rs read short⟩

theorem honest (b : Bytes) (sized : ∀ k : Fin cs.length, cs[k].length = b.length) :
    let v := encoding.cast ∘ PayloadBits.bits b
    Early encoding b.length v ∧
      Ordered b.length v cs (fun k => accumulate encoding v (coeff Q cs[k])) :=
  ⟨Reads.early (b:=b) (fun _ _ => rfl),fun k => ⟨sized k,run_accumulate _ _ _ _⟩⟩

private instance [DecidableEq F] : Decidable (Early e n v) := by
  unfold Early
  infer_instance

private instance [DecidableEq F] : Decidable (Run e n v c T) := by
  unfold Run
  infer_instance

-- Both low and high public digits are nonzero. Changing the initial,
-- intermediate or final accumulator cannot pass the same transitions.
#guard
  let b : Bytes := [128,1,255,0]
  let v := encoding.cast ∘ PayloadBits.bits b
  let w := fun i => (i+1) * (1+B^7)
  let t := accumulate encoding v w
  let accept := fun u t => decide (Run encoding b.length u w t)
  let changed := fun (row i j : Nat) => if i == row && j == 7 then t i j + 1 else t i j
  decide (Early encoding b.length v) &&
    !decide (Early encoding b.length (fun i => if i == 7 then encoding.cast 2 else v i)) &&
    val modulus (t 4 7) == 895 && val modulus (t 4 0) == 895 &&
    accept v t && !accept (fun i => if i == 7 then 0 else v i) t &&
    [0,2,4].all (fun row => !accept v (changed row))

#print axioms early_iff
#print axioms Reads.unique
#print axioms Reads.byte_eq
#print axioms partial_eq
#print axioms run_iff
#print axioms run_accumulate
#print axioms run_unique
#print axioms no_wrap
#print axioms exact_iff
#print axioms ordered_iff
#print axioms fixed
#print axioms honest
end No.GoldTrace
