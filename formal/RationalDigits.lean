import CompactBytes
import PayloadBits

/- A fixed numerator and denominator precede selection. The interface
   must supply both the bounds and the exact link to each field cell.
   No integrality, reduced form, or byte type is assumed. -/
namespace No.RationalDigits
open ByteCheck WireSumcheck PrimeField Encoding

structure Slot where
  num : Int
  den : Nat

def Bounded (N : Nat) (r : Slot) :=
  0 < r.den ∧ r.den ≤ 2^253 ∧ r.num.natAbs + (N-1)*r.den ≤ 2^253

-- Use only the original numerator and denominator. The checks prove
-- the division was exact, including for unreduced representatives.
def digit (r : Slot) := r.num.toNat / r.den

variable {F : Type} [Lean.Grind.Field F] {q N : Nat} {r : Slot}

def value (cast : Nat → F) (r : Slot) := signed cast r.num / cast r.den

theorem exact_digit (e : Air.Encoding F q) (pos : 0 < r.den) (den : r.den < q)
    (small : r.num.natAbs + (N-1)*r.den < q) {j : Nat} (lt : j < N) :
    value e.cast r = e.cast j ↔ r.num = ((j*r.den : Nat) : Int) := by
  have nz : e.cast r.den ≠ 0 := by
    rw [← WireOpening.zero_cast e,Ne,e.eq,Nat.mod_eq_of_lt den,Nat.zero_mod]
    omega
  have le := Nat.mul_le_mul_right r.den (by omega : j ≤ N-1)
  rw [← signed_eq e (by omega),e.mul,value,Lean.Grind.Field.div_eq_mul_inv]
  have := Lean.Grind.Field.inv_mul_cancel nz
  grind

theorem member (bound : Bounded N r) (sel : NativeProjection.Selection)
    (ok : factors (encoding sel.field).cast (value (encoding sel.field).cast r) 1 N = 0) :
    digit r < N ∧ r.num = ((digit r * r.den : Nat) : Int) ∧
    value (encoding sel.field).cast r = (encoding sel.field).cast (digit r) := by
  obtain ⟨pos,den,small⟩ := bound
  have size := lower sel
  obtain ⟨j,legal,eq⟩ := (roots (encoding sel.field) N true _).mp ok
  have exact := (exact_digit (encoding sel.field) pos (by omega) (by omega) legal.1).mp eq
  have known : digit r = j := by rw [digit,exact,Int.toNat_natCast,Nat.mul_div_cancel _ pos]
  rw [known]
  exact ⟨legal.1,exact,eq⟩

theorem boolean (sel : NativeProjection.Selection) (x : Residue sel.field) :
    (ByteRound.prefixFor 2 (encoding sel.field).cast).gate x 1 = 0 ↔ x = 0 ∨ x = 1 := by
  rw [ByteRound.prefixFor_gate,factors,factors,factors]
  have zero : (encoding sel.field).cast 0 = 0 := rfl
  have one : (encoding sel.field).cast 1 = 1 := rfl
  rw [zero,one]
  grind

theorem digits (N n : Nat) (rs : Nat → Slot) (bound : ∀ i < n, Bounded N (rs i))
    (sel : NativeProjection.Selection) (v : Vector (Residue sel.field))
    (link : ∀ i < n, v i = value (encoding sel.field).cast (rs i))
    (clean : ∀ i < n, factors (encoding sel.field).cast (v i) 1 N = 0) :
    ∀ i < n, digit (rs i) < N ∧ (rs i).num = ((digit (rs i) * (rs i).den : Nat) : Int) ∧
      v i = (encoding sel.field).cast (digit (rs i)) := by
  intro i hi
  rw [link i hi]
  exact member (bound i hi) sel (by rw [← link i hi]; exact clean i hi)

def packBits (n : Nat) (rs : Nat → Slot) := PayloadBits.pack n (digit ∘ rs)

theorem bits (n : Nat) (rs : Nat → Slot) (bound : ∀ i < 8*n, Bounded 2 (rs i))
    (sel : NativeProjection.Selection) (v : Vector (Residue sel.field))
    (link : ∀ i < 8*n, v i = value (encoding sel.field).cast (rs i))
    (clean : ∀ i < 8*n, v i = 0 ∨ v i = 1) :
    let bs := packBits n rs
    bs.length = n ∧ ∀ i < 8*bs.length, v i = (encoding sel.field).cast (PayloadBits.bits bs i) := by
  have exact := digits 2 (8*n) rs bound sel v link (by
    intro i hi
    have pass := (boolean sel (v i)).mpr (clean i hi)
    rwa [ByteRound.prefixFor_gate,Lean.Grind.Semiring.one_mul] at pass)
  have small (i) (hi : i < 8*n) : (digit ∘ rs) i < 2 := (exact i hi).1
  dsimp only [packBits]
  rw [PayloadBits.pack_length]
  refine ⟨rfl,fun i hi => ?_⟩
  rw [PayloadBits.bits_pack small hi]
  exact (exact i hi).2.2

open RetainedRecord

def packBytes (n : Nat) (rs : Nat → Slot) := CompactBytes.pack n (digit ∘ rs)

-- A byte prefix uses the original compact decoder. No denominator
-- or magnitude restriction is placed on a field-only suffix.
theorem bytes {P : Record.Plan} {c : Profile P} {h : Nat} (ok : Valid P)
    (rs : Nat → Slot) (bound : ∀ i < (widths P c).sum, Bounded 256 (rs i))
    (sel : NativeProjection.Selection) (v : Vector (Residue sel.field))
    (link : ∀ i < (widths P c).sum, v i = value (encoding sel.field).cast (rs i))
    (clean : ∀ i < 2^SupportDot.depth P c h,
      ByteRound.prefixGate (encoding sel.field).cast (v i) (CompactBytes.support _ P c i) = 0) :
    let bs := packBytes (widths P c).sum rs
    ∃ ins xs, reconstructWith P c bs = some (ins,xs) ∧ CompactBytes.Exact (digit ∘ rs) bs ∧
      ∀ i < bs.length, v i = SupportDot.bytes (encoding sel.field).cast bs i := by
  have exact := digits 256 _ rs bound sel v link (by
    intro i hi
    have inside := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right ..) (SupportDot.fits P c h))
    have pass := clean i inside
    rwa [ByteRound.prefixGate,CompactBytes.support,if_pos hi,Lean.Grind.Semiring.one_mul] at pass)
  apply CompactBytes.prior_payload ok (digit ∘ rs) _ sel v _ clean
  · intro i hi
    exact Nat.le_trans (Nat.le_of_lt (exact i hi).1) (by decide)
  · exact fun i hi => (exact i hi).2.2

#guard
  let cast := fun i : Nat => (i : Rat)
  let gate := fun x => constraint cast (value cast x) 1
  gate ⟨510,2⟩ == 0 && gate ⟨511,2⟩ != 0 && gate ⟨-2,2⟩ != 0 &&
    packBits 1 (fun i => if i = 0 ∨ i = 7 then ⟨2,2⟩ else ⟨0,3⟩) == [129]

#print axioms exact_digit
#print axioms member
#print axioms digits
#print axioms boolean
#print axioms bits
#print axioms bytes
end No.RationalDigits
