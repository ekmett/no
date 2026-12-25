import PrimeCheck

/- First 128-bit little-endian word of each SHAKE output. The
   distribution result below is combinatorial. It does not model
   the hash function or the distribution after rejecting candidates. -/
namespace No.CandidateMask
open PrimeCheck

def key (x : Nat) := (x &&& (2^126 - 1)) ||| 2^125 ||| 1
def slot (x : Nat) := (x/2) % 2^124

theorem bit (x i : Nat) :
    (key x).testBit i =
      ((x.testBit i && decide (i < 126)) || decide (125 = i) || decide (0 = i)) := by
  unfold key
  rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow]
  have h : (1 : Nat).testBit i = decide (0 = i) := Nat.testBit_two_pow (n:=0)
  rw [h]

theorem valid (x : Nat) : validK (key x) := by
  have bound : (key x)%2^126 = key x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,bit]
    by_cases h : i < 126
    · simp [h]
    · simp [h,show 125 ≠ i by omega,show 0 ≠ i by omega]
  have high : (key x).testBit 125 = true := by simp [bit]
  have low : (key x).testBit 0 = true := by rw [bit]; simp
  rw [Nat.testBit_zero,decide_eq_true_eq] at low
  refine ⟨?_,?_,low⟩
  · by_cases small : key x < 2^125
    · have b := Nat.testBit_mod_two_pow (key x) 125 125
      rw [Nat.mod_eq_of_lt small,high] at b
      contradiction
    · omega
  · have := Nat.mod_lt (key x) (Nat.two_pow_pos 126)
    omega

theorem preserves (x : Nat) : slot (key x) = slot x := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold slot
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,← Nat.testBit_succ,
    ← Nat.testBit_succ,bit]
  by_cases h : i < 124
  · simp [h,show i+1 < 126 by omega,show 125 ≠ i+1 by omega]
  · simp [h]

theorem formula (x : Nat) : key x = 2^125 + 2 * slot x + 1 := by
  obtain ⟨a,b,c⟩ := valid x
  rw [← preserves]
  unfold slot
  omega

-- Three high bits and the low bit are discarded. The remaining 124
-- bits select a candidate. These maps exhibit the 16 preimages exactly.
def unpack (x : Fin (2^128)) : Fin (2^124) × Fin 16 :=
  (⟨slot x.val,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
   ⟨2*(x.val/2^125)+x.val%2,by have := x.isLt; omega⟩)

def pack (p : Fin (2^124) × Fin 16) : Fin (2^128) :=
  ⟨(p.2.val/2)*2^125 + 2*p.1.val + p.2.val%2,
    by have := p.1.isLt; have := p.2.isLt; omega⟩

theorem pack_unpack (x : Fin (2^128)) : pack (unpack x) = x := by
  apply Fin.ext
  simp only [pack,unpack,slot]
  omega

theorem unpack_pack (p : Fin (2^124) × Fin 16) : unpack (pack p) = p := by
  have := p.1.isLt
  have := p.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> simp only [pack,unpack,slot] <;> omega

theorem same_iff (x y : Fin (2^128)) :
    modulus (key x.val) = modulus (key y.val) ↔ (unpack x).1 = (unpack y).1 := by
  rw [Fin.ext_iff]
  simp only [unpack,formula,modulus]
  omega

#print axioms formula
#print axioms valid
#print axioms pack_unpack
#print axioms unpack_pack
#print axioms same_iff
end No.CandidateMask
