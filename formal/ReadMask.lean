import Compare

/- A read supplies a power-of-two address, which doubles as the weight of
   a linear variable. Seven bounded ring equations select a set bit from
   a public or previously constrained mask, independent of its density. -/
namespace No.ReadMask

private theorem divisor {x y d : Nat} (product : x*y = 2^d) :
    ∃ j ≤ d, x = 2^j := by
  induction d generalizing x y with
  | zero =>
    have : x = 1 := Nat.eq_one_of_mul_eq_one_right product
    exact ⟨0,Nat.le_refl _,this⟩
  | succ d ih =>
    rw [Nat.pow_succ] at product
    by_cases even : x % 2 = 0
    · have hx : x = (x/2)*2 := by omega
      rw [hx,Nat.mul_right_comm] at product
      obtain ⟨j,le,h⟩ := ih (Nat.mul_right_cancel (by decide) product)
      exact ⟨j+1, by omega,by rw [Nat.pow_succ,← h]; exact hx⟩
    · have hy : y = (y/2)*2 := by
        have e : x*y%2 = 2^d*2%2 := congrArg (· % 2) product
        rw [Nat.mul_mod,Nat.mul_mod_left] at e
        rw [show x % 2 = 1 by omega, Nat.one_mul] at e
        omega
      rw [hy,← Nat.mul_assoc] at product
      obtain ⟨j,le,h⟩ := ih (Nat.mul_right_cancel (by decide) product)
      exact ⟨j,by omega,h⟩

-- A selected bit has an odd quotient. The low remainder must be strictly
-- smaller than the address, even when it contains all the preceding bits.
theorem selection (d mask z : Nat) :
    (∃ w h lo slack, z*w = 2^d ∧ (h+h+1)*z + lo = mask ∧ lo+1+slack = z) ↔
    ∃ j ≤ d, z = 2^j ∧ mask.testBit j = true := by
  constructor
  · rintro ⟨w,h,lo,slack,power,word,bound⟩
    obtain ⟨j,le,rfl⟩ := divisor power
    refine ⟨j,le,rfl,?_⟩
    rw [← word,Nat.mul_comm,Nat.testBit_mul_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega)]
    simp [show (h+h+1)%2=1 by omega]
  · rintro ⟨j,le,rfl,hit⟩
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hit
    have low := Nat.mod_lt mask (Nat.two_pow_pos j)
    refine ⟨2^(d-j), mask / 2^j / 2, mask % 2^j, 2^j - mask%2^j - 1,?_,?_,by omega⟩
    · rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le]
    · rw [show mask / 2^j / 2 + mask / 2^j / 2 + 1 = mask / 2^j by omega,
          Nat.mul_comm,Nat.div_add_mod]

-- The nine variable slots at i contain z, its complementary factor,
-- high part, double, odd quotient, shifted quotient, low part, successor
-- and slack. The first slot is also the output consumed by the caller.
def gates (one cap mask i : Nat) : List Gate :=
  [.mul i (i+1) cap, .add (i+2) (i+2) (i+3), .add (i+3) one (i+4),
   .mul (i+4) i (i+5), .add (i+5) (i+6) mask,
   .add (i+6) one (i+7), .add (i+7) (i+8) i]

theorem read {v : Values} {one cap mask i d}
    (unit : v one = 1) (power : v cap = 2^d)
    (ok : Accept (gates one cap mask i) v) :
    ∃ j ≤ d, v i = 2^j ∧ (v mask).testBit j = true := by
  apply (selection d (v mask) (v i)).mp
  simp [gates,Accept,Gate.holds,unit,power] at ok
  obtain ⟨p,dbl,odd,prod,word,next,bound⟩ := ok
  refine ⟨v (i+1), v (i+2), v (i+6), v (i+8), p, ?_, ?_⟩
  · rw [dbl,odd,prod,word]
  · rw [next,bound]

def witness (d mask j : Nat) : List Nat :=
  let z := 2^j
  let q := mask / z
  let h := q / 2
  let lo := mask % z
  [z, 2^(d-j), h, h+h, q, q*z, lo, lo+1, z-lo-1]

-- For every admitted address the producer's nine cells satisfy the
-- circuit. Conversely a successful read fixes all nine cells, including
-- both slacks and the complementary factor.
theorem exact_read {v : Values} {one cap mask i d}
    (unit : v one = 1) (power : v cap = 2^d) :
    Accept (gates one cap mask i) v ↔
      ∃ j ≤ d, (v mask).testBit j = true ∧ Compare.Stores v i (witness d (v mask) j) := by
  constructor
  · intro ok
    obtain ⟨j,le,hz,hit⟩ := read unit power ok
    refine ⟨j,le,hit,?_⟩
    simp [gates,Accept,Gate.holds,unit,power,hz] at ok
    obtain ⟨p,dbl,odd,prod,word,next,bound⟩ := ok
    have w : v (i+1) = 2^(d-j) := by
      apply Nat.mul_left_cancel (Nat.two_pow_pos j)
      rw [p,Nat.mul_comm,Nat.pow_sub_mul_pow _ le]
    have q : v mask / 2^j = v (i+4) := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,Nat.one_mul]; omega
    have r := Nat.div_add_mod (v mask) (2^j)
    rw [q,Nat.mul_comm] at r
    simp [Compare.Stores,witness,q,hz,w,Nat.add_assoc]
    omega
  · rintro ⟨j,le,hit,cells⟩
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hit
    have low := Nat.mod_lt (v mask) (Nat.two_pow_pos j)
    simp [Compare.Stores,witness] at cells
    obtain ⟨a,b,c,dbl,q,t,r,next,slack⟩ := cells
    simp [gates,Accept,Gate.holds,unit,power,a,b,c,dbl,q,t,r,next,slack]
    rw [Nat.mul_comm,Nat.pow_sub_mul_pow _ le,Nat.mul_comm _ (2^j),Nat.div_add_mod]
    omega

#print axioms selection
#print axioms read
#print axioms exact_read
end No.ReadMask
