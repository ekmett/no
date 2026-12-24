import FFT

/- Pure-array semantics of the bit-reversed, increasing block-size
   transforms in proof/src/variable.rs. Each stage reads the preceding
   array. In-place execution uses the fact that pairs are disjoint. -/
namespace No.Butterfly
open No.FFT
variable {F : Type} [Lean.Grind.Field F]

def reverse : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i =>
    if i < 2^k then 2 * reverse k i
    else 2 * reverse k (i-2^k) + 1

theorem inside {k i : Nat} (hi : i < 2^k) : reverse k i < 2^k := by
  induction k generalizing i with
  | zero => simp [reverse]
  | succ k ih =>
    rw [Nat.pow_succ] at hi ⊢
    rw [reverse]
    split
    · have := ih (i:=i) (by omega); omega
    · have := ih (i:=i-2^k) (by omega); omega

theorem push_bit {k i b : Nat} (hi : i < 2^k) (bit : b < 2) :
    reverse (k+1) (2*i+b) = reverse k i + 2^k*b := by
  induction k generalizing i with
  | zero =>
    have eq : i = 0 := by simpa using hi
    subst i
    simp [reverse]
    <;> split <;> omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    rw [reverse.eq_2 (2*i+b), Nat.pow_succ, reverse.eq_2 i]
    by_cases small : i < 2^k
    · rw [if_pos (by omega : 2*i+b < 2^k*2), if_pos small, ih small,
          Nat.mul_comm (2^k) 2, Nat.mul_assoc]
      omega
    · rw [if_neg (by omega : ¬2*i+b < 2^k*2), if_neg small,
          show 2*i+b-2^k*2 = 2*(i-2^k)+b by omega, ih (by omega : i-2^k < 2^k),
          Nat.mul_comm (2^k) 2, Nat.mul_assoc]
      omega

theorem involution {k i : Nat} (hi : i < 2^k) : reverse k (reverse k i) = i := by
  induction k generalizing i with
  | zero => simpa [reverse] using (show 0 = i by simp at hi; omega)
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    conv => lhs; arg 2; rw [reverse]
    split
    · rename_i h
      have eq := push_bit (inside h) (by decide : 0 < 2)
      simpa [ih h] using eq
    · have h : i-2^k < 2^k := by omega
      rw [push_bit (inside h) (by decide : 1 < 2), ih h, Nat.mul_one]
      omega

def pass (half : Nat) (g : F) (v : Nat → F) (i : Nat) :=
  let localIndex := i % (2*half)
  let start := i - localIndex
  let j := localIndex % half
  let a := v (start+j)
  let b := g^j * v (start+half+j)
  if localIndex < half then a+b else a-b

def stages : Nat → F → (Nat → F) → Nat → F
  | 0, _, v => v
  | k+1, g, v => pass (2^k) g (stages k (g*g) v)

def run (k : Nat) (g : F) (v : Nat → F) :=
  stages k g (fun i => v (reverse k i))

theorem block {k start : Nat} {v a : Nat → F} (g : F) (align : 2^k ∣ start)
    (data : ∀ i, i < 2^k → a (start+i) = v (reverse k i))
    {i : Nat} (hi : i < 2^k) :
    stages k g a (start+i) = fft k g v i := by
  induction k generalizing i start g v with
  | zero => exact data i hi
  | succ k ih =>
    rw [show 2^(k+1)=2*2^k by rw [Nat.pow_succ,Nat.mul_comm]] at align data hi
    have localIndex : (start+i)%(2*2^k)=i := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd align, Nat.zero_add,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    have first : 2^k ∣ start := Nat.dvd_trans (Nat.dvd_mul_left _ _) align
    have second := Nat.dvd_add first (Nat.dvd_refl _)
    have j := Nat.mod_lt i (Nat.pow_pos (by decide : 0 < 2) (n:=k))
    have left := ih (v:=fun t => v (2*t)) (g*g) first (by
      intro t ht
      rw [data t (by omega), reverse, if_pos ht]) j
    have right := ih (v:=fun t => v (2*t+1)) (g*g) second (by
      intro t ht
      rw [Nat.add_assoc, data _ (by omega), reverse, if_neg (by omega : ¬2^k+t < 2^k),
          Nat.add_sub_cancel_left]) j
    rw [stages, pass, localIndex, Nat.add_sub_cancel, left, right]
    rfl

theorem agrees (k : Nat) (g : F) (v : Nat → F) {i : Nat} (hi : i < 2^k) :
    run k g v i = fft k g v i := by
  simpa only [Nat.zero_add] using block (k:=k) (start:=0) (v:=v)
    (a:=fun j => v (reverse k j)) g (Nat.dvd_zero _) (by simp) hi

-- Each transposition runs once, at the smaller index. The loop
-- preserves fixed points and never touches a completed pair again.
def permute (k : Nat) (v : Nat → F) : Nat → Nat → F
  | 0 => v
  | n+1 =>
    let prev := permute k v n
    let j := reverse k n
    if n < j then fun i => if i=n then prev j else if i=j then prev n else prev i
    else prev

omit [Lean.Grind.Field F] in
theorem prefix_permutation {k m i : Nat} (v : Nat → F)
    (stop : m ≤ 2^k) (hi : i < 2^k) :
    permute k v m i = if min i (reverse k i) < m then v (reverse k i) else v i := by
  induction m generalizing i with
  | zero => simp [permute]
  | succ n ih =>
    have hn : n < 2^k := by omega
    have hj := inside hn
    have back := involution hn
    rw [permute]
    split
    · rename_i lt
      dsimp only
      by_cases left : i=n
      · subst i
        rw [if_pos rfl, ih (Nat.le_of_lt hn) hj, back, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg left]
        split
        · rename_i right
          subst i
          rw [ih (Nat.le_of_lt hn) hn, back, if_neg (by omega), if_pos (by omega)]
        · rename_i right
          have ne : reverse k i ≠ n := by
            intro bad
            apply right
            rw [← bad, involution hi]
          rw [ih (Nat.le_of_lt hn) hi]
          split <;> split <;> first | rfl | omega
    · rename_i ge
      rw [ih (Nat.le_of_lt hn) hi]
      by_cases same : i = reverse k i
      · simp [← same]
      have before : reverse k i = n → i ≤ n := by
        intro eq
        rw [← eq, involution hi] at ge
        omega
      by_cases direct : i = n
      · subst i
        split <;> split <;> first | rfl | omega
      by_cases reflected : reverse k i = n
      · have := before reflected
        split <;> split <;> first | rfl | omega
      split <;> split <;> first | rfl | omega

omit [Lean.Grind.Field F] in
theorem permuted {k i : Nat} (v : Nat → F) (hi : i < 2^k) :
    permute k v (2^k) i = v (reverse k i) := by
  rw [prefix_permutation v (Nat.le_refl _) hi, if_pos (by omega)]

-- Stage outputs below n use only input indices below n, even when
-- the total-array functions differ at every other address.
theorem transformed {k i : Nat} {g : F} (cert : root k g) (v : Nat → F)
    (hi : i < 2^k) :
    stages k g (permute k v (2^k)) i = horner (2^k) v (g^i) := by
  have h := block (k:=k) (start:=0) (v:=v) (a:=permute k v (2^k)) g (Nat.dvd_zero _)
    (fun j hj => by rw [Nat.zero_add, permuted v hj]) hi
  rw [Nat.zero_add, forward cert _ hi] at h
  exact h

#print axioms permuted
#print axioms transformed
#print axioms inside
#print axioms involution
#print axioms agrees
end No.Butterfly
