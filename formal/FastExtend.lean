import FFT

/- Materialize both radix-two transforms in natural output order. Each
   subtransform is shared by every butterfly at its parent. -/
namespace No.FastExtend
variable {F : Type} [Lean.Grind.Field F]

private def powers (g : F) : Nat → F → Array F → Array F
  | 0, _, a => a
  | n+1, w, a => powers g n (w*g) (a.push w)

private theorem powers_eq (g : F) (n : Nat) (w : F) (a : Array F) :
    powers g n w a = a ++ Array.ofFn (fun j : Fin n => w*g^j.val) := by
  induction n generalizing w a with
  | zero => simp [powers]
  | succ n ih =>
    rw [powers,ih,Array.ofFn_succ']
    simp only [Fin.val_zero,Fin.val_succ,Lean.Grind.Semiring.pow_zero,
      Lean.Grind.Semiring.mul_one,← Array.append_assoc,Array.append_singleton]
    have step (i : Nat) : w*g*g^i = w*g^(i+1) := by
      rw [Lean.Grind.Semiring.pow_succ]
      grind
    simp only [step]

private theorem power (g : F) {n j : Nat} (hj : j < n) :
    (powers g n 1 #[])[j]?.getD 0 = g^j := by
  simp [powers_eq,hj,Lean.Grind.Semiring.one_mul]

private def transform : Nat → F → (Nat → F) → Array F
  | 0, _, v => #[v 0]
  | k+1, g, v =>
    let even := transform k (g*g) (fun r => v (2*r))
    let odd := transform k (g*g) (fun r => v (2*r+1))
    let n : Nat := 2^k
    let weights := powers g n 1 #[]
    Array.ofFn fun i : Fin (2^(k+1)) =>
      let j := i.val % n
      let a := even[j]?.getD 0
      let b := weights[j]?.getD 0 * odd[j]?.getD 0
      if i.val < n then a+b else a-b

private theorem transform_eq (k : Nat) (g : F) (v : Nat → F) {i : Nat} (hi : i < 2^k) :
    (transform k g v)[i]?.getD 0 = FFT.fft k g v i := by
  induction k generalizing g v i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this,transform,FFT.fft]
  | succ k ih =>
    have hj := Nat.mod_lt i (Nat.pow_pos (n:=k) (by decide : 0 < 2))
    rw [transform,Array.getElem?_ofFn,dif_pos hi,Option.getD_some,FFT.fft]
    simp only [ih _ _ hj,power _ hj]

attribute [local instance] Lean.Grind.Semiring.natCast

private theorem count (n : Nat) : (n : F) = Opening.count n := by
  induction n with
  | zero => exact Lean.Grind.Semiring.natCast_zero
  | succ n ih => rw [Lean.Grind.Semiring.natCast_succ,ih,Opening.count]

-- Both the inverse normalization and all twist powers are shared.
def table (k : Nat) (h G s : F) (v : Nat → F) : Array F :=
  let n : Nat := 2^k
  let inverse := transform k h v
  let scale := (n : F)⁻¹
  let twist := powers s n 1 #[]
  transform (k+2) G fun i =>
    if i < n then inverse[i]?.getD 0 * scale * twist[i]?.getD 0 else 0

theorem size (k : Nat) (h G s : F) (v : Nat → F) :
    (table k h G s v).size = 2^(k+2) := by
  unfold table
  rw [transform,Array.size_ofFn]

theorem lookup (k : Nat) (h G s : F) (v : Nat → F) {i : Nat} (hi : i < 2^(k+2)) :
    (table k h G s v)[i]?.getD 0 = FFT.extend k h G s v i := by
  unfold table FFT.extend
  rw [transform_eq _ _ _ hi]
  congr 1
  funext j
  unfold FFT.padded FFT.coefficients
  by_cases hj : j < 2^k
  · rw [if_pos hj,if_pos hj,transform_eq _ _ _ hj,power _ hj,count,
      Lean.Grind.Field.div_eq_mul_inv]
  · rw [if_neg hj,if_neg hj]

#print axioms lookup
end No.FastExtend
