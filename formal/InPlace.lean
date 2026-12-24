import Butterfly

/- Array update semantics for one in-place pass. The two input values
   are read before either store. Addresses are mathematical naturals. -/
namespace No.InPlace
open Butterfly
variable {F : Type} [Lean.Grind.Field F]

def update (v : Nat → F) (left right : Nat) (w : F) (i : Nat) :=
  if i = left then v left + w*v right
  else if i = right then v left - w*v right
  else v i

-- Second component is the running twiddle after the j-th butterfly.
def loop (v : Nat → F) (h base : Nat) (g : F) : Nat → (Nat → F) × F
  | 0 => (v,1)
  | j+1 =>
    let (a,w) := loop v h base g j
    (update a (base+j) (base+h+j) w, w*g)

def touched (h base j i : Nat) :=
  (base ≤ i ∧ i < base+j) ∨ (base+h ≤ i ∧ i < base+h+j)

instance (h base j i : Nat) : Decidable (touched h base j i) := by
  unfold touched
  infer_instance

private theorem offset {h base j : Nat} (align : 2*h ∣ base) (hj : j < 2*h) :
    (base+j) % (2*h) = j := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd align,Nat.zero_add,
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj]

private theorem left {h base j : Nat} (align : 2*h ∣ base) (hj : j < h)
    (v : Nat → F) (g : F) :
    pass h g v (base+j) = v (base+j) + g^j * v (base+h+j) := by
  simp only [pass,offset align (by omega : j < 2*h),Nat.add_sub_cancel,
    Nat.mod_eq_of_lt hj, if_pos hj]

private theorem right {h base j : Nat} (align : 2*h ∣ base) (hj : j < h)
    (v : Nat → F) (g : F) :
    pass h g v (base+h+j) = v (base+j) - g^j * v (base+h+j) := by
  have eq : (h+j)%h = j := by rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  rw [Nat.add_assoc base,pass,offset align (by omega : h+j < 2*h),
    eq,Nat.add_sub_cancel,if_neg (by omega : ¬h+j<h),Nat.add_assoc base]

theorem partial_pass {h base j : Nat} (align : 2*h ∣ base) (size : j ≤ h)
    (v : Nat → F) (g : F) :
    (loop v h base g j).2 = g^j ∧
    ∀ i, (loop v h base g j).1 i =
      if touched h base j i then pass h g v i else v i := by
  induction j with
  | zero =>
    simp [loop,touched,Lean.Grind.Semiring.pow_zero]; intro i hbad; omega
  | succ j ih =>
    obtain ⟨twiddle, prior⟩ := ih (by omega)
    refine ⟨?_, ?_⟩
    · simp only [loop,twiddle,Lean.Grind.Semiring.pow_succ]
    intro i
    simp only [loop,update,prior,twiddle]
    have a : ¬touched h base j (base+j) := by unfold touched; omega
    have b : ¬touched h base j (base+h+j) := by unfold touched; omega
    rw [if_neg a,if_neg b]
    by_cases lo : i = base+j
    · subst i
      rw [if_pos rfl,if_pos (by unfold touched; omega : touched h base (j+1) (base+j)),
        left align size]
    rw [if_neg lo]
    by_cases hi : i = base+h+j
    · subst i
      rw [if_pos rfl,if_pos (by unfold touched; omega : touched h base (j+1) (base+h+j)),
        right align size]
    rw [if_neg hi]
    have same : touched h base j i ↔ touched h base (j+1) i := by unfold touched; omega
    simp only [same]

def blocks (v : Nat → F) (h : Nat) (g : F) : Nat → Nat → F
  | 0 => v
  | b+1 => (loop (blocks v h g b) h (b*(2*h)) g h).1

theorem in_place (v : Nat → F) (h : Nat) (g : F) (b i : Nat) :
    blocks v h g b i = if i < b*(2*h) then pass h g v i else v i := by
  induction b generalizing i with
  | zero => simp [blocks]
  | succ b ih =>
    have align := Nat.dvd_mul_left (2*h) b
    have done := (partial_pass align (Nat.le_refl h) (blocks v h g b) g).2 i
    rw [blocks,done,Nat.succ_mul b (2*h)]
    split
    · rename_i active
      unfold touched at active
      have lt : i < b*(2*h)+2*h := by omega
      rw [if_pos lt]
      let j := i - b*(2*h)
      have here : i = b*(2*h)+j := by unfold j; omega
      have offs : i%(2*h) = j := by
        conv => lhs; arg 1; rw [here]
        exact offset align (by unfold j; omega)
      have base : i-j = b*(2*h) := by omega
      simp only [pass,offs,base,ih, if_neg (by omega : ¬b*(2*h)+j%h < b*(2*h)),
        if_neg (by omega : ¬b*(2*h)+h+j%h < b*(2*h))]
    · rename_i inactive
      rw [ih]
      unfold touched at inactive
      split <;> split <;> first | rfl | omega

-- For b adjacent transforms of length 2^k the previous pass has twice
-- as many blocks, half as large, and its root is squared.
def sweeps (b : Nat) : Nat → F → (Nat → F) → Nat → F
  | 0, _, v => v
  | k+1, g, v => blocks (sweeps (b*2) k (g*g) v) (2^k) g b

theorem sweeps_correct {b k i : Nat} {g : F} (v : Nat → F) (hi : i < b*2^k) :
    sweeps b k g v i = stages k g v i := by
  induction k generalizing b g i with
  | zero => rfl
  | succ k ih =>
    rw [show 2^(k+1)=2*2^k by rw [Nat.pow_succ,Nat.mul_comm]] at hi
    rw [sweeps,in_place,if_pos hi,stages]
    let h := 2^k
    let base := i-i%(2*h)
    let j := i%(2*h)%h
    have pos : 0 < h := Nat.pow_pos (by decide)
    have offset : j < h := Nat.mod_lt _ pos
    have whole := Nat.div_lt_iff_lt_mul (by omega : 0 < 2*h) |>.mpr hi
    have limit : base + 2*h ≤ b*2*2^k := by
      have endBlock := Nat.mul_le_mul_right (2*h) whole
      rw [Nat.succ_mul, Nat.mul_comm (i/(2*h)), ← Nat.mul_assoc b] at endBlock
      have := Nat.mod_add_div i (2*h)
      change i-i%(2*h)+2*h ≤ b*2*h
      omega
    have a := ih (b:=b*2) (g:=g*g) (i:=base+j) (by omega)
    have c := ih (b:=b*2) (g:=g*g) (i:=base+h+j) (by omega)
    unfold pass
    dsimp only [base,j,h] at a c
    simp only [a,c]

theorem forward {k i : Nat} {g : F} (cert : FFT.root k g)
    (v : Nat → F) (hi : i < 2^k) :
    sweeps 1 k g (permute k v (2^k)) i = horner (2^k) v (g^i) := by
  rw [sweeps_correct _ (by simpa using hi : i < 1*2^k), transformed cert v hi]

#print axioms sweeps_correct
#print axioms forward
#print axioms partial_pass
#print axioms in_place
end No.InPlace
