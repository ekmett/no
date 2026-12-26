import GoldMerkle
import FastExtend

/- All twiddle factors on this coset live in the base field. Keep
   cubic inputs, but use just three scalar products per butterfly. -/
namespace No.GoldExtend
open GoldCubic (embed E)
open Goldilocks (F encoding p)
open EarlyGeometry (depth h shift outer)
open GoldMerkle (enc point)
open FastExtend (powers power)

@[inline] private def scale (x : E) (t : F) : E := ⟨x.c0*t,x.c1*t,x.c2*t⟩

-- A sum of two canonical residues needs at most one subtraction.
-- Use the same bound to compute differences directly.
@[inline] private def plus (x y : Fin p) : Fin p :=
  let z := x.val + y.val
  if h : z < p then ⟨z,h⟩ else ⟨z-p,by omega⟩

@[inline] private def minus (x y : Fin p) : Fin p :=
  if h : y.val ≤ x.val then ⟨x.val-y.val,by omega⟩
  else ⟨p-(y.val-x.val),by omega⟩

private theorem plus_eq (x y : Fin p) : plus x y = x+y := by
  apply Fin.ext
  rw [Fin.val_add,plus]
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem minus_eq (x y : Fin p) : minus x y = x-y := by
  have val (a b : Fin p) : (a-b).val = ((p-b.val)+a.val)%p := by cases a; cases b; rfl
  apply Fin.ext
  rw [val,minus]
  split
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; dsimp; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; dsimp; omega

@[inline] private def plusE (x y : E) : E :=
  ⟨plus x.c0 y.c0, plus x.c1 y.c1, plus x.c2 y.c2⟩

@[inline] private def minusE (x y : E) : E :=
  ⟨minus x.c0 y.c0, minus x.c1 y.c1, minus x.c2 y.c2⟩

private theorem plusE_eq (x y : E) : plusE x y = x+y := by
  simp only [plusE,plus_eq]; rfl

private theorem minusE_eq (x y : E) : minusE x y = x-y := by
  simp only [minusE,minus_eq]
  change (⟨x.c0-y.c0,x.c1-y.c1,x.c2-y.c2⟩ : E) = _
  simp only [Lean.Grind.Ring.sub_eq_add_neg]; rfl

-- Build just one table of powers per level. Both strided calls
-- use the same child transform.
private inductive Plan where
  | leaf
  | stage (n : Nat) (weights : Array F) (child : Plan)

private def plan : Nat → F → Plan
  | 0, _ => .leaf
  | k+1, g => .stage (2^k) (powers g (2^k) 1 #[]) (plan k (g*g))

private def transform (v : Nat → E) : Plan → Nat → Nat → Array E
  | .leaf, i, _ => #[v i]
  | .stage n weights child, i, stride =>
      let even := transform v child i (2*stride)
      let odd := transform v child (i+stride) (2*stride)
      let terms := Array.ofFn fun j : Fin n =>
        scale (odd[j.val]?.getD 0) (weights[j.val]?.getD 0)
      Array.ofFn fun r : Fin (n*2) =>
        let j := r.val % n
        let a := even[j]?.getD 0
        let b := terms[j]?.getD 0
        if r.val < n then plusE a b else minusE a b

private theorem transform_eq (v : Nat → E) (k : Nat) (g : F) (a d : Nat)
    {i : Nat} (hi : i < 2^k) :
    (transform v (plan k g) a d)[i]?.getD 0 =
      FFT.fft k (embed g) (fun r => v (a+d*r)) i := by
  induction k generalizing g a d i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this,plan,transform,FFT.fft]
  | succ k ih =>
    have hj := Nat.mod_lt i (Nat.two_pow_pos k)
    rw [plan,transform,Array.getElem?_ofFn,← Nat.pow_succ,dif_pos hi,Option.getD_some,FFT.fft]
    have even (r : Nat) : a+d*(2*r) = a+2*d*r := by rw [← Nat.mul_assoc,Nat.mul_comm d]
    have odd (r : Nat) : a+d*(2*r+1) = a+d+2*d*r := by
      rw [Nat.mul_succ,← Nat.mul_assoc,Nat.mul_comm d 2]; omega
    have sc (x : E) (z : F) : scale x z = embed z*x := by
      rw [show embed z*x = x*embed z by grind,GoldCubic.mul_base]; rfl
    simp only [Array.getElem?_ofFn,dif_pos hj,Option.getD_some,ih _ _ _ hj,
      power _ hj,sc,plusE_eq,minusE_eq,GoldCubic.embed_pow,GoldCubic.embed_mul,even,odd]

theorem embed_inv (a : F) : embed a⁻¹ = (embed a)⁻¹ := by
  by_cases z : a = 0
  · rw [z,Lean.Grind.Field.inv_zero,show embed 0 = 0 from rfl,Lean.Grind.Field.inv_zero]
  have nz : embed a ≠ 0 := fun eq => z (GoldCubic.embed_inj.mp eq)
  have e : embed a * embed a⁻¹ = 1 := by
    rw [GoldCubic.embed_mul,Lean.Grind.Field.mul_inv_cancel z]; rfl
  rw [← Lean.Grind.Semiring.one_mul (embed a⁻¹),← Lean.Grind.Field.mul_inv_cancel nz]
  grind

theorem embed_outer (P : Nat) : embed (outer encoding P) = outer enc P := by
  rw [outer,GoldCubic.embed_pow]; rfl

theorem embed_h (P : Nat) : embed (h encoding P) = h enc P := by
  rw [h,embed_inv,EarlyGeometry.g,GoldCubic.embed_pow,embed_outer]; rfl

private theorem count (n : Nat) : embed (encoding.cast n) = Opening.count n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [encoding.add,← GoldCubic.embed_add,ih,Opening.count]; rfl

def table (P : Nat) (v : Nat → E) : Array E :=
  let k := depth P
  let n : Nat := 2^k
  let inverse := transform v (plan k (h encoding P)) 0 1
  let twist := powers (shift encoding) n 1 #[]
  let factor := (encoding.cast n)⁻¹
  let twisted := fun i =>
    if i < n then scale (inverse[i]?.getD 0) (factor * twist[i]?.getD 0) else 0
  transform twisted (plan (k+2) (outer encoding P)) 0 1

private theorem run (v : Nat → E) (k : Nat) (g : F) {i : Nat} (hi : i < 2^k) :
    (transform v (plan k g) 0 1)[i]?.getD 0 = FFT.fft k (embed g) v i := by
  simpa only [Nat.one_mul,Nat.zero_add] using transform_eq v k g 0 1 hi

-- Forward transform alone for tapes already in coefficient order.
def forward (k : Nat) (g : F) (v : Nat → E) : Array E :=
  transform v (plan k g) 0 1

theorem forward_size (k : Nat) (g : F) (v : Nat → E) :
    (forward (k+1) g v).size = 2^(k+1) := by
  rw [forward,plan,transform,Array.size_ofFn,Nat.pow_succ]

theorem forward_eq (k : Nat) (g : F) (v : Nat → E) {i : Nat} (hi : i < 2^k) :
    (forward k g v)[i]?.getD 0 = FFT.fft k (embed g) v i :=
  run v k g hi

theorem lookup {P i : Nat} (v : Nat → E) (fit : depth P ≤ 30)
    (hi : i < 2^(depth P+2)) :
    (table P v)[i]?.getD 0 = FFT.polynomial (depth P) (h enc P) v (point P i) := by
  apply Eq.trans _ (FFT.extended _ _ _ _ (EarlyGeometry.outer_ok enc P fit) hi)
  unfold table FFT.extend
  rw [run _ _ _ hi,embed_outer]
  congr 1
  funext j
  unfold FFT.padded FFT.coefficients
  by_cases hj : j < 2^depth P
  · have sc (x : E) (z : F) : scale x z = x * embed z := (GoldCubic.mul_base x z).symm
    rw [if_pos hj,if_pos hj,run _ _ _ hj,power _ hj,sc,embed_h,
      ← GoldCubic.embed_mul,embed_inv,count,GoldCubic.embed_pow,
      Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Semiring.mul_assoc]
    rfl
  · rw [if_neg hj,if_neg hj]

-- Compare all four cosets of a mixed-coordinate cubic column.
#guard
  let v := fun i => GoldCubic.ofTriple (i*i,2^64-i,i*65537+3)
  table 0 v == FastExtend.table (depth 0) (h enc 0) (outer enc 0) (shift enc) v

#print axioms forward_size
#print axioms forward_eq
#print axioms lookup
end No.GoldExtend
