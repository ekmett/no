import GoldMerkle
import GoldTransform

/- All twiddle factors on this coset live in the base field. Keep
   cubic inputs, but use just three scalar products per butterfly. -/
namespace No.GoldExtend
open GoldCubic (embed E)
open Goldilocks (F encoding p)
open EarlyGeometry (depth h shift outer)
open GoldMerkle (enc point)
open FastExtend (powers power)

-- Cubic columns and the row accumulator share one representation.
structure Total where
  x : GoldWord.Word
  y : GoldWord.Word
  z : GoldWord.Word

@[inline] def pack (v : E) : Total :=
  ⟨GoldWord.pack v.c0,GoldWord.pack v.c1,GoldWord.pack v.c2⟩

@[inline] def unpack (s : Total) : E :=
  ⟨GoldWord.unpack s.x,GoldWord.unpack s.y,GoldWord.unpack s.z⟩

theorem unpack_pack (x : E) : unpack (pack x) = x := by
  simp only [unpack,pack,GoldWord.unpack_pack]

@[inline] def Total.scale (t : GoldWord.Word) (s : Total) : Total :=
  ⟨GoldWord.mul s.x t,GoldWord.mul s.y t,GoldWord.mul s.z t⟩

@[inline] def Total.plus (s t : Total) : Total :=
  ⟨GoldWord.add s.x t.x,GoldWord.add s.y t.y,GoldWord.add s.z t.z⟩

@[inline] def Total.minus (s t : Total) : Total :=
  ⟨GoldWord.sub s.x t.x,GoldWord.sub s.y t.y,GoldWord.sub s.z t.z⟩

@[inline] def scale (x : E) (t : F) := unpack (Total.scale (GoldWord.pack t) (pack x))
@[inline] def plusE (x y : E) := unpack (Total.plus (pack x) (pack y))
@[inline] def minusE (x y : E) := unpack (Total.minus (pack x) (pack y))

theorem scale_eq (x : E) (z : F) : scale x z = x * embed z := by
  simp only [scale,unpack,Total.scale,pack,GoldWord.unpack_mul,GoldWord.unpack_pack,
    GoldCubic.mul_base]

theorem plusE_eq (x y : E) : plusE x y = x+y := by
  simp only [plusE,unpack,Total.plus,pack,GoldWord.unpack_add,GoldWord.unpack_pack]; rfl

theorem minusE_eq (x y : E) : minusE x y = x-y := by
  simp only [minusE,unpack,Total.minus,pack,GoldWord.unpack_sub,GoldWord.unpack_pack]
  change (⟨x.c0-y.c0,x.c1-y.c1,x.c2-y.c2⟩ : E) = _
  simp only [Lean.Grind.Ring.sub_eq_add_neg]; rfl

abbrev Plan := FastExtend.Plan F
abbrev plan := FastExtend.plan (F:=F)

theorem pack_unpack (x : Total) : pack (unpack x) = x := by
  simp only [pack,unpack,GoldWord.pack_unpack]

def transform (v : Nat → E) (p : Plan) (i d : Nat) : Array E :=
  (FastExtend.runWith (pack 0) (fun x z => Total.scale (GoldWord.pack z) x)
    Total.plus Total.minus (fun j => pack (v j)) p i d).map unpack

theorem transform_eq (v : Nat → E) (p : Plan) (i d : Nat) :
    transform v p i d = FastExtend.run scale plusE minusE v p i d := by
  have eq := GoldTransform.runWith_eq unpack (pack 0) Total.scale Total.plus Total.minus
    scale plusE minusE (unpack_pack 0)
    (by intros; simp only [scale,pack_unpack])
    (by intros; simp only [plusE,pack_unpack])
    (by intros; simp only [minusE,pack_unpack])
    (fun j => pack (v j)) p i d
  simpa only [transform,unpack_pack] using eq

theorem transform_size (v : Nat → E) (k : Nat) (g : F) (i d : Nat) :
    (transform v (plan k g) i d).size = 2^k := by
  rw [transform_eq]
  exact FastExtend.run_size ..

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
  have sc (x : E) (z : F) : scale x z = embed z*x := by
    rw [show embed z*x = x*embed z by grind,scale_eq]
  simpa only [transform_eq,plan,Nat.one_mul,Nat.zero_add] using
    FastExtend.run_eq embed scale plusE minusE sc plusE_eq minusE_eq
      GoldCubic.embed_pow GoldCubic.embed_mul v k g 0 1 hi

-- Forward transform alone for tapes already in coefficient order.
def forward (k : Nat) (g : F) (v : Nat → E) : Array E :=
  transform v (plan k g) 0 1

theorem forward_size (k : Nat) (g : F) (v : Nat → E) :
    (forward (k+1) g v).size = 2^(k+1) := by
  rw [forward,transform_size]

theorem forward_eq (k : Nat) (g : F) (v : Nat → E) {i : Nat} (hi : i < 2^k) :
    (forward k g v)[i]?.getD 0 = FFT.fft k (embed g) v i :=
  run v k g hi

theorem lookup {P i : Nat} (v : Nat → E) (fit : depth P ≤ 30)
    (hi : i < 2^(depth P+2)) :
    (table P v)[i]?.getD 0 = FFT.polynomial (depth P) (h enc P) v (point P i) := by
  apply Eq.trans _ (FFT.extended _ _ _ _ (EarlyGeometry.outer_ok enc P fit) hi)
  unfold table FFT.extend
  rw [run _ _ _ hi,embed_outer]
  simp only [scale_eq]
  congr 1
  funext j
  unfold FFT.padded FFT.coefficients
  by_cases hj : j < 2^depth P
  · rw [if_pos hj,if_pos hj,run _ _ _ hj,power _ hj,embed_h,
      ← GoldCubic.embed_mul,embed_inv,count,GoldCubic.embed_pow,
      Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Semiring.mul_assoc]
    rfl
  · rw [if_neg hj,if_neg hj]

-- Compare the shared traversal directly against the recursive equations.
#guard
  let g := Goldilocks.radix 3
  let v := fun i => encoding.cast (i*i + 5*i + 17)
  FastExtend.transform 4 g v == Array.ofFn (fun i : Fin 16 => FFT.fft 4 g v i)

-- Compare all four cosets of a mixed-coordinate cubic column.
#guard
  let v := fun i => GoldCubic.ofTriple (i*i,2^64-i,i*65537+3)
  table 0 v == FastExtend.table (depth 0) (h enc 0) (outer enc 0) (shift enc) v

#print axioms pack_unpack
#print axioms transform_eq
#print axioms unpack_pack
#print axioms scale_eq
#print axioms plusE_eq
#print axioms minusE_eq
#print axioms forward_size
#print axioms forward_eq
#print axioms lookup
end No.GoldExtend
