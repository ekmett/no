import FFT

/- Materialize both radix-two transforms in natural output order.
   A single traversal works with scalar or extension-field values.
   The twiddle factors can stay in the smaller field. -/
namespace No.FastExtend
variable {F : Type} [Lean.Grind.Field F]

def powers (g : F) : Nat → F → Array F → Array F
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

theorem power (g : F) {n j : Nat} (hj : j < n) :
    (powers g n 1 #[])[j]?.getD 0 = g^j := by
  simp [powers_eq,hj,Lean.Grind.Semiring.one_mul]

-- Each level stores one table of powers. The even and odd branches
-- use the same child plan with different starting indices.
inductive Plan (F : Type) where
  | leaf
  | stage (n : Nat) (weights : Array F) (child : Plan F)

def plan : Nat → F → Plan F
  | 0, _ => .leaf
  | k+1, g => .stage (2^k) (powers g (2^k) 1 #[]) (plan k (g*g))

-- Share the traversal between a field and extensions of that field.
-- Materialize each scaled odd term once for both outputs.
@[specialize scale plus minus]
def runWith {E : Type} (zero : E) (scale : E → F → E) (plus minus : E → E → E) (v : Nat → E) :
    Plan F → Nat → Nat → Array E
  | .leaf, i, _ => #[v i]
  | .stage n weights child, i, stride =>
      let even := runWith zero scale plus minus v child i (2*stride)
      let odd := runWith zero scale plus minus v child (i+stride) (2*stride)
      let terms := Array.ofFn fun j : Fin n =>
        scale (odd[j.val]?.getD zero) (weights[j.val]?.getD 0)
      Array.ofFn fun r : Fin (n*2) =>
        let j := r.val % n
        let a := even[j]?.getD zero
        let b := terms[j]?.getD zero
        if r.val < n then plus a b else minus a b

variable {E : Type} [Lean.Grind.Field E]

@[inline] def run (scale : E → F → E) (plus minus : E → E → E) (v : Nat → E)
    (p : Plan F) (i stride : Nat) :=
  runWith 0 scale plus minus v p i stride

theorem run_size (scale : E → F → E) (plus minus : E → E → E) (v : Nat → E)
    (k : Nat) (g : F) (a d : Nat) :
    (run scale plus minus v (plan k g) a d).size = 2^k := by
  cases k <;> simp [plan,run,runWith,Nat.pow_succ]

-- Agreement with the recursive butterfly equations needs no root
-- condition. The polynomial evaluation theorem supplies that separately.
theorem run_eq (embed : F → E) (scale : E → F → E) (plus minus : E → E → E)
    (sc : ∀ x z, scale x z = embed z*x)
    (add : ∀ x y, plus x y = x+y) (sub : ∀ x y, minus x y = x-y)
    (pow : ∀ g n, embed (g^(n : Nat)) = embed g^n)
    (mul : ∀ a b, embed a * embed b = embed (a*b))
    (v : Nat → E) (k : Nat) (g : F) (a d : Nat)
    {i : Nat} (hi : i < 2^k) :
    (run scale plus minus v (plan k g) a d)[i]?.getD 0 =
      FFT.fft k (embed g) (fun r => v (a+d*r)) i := by
  induction k generalizing g a d i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this,plan,run,runWith,FFT.fft]
  | succ k ih =>
    have hj := Nat.mod_lt i (Nat.two_pow_pos k)
    unfold run at ih ⊢
    rw [plan,runWith,Array.getElem?_ofFn,← Nat.pow_succ,dif_pos hi,Option.getD_some,FFT.fft]
    have even (r : Nat) : a+d*(2*r) = a+2*d*r := by rw [← Nat.mul_assoc,Nat.mul_comm d]
    have odd (r : Nat) : a+d*(2*r+1) = a+d+2*d*r := by
      rw [Nat.mul_succ,← Nat.mul_assoc,Nat.mul_comm d 2]; omega
    simp only [Array.getElem?_ofFn,dif_pos hj,Option.getD_some,ih _ _ _ hj,
      power _ hj,sc,add,sub,pow,mul,even,odd]

def transform (k : Nat) (g : F) (v : Nat → F) : Array F :=
  run (fun x z => z*x) (·+·) (·-·) v (plan k g) 0 1

theorem transform_size (k : Nat) (g : F) (v : Nat → F) :
    (transform k g v).size = 2^k := run_size ..

theorem transform_eq (k : Nat) (g : F) (v : Nat → F) {i : Nat} (hi : i < 2^k) :
    (transform k g v)[i]?.getD 0 = FFT.fft k g v i := by
  simpa only [transform,Nat.one_mul,Nat.zero_add,id] using
    run_eq id (fun x z => z*x) (·+·) (·-·) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (by intros; rfl) (by intros; rfl) v k g 0 1 hi

attribute [local instance] Lean.Grind.Semiring.natCast

theorem count (n : Nat) : (n : F) = Opening.count n := by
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
  rw [transform_size]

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

#print axioms run_eq
#print axioms transform_size
#print axioms transform_eq
#print axioms lookup
end No.FastExtend
