import GoldTrace

/- Running sums for rotated Lagrange weights. Build the products and
   reverse inverse products once per coset, using one field inverse. -/
namespace No.GoldWindows

def fill {A : Type} (step : Nat → A → A) : Nat → Nat → A → Array A → Array A
  | 0, _, _, a => a
  | n+1, i, x, a => fill step n (i+1) (step i x) (a.push x)

private def scan {A : Type} (n : Nat) (x : A) (step : Nat → A → A) :=
  fill step n 0 x #[]

private theorem fill_eq {A : Type} (spec : Nat → A) (step : Nat → A → A)
    (n i : Nat) (a : Array A)
    (next : ∀ j, i ≤ j → j+1 < i+n → step j (spec j) = spec (j+1)) :
    fill step n i (spec i) a = a ++ Array.ofFn (fun j : Fin n => spec (i+j.val)) := by
  induction n generalizing i a with
  | zero => simp [fill]
  | succ n ih =>
    rw [fill,Array.ofFn_succ']
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,← Array.append_assoc,Array.append_singleton]
    cases n with
    | zero => simp [fill]
    | succ n =>
      rw [next i (by omega) (by omega),ih _ _ (by intros; apply next <;> omega)]
      simp only [Nat.add_assoc,Nat.add_comm 1]

variable {F : Type} [Lean.Grind.Field F]
private theorem get {n i : Nat} (spec : Nat → F) {seed : F} {step : Nat → F → F}
    (hi : i < n) (init : seed = spec 0)
    (next : ∀ j, j+1 < n → step j (spec j) = spec (j+1)) :
    (scan n seed step)[i]?.getD 0 = spec i := by
  rw [scan,init,fill_eq spec step n 0 _ (by simpa)]
  simp [hi]

private def product (d : Nat → F) : Nat → F
  | 0 => 1
  | n+1 => product d n * d n

@[inline] private def inversesWith (mul : F → F → F) (n : Nat) (d : Nat → F) : Array F :=
  let p := scan (n+1) 1 fun i x => mul x (d i)
  let rev := scan n (p[n]?.getD 0)⁻¹ fun i x => mul x (d (n-(i+1)))
  Array.ofFn fun i : Fin n => mul (p[i.val]?.getD 0) (rev[n-(i.val+1)]?.getD 0)

private abbrev inverses := inversesWith (F:=F) (· * ·)

private theorem inverse_ok (n : Nat) (d : Nat → F) (nz : ∀ j, j < n → d j ≠ 0)
    (i : Nat) (hi : i < n) : (inverses n d)[i]?.getD 0 = (d i)⁻¹ := by
  let p := scan (n+1) 1 fun j x => x*d j
  have pget (j : Nat) (hj : j ≤ n) : p[j]?.getD 0 = product d j :=
    get (product d) (by omega) rfl (by intros; rfl)
  have ok (j : Nat) (hj : j ≤ n) : product d j ≠ 0 := by
    induction j with
    | zero => rw [product]; grind
    | succ j ih =>
      rw [product]
      have := nz j (by omega)
      have := ih (by omega)
      grind
  let inv := fun j => (product d (n-j))⁻¹
  have step (j : Nat) (hj : j+1 < n) : inv j * d (n-(j+1)) = inv (j+1) := by
    unfold inv
    rw [show n-j = n-(j+1)+1 by omega,product]
    have := nz (n-(j+1)) (by omega)
    have := ok (n-(j+1)) (by omega)
    grind
  unfold inverses inversesWith
  rw [Array.getElem?_ofFn,dif_pos hi,Option.getD_some]
  rw [get inv (by omega) (congrArg (·⁻¹) (pget n (by omega))) step,pget i (by omega)]
  unfold inv
  rw [show n-(n-(i+1)) = i+1 by omega,product]
  have := nz i hi
  have := ok i (by omega)
  grind

def geometric (n : Nat) (g shift : F) : Array F := scan n shift (fun _ x => x*g)

theorem geometric_eq (n : Nat) (g shift : F) {i : Nat} (hi : i < n) :
    (geometric n g shift)[i]?.getD 0 = shift*g^i :=
  get (fun j => shift*g^j) hi (by simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one])
    (fun j _ => by simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.mul_assoc])

-- Ignore zero factors in the shared product and restore those entries
-- afterwards. This matches field inversion even on a zero denominator.
def batch [DecidableEq F] (n : Nat) (d : Nat → F) : Array F :=
  let xs := inverses n (fun i => if d i = 0 then 1 else d i)
  Array.ofFn fun i : Fin n => if d i.val = 0 then 0 else xs[i.val]?.getD 0

theorem batch_eq [DecidableEq F] (n : Nat) (d : Nat → F) {i : Nat} (hi : i < n) :
    (batch n d)[i]?.getD 0 = (d i)⁻¹ := by
  rw [batch,Array.getElem?_ofFn,dif_pos hi,Option.getD_some]
  split
  · grind
  · rw [inverse_ok _ _ (by intro j _; split <;> grind) _ hi]
    rw [if_neg (by assumption)]

attribute [local instance] Lean.Grind.Semiring.natCast

private theorem count_eq (n : Nat) : (n : F) = Opening.count n := by
  induction n with
  | zero => exact Lean.Grind.Semiring.natCast_zero
  | succ n ih => rw [Lean.Grind.Semiring.natCast_succ,ih,Opening.count]

-- A rotation by g^k moves every lookup to j-k modulo n.
private def cycleAt (n : Nat) (a : Array F) (i : Nat) := a[i%n]?.getD 0

@[inline] private def basisWith (mul sub : F → F → F) (n : Nat) (g x : F) : Array F :=
  let a := scan n 1 fun _ z => mul z g
  let c := (x^n-1)/(n:F)
  let inv := inversesWith mul n fun i => sub x (a[i]?.getD 0)
  Array.ofFn (fun j : Fin n => mul c (mul (a[j.val]?.getD 0) (inv[j.val]?.getD 0)))

private abbrev basis := basisWith (F:=F) (· * ·) (· - ·)

private theorem basis_ok {n : Nat} (pos : 0 < n) {g x : F}
    (cycle : g^n=1) (outside : x^n ≠ 1) (j : Nat) :
    cycleAt n (basis n g x) j = Wiring.weight n x (g^j) := by
  let a := scan n 1 fun _ z => z*g
  have pow (i : Nat) (hi : i < n) : a[i]?.getD 0 = g^i :=
    get (g^·) hi (Lean.Grind.Semiring.pow_zero _).symm (fun _ _ => (Lean.Grind.Semiring.pow_succ ..).symm)
  have period (i : Nat) : g^(n*i) = 1 := by
    induction i with
    | zero => rw [Nat.mul_zero,Lean.Grind.Semiring.pow_zero]
    | succ i ih => rw [Nat.mul_succ,Lean.Grind.Semiring.pow_add,cycle,ih]; grind
  have shift : g^(j%n) = g^j := by
    conv => rhs; arg 2; rw [← Nat.mod_add_div j n]
    rw [Lean.Grind.Semiring.pow_add,period,Lean.Grind.Semiring.mul_one]
  have nz (i : Nat) (hi : i < n) : x - a[i]?.getD 0 ≠ 0 := by
    rw [pow i hi]
    intro e
    apply outside
    rw [show x = g^i by grind,Coset.power_power,Nat.mul_comm,period]
  have hj := Nat.mod_lt j pos
  unfold cycleAt basis basisWith Wiring.weight
  rw [Array.getElem?_ofFn,dif_pos hj,Option.getD_some,
      inverse_ok n _ nz _ hj,pow _ hj,shift,count_eq,Lean.Grind.Field.div_eq_mul_inv (g^j)]

def window (w : Nat → F) (i m : Nat) := FFT.sum m fun j => w (i+j)
def block (w : Nat → F) (i m : Nat) := FFT.sum m fun j => w (i+j) * (2:F)^j

theorem block_succ (w : Nat → F) (i m : Nat) :
    block w i (m+1) = block w i m + w (i+m) * (2:F)^m := GoldTrace.sum_succ _ m

private theorem block_step (w : Nat → F) (i m : Nat) :
    w i + 2 * block w (i+1) m - w (i+m) * (2:F)^m = block w i m := by
  have first : block w i (m+1) = w i + 2 * block w (i+1) m := by
    unfold block
    rw [FFT.sum, ← FFT.sum_scale]
    simp only [Nat.add_zero,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]
    congr 1
    apply FFT.sum_congr
    intro j _
    rw [show i+(j+1)=i+1+j by omega,Lean.Grind.Semiring.pow_succ]
    grind
  rw [block_succ] at first
  grind

private theorem window_step (w : Nat → F) (i m : Nat) :
    window w 0 (i+m) - window w 0 i = window w i m := by
  induction m with
  | zero => simp [window,FFT.sum]; grind
  | succ m ih =>
    unfold window at *
    rw [← Nat.add_assoc,GoldTrace.sum_succ,GoldTrace.sum_succ _ m,Nat.zero_add]
    grind


structure Table (F : Type) where
  lagrange : Nat → F
  select : Nat → Nat → F
  q : Nat → F

-- The concrete selector reader can specialize the arithmetic without
-- duplicating the scans or changing their indices.
@[inline] def buildWith (mul add sub : F → F → F) (n : Nat) (g x : F) : Table F :=
  let w := cycleAt n (basisWith mul sub n g x)
  let sums := scan (2*n+1) 0 (fun i a => add a (w i))
  let cap := (2:F)^28
  let q := scan (2*n+1) (block w (2*n) 28) fun i a =>
    let j := 2*n-(i+1)
    sub (add (w j) (mul 2 a)) (mul (w (j+28)) cap)
  ⟨w, fun i m => (sums[i+m]?.getD 0) - (sums[i]?.getD 0),
    fun i => q[2*n-i]?.getD 0⟩

def build (n : Nat) (g x : F) : Table F :=
  buildWith (· * ·) (· + ·) (· - ·) n g x

structure Correct (n : Nat) (w : Nat → F) (t : Table F) : Prop where
  base (i : Nat) : t.lagrange i = w i
  select (i m : Nat) : i+m ≤ 2*n → t.select i m = window w i m
  q (i : Nat) : i ≤ 2*n → t.q i = block w i 28

theorem correct {n : Nat} (pos : 0 < n) {g x : F}
    (cycle : g^n=1) (outside : x^n ≠ 1) :
    Correct n (fun j : Nat => Wiring.weight n x (g^j)) (build n g x) := by
  let w := fun j : Nat => Wiring.weight n x (g^j)
  rw [build,buildWith,show cycleAt n (basis n g x) = w from funext (basis_ok pos cycle outside)]
  refine ⟨fun i => rfl, ?_, ?_⟩
  · intro i m hi
    have pre (j : Nat) (hj : j ≤ 2*n) :
        (scan (2*n+1) 0 (fun i a => a+w i))[j]?.getD 0 = window w 0 j := by
      apply get (window w 0) (by omega) (by rfl)
      intro k _
      simp only [window,GoldTrace.sum_succ,Nat.zero_add]
    dsimp only
    rw [pre _ hi,pre _ (by omega),window_step]
  · intro i hi
    change (scan _ _ _)[2*n-i]?.getD 0 = block w i 28
    have eq := get (fun k => block w (2*n-k) 28)
      (n:=2*n+1) (i:=2*n-i) (step:=fun j a =>
       w (2*n-(j+1)) + 2*a - w (2*n-(j+1)+28)*(2:F)^28)
      (by omega) (seed:=block w (2*n) 28) rfl (by
        intro j hj
        dsimp only
        rw [show 2*n-j=2*n-(j+1)+1 by omega]
        exact block_step ..)
    simpa only [Nat.sub_sub_self hi] using eq

#print axioms correct
#print axioms geometric_eq
#print axioms batch_eq
end No.GoldWindows
