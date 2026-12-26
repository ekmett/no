import GoldPublic
import GoldExtend
import GoldWindows

/- Compute five public selectors and the eight correction columns by
   lookup. All four offsets share the same cyclic indexing convention. -/
namespace No.GoldSelectors
open GoldWindows
open Goldilocks (F encoding)
open GoldCubic (E embed)
open EarlyGeometry (depth g h outer shift column)
open GoldMerkle (enc point)
open GoldMix (Spec Public)

private def lift (t : Table F) : Table E :=
  ⟨fun i => embed (t.lagrange i),fun i m => embed (t.select i m),fun i => embed (t.q i)⟩

private theorem embed_sum (n : Nat) (v : Nat → F) :
    embed (FFT.sum n v) = FFT.sum n (fun j => embed (v j)) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [FFT.sum,FFT.sum,← GoldCubic.embed_add,ih]

private theorem lift_ok {n : Nat} {t : Table F} {w : Nat → F} (ok : Correct n w t) :
    Correct n (fun j => embed (w j)) (lift t) := by
  have two : embed 2 = 2 := rfl
  constructor
  · intro i; exact congrArg embed (ok.base i)
  · intro i m hi
    rw [lift]; dsimp only
    rw [ok.select i m hi,window,embed_sum]
    rfl
  · intro i hi
    rw [lift]; dsimp only
    rw [ok.q i hi,block,embed_sum]
    simp only [← GoldCubic.embed_mul,GoldCubic.embed_pow,two,block]

private theorem embed_sub (a b : F) : embed (a-b) = embed a - embed b := by
  have aux := GoldCubic.embed_add (a-b) b
  rw [show a-b+b=a by grind] at aux
  grind

private theorem embed_count (n : Nat) :
    embed (Opening.count n) = Opening.count n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Opening.count,← GoldCubic.embed_add,ih]; rfl

private theorem embed_weight (n : Nat) (x y : F) :
    embed (Wiring.weight n x y) = Wiring.weight n (embed x) (embed y) := by
  simp only [Wiring.weight,Lean.Grind.Field.div_eq_mul_inv,← GoldCubic.embed_mul,
    embed_sub,GoldExtend.embed_inv,embed_count,GoldCubic.embed_pow]
  rfl

private theorem outside (P : Nat) (fit : depth P ≤ 30) (i : Nat) (hi : i < 2^(depth P+2)) :
    point P i ^ (2^depth P : Nat) ≠ 1 := by
  have d := EarlyGeometry.domain enc P fit
  have total : 2*(2*2^depth P) = 2^(depth P+2) := by rw [Nat.pow_succ',Nat.pow_succ']
  apply d.coset
  rw [EarlyGeometry.pairs,← Coset.opposite _ (EarlyGeometry.half enc P fit),total]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

private def phase (P a : Nat) : Table E :=
  lift (GoldWindows.build (2^depth P) (g encoding P) (shift encoding * outer encoding P ^ a))

-- Use the packed single-word operations on each selector scan.
open GoldWord (pack unpack)

@[inline] private def wordOp (op : GoldWord.Word → GoldWord.Word → GoldWord.Word) (x y : F) :=
  unpack (op (pack x) (pack y))

private def phaseFast (P a : Nat) : Table E :=
  lift (GoldWindows.buildWith (wordOp GoldWord.mul) (wordOp GoldWord.add) (wordOp GoldWord.sub)
    (2^depth P) (g encoding P) (shift encoding * outer encoding P ^ a))

@[csimp] private theorem phase_fast : phase = phaseFast := by
  have mul : wordOp GoldWord.mul = (· * ·) := by
    funext x y; simp [wordOp,GoldWord.unpack_mul,GoldWord.unpack_pack]
  have add : wordOp GoldWord.add = (· + ·) := by
    funext x y; simp [wordOp,GoldWord.unpack_add,GoldWord.unpack_pack]
  have sub : wordOp GoldWord.sub = (· - ·) := by
    funext x y; simp [wordOp,GoldWord.unpack_sub,GoldWord.unpack_pack]
  funext P a
  rw [phaseFast,mul,add,sub]
  rfl

#print axioms phase_fast

private theorem phase_ok {P a : Nat} (fit : depth P ≤ 30) (ha : a < 4) :
    Correct (2^depth P) (fun j : Nat => Wiring.weight (2^depth P) (point P a) (g enc P ^ j))
      (phase P a) := by
  let x := shift encoding * outer encoding P ^ a
  have ex : embed x = point P a := by
    dsimp only [x,point]
    rw [← GoldCubic.embed_mul,GoldCubic.embed_pow,GoldExtend.embed_outer]
    rfl
  have off : x ^ (2^depth P : Nat) ≠ 1 := by
    intro eq
    have h := congrArg embed eq
    rw [GoldCubic.embed_pow,ex] at h
    have n := Nat.two_pow_pos (depth P)
    exact outside P fit a (by rw [Nat.pow_succ',Nat.pow_succ']; omega) h
  have ok := lift_ok (GoldWindows.correct (Nat.two_pow_pos _) (FFT.root_cycle
    (EarlyGeometry.root encoding P fit)) off)
  have eg : embed (g encoding P) = g enc P := by
    rw [g,GoldCubic.embed_pow,GoldExtend.embed_outer]; rfl
  simp only [embed_weight,ex,GoldCubic.embed_pow,eg] at ok
  exact ok

private theorem weighted {A : Type} [Lean.Grind.Field A] (n : Nat) (z : A)
    (v : A → A) (m : Nat) (a : Nat → A) :
    Opening.barycentric n v ((List.range m).map a) z =
      FFT.sum m (fun j => Wiring.weight n z (a j) * v (a j)) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,Opening.barycentric,ih,FFT.sum]
    rfl

private theorem formula {P i : Nat} (fit : depth P ≤ 30)
    (hi : i < 2^(depth P+2)) (v : Nat → E) :
    column enc P v (point P i) =
      FFT.sum (2^depth P) (fun j : Nat =>
        Wiring.weight (2^depth P) (point P i) (g enc P ^ j) * v j) := by
  have rs := EarlyGeometry.roots enc P fit
  have hit := Opening.agreement (column enc P v) (point P i) (Nat.two_pow_pos _)
    rs.invertible rs.distinct rs.length rs.roots (outside P fit i hi)
    (EarlyGeometry.degree enc P v) (fun _ _ => rfl)
  rw [← hit,Coset.points,weighted]
  apply FFT.sum_congr
  intro j hj
  rw [Lean.Grind.Semiring.one_mul,EarlyGeometry.original enc P fit v hj]

private theorem scaled {A : Type} [Lean.Grind.Field A] {n : Nat} {x a t : A}
    (period : t^n=1) (away : x^n ≠ 1) (root : a^n=1) :
    Wiring.weight n (x*t) (a*t) = Wiring.weight n x a := by
  have nz : t ≠ 0 := by
    intro e; subst t
    cases n with
    | zero => rw [Lean.Grind.Semiring.pow_zero] at away; contradiction
    | succ n => rw [Lean.Grind.Semiring.pow_succ] at period; grind
  have ne : x ≠ a := by intro e; apply away; rw [e, root]
  unfold Wiring.weight
  rw [Coset.product_power,period,Lean.Grind.Semiring.mul_one]
  congr 1
  rw [show x*t-a*t=(x-a)*t by grind]
  grind

private theorem rot {P a k : Nat} (fit : depth P ≤ 30) (ha : a < 4)
    (hk : k < 2^depth P) (j : Nat) :
    Wiring.weight (2^depth P) (point P (a+4*k)) (g enc P ^ j) =
    Wiring.weight (2^depth P) (point P a) (g enc P ^ (2^depth P-k+j)) := by
  let b := g enc P
  have cycle : b ^ (2^depth P : Nat) = 1 := FFT.root_cycle (EarlyGeometry.root enc P fit)
  have turn (m : Nat) : (b^m) ^ (2^depth P : Nat) = 1 := by
    rw [Coset.power_power,Nat.mul_comm]
    induction m with
    | zero => rw [Nat.mul_zero,Lean.Grind.Semiring.pow_zero]
    | succ m ih => rw [Nat.mul_succ,Lean.Grind.Semiring.pow_add,cycle,ih]; grind
  have shift : point P (a+4*k) = point P a*b^k := by
    rw [point,point,Lean.Grind.Semiring.pow_add,← Lean.Grind.Semiring.mul_assoc]
    simp only [b,g,Coset.power_power]
  have ok : b^(2^depth P-k+j)*b^k=b^j := by
    rw [← Lean.Grind.Semiring.pow_add,show 2^depth P-k+j+k=2^depth P+j by omega,
      Lean.Grind.Semiring.pow_add,cycle,Lean.Grind.Semiring.one_mul]
  have room := Nat.two_pow_pos (depth P)
  rw [shift,← scaled (turn k)
    (outside P fit a (by rw [Nat.pow_succ',Nat.pow_succ']; omega))
    (turn (2^depth P-k+j)),ok]

private theorem cutoff {n m : Nat} (room : m ≤ n) (v : Nat → E) :
    FFT.sum n (fun i => if i < m then v i else 0) = FFT.sum m v := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases eq : m = n+1
    · subst m
      exact FFT.sum_congr (fun _ h => if_pos h)
    · rw [GoldTrace.sum_succ,if_neg (show ¬ n < m by omega),ih (by omega)]
      grind

private theorem take {m n : Nat} (w : Nat → E) (base : Nat) (le : m ≤ n) :
    FFT.sum n (fun i => w (base+i) * EarlyRows.active m i) = window w base m := by
  have step (i : Nat) : w (base+i) * EarlyRows.active m i =
      if i < m then w (base+i) else 0 := by unfold EarlyRows.active; split <;> grind
  rw [FFT.sum_congr (fun i _ => step i)]
  exact cutoff le _

private theorem rotated {m n : Nat} (w : Nat → E) (base : Nat) (pos : 0 < m) (le : m ≤ n) :
    FFT.sum n (fun i => w (base+i) * EarlyRows.active m ((i+1)%n)) =
      window w base (m-1) + w (base+(n-1)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [GoldTrace.sum_succ,Nat.mod_self]
    have step (i : Nat) (hi : i < n) :
        w (base+i) * EarlyRows.active m ((i+1)%(n+1)) =
        w (base+i) * EarlyRows.active (m-1) i := by
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [EarlyRows.active,show i+1<m ↔ i<m-1 by omega]
    rw [FFT.sum_congr step,take w base (show m-1 ≤ n by omega)]
    simp only [EarlyRows.active,if_pos pos,Lean.Grind.Semiring.mul_one,Nat.add_sub_cancel]

private theorem cast_pow (m : Nat) : enc.cast (2^m) = (2:E)^m := by
  induction m with
  | zero => rw [Nat.pow_zero,Lean.Grind.Semiring.pow_zero]; rfl
  | succ m ih => rw [Nat.pow_succ,enc.mul,ih,Lean.Grind.Semiring.pow_succ]; rfl

private theorem val_eq (w : Nat → E) (d b m : Nat) :
    EarlyTrace.value enc (fun j => w (d + (b+j))) m = block w (d+b) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [EarlyTrace.value,ih,block_succ,cast_pow,Nat.add_assoc]

private def carry (t : Table E) (d j : Nat) : E :=
  if 0 < j ∧ j < 8 then
    let i := d + CarryBits.start j
    t.q i + t.lagrange (i+28) * enc.cast BoundedCarry.C
  else 0

private def correction (t : Table E) (q d j : Nat) :=
  carry t d j - enc.cast (DigitAgreement.digit DigitAgreement.B q j) * t.q d -
    enc.cast DigitAgreement.B * carry t d (j+1)

private theorem carry_ok {t : Table E} {w : Nat → E} {d n : Nat}
    (ok : Correct n w t) (room : 231 ≤ n) (hd : d ≤ n) (j : Nat) :
    FFT.sum 231 (fun i => w (d+i) * CarryBits.internal enc j i) = carry t d j := by
  unfold carry CarryBits.internal
  by_cases h : 0 < j ∧ j < 8
  · have le : CarryBits.start j + 29 ≤ 231 := by unfold CarryBits.start; omega
    simp only [if_pos h]
    rw [CarryBits.block enc (fun i => w (d+i)) le,val_eq,ok.q _ (by omega),ok.base,
      BoundedCarry.C,cast_pow]
    exact block_succ w _ 28
  · simp only [if_neg h,Lean.Grind.Semiring.mul_zero,FFT.sum_zero]

private theorem correction_ok {t : Table E} {w : Nat → E} {d n : Nat}
    (ok : Correct n w t) (room : 231 ≤ n) (hd : d ≤ n) (q : Nat) (j : Fin 8) :
    FFT.sum n (fun i => w (d+i) * EarlyRows.adjust enc q j i) = correction t q d j := by
  let u := fun i => w (d+i)
  have trim (i : Nat) :
      w (d+i) * EarlyRows.adjust enc q j i =
      if i < 231 then u i * CarryBits.correction enc q j i else 0 := by
    unfold EarlyRows.adjust u; split <;> grind
  have expand (i : Nat) :
      u i * CarryBits.correction enc q j i = u i * CarryBits.internal enc j i +
        (-enc.cast (DigitAgreement.digit DigitAgreement.B q j)) * (u i * CarryBits.weight enc 0 28 i) +
        (-enc.cast DigitAgreement.B) * (u i * CarryBits.internal enc (j.val+1) i) := by
    unfold CarryBits.correction; grind
  rw [FFT.sum_congr (fun i _ => trim i),cutoff room,FFT.sum_congr (fun i _ => expand i),
    FFT.sum_add,FFT.sum_add,FFT.sum_scale,FFT.sum_scale,
    CarryBits.block enc u (by decide : 0+28≤231)]
  unfold u
  rw [carry_ok ok room hd,carry_ok ok room hd,val_eq,Nat.add_zero,correction,ok.q d (by omega)]
  grind

-- Adjacent digits use the same carry on opposite sides. Compute all
-- seven nonzero positions once, with zero at either endpoint.
@[noinline] private def carries (t : Table E) (d : Nat) :=
  Vector.ofFn fun j : Fin 9 =>
    if 0 < j.val ∧ j.val < 8 then
      let i := d + CarryBits.start j
      GoldExtend.plusE (t.q i) (GoldExtend.scale (t.lagrange (i+28)) (encoding.cast BoundedCarry.C))
    else 0

private def adjust (xs : Vector E 9) (w : E) (q : Nat) (j : Fin 8) :=
  let digit := encoding.cast (DigitAgreement.digit DigitAgreement.B q j)
  GoldExtend.minusE (GoldExtend.minusE xs[j.val] (GoldExtend.scale w digit))
    (GoldExtend.scale xs[j.val+1] (encoding.cast DigitAgreement.B))

private theorem adjust_eq (t : Table E) (q d : Nat) (j : Fin 8) :
    adjust (carries t d) (t.q d) q j = correction t q d j := by
  have cast (n : Nat) : embed (encoding.cast n) = enc.cast n := rfl
  simp only [adjust,carries,Vector.getElem_ofFn,GoldExtend.plusE_eq,GoldExtend.minusE_eq,
    GoldExtend.scale_eq,cast,correction,carry]
  have comm (x y : E) : x * y = y * x := by grind
  rw [comm (t.q d),comm (enc.cast DigitAgreement.B)]

structure Cache where
  n : Nat
  bytes : Nat
  modulus : Nat
  tables : Vector (Table E) 4

def cache (P : Nat) (s : Spec) : Cache :=
  ⟨2^depth P,s.bytes,s.q,Vector.ofFn (fun a => phase P a.val)⟩

def lookup (c : Cache) (i : Nat) : Public E :=
  let t := c.tables[i%4]'(Nat.mod_lt i (by decide : 0 < 4))
  let d := c.n - i/4
  let live := max c.bytes 231
  ⟨t.select d c.bytes,t.select d 231,t.select d 1,t.select d live,
    t.select d (live-1) + t.lagrange (d+(c.n-1)),adjust (carries t d) (t.q d) c.modulus,
    fun _ _ => 0⟩

def build (P : Nat) (s : Spec) (i : Nat) : Public E := lookup (cache P s) i

theorem correct {P : Nat} {s : Spec} (fit : depth P ≤ 30)
    (room : max s.bytes 231 ≤ 2^depth P) (i : Nat) (hi : i < 2^(depth P+2)) :
    build P s i =
      { GoldMix.publicCols (depth P) s
          (fun v => FFT.polynomial (depth P) (h enc P) v (point P i)) with
        weight := fun _ _ => 0 } := by
  let n := 2^depth P
  let d := n-i/4
  let w := fun j : Nat => Wiring.weight n (point P (i%4)) (g enc P ^ j)
  let t := phase P (i%4)
  have ha := Nat.mod_lt i (by decide : 0<4)
  have hk : i/4 < 2^depth P := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    rw [Nat.pow_add] at hi
    exact hi
  have ok : Correct n w t := phase_ok fit ha
  have hd : d ≤ n := Nat.sub_le _ _
  have interp (v : Nat → E) :
      FFT.polynomial (depth P) (h enc P) v (point P i) =
      FFT.sum n (fun j => w (d+j) * v j) := by
    rw [← EarlyGeometry.column,formula fit hi]
    apply FFT.sum_congr
    intro j _
    have eq := rot fit ha hk j
    rw [Nat.mod_add_div] at eq
    rw [eq]
  have act (m : Nat) (le : m ≤ n) :
      t.select d m = FFT.polynomial (depth P) (h enc P)
        (EarlyRows.active m) (point P i) := by
    rw [interp,take w d le,ok.select d m (by omega)]
  have bound : max s.bytes 231 ≤ n := room
  simp only [build,lookup,cache,Vector.getElem_ofFn,GoldMix.Public.mk.injEq]
  refine ⟨act _ (by omega),act _ (by omega),act _ (by omega),act _ bound,?_,?_,True.intro⟩
  · change t.select d _ + t.lagrange _ = FFT.polynomial _ _ _ _
    rw [interp,rotated w d (by omega) bound,ok.select d _ (by omega),ok.base]
  · funext j
    rw [adjust_eq,GoldMix.publicCols_adjust,interp]
    exact (correction_ok ok (by omega) hd _ _).symm

#print axioms adjust_eq
#print axioms correct
end No.GoldSelectors
