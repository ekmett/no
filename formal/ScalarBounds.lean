import AffineView
import SignedSource

/- Interval propagation over unbounded integers. Each missing endpoint
   is independent, so a one-sided fact can survive several operations. -/
namespace No.ScalarBounds
open AffineView SignedText

private def both (f : Int → Int → Int) (l r : Option Int) :=
  l.bind fun x => r.map (f x)

-- A fixed summand transports exclusions in either direction. For
-- example, if 0 - z cannot be zero then z cannot be zero either.
def singleton (d : Domain) : Option Int := do
  let x ← d.low
  guard (d.high = some x)
  return x

theorem singleton_ok {d : Domain} {x y} (ok : d.allows x) (h : y ∈ (singleton d).toList) :
    y = x := by
  simp [singleton,guard,Option.bind_eq_some_iff] at h
  have lo := ok.1 _ h.1
  have hi := ok.2.1 _ h.2
  omega

private def transported (f : Int → Int → Int) (l r : Domain) :=
  ((singleton l).toList.flatMap fun x => r.excluded.map (f x)) ++
  ((singleton r).toList.flatMap fun y => l.excluded.map (fun x => f x y))

private theorem transported_ok {f : Int → Int → Int} {l r : Domain} {x y}
    (hx : l.allows x) (hy : r.allows y)
    (left : ∀ x a b, f x a = f x b → a = b)
    (right : ∀ y a b, f a y = f b y → a = b) :
    f x y ∉ transported f l r := by
  intro mem
  rcases List.mem_append.mp mem with atLeft | atRight
  · obtain ⟨u,h,hit⟩ := List.mem_flatMap.mp atLeft
    obtain rfl := singleton_ok hx h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
    exact hy.2.2 (left _ _ _ eq ▸ hv)
  · obtain ⟨v,h,hit⟩ := List.mem_flatMap.mp atRight
    obtain rfl := singleton_ok hy h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
    exact hx.2.2 (right _ _ _ eq ▸ hu)

private def add (l r : Domain) : Domain :=
  ⟨both (· + ·) l.low r.low, both (· + ·) l.high r.high, transported (· + ·) l r⟩

private def sub (l r : Domain) : Domain :=
  ⟨both (· - ·) l.low r.high, both (· - ·) l.high r.low, transported (· - ·) l r⟩

variable {l r : Domain} {x y : Int}

private theorem add_ok (hx : l.allows x) (hy : r.allows y) :
    (add l r).allows (x + y) := by
  have holes := transported_ok (f:=(· + ·)) hx hy
    (fun _ _ _ h => by simpa using h) (fun _ _ _ h => by simpa using h)
  obtain ⟨a,b,_⟩ := hx
  obtain ⟨c,d,_⟩ := hy
  refine ⟨?_,?_,holes⟩
  · cases hl : l.low <;> cases hr : r.low <;> simp [add,both,hl,hr] at * <;> omega
  · cases hl : l.high <;> cases hr : r.high <;> simp [add,both,hl,hr] at * <;> omega

private theorem sub_ok (hx : l.allows x) (hy : r.allows y) :
    (sub l r).allows (x - y) := by
  have holes := transported_ok (f:=(· - ·)) hx hy
    (fun _ _ _ h => by simpa using h) (fun _ _ _ h => by simpa using h)
  obtain ⟨a,b,_⟩ := hx
  obtain ⟨c,d,_⟩ := hy
  refine ⟨?_,?_,holes⟩
  · cases hl : l.low <;> cases hr : r.high <;> simp [sub,both,hl,hr] at * <;> omega
  · cases hl : l.high <;> cases hr : r.low <;> simp [sub,both,hl,hr] at * <;> omega

private theorem both_mem {f : Int → Int → Int} {a b z}
    (h : z ∈ both f a b) : ∃ x ∈ a, ∃ y ∈ b, f x y = z := by
  simpa [both,Option.mem_def,Option.bind_eq_some_iff,Option.map_eq_some_iff] using h

private def neg (d : Domain) : Domain := ⟨d.high.map (-·),d.low.map (-·),[]⟩

private theorem neg_ok (hx : l.allows x) : (neg l).allows (-x) := by
  obtain ⟨a,b,_⟩ := hx
  refine ⟨?_,?_,by simp [neg]⟩
  · cases h : l.high <;> simp [neg,h] at b ⊢ <;> omega
  · cases h : l.low <;> simp [neg,h] at a ⊢ <;> omega

private def nonneg (d : Domain) := decide (0 ≤ d.low.getD (-1))

private theorem nonneg_ok (hx : l.allows x) (h : nonneg l = true) : 0 ≤ x := by
  have a := hx.1
  cases e : l.low <;> simp [nonneg,e] at a h <;> omega

-- Positive factors achieve their maximum at two upper endpoints.
-- A zero endpoint absorbs a missing bound on the other factor.
private def quadrant (l r : Domain) : Option Int :=
  if l.high.getD 1 ≤ 0 ∨ r.high.getD 1 ≤ 0 then some 0
  else both (· * ·) l.high r.high

private theorem quadrant_ok (hx : l.allows x) (hy : r.allows y) {z}
    (h : z ∈ quadrant l r) : 0 ≤ z ∧ (0 ≤ x → 0 ≤ y → x*y ≤ z) := by
  unfold quadrant at h
  split at h
  · rename_i edge
    have le : x ≤ 0 ∨ y ≤ 0 := by
      rcases edge with a | b
      · left
        have u := hx.2.1
        cases e : l.high <;> simp [e] at u a <;> omega
      · right
        have u := hy.2.1
        cases e : r.high <;> simp [e] at u b <;> omega
    simp only [Option.mem_def,Option.some.injEq] at h
    subst z
    refine ⟨by omega,fun nx ny => ?_⟩
    rcases le with a | b
    · exact Int.mul_nonpos_of_nonpos_of_nonneg a ny
    · exact Int.mul_nonpos_of_nonneg_of_nonpos nx b
  · rename_i edge
    obtain ⟨a,ha,b,hb,rfl⟩ := both_mem h
    simp [Option.mem_def] at ha hb
    simp [ha,hb] at edge
    exact ⟨Int.mul_nonneg (by omega) (by omega),fun _ ny =>
      Int.mul_le_mul (hx.2.1 a ha) (hy.2.1 b hb) ny (by omega)⟩

private def upper (l r : Domain) :=
  if nonneg l && nonneg (neg r) then both (· * ·) l.low r.high
  else if nonneg (neg l) && nonneg r then both (· * ·) l.high r.low
  else both max (quadrant l r) (quadrant (neg l) (neg r))

private theorem upper_ok (hx : l.allows x) (hy : r.allows y) {z}
    (h : z ∈ upper l r) : x*y ≤ z := by
  unfold upper at h
  split at h
  · rename_i side
    obtain ⟨a,ha,b,hb,rfl⟩ := both_mem h
    obtain ⟨ha',hb'⟩ := Bool.and_eq_true_iff.mp side
    have ny := nonneg_ok (neg_ok hy) hb'
    have az : 0 ≤ a := by simpa [nonneg,Option.mem_def.mp ha] using ha'
    exact Int.le_trans (Int.mul_le_mul_of_nonpos_right (hx.1 a ha) (by omega))
      (Int.mul_le_mul_of_nonneg_left (hy.2.1 b hb) az)
  split at h
  · rename_i side
    obtain ⟨a,ha,b,hb,rfl⟩ := both_mem h
    obtain ⟨ha',hb'⟩ := Bool.and_eq_true_iff.mp side
    have nx := nonneg_ok (neg_ok hx) ha'
    have bz : 0 ≤ b := by simpa [nonneg,Option.mem_def.mp hb] using hb'
    exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) (hy.1 b hb))
      (Int.mul_le_mul_of_nonneg_right (hx.2.1 a ha) bz)
  obtain ⟨a,ha,b,hb,rfl⟩ := both_mem h
  obtain ⟨az,plus⟩ := quadrant_ok hx hy ha
  obtain ⟨bz,minus⟩ := quadrant_ok (neg_ok hx) (neg_ok hy) hb
  rw [Int.neg_mul_neg] at minus
  rcases Int.le_total 0 x with nx|nx <;> rcases Int.le_total 0 y with ny|ny
  · have := plus nx ny; omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos nx ny; omega
  · have := Int.mul_nonpos_of_nonpos_of_nonneg nx ny; omega
  · have := minus (by omega) (by omega); omega

private def away (d : Domain) :=
  decide (0 < d.low.getD 0 ∨ d.high.getD 0 < 0) || d.excluded.contains 0

private theorem away_ok (hx : l.allows x) (h : away l = true) : x ≠ 0 := by
  simp only [away,Bool.or_eq_true,List.contains_iff,decide_eq_true_eq] at h
  rcases h with (a | b) | c
  · have := hx.1
    cases e : l.low <;> simp [e] at this a <;> omega
  · have := hx.2.1
    cases e : l.high <;> simp [e] at this b <;> omega
  · exact fun e => hx.2.2 (e.symm ▸ c)

private def product (same : Bool) (l r : Domain) : Domain :=
  let lo := (upper (neg l) r).map (-·)
  ⟨if same then some (max 0 (lo.getD 0)) else lo,upper l r,
   if away l && away r then [0] else []⟩

private theorem product_ok (hx : l.allows x) (hy : r.allows y) {same : Bool}
    (eq : same = true → x = y) : (product same l r).allows (x*y) := by
  have holes : x*y ∉ (product same l r).excluded := by
    simp only [product]
    split
    · next h =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      simp [Int.mul_eq_zero,away_ok hx a,away_ok hy b]
    · simp
  refine ⟨?_,fun _ => upper_ok hx hy,holes⟩
  have bound := @upper_ok _ _ _ _ (neg_ok hx) hy
  simp only [Int.neg_mul] at bound
  have sq (h : same = true) : 0 ≤ x*y := by
    rw [eq h,← Int.natAbs_mul_self]
    exact Int.natCast_nonneg _
  cases same <;> cases hi : upper (neg l) r <;>
    simp [product,hi] at bound sq ⊢ <;> omega

-- The inverse at a strictly positive sibling. A positive product
-- gives the largest quotient at the nearest possible divisor. For
-- a negative product use the farthest divisor, or -1 if unbounded.
private def divideHigh (d : Domain) (h : Int) :=
  if 0 ≤ h then h / max 1 (d.low.getD 1)
  else (d.high.map fun y => h / y).getD (-1)

private theorem divideHigh_ok (hy : r.allows y) (pos : 0 < y)
    {h} (ok : x*y ≤ h) : x ≤ divideHigh r h := by
  unfold divideHigh
  split
  · by_cases s : 0 ≤ x
    · have small : max 1 (r.low.getD 1) ≤ y := by
        have := hy.1
        cases e : r.low <;> simp [e] at this ⊢ <;> omega
      exact (Int.le_ediv_iff_mul_le (by omega)).mpr
        (Int.le_trans (Int.mul_le_mul_of_nonneg_left small s) ok)
    · have zero : 0 ≤ h / max 1 (r.low.getD 1) :=
        (Int.le_ediv_iff_mul_le (by omega)).mpr (by rw [Int.zero_mul]; omega)
      omega
  · have neg : x < 0 := by
      by_cases n : 0 ≤ x
      · have := Int.mul_nonneg n (Int.le_of_lt pos)
        omega
      · omega
    cases e : r.high with
    | none => simp; omega
    | some b =>
      have big := hy.2.1 b e
      exact (Int.le_ediv_iff_mul_le (by omega)).mpr
        (Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) big) ok)

private def divide (out d : Domain) : Domain :=
  ⟨out.low.map (fun z => -(divideHigh d (-z))),out.high.map (divideHigh d),[]⟩

variable {out : Domain}

private theorem divide_ok (hy : r.allows y) (pos : 0 < y)
    (ok : out.allows (x*y)) : (divide out r).allows x := by
  refine ⟨?_,?_,by simp [divide]⟩
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hv
    have lo := ok.1 z hz
    have := divideHigh_ok (x := -x) (h := -z) hy pos (by rw [Int.neg_mul]; omega)
    omega
  · intro v hv
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact divideHigh_ok hy pos (ok.2.1 z hz)

private def empty : Domain := ⟨some 1,some 0,[]⟩

private def factor (out d : Domain) : Domain :=
  if away out || away d then
    if nonneg d && nonneg (neg d) then empty
    else if nonneg d then divide out d
    else if nonneg (neg d) then divide (neg out) (neg d)
    else
      let cap := both (fun a b => max (-a) b) out.low out.high
      ⟨cap.map (-·),cap,[]⟩
  else ⟨none,none,[]⟩

private theorem factor_ok (hy : r.allows y) (ok : out.allows (x*y)) :
    (factor out r).allows x := by
  unfold factor
  split
  · rename_i nz
    have yn : y ≠ 0 := by
      rcases Bool.or_eq_true_iff.mp nz with n | n
      · exact fun e => away_ok ok n (by rw [e,Int.mul_zero])
      · exact away_ok hy n
    split
    · rename_i h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      have := nonneg_ok hy a
      have := nonneg_ok (neg_ok hy) b
      omega
    split
    · rename_i h
      exact divide_ok hy (by have := nonneg_ok hy h; omega) ok
    split
    · rename_i h
      exact divide_ok (neg_ok hy) (by have := nonneg_ok (neg_ok hy) h; omega)
        (by rw [Int.mul_neg]; exact neg_ok ok)
    have bound {z} (h : z ∈ both (fun a b => max (-a) b) out.low out.high) :
        -z ≤ x ∧ x ≤ z := by
      obtain ⟨a,ha,b,hb,rfl⟩ := both_mem h
      have lo := ok.1 a ha
      have hi := ok.2.1 b hb
      have abs : x.natAbs ≤ (x*y).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine ⟨?_,fun _ h => (bound h).2,by simp⟩
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact (bound hz).1
  · simp [Domain.allows]

-- Binary search in [lo,hi) gives the integer square-root endpoint.
private def root (n lo hi : Nat) : Nat :=
  if lo + 1 < hi then
    let m := (lo + hi) / 2
    if m*m ≤ n then root n m hi else root n lo m
  else lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem root_bound {n lo hi : Nat} (h : n < hi*hi) :
    n < (root n lo hi + 1)*(root n lo hi + 1) := by
  rw [root]
  split
  · dsimp only
    split
    · exact root_bound h
    · exact root_bound (by omega)
  · exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul (by omega) (by omega))
termination_by hi - lo
decreasing_by all_goals omega

private theorem root_low {n lo hi : Nat} (h : lo*lo ≤ n) :
    root n lo hi * root n lo hi ≤ n := by
  rw [root]
  split
  · dsimp only
    split
    · exact root_low (by assumption)
    · exact root_low h
  · exact h
termination_by hi - lo
decreasing_by all_goals omega

def radius (n : Int) : Int := root n.toNat 0 (n.toNat+1)

theorem radius_iff (x : Int) {n : Int} (pos : 0 ≤ n) :
    x*x ≤ n ↔ -radius n ≤ x ∧ x ≤ radius n := by
  have cap : n.toNat < (n.toNat+1)*(n.toNat+1) :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))
  rw [← Int.natAbs_mul_self]
  unfold radius
  constructor
  · intro bound
    have := Nat.mul_self_lt_mul_self_iff.mp
      (Nat.lt_of_le_of_lt (show x.natAbs*x.natAbs ≤ n.toNat by omega) (root_bound (lo:=0) cap))
    omega
  · intro bound
    have h : x.natAbs ≤ root n.toNat 0 (n.toNat+1) := by omega
    have := Nat.le_trans (Nat.mul_le_mul h h) (root_low (by simp))
    omega

private def squareInverse (out : Domain) : Domain :=
  match out.high with
  | none => ⟨none,none,[]⟩
  | some h =>
    let cap := radius h
    if h < 0 ∨ cap*cap < out.low.getD 0 then empty else ⟨some (-cap),some cap,[]⟩

private theorem squareInverse_ok (ok : out.allows (x*x)) : (squareInverse out).allows x := by
  unfold squareInverse
  split
  · simp [Domain.allows]
  rename_i h hh
  have high := ok.2.1 h hh
  have nonneg : 0 ≤ x*x := by rw [← Int.natAbs_mul_self]; omega
  have pos : 0 ≤ h := by omega
  have bound := (radius_iff x pos).mp high
  have lower : out.low.getD 0 ≤ x*x := by
    have := ok.1
    cases e : out.low <;> simp [e] at this ⊢
    · exact nonneg
    · exact this
  dsimp only
  split
  · have := Nat.mul_le_mul (show x.natAbs ≤ (radius h).natAbs by omega)
        (show x.natAbs ≤ (radius h).natAbs by omega)
    rw [← Int.natAbs_mul_self] at lower
    rename_i gap
    rw [← Int.natAbs_mul_self] at gap
    omega
  · simp [Domain.allows,bound]

#print axioms radius_iff

private def half (out : Domain) : Domain :=
  ⟨out.low.map (fun z => -((-z)/2)),out.high.map (fun z => z/2),[]⟩

private theorem half_ok (ok : out.allows (x+x)) : (half out).allows x := by
  obtain ⟨a,b,_⟩ := ok
  refine ⟨?_,?_,by simp [half]⟩
  · cases e : out.low <;> simp [half,e] at a ⊢ <;> omega
  · cases e : out.high <;> simp [half,e] at b ⊢ <;> omega

def image (op : Op) (same : Bool) (l r : Domain) : Domain :=
  match op with
  | .add => add l r
  | .sub => if same then ⟨some 0,some 0,[]⟩ else sub l r
  | .mul => product same l r

-- A nonzero product rules out zero in both operands even when the
-- sign of either factor is unknown. Another equation may depend on it.
private def operand (out d : Domain) :=
  if away out then {d with excluded := [0]} else d

private theorem operand_ok {d : Domain} (bound : d.allows x) (ok : out.allows (x*y)) :
    (operand out d).allows x := by
  unfold operand
  split
  · next h =>
    refine ⟨bound.1,bound.2.1,?_⟩
    simp only [List.mem_singleton]
    exact fun zero => away_ok ok h (by rw [zero,Int.zero_mul])
  · exact bound

def inverse (op : Op) (same : Bool) (out l r : Domain) : Domain × Domain :=
  match op with
  | .add => if same then (half out,half out) else (sub out r,sub out l)
  | .sub => (add out r,sub l out)
  | .mul =>
    if same then
      let d := operand out (squareInverse out)
      (d,d)
    else (operand out (factor out r),operand out (factor out l))

theorem image_ok (op : Op) (same : Bool) (hx : l.allows x) (hy : r.allows y)
    (eq : same = true → x = y) : (image op same l r).allows (op.eval x y) := by
  cases op with
  | add => exact add_ok hx hy
  | sub =>
    cases same
    · exact sub_ok hx hy
    · simp [image,eq rfl,Domain.allows,Op.eval]
  | mul => exact product_ok hx hy eq

theorem inverse_ok (op : Op) (same : Bool) (hx : l.allows x) (hy : r.allows y)
    (eq : same = true → x = y) {out : Domain} (ok : out.allows (op.eval x y)) :
    (inverse op same out l r).1.allows x ∧ (inverse op same out l r).2.allows y := by
  cases op <;> simp only [Op.eval] at ok
  · cases same
    · exact ⟨by simpa using sub_ok ok hy,by simpa [show x+y-x=y by omega] using sub_ok ok hx⟩
    · rw [eq rfl] at ok ⊢
      exact ⟨half_ok ok,half_ok ok⟩
  · cases same
    · have swapped : out.allows (y*x) := by rw [Int.mul_comm]; exact ok
      exact ⟨operand_ok (factor_ok hy ok) ok,operand_ok (factor_ok hx swapped) swapped⟩
    · rw [eq rfl] at ok ⊢
      have valid := operand_ok (squareInverse_ok ok) ok
      exact ⟨valid,valid⟩
  · exact ⟨by simpa using add_ok ok hy,by simpa [show x-(x-y)=y by omega] using sub_ok hx ok⟩

-- When the other operand is a point, its nearest and farthest
-- positive divisors agree. The quotient then loses no integer.
private def withinBounds (d : Domain) (x : Int) :=
  (∀ l ∈ d.low, l ≤ x) ∧ (∀ h ∈ d.high, x ≤ h)

private theorem divide_point {k : Int} (pos : 0 < k) (d : Domain) (x : Int) :
    withinBounds (divide d ⟨some k,some k,[]⟩) x ↔ withinBounds d (k*x) := by
  let p : Domain := ⟨some k,some k,[]⟩
  have value (z : Int) : divideHigh p z = z / k := by
    simp [divideHigh,p,show max 1 k = k by omega]
  have hi (z : Int) : x ≤ divideHigh p z ↔ k*x ≤ z := by
    rw [value,Int.le_ediv_iff_mul_le pos,Int.mul_comm]
  have lo (z : Int) : -(divideHigh p (-z)) ≤ x ↔ z ≤ k*x := by
    have h := Int.le_ediv_iff_mul_le (a := -x) (b := -z) pos
    rw [Int.neg_mul,Int.mul_comm x] at h
    rw [value]
    omega
  change withinBounds (divide d p) x ↔ _
  cases l : d.low <;> cases h : d.high <;>
    simp [withinBounds,divide,l,h,hi,lo]

theorem inverse_scale (k x : Int) (low high : Option Int) :
    let d := (inverse .mul false ⟨low,high,[]⟩ ⟨some k,some k,[]⟩ ⟨none,none,[]⟩).2
    (∀ l ∈ d.low, l ≤ x) ∧ (∀ h ∈ d.high, x ≤ h) ↔
      (∀ l ∈ low, l ≤ k*x) ∧ (∀ h ∈ high, k*x ≤ h) := by
  let out : Domain := ⟨low,high,[]⟩
  let p : Domain := ⟨some k,some k,[]⟩
  change withinBounds (operand out (factor out p)) x ↔ withinBounds out (k*x)
  have strip (d : Domain) : withinBounds (operand out d) x = withinBounds d x := by
    unfold operand
    split <;> rfl
  rw [strip]
  by_cases pos : 0 < k
  · have eq : factor out p = divide out p := by
      simp [factor,p,away,nonneg,neg,pos,show 0 ≤ k by omega,show ¬k ≤ 0 by omega]
    rw [eq]
    exact divide_point pos out x
  by_cases negk : k < 0
  · have eq : factor out p = divide (neg out) ⟨some (-k),some (-k),[]⟩ := by
      simp [factor,p,away,nonneg,neg,negk,show ¬0 ≤ k by omega,show k ≤ 0 by omega]
    rw [eq,divide_point (by omega),Int.neg_mul]
    cases low <;> cases high <;> simp [out,neg,withinBounds] <;> omega
  obtain rfl : k = 0 := by omega
  cases low <;> cases high <;>
    simp [out,p,withinBounds,factor,away,nonneg,neg,empty] <;> split <;> simp <;> omega

#print axioms inverse_scale
#print axioms image_ok
#print axioms inverse_ok
end No.ScalarBounds
