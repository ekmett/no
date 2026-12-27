import Borrow

/- The interleaved four-word routine. Each round adds one multiplicand row
   and cancels the low word, so the accumulator never outgrows four words.
   Every machine operation is reduced modulo its word size here. The proof
   shows that none of these reductions discards anything. -/
namespace No.Interleaved
open Montgomery Limbs

structure Words where
  (a b c d : Nat)

def Words.list (w : Words) : List Nat := [w.a, w.b, w.c, w.d]

/-- The u128 multiply-add, split into its low and high words. -/
def mac (x y z c : Nat) : Nat × Nat :=
  let v := (x + y*z + c) % 2^128
  (v % 2^64, v / 2^64 % 2^64)

/-- One iteration for a modulus with words 1, 0, q2, q3. -/
def round (y : Words) (q2 q3 x : Nat) (t : Words) : Words :=
  let p0 := mac t.a x y.a 0
  let p1 := mac t.b x y.b p0.2
  let p2 := mac t.c x y.c p1.2
  let p3 := mac t.d x y.d p2.2
  let m := (2^64 - p0.1) % 2^64
  let s := p1.1 + (if p0.1 = 0 then 0 else 1)
  let r1 := mac p2.1 m q2 (s / 2^64)
  let r2 := mac p3.1 m q3 r1.2
  ⟨s % 2^64, r1.1, r2.1, (p3.2 + r2.2) % 2^64⟩

def rounds (x y : Words) (q2 q3 : Nat) : Words :=
  round y q2 q3 x.d (round y q2 q3 x.c (round y q2 q3 x.b (round y q2 q3 x.a ⟨0,0,0,0⟩)))

def multiply (x y : Words) (q2 q3 : Nat) : List Nat :=
  Borrow.finish limb (rounds x y q2 q3).list [1,0,q2,q3]

def Words.nat (w : Words) : Nat := w.a + 2^64*w.b + 2^128*w.c + 2^192*w.d

def Words.Ok (w : Words) : Prop := w.a < 2^64 ∧ w.b < 2^64 ∧ w.c < 2^64 ∧ w.d < 2^64

theorem mac_exact {x y z c : Nat} (hx : x < 2^64) (hy : y < 2^64) (hz : z < 2^64)
    (hc : c < 2^64) :
    (mac x y z c).1 < 2^64 ∧ (mac x y z c).2 < 2^64 ∧
      (mac x y z c).1 + 2^64*(mac x y z c).2 = x + y*z + c := by
  have cap := Nat.mul_le_mul (by omega : y ≤ 2^64-1) (by omega : z ≤ 2^64-1)
  simp only [mac]
  generalize y*z = p at *
  omega

theorem spread (x : Nat) (w : Words) :
    x*w.nat = x*w.a + 2^64*(x*w.b) + 2^128*(x*w.c) + 2^192*(x*w.d) := by
  simp only [Words.nat, Nat.mul_add, Nat.mul_left_comm x]

private theorem cancels {a : Nat} (h : a < 2^64) :
    a + (2^64 - a) % 2^64 = 2^64*(if a = 0 then 0 else 1) := by
  split <;> omega

/-- Telescoping the carries of one round. Lower-case letters are words. -/
private theorem telescope {t0 t1 t2 t3 p0 p1 p2 p3 c0 c1 c2 c3 : Nat}
    {x0 x1 x2 x3 m m2 m3 f s u r1 r2 d1 d2 : Nat}
    (e0 : p0 + 2^64*c0 = t0 + x0 + 0) (e1 : p1 + 2^64*c1 = t1 + x1 + c0)
    (e2 : p2 + 2^64*c2 = t2 + x2 + c1) (e3 : p3 + 2^64*c3 = t3 + x3 + c2)
    (clear : p0 + m = 2^64*f) (e : s + 2^64*u = p1 + f)
    (e4 : r1 + 2^64*d1 = p2 + m2 + u) (e5 : r2 + 2^64*d2 = p3 + m3 + d1) :
    (s + 2^64*r1 + 2^128*r2 + 2^192*(c3+d2)) * 2^64 =
      (t0 + 2^64*t1 + 2^128*t2 + 2^192*t3) +
      (x0 + 2^64*x1 + 2^128*x2 + 2^192*x3) + (m + 2^128*m2 + 2^192*m3) := by
  omega

private theorem capped {t X M q x m n : Nat} (hx : x < 2^64) (hm : m < 2^64)
    (hX : X ≤ x*q) (hM : M = m*q) (small : t < 2*q)
    (eq : n*2^64 = t + X + M) : n < 2*q := by
  have a := Nat.mul_le_mul_right q (by omega : x ≤ 2^64-1)
  have b := Nat.mul_le_mul_right q (by omega : m ≤ 2^64-1)
  generalize x*q = xq at *
  generalize m*q = mq at *
  omega

/-- A round is exact division by the word base, and preserves t < 2q. -/
theorem round_exact {y t : Words} {q2 q3 x : Nat} (hy : y.Ok) (ht : t.Ok)
    (h2 : q2 < 2^64) (h3 : q3 < 2^64) (hx : x < 2^64)
    (less : y.nat < (Words.mk 1 0 q2 q3).nat)
    (slack : 2*(Words.mk 1 0 q2 q3).nat < 2^256)
    (small : t.nat < 2*(Words.mk 1 0 q2 q3).nat) :
    (round y q2 q3 x t).Ok ∧
    (round y q2 q3 x t).nat < 2*(Words.mk 1 0 q2 q3).nat ∧
    ∃ m, (round y q2 q3 x t).nat * 2^64 = t.nat + x*y.nat + m*(Words.mk 1 0 q2 q3).nat := by
  obtain ⟨y0,y1,y2,y3⟩ := hy
  obtain ⟨t0,t1,t2,t3⟩ := ht
  have e0 := mac_exact t0 hx y0 (by decide : 0 < 2^64)
  have e1 := mac_exact t1 hx y1 e0.2.1
  have e2 := mac_exact t2 hx y2 e1.2.1
  have e3 := mac_exact t3 hx y3 e2.2.1
  simp only [round]
  generalize mac t.a x y.a 0 = p0 at *
  generalize mac t.b x y.b p0.2 = p1 at *
  generalize mac t.c x y.c p1.2 = p2 at *
  generalize mac t.d x y.d p2.2 = p3 at *
  have hm : (2^64 - p0.1) % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  have clear := cancels e0.1
  have bit : (if p0.1 = 0 then 0 else 1) ≤ 1 := by split <;> decide
  generalize (2^64 - p0.1) % 2^64 = m at *
  generalize (if p0.1 = 0 then 0 else 1) = f at *
  have hs : (p1.1 + f) / 2^64 < 2^64 := by
    have := e1.1
    clear e0 e1 e2 e3 less slack small clear
    omega
  have e4 := mac_exact e2.1 hm h2 hs
  have e5 := mac_exact e3.1 hm h3 e4.2.1
  generalize mac p2.1 m q2 ((p1.1 + f) / 2^64) = r1 at *
  generalize mac p3.1 m q3 r1.2 = r2 at *
  have total := telescope e0.2.2 e1.2.2 e2.2.2 e3.2.2 clear
    (Nat.mod_add_div (p1.1+f) (2^64)) e4.2.2 e5.2.2
  have row := spread x y
  have fix : m*(Words.mk 1 0 q2 q3).nat = m + 2^128*(m*q2) + 2^192*(m*q3) := by
    rw [spread, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  rw [← row, ← fix] at total
  have bound := capped hx hm (Nat.mul_le_mul_left x (Nat.le_of_lt less)) rfl small total
  have top : p3.2 + r2.2 < 2^64 := by
    clear e0 e1 e2 e3 e4 e5 row fix total clear
    omega
  rw [Nat.mod_eq_of_lt top]
  exact ⟨⟨Nat.mod_lt _ (by decide), e4.1, e5.1, top⟩, bound, m, total⟩

theorem value_list (w : Words) : value limb w.list = w.nat := by
  simp only [Words.list, value, Words.nat, limb]
  omega

theorem valid_list {w : Words} (h : w.Ok) : Valid limb w.list := by
  obtain ⟨a,b,c,d⟩ := h
  simp [Words.list, Valid, limb, a, b, c, d]

/-- Four rounds divide the full product, plus a multiple of q, by 2^256. -/
theorem rounds_exact {x y : Words} {q2 q3 : Nat} (hx : x.Ok) (hy : y.Ok)
    (h2 : q2 < 2^64) (h3 : q3 < 2^64)
    (less : y.nat < (Words.mk 1 0 q2 q3).nat)
    (slack : 2*(Words.mk 1 0 q2 q3).nat < 2^256) :
    (rounds x y q2 q3).Ok ∧ (rounds x y q2 q3).nat < 2*(Words.mk 1 0 q2 q3).nat ∧
    ∃ m, (rounds x y q2 q3).nat * 2^256 = x.nat*y.nat + m*(Words.mk 1 0 q2 q3).nat := by
  obtain ⟨xa,xb,xc,xd⟩ := hx
  have zero : (Words.mk 0 0 0 0).Ok := by simp [Words.Ok]
  obtain ⟨o1,s1,m1,e1⟩ := round_exact (t:=⟨0,0,0,0⟩) hy zero h2 h3 xa less slack
    (by simp only [Words.nat]; omega)
  obtain ⟨o2,s2,m2,e2⟩ := round_exact hy o1 h2 h3 xb less slack s1
  obtain ⟨o3,s3,m3,e3⟩ := round_exact hy o2 h2 h3 xc less slack s2
  obtain ⟨o4,s4,m4,e4⟩ := round_exact hy o3 h2 h3 xd less slack s3
  refine ⟨o4,s4,m1+2^64*m2+2^128*m3+2^192*m4,?_⟩
  have z : (Words.mk 0 0 0 0).nat = 0 := rfl
  rw [z] at e1
  change (round y q2 q3 x.d _).nat * _ = _
  rw [show x.nat = x.a + 2^64*x.b + 2^128*x.c + 2^192*x.d from rfl]
  simp only [Nat.add_mul, Nat.mul_assoc]
  omega

/-- For every raw multiplicand and reduced multiplier, the interleaved
    routine returns the same words as the nine-word routine it replaces. -/
theorem agrees {x y : Words} {q2 q3 : Nat} (hx : x.Ok) (hy : y.Ok)
    (h2 : q2 < 2^64) (h3 : q3 < 2^64)
    (less : y.nat < (Words.mk 1 0 q2 q3).nat)
    (slack : 2*(Words.mk 1 0 q2 q3).nat < 2^256) :
    Borrow.multiply limb x.list y.list [1,0,q2,q3] = some (multiply x y q2 q3) := by
  have hq : (Words.mk 1 0 q2 q3).Ok := ⟨(by decide : 1 < 2^64), (by decide : 0 < 2^64), h2, h3⟩
  have vq : value limb [1,0,q2,q3] = (Words.mk 1 0 q2 q3).nat := value_list ⟨1,0,q2,q3⟩
  have okq : Valid limb [1,0,q2,q3] := valid_list hq
  have low : value limb [1,0,q2,q3] % limb = 1 := low_word limb (by decide)
  obtain ⟨old,ran,len,ok,bound,eq⟩ := Borrow.result limb (by decide) low
    (xs:=x.list) (ys:=y.list) rfl rfl rfl (valid_list hx) okq
    (by rw [value_list,vq]; exact less) (by rw [vq]; exact slack)
  obtain ⟨o,s,m,e⟩ := rounds_exact hx hy h2 h3 less slack
  have okr := valid_list o
  have pick := (Borrow.comparison limb (by decide) okr okq rfl).2
  have sound := Borrow.exact limb (by decide) okr okq rfl (by decide : 0 ≤ 1)
  have can := single_subtraction s
  rw [ran]
  congr 1
  have okn : Valid limb (multiply x y q2 q3) := by
    simp only [multiply, Borrow.finish]
    split
    · exact okr
    · exact sound.1
  have lenn : (multiply x y q2 q3).length = 4 := by
    simp only [multiply, Borrow.finish]
    split
    · rfl
    · exact sound.2.1
  have val : value limb (multiply x y q2 q3) =
      canonical (Words.mk 1 0 q2 q3).nat (rounds x y q2 q3).nat := by
    rw [← vq, ← value_list, ← pick]
    simp only [multiply, Borrow.finish]
    split <;> rfl
  apply unique ok okn (len.trans lenn.symm)
  rw [vq] at bound eq low
  apply unscale (b:=limb) (n:=4) low bound (by rw [val]; exact can.1)
  rw [eq, val, can.2, Nat.mod_mul_mod, value_list, value_list,
    show limb^4 = 2^256 by decide, e, Nat.add_mul_mod_self_right]
where
  unique {xs ys : List Nat} (hx : Valid limb xs) (hy : Valid limb ys)
      (len : xs.length = ys.length) (eq : value limb xs = value limb ys) : xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons a xs ih =>
      cases ys with
      | nil => simp at len
      | cons b ys =>
        obtain ⟨ha,hx⟩ := (Limbs.cons limb).mp hx
        obtain ⟨hb,hy⟩ := (Limbs.cons limb).mp hy
        simp only [value, limb] at eq ha hb
        have h : a = b := by omega
        have t : value (2^64) xs = value (2^64) ys := by omega
        rw [h, ih hx hy (by simpa using len) t]

/-- The new routine returns a reduced Montgomery product for every input. -/
theorem result {x y : Words} {q2 q3 : Nat} (hx : x.Ok) (hy : y.Ok)
    (h2 : q2 < 2^64) (h3 : q3 < 2^64)
    (less : y.nat < (Words.mk 1 0 q2 q3).nat)
    (slack : 2*(Words.mk 1 0 q2 q3).nat < 2^256) :
    let q := (Words.mk 1 0 q2 q3).nat
    let out := value limb (multiply x y q2 q3)
    out < q ∧ out*2^256 % q = x.nat*y.nat % q := by
  have hq : (Words.mk 1 0 q2 q3).Ok := ⟨(by decide : 1 < 2^64), (by decide : 0 < 2^64), h2, h3⟩
  have vq : value limb [1,0,q2,q3] = (Words.mk 1 0 q2 q3).nat := value_list ⟨1,0,q2,q3⟩
  obtain ⟨old,ran,_,_,bound,eq⟩ := Borrow.result limb (by decide) (low_word limb (by decide))
    (xs:=x.list) (ys:=y.list) rfl rfl rfl (valid_list hx) (valid_list hq)
    (by rw [value_list,vq]; exact less) (by rw [vq]; exact slack)
  rw [agrees hx hy h2 h3 less slack] at ran
  cases ran
  rw [vq] at bound eq
  rw [value_list, value_list] at eq
  exact ⟨bound, eq⟩

#print axioms result
#print axioms mac_exact
#print axioms round_exact
#print axioms rounds_exact
#print axioms agrees
end No.Interleaved
