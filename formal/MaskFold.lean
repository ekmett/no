import Std

/- Keep a bounded rectangle of residue pairs. A fold projects both
   inputs to half the period. The product is lifted by repetition.
   Every smaller support can only keep or refine the chosen period. -/
namespace No.MaskFold

def active (q : Nat) (xs : List Nat) :=
  (List.range q).filter fun r => xs.any fun x => x % q == r

def work (q : Nat) (xs ys : List Nat) := (active q xs).length * (active q ys).length

def choose (cap : Nat) (xs ys : List Nat) (q : Nat) : Nat :=
  if 1 < q ∧ q%2 = 0 ∧ cap < work q xs ys then choose cap xs ys (q/2) else q
termination_by q
decreasing_by omega

def product (m cap : Nat) (xs ys : List Nat) : Nat → Bool :=
  let q := choose cap xs ys m
  let lhs := active q xs
  let rhs := active q ys
  fun z => lhs.any fun i => rhs.any fun j => (i*j)%q == z%q

variable {xs ys as bs : List Nat} {q m cap r z : Nat}

theorem mem (pos : 0 < q) : r ∈ active q xs ↔ ∃ i ∈ xs, i%q = r := by
  simp [active]
  rintro i h rfl
  exact Nat.mod_lt _ pos

-- Folding the upper half onto the lower half takes their bitwise union.
theorem half (xs : List Nat) (low : r < q) :
    r ∈ active q xs ↔ r ∈ active (2*q) xs ∨ r+q ∈ active (2*q) xs := by
  have pos : 0 < q := by omega
  rw [mem pos,mem (by omega : 0 < 2*q),mem (by omega : 0 < 2*q)]
  have small (x : Nat) : x%(2*q)%q = x%q := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  constructor
  · rintro ⟨x,h,rfl⟩
    have bound := Nat.mod_lt x (by omega : 0 < 2*q)
    by_cases below : x%(2*q) < q
    · exact Or.inl ⟨x,h,(Nat.mod_eq_of_lt below).symm.trans (small x)⟩
    · have eq := small x
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt below),Nat.mod_eq_of_lt (by omega)] at eq
      exact Or.inr ⟨x,h,by omega⟩
  · rintro (⟨x,h,hx⟩|⟨x,h,hx⟩)
    · exact ⟨x,h,by rw [← small,hx,Nat.mod_eq_of_lt low]⟩
    · exact ⟨x,h,by rw [← small,hx,Nat.add_mod_right,Nat.mod_eq_of_lt low]⟩

theorem filter_count {p q : Nat → Bool} (sub : ∀ i, p i = true → q i = true)
    (rs : List Nat) : (rs.filter p).length ≤ (rs.filter q).length := by
  induction rs with
  | nil => simp
  | cons i rs ih =>
    simp only [List.filter_cons]
    split
    · next h => rw [if_pos (sub i h)]; simp only [List.length_cons]; omega
    · split
      · rw [List.length_cons]; omega
      · exact ih

private theorem count (q : Nat) (left : xs ⊆ ys) :
    (active q xs).length ≤ (active q ys).length := by
  apply filter_count
  intro i h
  obtain ⟨x,m,ok⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨x,left m,ok⟩

private theorem div_two (h : q % 2 = 0) : q/2 ∣ q := ⟨2,by omega⟩

theorem divisor (cap : Nat) (xs ys : List Nat) (m : Nat) : choose cap xs ys m ∣ m := by
  fun_induction choose cap xs ys m
  · next h ih => exact Nat.dvd_trans ih (div_two h.2.1)
  · exact Nat.dvd_refl _

theorem bounded (pos : 0 < cap) (xs ys : List Nat) (k : Nat) :
    work (choose cap xs ys (2^k)) xs ys ≤ cap := by
  induction k with
  | zero =>
    have one (xs : List Nat) : (active 1 xs).length ≤ 1 := by
      simpa using List.length_filter_le (fun r => xs.any fun x => x%1 == r) (List.range 1)
    rw [Nat.pow_zero,choose,if_neg (by omega)]
    exact Nat.le_trans (Nat.mul_le_mul (one xs) (one ys)) (by omega)
  | succ k ih =>
    have full := Nat.two_pow_pos k
    rw [Nat.pow_succ,choose]
    split
    · simpa only [Nat.mul_div_cancel _ (by decide : 0 < 2)] using ih
    · omega

theorem refines (l : xs ⊆ as) (r : ys ⊆ bs) (cap m : Nat) :
    choose cap as bs m ∣ choose cap xs ys m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have cost : work m xs ys ≤ work m as bs := Nat.mul_le_mul (count m l) (count m r)
    rw [choose.eq_1 cap as bs m,choose.eq_1 cap xs ys m]
    split
    · next h =>
      split
      · exact ih _ (by omega)
      · exact Nat.dvd_trans (divisor ..) (div_two h.2.1)
    · split
      · omega
      · exact Nat.dvd_refl _

theorem spec (pos : 0 < m) (cap : Nat) (xs ys : List Nat) (z : Nat) :
    product m cap xs ys z = true ↔
      ∃ x ∈ xs, ∃ y ∈ ys, (x*y) % choose cap xs ys m = z % choose cap xs ys m := by
  have positive := Nat.pos_of_dvd_of_pos (divisor cap xs ys m) pos
  simp only [product,List.any_eq_true,beq_iff_eq,mem positive]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ok⟩
    exact ⟨x,hx,y,hy,by rwa [← Nat.mul_mod] at ok⟩
  · rintro ⟨x,hx,y,hy,ok⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,by rwa [← Nat.mul_mod]⟩

private theorem restrict {x y i j : Nat} (divides : i ∣ j) (same : x%j = y%j) :
    x%i = y%i := by rw [← Nat.mod_mod_of_dvd x divides,same,Nat.mod_mod_of_dvd _ divides]

theorem sound (pos : 0 < m) (cap : Nat) {x y : Nat}
    (left : x ∈ xs) (right : y ∈ ys) (same : (x*y)%m = z%m) :
    product m cap xs ys z = true :=
  (spec pos ..).mpr ⟨x,left,y,right,restrict (divisor ..) same⟩

theorem monotone (pos : 0 < m) (l : xs ⊆ as) (r : ys ⊆ bs)
    (hit : product m cap xs ys z = true) : product m cap as bs z = true := by
  obtain ⟨x,a,y,b,eq⟩ := (spec pos ..).mp hit
  exact (spec pos ..).mpr ⟨x,l a,y,r b,restrict (refines l r ..) eq⟩

-- Repeating the final bit block preserves exactly the classes tested.
theorem lift (pos : 0 < m) (cap : Nat) (xs ys : List Nat) (z : Nat) :
    product m cap xs ys (z + choose cap xs ys m) = product m cap xs ys z := by
  apply Bool.eq_iff_iff.mpr
  rw [spec pos,spec pos,Nat.add_mod_right]

-- A full pair of folded masks needs no further work. Even if the
-- selected period is smaller, its product still contains every class.
theorem full (pos : 0 < m) (current : 0 < q)
    (divides : choose cap xs ys m ∣ q)
    (l : ∀ i < q, i ∈ active q xs) (r : ∀ i < q, i ∈ active q ys) (z : Nat) :
    product m cap xs ys z = true := by
  obtain ⟨x,hx,eqx⟩ := (mem current).mp (l _ (Nat.mod_lt z current))
  obtain ⟨y,hy,eqy⟩ := (mem current).mp (r _ (Nat.mod_lt 1 current))
  have eq : (x*y)%q = z%q := by
    rw [Nat.mul_mod,eqx,eqy,← Nat.mul_mod,Nat.mul_one]
  exact (spec pos ..).mpr ⟨x,hx,y,hy,restrict divides eq⟩

#print axioms full
#print axioms lift
#print axioms half
#print axioms bounded
#print axioms divisor
#print axioms refines
#print axioms spec
#print axioms sound
#print axioms monotone
end No.MaskFold
