import Limbs

/- Schoolbook products in numbers/src. A fixed word rejects every
   contribution beyond the last limb. The variable-width path owns
   one fresh carry position at the end of each row. -/
namespace No.ProductRows
open Limbs

-- The two source vectors each occupy fewer than 2^(bits-1) bytes.
-- Their length sum and every computed index fit in usize on either
-- host. Successful allocation of that many output limbs is separate.
theorem positions {bits m n : Nat} (host : bits = 32 ∨ bits = 64)
    (left : 4*m < 2^(bits-1)) (right : 4*n < 2^(bits-1)) :
    m+n < 2^bits ∧ ∀ i < m, i+n < m+n ∧ ∀ j < n, i+j < i+n := by
  exact ⟨by rcases host with rfl|rfl <;> omega,fun i hi => ⟨by omega,fun j hj => by omega⟩⟩

def column (w x y t c : Nat) :=
  let extend := BitVec.ofNat (w+w)
  let wide := extend x * extend y + extend t + extend c
  ((BitVec.ofNat w wide.toNat).toNat,(wide >>> w).toNat)

private theorem bound {b x y t c : Nat} (hx : x < b) (hy : y < b)
    (ht : t < b) (hc : c < b) : x*y+t+c < b*b := by
  cases b with
  | zero => omega
  | succ k =>
    have high := Nat.mul_le_mul (show x ≤ k by omega) (show y ≤ k by omega)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

variable {w x y t c : Nat}

theorem column_ok (hx : x < 2^w) (hy : y < 2^w) (ht : t < 2^w) (hc : c < 2^w) :
    column w x y t c = ((x*y+t+c)%2^w,(x*y+t+c)/2^w) ∧
    x*y+t+c < 2^(w+w) ∧ (x*y+t+c)/2^w < 2^w := by
  have safe : x*y+t+c < 2^(w+w) := by rw [Nat.pow_add];exact bound hx hy ht hc
  have high := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (bound hx hy ht hc)
  refine ⟨?_,safe,high⟩
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right w w)
  let extend := BitVec.ofNat (w+w)
  have cast {n : Nat} (ok : n < 2^w) : (extend n).toNat = n :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ok small)
  let total := extend x * extend y + extend t + extend c
  have exact : total.toNat = x*y+t+c := by
    unfold total
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,
      cast hx,cast hy,cast ht,cast hc,Nat.mod_eq_of_lt (by omega : x*y < 2^(w+w)),
      Nat.mod_eq_of_lt (by omega : x*y+t < 2^(w+w)),Nat.mod_eq_of_lt safe]
  change ((BitVec.ofNat w total.toNat).toNat,(total >>> w).toNat) = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,exact]
  rfl

-- The unprocessed suffix of the old result is zero once the
-- multiplier runs out. Writing the final carry there is exact.
def row (w x : Nat) : List Nat → List Nat → Nat → Option (List Nat)
  | [],ys,c => if c ≠ 0 ∨ (x ≠ 0 ∧ ys.any (· != 0)) then none else some []
  | _::ts,[],c => some (c::ts)
  | t::ts,y::ys,c =>
    let (d,next) := column w x y t c
    (row w x ts ys next).map (d :: ·)

def Result (b n v : Nat) : Option (List Nat) → Prop
  | none => b^n ≤ v
  | some ds => ds.length = n ∧ Valid b ds ∧ value b ds = v

variable {b n v : Nat} {ts xs ys : List Nat}

private theorem shift {out} (low : t < b) (ok : Result b n v out) :
    Result b (n+1) (t+b*v) (out.map (t :: ·)) := by
  cases out with
  | none =>
    change b^n ≤ v at ok
    change b^(n+1) ≤ _
    rw [Nat.pow_succ,Nat.mul_comm _ b]
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left b ok)
  | some ds =>
    obtain ⟨size,valid,same⟩ := ok
    exact ⟨by simp [size],(cons b).mpr ⟨low,valid⟩,by rw [value,same]⟩

private theorem nonzero (pos : 0 < b) :
    ys.any (· != 0) = true ↔ value b ys ≠ 0 := by
  induction ys with
  | nil => simp [value]
  | cons y ys ih =>
    simp [value,ih,Nat.add_eq_zero,Nat.mul_eq_zero,Nat.ne_of_gt pos];omega

private theorem drop (low : t+b*v < b^(n+1)) : v < b^n := by
  rw [Nat.pow_succ,Nat.mul_comm _ b] at low
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ t) low)

theorem row_ok (hx : x < 2^w) (ht : Valid (2^w) ts) (hy : Valid (2^w) ys)
    (hc : c < 2^w) (fresh : value (2^w) ts < (2^w)^ys.length) :
    Result (2^w) ts.length (value (2^w) ts + x*value (2^w) ys + c) (row w x ts ys c) := by
  have pos := Nat.two_pow_pos w
  induction ts generalizing ys c with
  | nil =>
    simp only [row,nonzero pos]
    by_cases zero : x*value (2^w) ys = 0
    · have skip : ¬(x ≠ 0 ∧ value (2^w) ys ≠ 0) := by
        rcases Nat.mul_eq_zero.mp zero with eq|eq <;> simp [eq]
      by_cases clear : c = 0
      · simp [skip,clear,zero,Result,Valid,value]
      · simp [skip,clear,zero,Result,value];omega
    · have pair : x ≠ 0 ∧ value (2^w) ys ≠ 0 := by simpa [Nat.mul_eq_zero] using zero
      simp [pair,Result,value];omega
  | cons t ts ih =>
    obtain ⟨low,tail⟩ := (cons _).mp ht
    cases ys with
    | nil =>
      have empty : t + 2^w*value (2^w) ts = 0 := by
        simpa [List.length_nil,Nat.pow_zero,Nat.lt_one_iff,value] using fresh
      rw [row,Result]
      exact ⟨rfl,(cons _).mpr ⟨hc,tail⟩,by simp only [value];omega⟩
    | cons y ys =>
      obtain ⟨ly,ry⟩ := (cons _).mp hy
      obtain ⟨same,_,high⟩ := column_ok hx ly low hc
      let u := x*y+t+c
      have next := ih tail ry high (drop fresh)
      rw [row,same,List.length_cons]
      have exact : value (2^w) (t::ts) + x*value (2^w) (y::ys) + c =
          u%2^w + 2^w*(value (2^w) ts + x*value (2^w) ys + u/2^w) := by
        rw [Nat.mul_add (2^w) _ (u/2^w),Nat.add_left_comm,Nat.mod_add_div,value,value,
            Nat.mul_add x,Nat.mul_left_comm x (2^w),Nat.mul_add]
        unfold u
        ac_rfl
      rw [exact]
      exact shift (Nat.mod_lt u pos) next

-- The inline loop skips zero rows. The unrestricted loop visits all
-- rows and writes the final carry even when it is zero.
private def update (skip : Bool) (w x : Nat) (ts ys : List Nat) :=
  if skip && x == 0 then some ts else row w x ts ys 0

def rows (skip : Bool) (w : Nat) (ys : List Nat) : List Nat → List Nat → Option (List Nat)
  | [],ts => some ts
  | x::xs,ts =>
    match update skip w x ts ys with
    | some (d::ds) => (rows skip w ys xs ds).map (d :: ·)
    | _ => none

private theorem updated (skip : Bool) (hx : x < 2^w)
    (ht : Valid (2^w) ts) (hy : Valid (2^w) ys)
    (fresh : value (2^w) ts < (2^w)^ys.length) :
    Result (2^w) ts.length (value (2^w) ts + x*value (2^w) ys) (update skip w x ts ys) := by
  rw [update]
  split
  · next zero =>
    simp only [Bool.and_eq_true,beq_iff_eq] at zero
    exact ⟨rfl,ht,by simp [zero.2]⟩
  · exact row_ok hx ht hy (Nat.two_pow_pos w) fresh

private theorem room (hx : x < b) (ht : value b ts < b^ys.length) (hy : Valid b ys) :
    value b ts + x*value b ys < b^(ys.length+1) := by
  have more := Nat.add_lt_add_of_lt_of_le ht (Nat.mul_le_mul_left x (Nat.le_of_lt (fits b hy)))
  rw [Nat.add_comm (b^ys.length),← Nat.succ_mul] at more
  rw [Nat.pow_succ,Nat.mul_comm _ b]
  exact Nat.lt_of_lt_of_le more (Nat.mul_le_mul_right _ hx)

theorem rows_ok (skip : Bool) (hx : Valid (2^w) xs) (hy : Valid (2^w) ys)
    (ht : Valid (2^w) ts) (space : xs.length ≤ ts.length)
    (fresh : value (2^w) ts < (2^w)^ys.length) :
    Result (2^w) ts.length (value (2^w) ts + value (2^w) xs * value (2^w) ys)
      (rows skip w ys xs ts) := by
  induction xs generalizing ts with
  | nil => exact ⟨rfl,ht,by simp [value]⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := (cons _).mp hx
    have next := updated skip head ht hy fresh
    rw [rows,value,Nat.add_mul,Nat.mul_assoc,← Nat.add_assoc]
    cases step : update skip w x ts ys with
    | none =>
      rw [step,Result] at next
      exact Nat.le_add_right_of_le next
    | some ds =>
      rw [step,Result] at next
      obtain ⟨len,valid,eq⟩ := next
      cases ds with
      | nil => simp at len space;omega
      | cons d ds =>
        obtain ⟨lo,ok⟩ := (cons _).mp valid
        have high := room head fresh hy
        rw [← eq,value] at high
        have advance := ih tail ok (by simp at len space;omega) (drop high)
        rw [← eq,value,Nat.add_assoc,← Nat.mul_add,← len,List.length_cons]
        exact shift lo advance

def product (skip : Bool) (w n : Nat) (xs ys : List Nat) :=
  rows skip w ys xs (List.replicate n 0)

theorem product_ok (skip : Bool) (hx : Valid (2^w) xs) (hy : Valid (2^w) ys)
    (space : xs.length ≤ n) :
    Result (2^w) n (value (2^w) xs * value (2^w) ys) (product skip w n xs ys) := by
  obtain ⟨zero,meaning⟩ := zeroes (2^w) (Nat.two_pow_pos w) n
  simpa only [product,List.length_replicate,meaning,Nat.zero_add] using
    rows_ok skip hx hy zero (by simpa using space)
      (by rw [meaning];exact Nat.pow_pos (Nat.two_pow_pos _))

theorem unrestricted (hx : Valid (2^w) xs) (hy : Valid (2^w) ys) :
    ∃ out, product false w (xs.length + ys.length) xs ys = some out ∧
      out.length = xs.length + ys.length ∧ Valid (2^w) out ∧
      value (2^w) out = value (2^w) xs * value (2^w) ys := by
  have ok := product_ok false hx hy (Nat.le_add_right _ ys.length)
  cases made : product false w (xs.length + ys.length) xs ys with
  | some out =>
    rw [made,Result] at ok
    exact ⟨out,rfl,ok⟩
  | none =>
    rw [made,Result,Nat.pow_add] at ok
    have small := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (value (2^w) ys) (Nat.le_of_lt (fits _ hx)))
      (Nat.mul_lt_mul_of_pos_left (fits _ hy) (Nat.pow_pos (Nat.two_pow_pos _)))
    exact (Nat.not_lt_of_ge ok small).elim

#print axioms positions
#print axioms column_ok
#print axioms row_ok
#print axioms product_ok
#print axioms unrestricted
end No.ProductRows
