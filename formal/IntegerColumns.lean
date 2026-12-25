import Borrow

/- Integer addition and subtraction in numbers/src. Both paths use
   double-width accumulators. The inline loop uses 64-bit limbs and
   the arbitrary-length loop uses 32-bit limbs. -/
namespace No.IntegerColumns
open Limbs

def column (sub : Bool) (w x y c : Nat) :=
  let extend := BitVec.ofNat (w+w)
  let wide := if sub then extend (2^w) + extend x - extend y - extend c
    else extend c + (extend x + extend y)
  let high := wide >>> w
  ((BitVec.ofNat w wide.toNat).toNat, (if sub then extend 1 - high else high).toNat)

variable {w x y c : Nat}

private theorem room (width : 0 < w) : 2*2^w ≤ 2^(w+w) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w from width))

theorem plus (width : 0 < w) (hx : x < 2^w) (hy : y < 2^w) (hc : c ≤ 1) :
    column false w x y c = ((x+y+c)%2^w,(x+y+c)/2^w) ∧
    x+y+c < 2^(w+w) ∧ (x+y+c)/2^w ≤ 1 := by
  have full := room width
  have safe : x+y+c < 2^(w+w) := by omega
  have high : (x+y+c)/2^w < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
  refine ⟨?_,safe,by omega⟩
  let extend := BitVec.ofNat (w+w)
  have cast {n : Nat} (ok : n < 2^(w+w)) : (extend n).toNat = n := Nat.mod_eq_of_lt ok
  have exact : (extend c + (extend x + extend y)).toNat = x+y+c := by
    rw [BitVec.toNat_add,BitVec.toNat_add,cast (by omega),cast (by omega),cast (by omega),
      Nat.mod_eq_of_lt (by omega : x+y < 2^(w+w)),Nat.add_comm,Nat.mod_eq_of_lt safe]
  change ((BitVec.ofNat w (extend c + (extend x + extend y)).toNat).toNat,
    ((extend c + (extend x + extend y)) >>> w).toNat) = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,exact]
  rfl

theorem minus (width : 0 < w) (hx : x < 2^w) (hy : y < 2^w) (hc : c ≤ 1) :
    column true w x y c = Borrow.minusWord (2^w) x y c ∧
    2^w+x < 2^(w+w) ∧ y+c ≤ 2^w+x := by
  have full := room width
  have safe : 2^w+x < 2^(w+w) := by omega
  refine ⟨?_,safe,by omega⟩
  let extend := BitVec.ofNat (w+w)
  have cast {n : Nat} (ok : n < 2^(w+w)) : (extend n).toNat = n := Nat.mod_eq_of_lt ok
  have start : (extend (2^w) + extend x).toNat = 2^w+x := by
    rw [BitVec.toNat_add,cast (by omega),cast (by omega),Nat.mod_eq_of_lt safe]
  let total := extend (2^w) + extend x - extend y - extend c
  have first : (extend (2^w) + extend x - extend y).toNat = 2^w+x-y := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,cast (by omega),start]; omega),
      start,cast (by omega)]
  have exact : total.toNat = 2^w+x-y-c := by
    unfold total
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def,cast (by omega),first];omega),first,cast (by omega)]
  have hi : (total >>> w).toNat = total.toNat / 2^w := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have bit : (total >>> w).toNat < 2 := by
    rw [hi,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    omega
  have left : (total >>> w) ≤ extend 1 := by rw [BitVec.le_def,cast (by omega)];omega
  change ((BitVec.ofNat w total.toNat).toNat,(extend 1 - (total >>> w)).toNat) = _
  rw [BitVec.toNat_sub_of_le left,cast (by omega),hi,BitVec.toNat_ofNat]
  have big : 1 < 2^w := Nat.one_lt_two_pow (Nat.ne_of_gt width)
  let answer := Borrow.minusWord (2^w) x y c
  obtain ⟨lo,flag,eq⟩ := Borrow.minus_correct (2^w) big hx hy hc
  change answer.1 < _ at lo
  change answer.2 ≤ _ at flag
  change answer.1 + y + c = x + answer.2 * 2^w at eq
  change _ = answer
  have either : answer.2 = 0 ∨ answer.2 = 1 := by omega
  rcases either with no|yes
  · rw [no,Nat.zero_mul] at eq
    have v : total.toNat = answer.1 + 2^w := by omega
    rw [v,Nat.add_mod_right,Nat.mod_eq_of_lt lo,Nat.add_div_right _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt lo]
    exact Prod.ext rfl no.symm
  · rw [yes,Nat.one_mul] at eq
    have v : total.toNat = answer.1 := by omega
    rw [v,Nat.mod_eq_of_lt lo,Nat.div_eq_of_lt lo]
    exact Prod.ext rfl yes.symm

def row (sub : Bool) (w : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | x::xs,y::ys,c =>
    let (z,next) := column sub w x y c
    let (tail,last) := row sub w xs ys next
    (z::tail,last)
  | _,_,c => ([],c)

private theorem add_row {xs ys : List Nat} (width : 0 < w) (hx : Valid (2^w) xs)
    (hy : Valid (2^w) ys) (size : xs.length = ys.length) (hc : c ≤ 1) :
    row false w xs ys c = accumulate (2^w) 1 xs ys c := by
  induction xs generalizing ys c with
  | nil => cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨lx,rx⟩ := (cons _).mp hx
      obtain ⟨ly,ry⟩ := (cons _).mp hy
      obtain ⟨eq,_,bit⟩ := plus width lx ly hc
      rw [row,eq,accumulate,Nat.one_mul]
      dsimp only
      rw [ih rx ry (Nat.succ.inj size) bit]

private theorem sub_row {xs ys : List Nat} (width : 0 < w) (hx : Valid (2^w) xs)
    (hy : Valid (2^w) ys) (size : xs.length = ys.length) (hc : c ≤ 1) :
    row true w xs ys c = Borrow.minus (2^w) xs ys c := by
  induction xs generalizing ys c with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨lx,rx⟩ := (cons _).mp hx
      obtain ⟨ly,ry⟩ := (cons _).mp hy
      have bit := (Borrow.minus_correct (2^w)
        (Nat.one_lt_two_pow (Nat.ne_of_gt width)) lx ly hc).2.1
      rw [row,(minus width lx ly hc).1,Borrow.minus]
      dsimp only
      rw [ih rx ry (Nat.succ.inj size) bit]

-- Shorter operands supply zero for the remaining high positions.
def pad (n : Nat) (xs : List Nat) := xs ++ List.replicate (n-xs.length) 0

private theorem padded {n xs} (ok : Valid (2^w) xs)
    (size : xs.length ≤ n) :
    Valid (2^w) (pad n xs) ∧ (pad n xs).length = n ∧ value (2^w) (pad n xs) = value (2^w) xs := by
  obtain ⟨valid,meaning⟩ := zeroes (2^w) (Nat.two_pow_pos w) (n-xs.length)
  rw [pad,concat,meaning]
  exact ⟨List.forall_mem_append.mpr ⟨ok,valid⟩,by simp;omega,by simp⟩

def run (sub : Bool) (w : Nat) (xs ys : List Nat) :=
  let n := max xs.length ys.length
  row sub w (pad n xs) (pad n ys) 0

theorem add_ok {xs ys : List Nat} (width : 0 < w)
    (hx : Valid (2^w) xs) (hy : Valid (2^w) ys) :
    let out := run false w xs ys
    Valid (2^w) out.1 ∧ out.1.length = max xs.length ys.length ∧ out.2 ≤ 1 ∧
    value (2^w) out.1 + (2^w)^out.1.length*out.2 = value (2^w) xs + value (2^w) ys := by
  let n := max xs.length ys.length
  obtain ⟨a,lx,ex⟩ := padded hx (Nat.le_max_left _ ys.length)
  obtain ⟨b,ly,ey⟩ := padded hy (Nat.le_max_right xs.length _)
  have size := lx.trans ly.symm
  let out := accumulate (2^w) 1 (pad n xs) (pad n ys) 0
  have exact : value (2^w) out.1 + (2^w)^n*out.2 =
      value (2^w) xs + value (2^w) ys := by
    simpa [lx,ex,ey,out,n] using exact_sum (2^w) 1 (Nat.le_of_eq size.symm) 0
  obtain ⟨len,valid⟩ := shape (2^w) (Nat.two_pow_pos w) 1 0 (pad n xs) (pad n ys) a
  have count : out.1.length = n := len.trans lx
  rw [run,add_row width a b size (by decide)]
  refine ⟨valid,count,?_,by rwa [count]⟩
  change out.2 ≤ 1
  have first := fits (2^w) a
  have second := fits (2^w) b
  rw [ex,lx] at first
  rw [ey,ly] at second
  apply Nat.le_of_not_gt
  intro overflow
  have big := Nat.mul_le_mul_left ((2^w)^n) (show 2 ≤ out.2 from overflow)
  rw [Nat.mul_two] at big
  dsimp [n] at *
  omega

theorem sub_ok {xs ys : List Nat} (width : 0 < w)
    (hx : Valid (2^w) xs) (hy : Valid (2^w) ys) (order : value (2^w) ys ≤ value (2^w) xs) :
    let out := run true w xs ys
    Valid (2^w) out.1 ∧ out.1.length = max xs.length ys.length ∧ out.2 = 0 ∧
    value (2^w) out.1 = value (2^w) xs - value (2^w) ys := by
  obtain ⟨a,lx,ex⟩ := padded hx (Nat.le_max_left _ ys.length)
  obtain ⟨b,ly,ey⟩ := padded hy (Nat.le_max_right xs.length _)
  have size := lx.trans ly.symm
  have large := Nat.one_lt_two_pow (Nat.ne_of_gt width)
  rw [run,sub_row width a b size (by decide)]
  obtain ⟨valid,len,bit,eq⟩ := Borrow.exact _ large a b size.symm (by decide : 0 ≤ 1)
  have final := (Borrow.comparison _ large a b size.symm).1
  rw [ex,ey] at final eq
  have clear := mt final.mp (Nat.not_lt_of_ge order)
  have zero : (Borrow.minus (2^w) (pad (max xs.length ys.length) xs)
      (pad (max xs.length ys.length) ys) 0).2 = 0 := by omega
  refine ⟨valid,len.trans lx,zero,?_⟩
  rw [zero,Nat.zero_mul] at eq
  omega

#print axioms plus
#print axioms minus
#print axioms add_ok
#print axioms sub_ok
end No.IntegerColumns
