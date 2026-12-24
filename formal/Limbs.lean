import Montgomery

/- Schoolbook accumulation, least significant word first. A suffix
   beginning at word i carries a factor of base^i in the whole array. -/
namespace No.Limbs
variable (base : Nat)

def value : List Nat → Nat
  | [] => 0
  | x :: xs => x + base * value xs

def Valid (xs : List Nat) := ∀ x ∈ xs, x < base

theorem cons {x xs} : Valid base (x :: xs) ↔ x < base ∧ Valid base xs := by
  simp [Valid]

theorem fits {xs} (h : Valid base xs) : value base xs < base^xs.length := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    obtain ⟨small,tail⟩ := (cons base).mp h
    have bound := Nat.mul_le_mul_left base (ih tail)
    rw [Nat.mul_succ] at bound
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ base,value]
    omega

theorem concat (xs ys : List Nat) :
    value base (xs ++ ys) = value base xs + base^xs.length * value base ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,Nat.pow_succ,
        Nat.mul_comm _ base,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

-- Multiply x into b and add it to t. The second component is any carry
-- escaping the suffix, which the caller must prove is zero.
def accumulate (x : Nat) : List Nat → List Nat → Nat → List Nat × Nat
  | [], _, c => ([],c)
  | t::ts, [], 0 => (t::ts,0)
  | t::ts, [], c+1 =>
    let u := t+(c+1)
    let next := accumulate x ts [] (u/base)
    (u%base :: next.1, next.2)
  | t::ts, b::bs, c =>
    let u := t+x*b+c
    let next := accumulate x ts bs (u/base)
    (u%base :: next.1, next.2)

private theorem combine {x t b v w d low : Nat}
    (h : v + base^d*w = t + x*b + (low/base)) :
    low%base + base*v + base^(d+1)*w = low + base*(t+x*b) := by
  rw [Nat.pow_succ, Nat.mul_comm _ base,Nat.mul_assoc,Nat.add_assoc,← Nat.mul_add,h,
      Nat.mul_add base (t+x*b),Nat.add_comm (base*(t+x*b)),← Nat.add_assoc,
      Nat.mod_add_div]

theorem exact_sum (x : Nat) {ts bs : List Nat} (width : bs.length ≤ ts.length) (c : Nat) :
    let out := accumulate base x ts bs c
    value base out.1 + base^ts.length * out.2 = value base ts + x*value base bs + c := by
  induction ts generalizing bs c with
  | nil =>
    cases bs with
    | nil => cases c <;> simp [accumulate,value]
    | cons => simp at width
  | cons t ts ih =>
    cases bs with
    | nil =>
      cases c with
      | zero => simp [accumulate,value]
      | succ c =>
        let u := t+(c+1)
        have h := ih (bs:=[]) (by simp) (u/base)
        have result := combine base (low:=u) h
        simp only [accumulate,value,List.length_cons]
        rw [result]
        unfold u
        simp only [value,Nat.mul_zero,Nat.add_zero]
        rw [Nat.add_right_comm]
    | cons b bs =>
      let u := t+x*b+c
      have h := ih (bs:=bs) (by simpa using width) (u/base)
      simp only [accumulate,value,List.length_cons]
      rw [combine base (low:=u) h]
      unfold u
      rw [Nat.mul_add x b,Nat.mul_left_comm x base,Nat.mul_add base (value base ts)]
      ac_rfl

theorem shape (pos : 0 < base) (x c : Nat) (ts bs : List Nat) (valid : Valid base ts) :
    (accumulate base x ts bs c).1.length = ts.length ∧ Valid base (accumulate base x ts bs c).1 := by
  induction ts generalizing c bs with
  | nil => cases bs <;> cases c <;> simp [accumulate,Valid]
  | cons t ts ih =>
    have tail := ((cons base).mp valid).2
    cases bs with
    | nil =>
      cases c with
      | zero => exact ⟨rfl,valid⟩
      | succ c =>
        have h := ih ((t+(c+1))/base) [] tail
        exact ⟨congrArg Nat.succ h.1, (cons base).mpr ⟨Nat.mod_lt _ pos, h.2⟩⟩
    | cons b bs =>
      have h := ih ((t+x*b+c)/base) bs tail
      exact ⟨congrArg Nat.succ h.1, (cons base).mpr ⟨Nat.mod_lt _ pos,h.2⟩⟩

theorem no_carry (x : Nat) {ts bs : List Nat} (width : bs.length ≤ ts.length)
    (room : value base ts + x*value base bs < base^ts.length) :
    (accumulate base x ts bs 0).2 = 0 ∧
    value base (accumulate base x ts bs 0).1 = value base ts + x*value base bs := by
  have eq := exact_sum base x width 0
  dsimp only at eq
  have none : (accumulate base x ts bs 0).2 = 0 := by
    apply Classical.byContradiction
    intro h
    have le := Nat.mul_le_mul_left (base^ts.length)
      (show 1 ≤ (accumulate base x ts bs 0).2 by omega)
    rw [Nat.mul_one] at le
    omega
  rw [none, Nat.mul_zero] at eq
  exact ⟨none,by omega⟩

-- One row writes the current suffix, then fixes its low word and
-- continues at the next offset. Reject a carry beyond the scratch array.
def school (ys : List Nat) : List Nat → List Nat → Option (List Nat)
  | [], ts => some ts
  | a :: rest, ts =>
    match accumulate base a ts ys 0 with
    | (d :: digits, 0) => (school ys rest digits).map (d :: ·)
    | _ => none

theorem school_correct {xs ys ts : List Nat} (pos : 0 < base) (valid : Valid base ts)
    (space : xs.length + ys.length ≤ ts.length)
    (room : value base ts + value base xs * value base ys < base^ts.length) :
    ∃ out, school base ys xs ts = some out ∧ out.length = ts.length ∧ Valid base out ∧
      value base out = value base ts + value base xs * value base ys := by
  induction xs generalizing ts with
  | nil => exact ⟨ts,rfl,rfl,valid,by simp [value]⟩
  | cons a xs ih =>
    simp only [List.length_cons] at space
    rw [value, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc] at room
    have first := no_carry base a (ts:=ts) (bs:=ys) (by omega) (by omega)
    have good := shape base pos a 0 ts ys valid
    obtain ⟨digits,c,eq⟩ : ∃ digits c, accumulate base a ts ys 0 = (digits,c) :=
      ⟨_,_,rfl⟩
    rw [eq] at first good
    simp only at first good
    obtain ⟨rfl, sum⟩ := first
    cases digits with
    | nil => simp at good; omega
    | cons d digits =>
      obtain ⟨len, bounds⟩ := good
      rw [List.length_cons] at len
      obtain ⟨head,tail⟩ := (cons base).mp bounds
      rw [← sum, value, Nat.add_assoc, ← Nat.mul_add, ← len, Nat.pow_succ,
          Nat.mul_comm _ base] at room
      have limit := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
        (Nat.le_add_left _ d) room)
      obtain ⟨out, done, size, ok, result⟩ := ih tail (by omega) limit
      refine ⟨d::out, by rw [school,eq]; simp [done], by simp [size,len],
        (cons base).mpr ⟨head,ok⟩, ?_⟩
      rw [value, result, Nat.mul_add, ← Nat.add_assoc, ← value, sum,
          value, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

open Montgomery

theorem low_word {t : Nat} {ts : List Nat} (h : t < base) :
    value base (t::ts) % base = t := by
  rw [value,Nat.mul_comm base,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

def cancelRows (qs : List Nat) : Nat → List Nat → Option (List Nat)
  | 0, ts => some ts
  | _+1, [] => none
  | n+1, t::ts =>
    match accumulate base (digit base t) (t::ts) qs 0 with
    | (0::tail,0) => cancelRows qs n tail
    | _ => none

theorem rows_correct {qs ts : List Nat} {n : Nat} (pos : 0 < base)
    (low : value base qs % base = 1) (valid : Valid base ts)
    (space : n + qs.length ≤ ts.length)
    (room : value base ts + (base^n-1)*value base qs < base^ts.length) :
    ∃ out, cancelRows base qs n ts = some out ∧ out.length+n=ts.length ∧ Valid base out ∧
      value base out = reduce base (value base qs) n (value base ts) := by
  induction n generalizing ts with
  | zero => exact ⟨ts,rfl,rfl,valid,rfl⟩
  | succ n ih =>
    cases ts with
    | nil => simp at space
    | cons t ts =>
      have lo := low_word base (ts:=ts) ((cons base).mp valid).1
      have mult : digit base (value base (t::ts)) = digit base t := by
        rw [digit,lo,digit,Nat.mod_eq_of_lt ((cons base).mp valid).1]
      have d := Nat.mod_lt (base-t%base) pos
      have span : digit base t + base*(base^n-1) ≤ base^(n+1)-1 := by
        have nz := Nat.pow_pos (n:=n) pos
        rw [Nat.pow_succ,Nat.mul_comm _ base,Nat.mul_sub_left_distrib,Nat.mul_one,digit]
        have ge : base ≤ base*base^n := by
          have := Nat.mul_le_mul_left base nz
          rwa [Nat.mul_one] at this
        omega
      have scale := Nat.mul_le_mul_right (value base qs) span
      rw [Nat.add_mul,Nat.mul_assoc] at scale
      have enough : value base (t::ts) + digit base t*value base qs +
          base*((base^n-1)*value base qs) < base^(t::ts).length := by omega
      have first := no_carry base (digit base t) (ts:=t::ts) (bs:=qs) (by omega) (by omega)
      have good := shape base pos (digit base t) 0 (t::ts) qs valid
      obtain ⟨digits,c,eq⟩ : ∃ digits c, accumulate base (digit base t) (t::ts) qs 0 = (digits,c) :=
        ⟨_,_,rfl⟩
      rw [eq] at first good
      simp only at first good
      obtain ⟨rfl,sum⟩ := first
      cases digits with
      | nil => simp at good
      | cons head tail =>
        obtain ⟨len,bounds⟩ := good
        have div := cancel pos low (value base (t::ts))
        rw [mult,← sum] at div
        have z : head = 0 := by
          rw [← low_word base (ts:=tail) ((cons base).mp bounds).1, ← div, Nat.mul_mod_left]
        subst head
        have next : value base tail = step base (value base qs) (value base (t::ts)) := by
          simp only [value,Nat.zero_add] at div ⊢
          rw [Nat.mul_comm base (value base tail)] at div
          exact Nat.eq_of_mul_eq_mul_right pos div.symm
        rw [← sum,value,Nat.zero_add,← Nat.mul_add,← len,List.length_cons,Nat.pow_succ,
            Nat.mul_comm _ base] at enough
        have smaller := Nat.lt_of_mul_lt_mul_left enough
        rw [List.length_cons] at space
        simp only [List.length_cons] at len
        obtain ⟨out,done,size,ok,res⟩ := ih ((cons base).mp bounds).2 (by omega) smaller
        exact ⟨out,by rw [cancelRows,eq]; exact done,by rw [List.length_cons]; omega,ok,
          by rw [res,next,reduce]⟩

theorem zeroes (pos : 0 < base) (n : Nat) :
    Valid base (List.replicate n 0) ∧ value base (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [Valid,value]
  | succ n ih =>
    rw [List.replicate_succ,cons,value,ih.2]
    simp [pos,ih.1]

-- The same bound covers 4-by-4 multiplication and all four subsequent
-- additions. The extra word may hold carry during the computation.
theorem scratch {xs ys qs : List Nat}
    (pos : 1 < base) (low : value base qs % base = 1)
    (widthX : xs.length = 4) (widthY : ys.length = 4) (widthQ : qs.length = 4)
    (hx : Valid base xs) (hy : value base ys < value base qs)
    (small : 2*value base qs < base^4) :
    let input := List.replicate 9 0
    ∃ product out, school base ys xs input = some product ∧
      cancelRows base qs 4 product = some out ∧ out.length = 5 ∧
      Valid base out ∧ value base out < base^4 ∧
      canonical (value base qs) (value base out) =
        mont base (value base qs) 4 (value base xs) (value base ys) := by
  have positive : 0 < base := by omega
  have raw := fits base hx
  rw [widthX] at raw
  have prod := Nat.mul_lt_mul_of_lt_of_lt raw hy
  have budget : value base xs * value base ys + (base^4-1)*value base qs < base^9 := by
    have cap := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (n:=4) positive)
    have le := Nat.mul_le_mul_right (value base qs) (Nat.sub_le (base^4) 1)
    rw [← Nat.pow_add, Nat.mul_left_comm (base^4) 2] at cap
    have more := Nat.pow_le_pow_right positive (by decide : 4+4 ≤ 9)
    omega
  obtain ⟨valid,empty⟩ := zeroes base positive 9
  obtain ⟨p, done, len, hp, eq⟩ := school_correct base (xs:=xs) (ys:=ys) positive valid
    (by rw [List.length_replicate]; omega)
    (by rw [List.length_replicate,empty]; omega)
  rw [List.length_replicate] at len
  rw [empty,Nat.zero_add] at eq
  obtain ⟨out,res,size,ok,reduced⟩ := rows_correct base (n:=4) positive low hp
    (by omega) (by rw [len,eq]; exact budget)
  rw [eq] at reduced
  exact ⟨p,out,done,res,by omega,ok,by rw [reduced]; exact Nat.lt_trans (bounded positive low prod) small,
    by rw [reduced]; rfl⟩

#print axioms scratch
#print axioms rows_correct
#print axioms school_correct
#print axioms exact_sum
#print axioms shape
end No.Limbs
