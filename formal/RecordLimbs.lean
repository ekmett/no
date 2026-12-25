import Limbs
import ExactSweep
import PlanText

/- Exact arithmetic in proof/src/record.rs. A wire has n little-endian
   16-bit digits. Keep the active 2*n scratch cells. Multiplication adds
   a whole row at each offset before any carries are propagated. -/
namespace No.RecordLimbs

abbrev Words := List UInt64
abbrev base : Nat := 65536

def value (xs : Words) := Limbs.value base (xs.map UInt64.toNat)
def Fits (n : Nat) (xs : Words) :=
  xs.length = n ∧ ∀ x ∈ xs, x.toNat < base

-- Slot i of the scratch array is the head of the current suffix.
-- The inner loop visits i+j, then the next row starts at i+1.
private def row (x : UInt64) : Words → Words → Words
  | y::ys,t::ts => (t + x*y) :: row x ys ts
  | _,ts => ts

private def rows (ys : Words) : Words → Words → Words
  | x::xs,t::ts =>
    match row x ys (t::ts) with
    | u::us => u :: rows ys xs us
    | [] => []  -- impossible for a nonempty scratch suffix
  | _,ts => ts

private def columns (mul : Bool) (xs ys : Words) :=
  if mul then rows ys xs (List.replicate (2*xs.length) 0)
  else xs.zipWith (· + ·) ys ++ List.replicate xs.length 0

private def carry : Nat → Words → Option Words
  | 0,ts => if ts.all (· == 0) then some [] else none
  | n+1,x::y::ts =>
    (carry n ((y + x/65536)::ts)).map ((x%65536) :: ·)
  | _,_ => none

def arithmetic (mul : Bool) (xs ys : Words) := carry xs.length (columns mul xs ys)

-- A carry out of the last digit and a raw high product both overflow.
-- A product can also use every bit without overflowing.
#guard arithmetic false [65535,65535] [1,0] == none
#guard arithmetic true [0,1] [0,1] == none
#guard arithmetic true [65535,0] [1,1] == some [65535,65535]

private theorem val_cons (x : UInt64) (xs) :
    value (x::xs) = x.toNat + base * value xs := rfl

private theorem zeroes (n) : value (List.replicate n 0) = 0 := by
  induction n <;> simp_all [List.replicate_succ,value,Limbs.value]

private theorem all_zero (ts) : ts.all (· == 0) = true ↔ value ts = 0 := by
  induction ts with
  | nil => simp [value,Limbs.value]
  | cons t ts ih =>
    rw [List.all_cons,val_cons,Bool.and_eq_true,ih]
    simp [base,Nat.mul_eq_zero,← UInt64.toNat_inj (a:=t) (b:=0)]

private abbrev term : Nat := 65535 * 65535
private def Bound (t : Nat) (xs : Words) := ∀ x ∈ xs, x.toNat ≤ t

private theorem bounded {n x xs} : Bound n (x::xs) ↔ x.toNat ≤ n ∧ Bound n xs := by
  simp [Bound]

-- There are at most 32 rows. The partial sums in every cell fit a
-- 64-bit word, even before splitting into digits.
private theorem row_ok {x : UInt64} {ys ts : Words} {k : Nat}
    (hx : x.toNat < base) (hy : ∀ y ∈ ys, y.toNat < base)
    (space : ys.length ≤ ts.length) (capacity : k < 32) (small : Bound (k*term) ts) :
    (row x ys ts).length = ts.length ∧ Bound ((k+1)*term) (row x ys ts) ∧
    value (row x ys ts) = value ts + x.toNat * value ys := by
  induction ys generalizing ts with
  | nil =>
    simp only [row, value, List.map_nil, Limbs.value, Nat.mul_zero, Nat.add_zero,
      and_true, true_and]
    intro z hz
    have := small z hz
    unfold term at *
    omega
  | cons y ys ih =>
    cases ts with
    | nil => simp at space
    | cons t ts =>
      obtain ⟨top,tail⟩ := bounded.mp small
      have prod : x.toNat*y.toNat ≤ term :=
        Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ (hy y (by simp)))
      have width : t.toNat + x.toNat*y.toNat < 2^64 := by unfold term at *; omega
      have add : (t + x*y).toNat = t.toNat + x.toNat*y.toNat := by
        rw [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt (show x.toNat*y.toNat < 2^64 by omega),
          Nat.mod_eq_of_lt width]
      obtain ⟨len,more,eq⟩ := ih (fun z hz => hy z (by simp [hz])) (by simpa using space) tail
      rw [row,List.length_cons,len,bounded,add,val_cons,add,eq,val_cons,val_cons]
      refine ⟨rfl,⟨?_,more⟩,?_⟩
      · unfold term at *
        omega
      · rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm x.toNat base]
        ac_rfl

private theorem rows_ok {xs ys ts : Words} {k : Nat}
    (hx : ∀ x ∈ xs, x.toNat < base) (hy : ∀ y ∈ ys, y.toNat < base)
    (space : xs.length + ys.length ≤ ts.length)
    (capacity : k + xs.length ≤ 32) (small : Bound (k*term) ts) :
    (rows ys xs ts).length = ts.length ∧ Bound (32*term) (rows ys xs ts) ∧
    value (rows ys xs ts) = value ts + value xs * value ys := by
  induction xs generalizing ts k with
  | nil =>
    simp only [rows, value,List.map_nil,Limbs.value, Nat.zero_mul,Nat.add_zero,and_true,true_and]
    intro z hz
    have := small z hz
    unfold term at *
    omega
  | cons x xs ih =>
    cases ts with
    | nil => simp at space
    | cons t ts =>
      simp only [List.length_cons] at space capacity
      have first := row_ok (hx x (by simp)) hy (by simp; omega) (by omega) small
      rw [rows]
      cases e : row x ys (t::ts) with
      | nil => simp [e] at first
      | cons u us =>
        rw [e,List.length_cons,List.length_cons,bounded] at first
        obtain ⟨len,⟨top,tail⟩,eq⟩ := first
        obtain ⟨size,rest,eval⟩ := ih (fun z hz => hx z (by simp [hz])) (ts:=us)
          (by omega) (by omega) tail
        simp only [List.length_cons, size, len, bounded, val_cons, eval]
        refine ⟨trivial,⟨?_,rest⟩,?_⟩
        · unfold term at *
          omega
        · rw [Nat.mul_add,← Nat.add_assoc,← val_cons,eq,val_cons,
            Nat.add_mul,Nat.mul_assoc]
          ac_rfl

private theorem plus_ok {xs ys : Words} (hx : ∀ x ∈ xs, x.toNat < base)
    (hy : ∀ y ∈ ys, y.toNat < base) (same : xs.length = ys.length) :
    let zs := xs.zipWith (· + ·) ys
    Bound (32*term) zs ∧ value zs = value xs + value ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Bound,value,Limbs.value]
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      obtain ⟨rest,eq⟩ := ih (ys:=ys) (fun z hz => hx z (by simp [hz]))
        (fun z hz => hy z (by simp [hz])) (by simpa using same)
      have top := hx a (by simp)
      have bot := hy b (by simp)
      have fit : a.toNat + b.toNat < 2^64 := by unfold base at *; omega
      simp only [List.zipWith_cons_cons,bounded,UInt64.toNat_add,Nat.mod_eq_of_lt fit,
        val_cons,eq,Nat.mul_add]
      unfold base term at *
      exact ⟨⟨by omega,rest⟩,by omega⟩

def result (mul : Bool) (x y : Nat) := if mul then x*y else x+y

private theorem columns_ok {xs ys n} (mul) (range : n ≤ 32) (hx : Fits n xs) (hy : Fits n ys) :
    let ts := columns mul xs ys
    ts.length = 2*n ∧ Bound (32*term) ts ∧ value ts = result mul (value xs) (value ys) := by
  cases mul with
  | true =>
    let ts : Words := List.replicate (2*xs.length) 0
    have init : Bound (0*term) ts := by simp [Bound,ts]
    have len : ts.length = 2*n := by simp [ts,hx.1]
    have h := rows_ok (ts:=ts) hx.2 hy.2 (by rw [hx.1,hy.1,len]; omega)
      (by simpa [hx.1]) init
    simpa [columns,result,ts,hx.1,zeroes] using h
  | false =>
    obtain ⟨bound,eq⟩ := plus_ok hx.2 hy.2 (hx.1.trans hy.1.symm)
    have val (as bs : Words) : value (as ++ bs) = value as + base^as.length * value bs := by
      simp [value,Limbs.concat]
    simp [columns,result,val,eq,zeroes,hx.1,hy.1,Bound] at bound ⊢
    exact ⟨by omega,fun z h => h.elim (bound z) (fun e => by simp [e.2])⟩

-- Fixed-width encoding rejects any bits above the word.
def digits : Nat → Nat → Option Words
  | 0, v => if v = 0 then some [] else none
  | n+1, v => (digits n (v/base)).map (((v%base).toUInt64) :: ·)

theorem digits_iff {n v xs} :
    digits n v = some xs ↔ Fits n xs ∧ value xs = v := by
  induction n generalizing v xs with
  | zero =>
    cases xs <;> by_cases h : v = 0 <;> simp [digits,h,Fits,value,Limbs.value,Ne.symm]
  | succ n ih =>
    cases xs with
    | nil => simp [digits,Option.map_eq_some_iff,Fits]
    | cons x xs =>
      have h : v%base < 2^64 := by unfold base; omega
      simp only [digits, Option.map_eq_some_iff, ih, List.cons.injEq,
        val_cons, Fits, List.length_cons, Nat.add_right_cancel_iff, List.forall_mem_cons,
        ← UInt64.toNat_inj (b:=x),Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]
      unfold base
      constructor
      · rintro ⟨_,⟨⟨len,valid⟩,eq⟩,low,rfl⟩
        exact ⟨⟨len,by omega,valid⟩,by omega⟩
      · rintro ⟨⟨len,small,valid⟩,eq⟩
        exact ⟨_,⟨⟨len,valid⟩,by omega⟩,by omega,rfl⟩

theorem digits_some {n x} : (digits n x).isSome = true ↔ x < base^n := by
  induction n generalizing x with
  | zero => simp [digits, Nat.lt_one_iff]
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.div_lt_iff_lt_mul (by decide : 0 < base)]
    simp [digits, ih]

private def Capacity : Words → Prop
  | [] => True
  | x::xs => x.toNat ≤ 32*(term+65535) ∧ Bound (32*term) xs

-- The head may already contain the carry from its predecessor. Each
-- propagation adds at most 32 * 65535 to the next untouched coefficient.
private theorem carry_ok {ts : Words} {n} (space : 2*n ≤ ts.length)
    (bound : Capacity ts) : carry n ts = digits n (value ts) := by
  induction n generalizing ts with
  | zero => simp only [carry,all_zero,digits]
  | succ n ih =>
    match ts with
    | [] | [_] => simp at space; omega
    | x::y::ts =>
      simp only [Capacity,bounded] at bound
      obtain ⟨top,mid,tail⟩ := bound
      have fits : y.toNat + x.toNat/base < 2^64 := by unfold base term at *; omega
      have add : (y + x/65536).toNat = y.toNat + x.toNat/base := by
        rw [UInt64.toNat_add,UInt64.toNat_div]
        exact Nat.mod_eq_of_lt fits
      have small : Capacity ((y + x/65536)::ts) := by
        rw [Capacity,add]
        refine ⟨?_,tail⟩
        unfold base term at *
        omega
      have low : x % 65536 = ((value (x::y::ts)) % base).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [val_cons,Nat.add_mul_mod_self_left,UInt64.toNat_mod,Nat.toUInt64,
          UInt64.toNat_ofNat',Nat.mod_eq_of_lt (show x.toNat%base < 2^64 by unfold base; omega)]
        rfl
      have high : value ((y + x/65536)::ts) = value (x::y::ts) / base := by
        rw [val_cons,add,val_cons,Nat.add_mul_div_left _ _ (by decide : 0 < base),val_cons]
        omega
      rw [carry,ih (by simp only [List.length_cons] at *; omega) small,high,low,digits]

theorem exact {xs ys n} (mul) (range : n ≤ 32) (hx : Fits n xs) (hy : Fits n ys) :
    arithmetic mul xs ys = digits n (result mul (value xs) (value ys)) := by
  obtain ⟨width,small,eq⟩ := columns_ok mul range hx hy
  rw [arithmetic, hx.1, ← eq]
  apply carry_ok (by omega)
  cases h : columns mul xs ys with
  | nil => trivial
  | cons z zs =>
    rw [h,bounded] at small
    rw [Capacity]
    exact ⟨by unfold term at *; omega,small.2⟩

theorem accepted {xs ys n} (mul) (range : n ≤ 32) (hx : Fits n xs) (hy : Fits n ys) :
    (arithmetic mul xs ys).isSome = true ↔ result mul (value xs) (value ys) < 2^(16*n) := by
  rw [exact mul range hx hy, digits_some, Nat.pow_mul]

def calculate (n : Nat) (mul : Bool) (x y : Nat) : Option Nat := do
  let a ← digits n x
  let b ← digits n y
  return value (← arithmetic mul a b)

theorem calculate_eq {n x y} (mul) (range : n ≤ 32)
    (hx : x < 2^(16*n)) (hy : y < 2^(16*n)) :
    calculate n mul x y =
      if result mul x y < 2^(16*n) then some (result mul x y) else none := by
  rw [Nat.pow_mul] at hx hy ⊢
  obtain ⟨a,ra⟩ := Option.isSome_iff_exists.mp (digits_some.mpr (show x < base^n from hx))
  obtain ⟨b,rb⟩ := Option.isSome_iff_exists.mp (digits_some.mpr (show y < base^n from hy))
  obtain ⟨sa,va⟩ := digits_iff.mp ra
  obtain ⟨sb,vb⟩ := digits_iff.mp rb
  simp only [calculate,ra,rb,Option.bind_eq_bind,Option.bind_some,exact mul range sa sb,va,vb]
  cases h : digits n (result mul x y) with
  | none =>
    have no : ¬ result mul x y < base^n := by rw [← digits_some,h]; simp
    rw [if_neg no]
    rfl
  | some c =>
    have fits : result mul x y < base^n := digits_some.mp (by rw [h]; rfl)
    rw [if_pos fits]
    exact congrArg some (digits_iff.mp h).2

-- Comparing all n output cells tests the equality of decoded values.
-- Matching a wrapped low part can never pass for a larger result.
theorem matches_iff {xs ys zs n} (mul) (range : n ≤ 32)
    (hx : Fits n xs) (hy : Fits n ys) (hz : Fits n zs) :
    arithmetic mul xs ys = some zs ↔ result mul (value xs) (value ys) = value zs := by
  rw [exact mul range hx hy,digits_iff]
  simp [hz,eq_comm]

open AffineTape Record Boundary

-- At a definition, return the newly computed value. At a residual
-- ring gate, the existing destination is an independent observation.
def compute (n : Nat) (d : Def) (w : Values) :=
  calculate n (d.op != .add) (w d.x) (w d.y)

theorem compute_eq {n} (range : n ≤ 32) (d : Def) (w : Values)
    (bound : ∀ i, w i < 2^(16*n)) :
    compute n d w = if d.result w < 2^(16*n) then some (d.result w) else none := by
  rw [compute,calculate_eq _ range (bound _) (bound _)]
  cases h : d.op <;> simp [h,Def.result,result]

-- Like the reversed iterators in record::check_gate, start at the high
-- end and consult a lower digit only if the higher prefixes agree.
private def digitOrder (a b : UInt64) := compare a.toNat b.toNat

private theorem tie {xs ys : Words} (x y : UInt64) (size : xs.length = ys.length) :
    List.compareLex digitOrder (xs ++ [x]) (ys ++ [y]) =
      (List.compareLex digitOrder xs ys).then (digitOrder x y) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [List.compareLex,Ordering.then] at *
    cases digitOrder x y <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at size
    | cons b ys =>
      simp only [List.cons_append,List.compareLex_cons_cons,Ordering.then_assoc]
      rw [ih (by simpa using size)]

def order (xs ys : Words) := List.compareLex digitOrder xs.reverse ys.reverse

theorem order_eq {n xs ys} (hx : Fits n xs) (hy : Fits n ys) :
    order xs ys = compare (value xs) (value ys) := by
  induction xs generalizing n ys with
  | nil =>
    have := hy.1.trans hx.1.symm
    cases ys with
    | nil => rfl
    | cons => simp at this
  | cons x xs ih =>
    have := hy.1.trans hx.1.symm
    cases ys with
    | nil => simp at this
    | cons y ys =>
      have lengths : xs.length = ys.length := (Nat.succ.inj this).symm
      obtain ⟨lx,tx⟩ := List.forall_mem_cons.mp hx.2
      obtain ⟨ly,ty⟩ := List.forall_mem_cons.mp hy.2
      rw [order,List.reverse_cons,List.reverse_cons,tie _ _ (by simpa using lengths),
        ← order,ih ⟨rfl,tx⟩ ⟨lengths.symm,ty⟩,val_cons,val_cons]
      simp only [digitOrder,Nat.compare_eq_ite_lt]
      unfold base at *
      repeat' split
      all_goals first | rfl | omega

def checkGate (w : Nat → Words) : Gate → Bool
  | .add x y z => arithmetic false (w x) (w y) == some (w z)
  | .mul x y z => arithmetic true (w x) (w y) == some (w z)
  | .eq x y => w x == w y
  | .ne x y => w x != w y
  | .lt x y => order (w x) (w y) == .lt
  | .le x y => order (w x) (w y) != .gt

private theorem injective {n xs ys} (hx : Fits n xs) (hy : Fits n ys) :
    xs = ys ↔ value xs = value ys := by
  refine ⟨fun h => congrArg _ h, fun h => ?_⟩
  exact Option.some.inj ((digits_iff.mpr ⟨hx,h⟩).symm.trans (digits_iff.mpr ⟨hy,rfl⟩))

theorem gate_eq {n w} (range : n ≤ 32) (ok : ∀ i, Fits n (w i)) (g) :
    checkGate w g = Record.test (value ∘ w) g := by
  apply Bool.eq_iff_iff.mpr
  cases g with
  | add x y z | mul x y z =>
    simp [checkGate,Record.test,matches_iff _ range (ok x) (ok y) (ok z),result]
  | eq x y | ne x y =>
    simp [checkGate,Record.test,injective (ok x) (ok y)]
  | lt x y | le x y =>
    simp [checkGate,Record.test,order_eq (ok x) (ok y),Nat.compare_eq_ite_lt]
    grind

-- A seed or scratch operand has already passed the width check.
-- test_eq proves all reads succeed inside this boundary.
def test (n : Nat) (w : Values) :=
  checkGate (fun i => (digits n (w i)).getD [])

theorem test_eq {n} (range : n ≤ 32) (w : Values) (g : Gate)
    (bound : ∀ i, w i < 2^(16*n)) : test n w g = Record.test w g := by
  let words := fun i => (digits n (w i)).getD []
  have fit (i) : Fits n (words i) ∧ value (words i) = w i := by
    have good := bound i
    rw [Nat.pow_mul] at good
    obtain ⟨xs,h⟩ := Option.isSome_iff_exists.mp (digits_some.mpr (show w i < base^n from good))
    simpa only [words,h,Option.getD_some] using digits_iff.mp h
  have all : value ∘ words = w := funext fun i => (fit i).2
  exact (gate_eq range (fun i => (fit i).1) g).trans (congrArg (fun v => Record.test v g) all)

def replay (p : Plan) (c : SlotSweep.Colors) (data : List Nat) :=
  let n := p.width / 16
  ExactSweep.replayUsing (compute n) (test n) p c data

theorem replay_eq {p : Plan} {n} (size : p.width = 16*n) (range : n ≤ 32)
    {c} (valid : ExactSweep.validate p c = true) (data) :
    replay p c data = ExactSweep.replayExact p c data := by
  simp only [replay,size,Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  apply ExactSweep.replayUsing_eq _ valid
  · rw [size]
    exact compute_eq range
  · rw [size]
    exact test_eq range

theorem decoded_width {source p} (parsed : TextRecord.decodePlan source = some p) :
    ∃ n : Nat, p.width = 16*n ∧ 1 ≤ n ∧ n ≤ 32 := by
  unfold TextRecord.decodePlan at parsed
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp parsed
  split at body <;> try contradiction
  split at body <;> try contradiction
  obtain ⟨w,_,steps⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,fits,steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨_,_,steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp steps
  cases eq
  simp [guard] at fits
  exact ⟨w/16,by dsimp; omega,by omega,by omega⟩

theorem replay_iff {source p} (parsed : TextRecord.decodePlan source = some p)
    {c data words} (valid : ExactSweep.validate p c = true) :
    replay p c data = some words ↔ ∃ full, reconstruct p data = some full ∧
        prepare p full = some words ∧ check p full = true := by
  obtain ⟨_,size,_,range⟩ := decoded_width parsed
  rw [replay_eq size range valid, ExactSweep.replay_iff valid]

#print axioms digits_iff
#print axioms exact
#print axioms accepted
#print axioms calculate_eq
#print axioms matches_iff
#print axioms compute_eq
#print axioms order_eq
#print axioms gate_eq
#print axioms test_eq
#print axioms replay_eq
#print axioms decoded_width
#print axioms replay_iff
end No.RecordLimbs
