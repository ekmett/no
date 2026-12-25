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

-- Comparing all n output cells tests the equality of decoded values.
-- Matching a wrapped low part can never pass for a larger result.
theorem matches_iff {xs ys zs n} (mul) (range : n ≤ 32)
    (hx : Fits n xs) (hy : Fits n ys) (hz : Fits n zs) :
    arithmetic mul xs ys = some zs ↔ result mul (value xs) (value ys) = value zs := by
  rw [exact mul range hx hy,digits_iff]
  simp [hz,eq_comm]

open AffineTape Record Boundary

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

theorem digits_zero {n} : digits n 0 = some (List.replicate n 0) := by
  induction n <;> simp_all [digits,List.replicate_succ]

-- Rust stores reconstructed words in a flat array indexed by physical
-- slot times the number of limbs per word. Permanent inputs stay separate.
namespace Scratch
open SlotSweep (Colors)
open ExactSweep (Event)

def slice (n : Nat) (m : Array UInt64) (k : Nat) :=
  (m.extract (k*n) (k*n+n)).toList

def copy (m : Array UInt64) (i : Nat) : Words → Array UInt64
  | [] => m
  | x::xs => copy (m.setIfInBounds i x) (i+1) xs

private theorem copy_size (m i xs) : (copy m i xs).size = m.size := by
  induction xs generalizing m i <;> simp_all [copy]

private theorem get_copy {m : Array UInt64} {i : Nat} {xs : Words} (room : i+xs.length ≤ m.size)
    (k : Nat) :
    (copy m i xs)[k]? = if i ≤ k ∧ k < i+xs.length then xs[k-i]? else m[k]? := by
  induction xs generalizing i m with
  | nil => simp [copy]; omega
  | cons x xs ih =>
    rw [copy,ih (by simp only [Array.size_setIfInBounds]; simp only [List.length_cons] at room; omega)]
    rw [Array.getElem?_setIfInBounds,List.length_cons]
    simp only [List.length_cons] at room
    rcases Nat.lt_trichotomy k i with lt|rfl|gt
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    · simp [show k<m.size by omega, show ¬k+1 ≤ k by omega]
    · rw [if_neg (show i≠k by omega), show k-i = k-(i+1)+1 by omega, List.getElem?_cons_succ]
      split <;> split <;> first | rfl | omega

-- For a valid slot neither extraction nor copying reaches beyond the
-- end of scratch. In particular the final slot ends at peak*n.
theorem window {k peak : Nat} (n : Nat) (inside : k < peak) : k*n+n ≤ peak*n := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ inside

theorem capacity {source p c} (parsed : TextRecord.decodePlan source = some p)
    (valid : ExactSweep.validate p c = true) :
    let n := p.width/16
    c.peak*n ≤ 4096*32 ∧ ∀ i, c.slot i = c.peak ∨ c.slot i*n+n ≤ c.peak*n := by
  obtain ⟨n,size,_,limit,slots,_⟩ := TextRecord.decoded_layout parsed
  have peak : c.peak ≤ p.slots.length := by
    simp only [ExactSweep.validate,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.1.1.1
  constructor
  · exact Nat.mul_le_mul (Nat.le_trans peak slots) (by omega)
  · intro i
    have addr := ExactSweep.address valid i
    split at addr
    · exact Or.inr (window _ addr)
    · exact Or.inl addr

-- Updating one slot replaces its whole word, including any leading
-- zeroes. Every disjoint slice retains its old contents.
theorem read_copy {n peak s k m xs} (size : Array.size m = peak*n)
    (write : s < peak) (read : k < peak) (len : List.length xs = n) :
    slice n (copy m (s*n) xs) k = if s = k then xs else slice n m k := by
  have dest := window n write
  have src := window n read
  have room : s*n+xs.length ≤ m.size := by omega
  apply List.ext_getElem?
  intro i
  simp only [slice,Array.getElem?_toList,Array.getElem?_extract,copy_size,size,
    Nat.min_eq_left src,Nat.add_sub_cancel_left,get_copy room,len]
  by_cases same : s=k
  · subst s
    rw [if_pos rfl]
    by_cases hi : i < n
    · rw [if_pos hi,if_pos (by omega),Nat.add_sub_cancel_left]
    · rw [if_neg hi,List.getElem?_eq_none (by omega)]
  · rw [if_neg same]
    simp only [Array.getElem?_toList,Array.getElem?_extract,size,
      Nat.min_eq_left src,Nat.add_sub_cancel_left]
    rcases Nat.lt_or_gt_of_ne same with before|after
    · have := window n before
      rw [if_neg (by omega : ¬ (s*n ≤ k*n+i ∧ k*n+i < s*n+n))]
    · have := window n after
      by_cases hi : i < n
      · rw [if_neg (by omega : ¬ (s*n ≤ k*n+i ∧ k*n+i < s*n+n))]
      · rw [if_neg hi,if_neg hi]

-- Relate each physical slice in m to its reference natural in r.
-- The same slot may represent different wires at successive events.
private def State (n peak : Nat) (m : Array UInt64) (r : Array Nat) :=
  m.size = peak*n ∧ r.size = peak ∧
    ∀ k < peak, digits n (r[k]?.getD 0) = some (slice n m k)

private theorem store {n c m r i x xs} (h : State n (Colors.peak c) m r)
    (write : c.slot i < c.peak) (ok : digits n x = some xs) :
    State n c.peak (copy m (c.slot i*n) xs) (ExactSweep.store c r i x) := by
  refine ⟨by rw [copy_size,h.1],by simp [ExactSweep.store,h.2.1],?_⟩
  intro k inside
  rw [read_copy h.1 write inside (digits_iff.mp ok).1.1]
  simp only [ExactSweep.store,Array.getElem?_setIfInBounds]
  split
  · rw [if_pos (by rw [h.2.1]; exact write : c.slot i < r.size)]
    exact ok
  · exact h.2.2 _ inside

private def read (n : Nat) (c : Colors) (inputs : Nat → Words) (m : Array UInt64) (i : Nat) :=
  if c.slot i = c.peak then inputs i else slice n m (c.slot i)

private theorem load {n c m r inputs seed} (h : State n (Colors.peak c) m r)
    (durable : ∀ i, digits n (seed i) = some (inputs i))
    (addr : ∀ i, c.slot i ≤ c.peak) (i : Nat) :
    digits n (ExactSweep.word c seed r i) = some (read n c inputs m i) := by
  unfold ExactSweep.word read
  split
  · exact durable _
  · have := addr i
    exact h.2.2 _ (by omega)

private def walk (n : Nat) (c : Colors) (inputs : Nat → Words) :
    List Event → Array UInt64 → Option (List Words)
  | [],_ => some []
  | .emit i :: es,m =>
    let v := read n c inputs m i
    (walk n c inputs es m).map (v :: ·)
  | .test g :: es,m =>
    if checkGate (read n c inputs m) g then walk n c inputs es m else none
  | .define d :: es,m =>
    let atWire := read n c inputs m
    (arithmetic (d.op != .add) (atWire d.x) (atWire d.y)).bind fun xs =>
      walk n c inputs es (copy m (c.slot d.z*n) xs)

private theorem walk_eq {n c inputs seed es m r} (range : n ≤ 32)
    (durable : ∀ i, digits n (seed i) = some (inputs i))
    (addr : ∀ i, Colors.slot c i ≤ c.peak)
    (writes : ∀ d ∈ List.filterMap Event.definition es, c.slot d.z < c.peak)
    (h : State n c.peak m r) :
    walk n c inputs es m =
      (ExactSweep.run c seed (2^(16*n)) es r).bind (List.mapM (digits n)) := by
  induction es generalizing m r with
  | nil => rfl
  | cons e es ih =>
    have good := load h durable addr
    let w := read n c inputs m
    let v := ExactSweep.word c seed r
    have fit (i) : Fits n (w i) := (digits_iff.mp (good i)).1
    have val (i) : value (w i) = v i := (digits_iff.mp (good i)).2
    cases e with
    | emit i =>
      have small : v i < 2^(16*n) := by
        rw [Nat.pow_mul]
        exact digits_some.mp (Option.isSome_iff_exists.mpr ⟨_,good i⟩)
      rw [walk,ExactSweep.run,if_pos small,ih writes h]
      cases ExactSweep.run c seed (2^(16*n)) es r with
      | none => rfl
      | some xs =>
        simp [List.mapM_cons,good]
        cases xs.mapM (digits n) <;> rfl
    | test g =>
      have gate : checkGate w g = Record.test v g := by
        rw [gate_eq range fit,show value ∘ w = v from funext val]
      rw [walk,ExactSweep.run,gate,ih writes h]
      split <;> rfl
    | define d =>
      simp only [List.filterMap_cons,Event.definition,List.forall_mem_cons] at writes
      have next : arithmetic (d.op != .add) (w d.x) (w d.y) = digits n (d.result v) := by
        rw [exact _ range (fit _) (fit _),val,val]
        cases step : d.op <;> simp [step,Def.result,result]
      rw [walk,ExactSweep.run,next]
      by_cases small : d.result v < 2^(16*n)
      · rw [if_pos small]
        rw [Nat.pow_mul] at small
        obtain ⟨xs,x⟩ := Option.isSome_iff_exists.mp (digits_some.mpr (show d.result v < base^n from small))
        rw [x]
        exact ih writes.2 (store h writes.1 x)
      · rw [if_neg small]
        rw [Nat.pow_mul] at small
        have no : digits n (d.result v) = none :=
          Option.not_isSome_iff_eq_none.mp (fun y => small (digits_some.mp y))
        rw [no]
        rfl

private theorem initial (n peak : Nat) :
    State n peak (Array.replicate (peak*n) 0) (Array.replicate peak 0) := by
  refine ⟨by simp,by simp,?_⟩
  intro k inside
  simp only [slice,Array.extract_replicate,Array.toList_replicate,
    Nat.min_eq_left (window n inside), Nat.add_sub_cancel_left,
    Array.getElem?_replicate,if_pos inside,Option.getD_some,digits_zero]

private theorem map_seed {n seed words} (h : List.mapM (digits n) seed = some words)
    (i : Nat) : digits n (values seed i) = some (words[i]?.getD (List.replicate n 0)) := by
  induction seed generalizing words i with
  | nil =>
    simp at h
    subst words
    simp [values,digits_zero]
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,ra,as,ras,rfl⟩ := h
    cases i
    · simpa [values] using ra
    · rename_i k
      simpa [values] using ih ras k

private theorem encode {n xs} (small : ∀ x ∈ xs, x < 2^(16*n)) :
    ∃ words, List.mapM (digits n) xs = some words := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp small
    rw [Nat.pow_mul] at h
    obtain ⟨a,ra⟩ := Option.isSome_iff_exists.mp (digits_some.mpr (show x < base^n from h))
    obtain ⟨as,ras⟩ := ih t
    exact ⟨a::as,by simp [List.mapM_cons,ra,ras]⟩
end Scratch

-- Expand the permanent inputs once. Only generated words use scratch.
-- Every subsequent arithmetic operation, copy and observation uses limbs.
def replay (p : Plan) (c : SlotSweep.Colors) (data : List Nat) : Option (List Words) := do
  let n := p.width/16
  let seed ← fill (mask p.slots (definitions .opening p)) data
  let words ← seed.mapM (digits n)
  let inputs := words.toArray
  Scratch.walk n c (fun i => inputs[i]?.getD (List.replicate n 0))
    (ExactSweep.events p) (Array.replicate (c.peak*n) 0)

theorem replay_eq {p : Plan} {n} (size : p.width = 16*n) (range : n ≤ 32)
    {c} (valid : ExactSweep.validate p c = true) (data) :
    replay p c data = (ExactSweep.replayExact p c data).bind (List.mapM (digits n)) := by
  have width : p.width/16 = n := by omega
  rw [replay,width]
  cases h : fill (mask p.slots (definitions .opening p)) data with
  | none => simp [ExactSweep.replayExact,h]
  | some seed =>
    cases s : seed.mapM (digits n) with
    | none =>
      cases report : ExactSweep.replayExact p c data with
      | none => simp [s]
      | some xs =>
        have ok := ExactSweep.seed_bound valid h report
        rw [size] at ok
        obtain ⟨words,good⟩ := Scratch.encode ok
        rw [s] at good
        contradiction
    | some words =>
      have address (i : Nat) : c.slot i ≤ c.peak := by
        have := ExactSweep.address valid i
        split at this <;> omega
      have writes : ∀ d ∈ (ExactSweep.events p).filterMap ExactSweep.Event.definition,
          c.slot d.z < c.peak := by
        rw [(ExactSweep.traversal p).1]
        exact fun _ hd => ExactSweep.hidden_slot valid (List.mem_map_of_mem hd)
      simp only [ExactSweep.replayExact,h,size,Option.bind_eq_bind,Option.bind_some,s,List.getElem?_toArray]
      exact Scratch.walk_eq range (Scratch.map_seed s) address writes (Scratch.initial n _)

theorem replay_iff {source p} (parsed : TextRecord.decodePlan source = some p)
    {c data words} (valid : ExactSweep.validate p c = true) :
    replay p c data = some words ↔ ∃ full xs, reconstruct p data = some full ∧
        prepare p full = some xs ∧ check p full = true ∧
        xs.mapM (digits (p.width/16)) = some words := by
  obtain ⟨n,size,_,range,_⟩ := TextRecord.decoded_layout parsed
  rw [replay_eq size range valid, Option.bind_eq_some_iff,show p.width/16 = n by omega]
  simp only [ExactSweep.replay_iff valid]
  grind

#print axioms digits_iff
#print axioms exact
#print axioms accepted
#print axioms matches_iff
#print axioms order_eq
#print axioms gate_eq
#print axioms Scratch.capacity
#print axioms Scratch.read_copy
#print axioms replay_eq
#print axioms replay_iff

end No.RecordLimbs
