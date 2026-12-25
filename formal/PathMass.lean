import BitTape

/- The answer table stores one bit per place, with the units bit
   first. Adding a mass (width, depth) starts at that depth and carries
   toward the front. Less significant stored bits stay untouched. -/
namespace No.PathMass
open BitTape

abbrev Bits := List Bool

private def carry : Nat → Bits → Option Bits
  | 0,ds => some ds
  | _+1,[] => none
  | w+1,b::ds => do
    let total := w+1+b.toNat
    return (total%2 == 1) :: (← carry (total/2) ds)

private theorem low (b : Bool) (ds : Bits) :
    number (b::ds).reverse = 2*number ds.reverse + b.toNat := by
  rw [List.reverse_cons,number_snoc]

private theorem carried {ds es w} (ok : carry w ds = some es) :
    es.length = ds.length ∧ number es.reverse = number ds.reverse + w := by
  induction ds generalizing w es with
  | nil =>
    cases w
    · cases ok; simp
    · contradiction
  | cons b ds ih =>
    cases w with
    | zero => cases ok; simp
    | succ w =>
      obtain ⟨tail,step,eq⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨len,val⟩ := ih step
      cases eq
      rw [List.length_cons,len,List.length_cons,low,low,val]
      cases h : (w+1+b.toNat)%2 == 1 <;> simp at h ⊢ <;> omega

private theorem capacity (ds : Bits) (w : Nat) :
    (carry w ds).isSome = true ↔ number ds.reverse + w < 2^ds.length := by
  constructor
  · intro hit
    obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨len,val⟩ := carried ok
    simpa only [List.length_reverse,len,val] using (canonical out.reverse).1
  · induction ds generalizing w with
    | nil =>
      cases w
      · intro; rfl
      · simp [number]
    | cons b ds ih =>
      intro small
      cases w with
      | zero => rfl
      | succ w =>
        rw [low,List.length_cons,Nat.pow_succ] at small
        have possible := ih ((w+1+b.toNat)/2) (by omega)
        obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp possible
        simp [carry,ok]

-- The machine loop uses one word throughout, including on the first
-- charge of a full 32-bit local interval.
private def loop (w : UInt64) (ds : Bits) : Option Bits := do
  if w == 0 then return ds
  let b::rest := ds | none
  let t := w + b.toNat.toUInt64
  return ((t &&& 1).toUInt8 == 1) :: (← loop (t >>> 1) rest)

private theorem loop_eq {w : UInt64} (small : w.toNat ≤ 2^32) (ds : Bits) :
    loop w ds = carry w.toNat ds := by
  induction ds generalizing w with
  | nil =>
    rw [loop]
    cases eq : w.toNat <;> simp [← UInt64.toNat_inj,eq,carry]
    simp
  | cons b ds ih =>
    let t := w + b.toNat.toUInt64
    have room : w.toNat+b.toNat < 2^64 := by cases b <;> simp <;> omega
    have value : t.toNat = w.toNat+b.toNat := by
      have bit : b.toNat.toUInt64.toNat = b.toNat := by cases b <;> rfl
      rw [UInt64.toNat_add,bit,Nat.mod_eq_of_lt room]
    have next : (t >>> 1).toNat = (w.toNat+b.toNat)/2 := by
      rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,value]
      rfl
    have digit : ((t &&& 1).toUInt8 == 1) = ((w.toNat+b.toNat)%2 == 1) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← UInt8.toNat_inj,
        UInt64.toNat_toUInt8,UInt64.toNat_and,value]
      change (w.toNat+b.toNat &&& 1)%256 = 1 ↔ _
      rw [Nat.and_one_is_mod,Nat.mod_eq_of_lt (by omega : (w.toNat+b.toNat)%2 < 256)]
    have bound : (t >>> 1).toNat ≤ 2^32 := by
      rw [next]
      cases b <;> simp <;> omega
    have test : (w == 0) = (w.toNat == 0) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,← UInt64.toNat_inj]
      rfl
    rw [loop,test]
    cases eq : w.toNat with
    | zero => rfl
    | succ v =>
      change (do return ((t &&& 1).toUInt8 == 1) :: (← loop (t >>> 1) ds)) = _
      rw [digit,ih bound,next,eq,carry]

private def pad (m : Bits) (depth : Nat) :=
  m ++ List.replicate (depth+1 - m.length) false

private def changeAt (m : Bits) (depth : Nat) (f : Bits → Option Bits) : Option Bits := do
  let all := pad m depth
  let top ← f (all.take (depth+1)).reverse
  return top.reverse ++ all.drop (depth+1)

def add (m : Bits) (width depth : Nat) := changeAt m depth (carry width)

def wordAdd (m : Bits) (width : UInt64) (depth : Nat) := changeAt m depth (loop width)

theorem machine (m : Bits) {w : Nat} (bound : w ≤ 2^32) (depth : Nat) :
    wordAdd m w.toUInt64 depth = add m w depth := by
  have fit : w.toUInt64.toNat = w := Nat.mod_eq_of_lt (by omega)
  have same : loop w.toUInt64 = carry w :=
    funext fun ds => (loop_eq (w:=w.toUInt64) (by omega) ds).trans (by rw [fit])
  rw [wordAdd,add,same]

def units (n : Nat) (m : Bits) := number m * 2^(n+1-m.length)

private theorem length_pad (m depth) : (pad m depth).length = max m.length (depth+1) := by
  simp [pad];omega

variable {m out : Bits} {depth width n : Nat}

private theorem padded (old : m.length ≤ n+1) (enough : depth ≤ n) :
    units n (pad m depth) = units n m := by
  rw [units,length_pad,pad,number_append,(number_padding _).1,List.length_replicate,Nat.add_zero,
    Nat.mul_assoc,←Nat.pow_add,units]
  congr 2
  omega

private theorem pieces (old : m.length ≤ n+1) (enough : depth ≤ n) :
    let all := pad m depth
    units n m = number (all.take (depth+1)) * 2^(n-depth) +
      number (all.drop (depth+1)) * 2^(n+1-all.length) := by
  intro all
  have split := number_append (all.take (depth+1)) (all.drop (depth+1))
  rw [List.take_append_drop] at split
  have len := length_pad m depth
  rw [←padded old enough]
  change number all * 2^(n+1-all.length) = _
  rw [split,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,List.length_drop]
  have length : all.length = max m.length (depth+1) := len
  rw [show all.length - (depth+1) + (n+1-all.length) = n-depth by omega]

-- Each successful call preserves the entire less-significant suffix,
-- including when it returns immediately after the first carry.
theorem added (old : m.length ≤ n+1) (enough : depth ≤ n)
    (ok : add m width depth = some out) :
    out.length = max m.length (depth+1) ∧
    out.drop (depth+1) = m.drop (depth+1) ∧
    units n out = units n m + width * 2^(n-depth) := by
  let all := pad m depth
  obtain ⟨ds,hit,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨len,same⟩ := carried hit
  rw [List.reverse_reverse] at same
  have full : all.length = max m.length (depth+1) := length_pad ..
  have high : ds.reverse.length = depth+1 := by
    rw [List.length_reverse,len,List.length_reverse,List.length_take,length_pad]
    omega
  have lowSize := List.length_drop (i:=depth+1) (l:=all)
  have size : (ds.reverse ++ all.drop (depth+1)).length = all.length := by
    rw [List.length_append,high,lowSize]
    omega
  cases done
  refine ⟨size.trans full,?_,?_⟩
  · rw [←high,List.drop_left,high]
    by_cases fit : depth+1 ≤ m.length
    · simp [pad,Nat.sub_eq_zero_of_le fit]
    · rw [List.drop_eq_nil_of_le (by rw [length_pad]; omega),List.drop_eq_nil_of_le (by omega)]
  · change number (ds.reverse ++ all.drop (depth+1)) *
      2^(n+1-(ds.reverse ++ all.drop (depth+1)).length) = _
    rw [size,number_append,same,Nat.add_mul,Nat.mul_assoc,←Nat.pow_add,lowSize,
      show all.length - (depth+1) + (n+1-all.length) = n-depth by omega,
      pieces old enough,Nat.add_mul]
    dsimp only [all]
    omega

-- An overflow aborts enumeration. Only successful results expose a
-- new vector, with no rollback assumption on the aborted scratch table.
theorem capacity_iff (old : m.length ≤ n+1) (enough : depth ≤ n) :
    (add m width depth).isSome = true ↔ units n m + width * 2^(n-depth) < 2^(n+1) := by
  constructor
  · intro ok
    obtain ⟨out,step⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨len,_,amount⟩ := added old enough step
    rw [←amount,units]
    have bound := Nat.mul_lt_mul_of_pos_right (canonical out).1
      (Nat.pow_pos (by decide : 0 < 2) (n:=n+1-out.length))
    rwa [←Nat.pow_add,Nat.add_sub_of_le (by omega : out.length ≤ n+1)] at bound
  intro small
  rw [pieces old enough] at small
  have carryFits : (carry width ((pad m depth).take (depth+1)).reverse).isSome := by
    rw [capacity,List.reverse_reverse,List.length_reverse,List.length_take,length_pad,
      Nat.min_eq_left (by omega)]
    apply Nat.lt_of_mul_lt_mul_right (a:=2^(n-depth))
    rw [Nat.add_mul,←Nat.pow_add,show depth+1+(n-depth) = n+1 by omega]
    omega
  obtain ⟨_,result⟩ := Option.isSome_iff_exists.mp carryFits
  simp [add,changeAt,result]

theorem accepted (old : m.length ≤ n+1) (enough : depth ≤ n)
    (small : units n m + width * 2^(n-depth) ≤ 2^n) : (add m width depth).isSome := by
  apply (capacity_iff old enough).mpr
  rw [Nat.pow_succ]
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  omega

def isOne : Bits → Bool
  | true::tail => tail.all (!·)
  | _ => false

private theorem zero_iff (ds : Bits) : number ds = 0 ↔ ds.all (!·) = true := by
  induction ds with
  | nil => simp [number]
  | cons b ds ih =>
    rw [number,List.foldl_cons,start_value]
    cases b <;> simp [push,ih]

theorem one_iff (old : m.length ≤ n+1) :
    isOne m = true ↔ units n m = 2^n := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  cases m with
  | nil => simp [isOne,units,number,Nat.ne_of_lt pos]
  | cons b ds =>
    rw [List.length_cons] at old
    have fits := (canonical ds).1
    have extra : n = ds.length + (n-ds.length) := by omega
    rw [units,List.length_cons,show n+1-(ds.length+1) = n-ds.length by omega]
    conv => rhs;rhs;rw [extra,Nat.pow_add]
    rw [Nat.mul_right_cancel_iff (Nat.pow_pos (by decide)),number,List.foldl_cons,start_value]
    cases b
    · simp [push,isOne]; omega
    · rw [isOne,←zero_iff]
      simp [push]

abbrev Charge := Nat × Nat

def amount (n : Nat) (xs : List Charge) :=
  (xs.map (fun wd => wd.1 * 2^(n - wd.2))).sum

def accumulate (xs : List Charge) (m : Bits := []) :=
  xs.foldlM (fun ds wd => add ds wd.1 wd.2) m

-- A healthy traversal need never roll over the units bit. The
-- arithmetic bound is on total received mass, independent of order.
theorem accumulated {xs : List Charge} (space : m.length ≤ n+1)
    (precision : ∀ x ∈ xs, x.2 ≤ n)
    (paid : units n m + amount n xs ≤ 2^n) :
    ∃ ds, accumulate xs m = some ds ∧ ds.length ≤ n+1 ∧
      units n ds = units n m + amount n xs := by
  induction xs generalizing m with
  | nil => exact ⟨m,rfl,space,by simp [amount]⟩
  | cons x xs ih =>
    obtain ⟨current,remaining⟩ := List.forall_mem_cons.mp precision
    have total : amount n (x::xs) = x.1 * 2^(n-x.2) + amount n xs := by simp [amount]
    rw [total] at paid ⊢
    obtain ⟨next,step⟩ := Option.isSome_iff_exists.mp
      (accepted (width:=x.1) space current (by omega))
    obtain ⟨len,_,value⟩ := added space current step
    obtain ⟨result,done,size,exact⟩ := ih (m:=next) (by omega) remaining (by omega)
    refine ⟨result,?_,size,by omega⟩
    simpa [accumulate,step] using done

-- Successful additions have an exact sum even if the caller supplied
-- overlapping intervals. This direction requires no budget premise.
theorem measured {xs : List Charge} (space : m.length ≤ n+1)
    (precision : ∀ x ∈ xs, x.2 ≤ n)
    (ok : accumulate xs m = some out) :
    out.length ≤ n+1 ∧ units n out = units n m + amount n xs := by
  induction xs generalizing m with
  | nil =>
    cases ok
    exact ⟨space,by simp [amount]⟩
  | cons x xs ih =>
    obtain ⟨current,remaining⟩ := List.forall_mem_cons.mp precision
    obtain ⟨next,step,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨len,_,value⟩ := added space current step
    have total : amount n (x::xs) = x.1 * 2^(n-x.2) + amount n xs := by simp [amount]
    obtain ⟨size,sum⟩ := ih (m:=next) (by omega) remaining done
    exact ⟨size,by rw [total];omega⟩

#print axioms measured

theorem charged {xs : List Charge} (precision : ∀ x ∈ xs, x.2 ≤ n)
    (paid : amount n xs ≤ 2^n) :
    ∃ ds, accumulate xs = some ds ∧ units n ds = amount n xs ∧
      (isOne ds = true ↔ amount n xs = 2^n) := by
  have zero : units n [] = 0 := by simp [units,number]
  obtain ⟨ds,done,space,value⟩ := accumulated (m:=[]) (by simp) precision (by omega)
  rw [zero,Nat.zero_add] at value
  exact ⟨ds,done,value,by rw [one_iff space,value]⟩

-- Unchanged least significant suffix even when carry propagates
-- through several previously occupied positions.
#guard Id.run do
  let some a := accumulate [(7,4),(1,1)] | return false
  let some b := add a 1 4 | return false
  return a == [false,true,true,true,true] && !isOne a && isOne b &&
    accumulate [(1,4),(7,4),(1,1)] == some b && (wordAdd b 1 0).isNone

#print axioms accumulated
#print axioms charged
#print axioms machine
#print axioms added
#print axioms capacity_iff
#print axioms accepted
#print axioms one_iff
end No.PathMass
