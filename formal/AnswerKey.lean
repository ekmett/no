import LimbOrder
import SwapRemove

/- Numeric order of decoder/answers.rs keys. Input is the magnitude
   returned by its own number pool, never an escaped word address. -/
namespace No.AnswerKey

abbrev base : Nat := 2^32

inductive Digits where
  | inline (words : List UInt64)
  | pooled (limbs : List UInt32)

def Digits.magnitude : Digits → Nat
  | .inline xs => Limbs.value (2^64) (xs.map UInt64.toNat)
  | .pooled xs => Limbs.value base (xs.map UInt32.toNat)

def Digits.Valid : Digits → Prop
  | .inline _ => True
  | .pooled xs => LimbOrder.Trimmed (xs.map UInt32.toNat)

private def halves (x : UInt64) := [(x >>> 32).toUInt32,x.toUInt32]

-- Inline storage has four 64-bit words. The identity holds for
-- any number of them. Pooled storage supplies minimal 32-bit limbs.
def Digits.append : Digits → List UInt32
  | .inline xs => (xs.reverse.flatMap halves).dropWhile (· == 0)
  | .pooled xs => xs.reverse

theorem unpad (xs : List UInt32) :
    let ds := (xs.dropWhile (· == 0)).reverse.map UInt32.toNat
    LimbOrder.Trimmed ds ∧
      Limbs.value base ds = Limbs.value base (xs.reverse.map UInt32.toNat) := by
  induction xs with
  | nil => simp [LimbOrder.Trimmed]
  | cons x xs ih =>
    by_cases zero : x = 0
    · subst x
      simp only [List.reverse_cons,List.map_append,List.map_singleton,Limbs.concat]
      simpa [Limbs.value] using ih
    · rw [List.dropWhile_cons_of_neg (by simpa)]
      refine ⟨?_,rfl⟩
      simpa [LimbOrder.Trimmed,← UInt32.toNat_inj] using zero

private theorem split_value (xs : List UInt64) :
    Limbs.value base ((xs.reverse.flatMap halves).reverse.map UInt32.toNat) =
      Limbs.value (2^64) (xs.map UInt64.toNat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.flatMap_append,List.reverse_append,List.map_append,Limbs.concat,ih,
      List.map_cons,Limbs.value]
    have low : x.toUInt32.toNat + base * (x >>> 32).toUInt32.toNat = x.toNat := by
      rw [UInt64.toNat_toUInt32,UInt64.toNat_toUInt32,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
      change x.toNat % base + base * (x.toNat / base % base) = x.toNat
      have hi : x.toNat / base < base := Nat.div_lt_of_lt_mul x.toNat_lt
      rw [Nat.mod_eq_of_lt hi,Nat.mod_add_div]
    simp only [halves,List.flatMap_singleton,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.map_cons,List.map_nil,Limbs.value,Nat.mul_zero,Nat.add_zero,low]
    simp [show base^2 = 2^64 by decide]

theorem Digits.exact {d : Digits} (valid : d.Valid) :
    let ds := d.append.reverse.map UInt32.toNat
    LimbOrder.Trimmed ds ∧ Limbs.value base ds = d.magnitude := by
  cases d with
  | inline xs =>
    obtain ⟨trim,same⟩ := unpad (xs.reverse.flatMap halves)
    exact ⟨trim,same.trans (split_value xs)⟩
  | pooled xs => simp [Digits.append,Digits.magnitude,Digits.Valid] at valid ⊢; exact valid

inductive Tag where
  | nat | negative | nonnegative
  deriving DecidableEq

def Tag.rank : Tag → Nat
  | .nat => 0
  | .negative => 1
  | .nonnegative => 2

inductive Part where
  | tag (t : Tag)
  | limb (x : UInt32)

structure Cell where
  tag : Tag
  digits : Digits

def Cell.Valid (x : Cell) :=
  x.digits.Valid ∧ (x.tag = .negative → 0 < x.digits.magnitude)

def Cell.value (x : Cell) : Int :=
  if x.tag = .negative then -(x.digits.magnitude : Int) else (x.digits.magnitude : Int)

def Cell.isInt (x : Cell) := decide (x.tag ≠ .nat)

def Cell.append (x : Cell) := x.digits.append.map Part.limb ++ [.tag x.tag]

structure Frame where
  tag : Tag
  limbs : List UInt32

def Cell.frame (x : Cell) : Frame := ⟨x.tag,x.digits.append.reverse⟩

def Frame.parts (f : Frame) := Part.tag f.tag :: f.limbs.map Part.limb

private def magnitudeOrder (x y : Frame) :=
  (compare x.parts.length y.parts.length).then
    (LimbOrder.high id (x.limbs.map UInt32.toNat) (y.limbs.map UInt32.toNat))

-- Rust counts the tag in both argument lengths.
private theorem magnitude_eq (x y : Frame) :
    magnitudeOrder x y = LimbOrder.order (x.limbs.map UInt32.toNat) (y.limbs.map UInt32.toNat) := by
  simp [magnitudeOrder,Frame.parts,LimbOrder.order,Nat.compare_eq_ite_lt]

def Frame.cmp (x y : Frame) :=
  let m := magnitudeOrder x y
  (compare x.tag.rank y.tag.rank).then (if x.tag = .negative then m.swap else m)

private theorem fit (xs : List UInt32) : Limbs.Valid base (xs.map UInt32.toNat) := by
  intro x mem
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  exact y.toNat_lt

theorem frame_cmp {x y : Cell} (hx : x.Valid) (hy : y.Valid) :
    Frame.cmp x.frame y.frame =
      (compare x.isInt y.isInt).then (compare x.value y.value) := by
  obtain ⟨tx,vx⟩ := Digits.exact hx.1
  obtain ⟨ty,vy⟩ := Digits.exact hy.1
  simp only [Frame.cmp,magnitude_eq,Cell.frame,LimbOrder.canonical (by decide : 0 < base) (fit _) (fit _) tx ty,vx,vy]
  have px := hx.2
  have py := hy.2
  cases a : x.tag <;> cases b : y.tag <;>
    simp [Cell.isInt,Cell.value,a,b,Tag.rank] at px py ⊢
  all_goals try rfl
  all_goals simp only [Nat.compare_eq_ite_lt,Int.compare_eq_ite_lt]
  all_goals repeat' split
  all_goals first | rfl | omega

private theorem frame_eq {x y : Frame} : Frame.cmp x y = .eq ↔ x = y := by
  have inj (xs ys : List UInt32) :
      xs.map UInt32.toNat = ys.map UInt32.toNat ↔ xs = ys := by
    refine ⟨fun eq => ?_,congrArg _⟩
    simpa [List.map_map,Function.comp_def] using congrArg (List.map Nat.toUInt32) eq
  obtain ⟨a,xs⟩ := x
  obtain ⟨b,ys⟩ := y
  cases a <;> cases b <;>
    simp [Frame.cmp,magnitude_eq,Tag.rank,Ordering.then_eq_eq,LimbOrder.order_eq,inj]

-- The LF spine visits arguments right to left. Each magnitude is
-- appended high end first, then its tag. A single reverse repairs both.
def encode (xs : List Cell) := (xs.reverse.flatMap Cell.append).reverse

theorem encoded (xs : List Cell) :
    encode xs = (xs.map Cell.frame).flatMap Frame.parts := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encode,List.reverse_cons,List.flatMap_append,List.reverse_append,← encode,ih]
    simp [Cell.append,Cell.frame,Frame.parts]

-- Group by the same adjacency rule as chunk_by. A limb continues
-- the preceding argument, while a tag starts a new argument.
private def group : List Part → List UInt32 × List Frame
  | [] => ([],[])
  | .limb d::ps => let (ds,fs) := group ps; (d::ds,fs)
  | .tag t::ps => let (ds,fs) := group ps; ([],⟨t,ds⟩::fs)

private theorem grouped (xs : List Frame) :
    group (xs.flatMap Frame.parts) = ([],xs) := by
  have aux (ds : List UInt32) (ps : List Part) :
      group (ds.map Part.limb ++ ps) = (ds ++ (group ps).1,(group ps).2) := by
    induction ds with
    | nil => simp
    | cons d ds ih => simp [group,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,Frame.parts,List.cons_append,group,aux,ih]
    simp

def arguments (ps : List Part) := (group ps).2

theorem arguments_eq (xs : List Cell) : arguments (encode xs) = xs.map Cell.frame := by
  rw [arguments,encoded,grouped]

-- The Rust loop zips corresponding arguments. Only when every
-- visited pair ties does it compare the full packed storage lengths.
private def zipped : List Frame → List Frame → Ordering
  | x::xs,y::ys => (Frame.cmp x y).then (zipped xs ys)
  | _,_ => .eq

def cmp (xs ys : List Part) :=
  (zipped (arguments xs) (arguments ys)).then (compare xs.length ys.length)

private theorem fallback (xs ys : List Frame) (n : Nat) :
    (zipped xs ys).then (compare
      (n + (xs.flatMap Frame.parts).length) (n + (ys.flatMap Frame.parts).length)) =
        List.compareLex Frame.cmp xs ys := by
  induction xs generalizing ys n with
  | nil =>
    cases ys <;> simp [zipped,Frame.parts,List.compareLex,Nat.compare_eq_ite_lt]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipped,Frame.parts,List.compareLex,Nat.compare_eq_ite_lt]
    | cons y ys =>
      rw [zipped,Ordering.then_assoc,List.compareLex_cons_cons]
      cases h : Frame.cmp x y with
      | lt | gt => rfl
      | eq =>
        obtain rfl := frame_eq.mp h
        simp only [Ordering.eq_then,List.flatMap_cons,List.length_append,← Nat.add_assoc]
        exact ih _ _

theorem cmp_eq (xs ys : List Cell) :
    cmp (encode xs) (encode ys) = List.compareLex Frame.cmp (xs.map Cell.frame) (ys.map Cell.frame) := by
  rw [cmp,arguments_eq,arguments_eq,encoded,encoded]
  simpa using fallback (xs.map Cell.frame) (ys.map Cell.frame) 0

def Valid (xs : List Cell) := ∀ x ∈ xs, x.Valid

private theorem read_eq {xs ys : List Cell} :
    encode xs = encode ys ↔ xs.map Cell.frame = ys.map Cell.frame := by
  rw [encoded,encoded]
  refine ⟨fun h => ?_,congrArg _⟩
  simpa [grouped] using congrArg group h

-- The map's ordering equality coincides with raw key equality, even
-- before imposing the pool's restrictions on canonical representations.
theorem tie (xs ys : List Cell) : cmp (encode xs) (encode ys) = .eq ↔ encode xs = encode ys := by
  rw [cmp_eq,read_eq]
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.compareLex]
    | cons y ys =>
      simp only [List.map_cons,List.compareLex_cons_cons,Ordering.then_eq_eq,List.cons.injEq,
        frame_eq,ih]

theorem injective {xs ys} (hx : Valid xs) (hy : Valid ys) :
    encode xs = encode ys ↔ xs.map Cell.isInt = ys.map Cell.isInt ∧ xs.map Cell.value = ys.map Cell.value := by
  rw [read_eq]
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      obtain ⟨vx,rx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨vy,ry⟩ := List.forall_mem_cons.mp hy
      simp only [List.map_cons,List.cons.injEq,← frame_eq,frame_cmp vx vy,
        Ordering.then_eq_eq,ih rx ry]
      simp [and_left_comm,and_comm,and_assoc]

theorem numeric {xs ys} (hx : Valid xs) (hy : Valid ys)
    (same : xs.map Cell.isInt = ys.map Cell.isInt) :
    cmp (encode xs) (encode ys) = .lt ↔ xs.map Cell.value < ys.map Cell.value := by
  rw [cmp_eq]
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.compareLex] at *
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨vx,rx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨vy,ry⟩ := List.forall_mem_cons.mp hy
      obtain ⟨hs,ts⟩ := List.cons.inj same
      simp only [List.map_cons,List.compareLex_cons_cons,frame_cmp vx vy,hs,
        show compare y.isInt y.isInt = .eq by simp,
        Ordering.eq_then,List.cons_lt_cons_iff]
      cases h : compare x.value y.value with
      | lt => simp [Int.compare_eq_lt.mp h]
      | gt =>
        have gt := Int.compare_eq_gt.mp h
        simp [show ¬x.value < y.value by omega,show x.value ≠ y.value by omega]
      | eq =>
        have eq : x.value = y.value := by simpa using h
        simpa [eq] using ih rx ry ts

def Typed (sorts : List Bool) (xs : List Cell) := Valid xs ∧ xs.map Cell.isInt = sorts

-- Distinct derivations can share a key. At a fixed signature they
-- alias exactly when their entire displayed numeric tuples agree.
theorem aliases {sorts x} {rows : List (List Cell)} (hx : Typed sorts x)
    (typed : ∀ y ∈ rows, Typed sorts y) :
    rows.countP (fun y => cmp (encode y) (encode x) == .eq) =
      (rows.map (·.map Cell.value)).count (x.map Cell.value) := by
  rw [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro y mem
  obtain ⟨valid,shape⟩ := typed y mem
  simp [tie,injective valid hx.1,shape,hx.2]

theorem ordered {sorts} {rows : List (List Cell)} (typed : ∀ y ∈ rows, Typed sorts y) :
    (rows.map encode).Pairwise (fun x y => cmp x y = .lt) ↔
      (rows.map (·.map Cell.value)).Pairwise (· < ·) := by
  rw [List.pairwise_map,List.pairwise_map]
  have eq {x y} (left : x ∈ rows) (right : y ∈ rows) :=
    numeric (typed _ left).1 (typed _ right).1 ((typed _ left).2.trans (typed _ right).2.symm)
  exact ⟨fun p => p.imp_of_mem (fun a b => (eq a b).mp),
    fun p => p.imp_of_mem (fun a b => (eq a b).mpr)⟩

-- The LF reader supplies the types and the census supplies coverage.
-- Binary-key order then fixes the same initial deck as numeric sorting.
def signature (a : AffineCover.Dense.Alternative) :=
  AnswerSupport.select a.mask (a.query.args.toList.map (fun x => !x.natural))

theorem sorted_table {a p} (ok : AffineLine.compile a = some p) {rows : List (List Cell)}
    (typed : ∀ y ∈ rows, Typed (signature a) y)
    (sorted : (rows.map encode).Pairwise (fun x y => cmp x y = .lt))
    (support : ∀ k, k ∈ rows.map (·.map Cell.value) ↔ ∃ vs, SignedText.Statement a.query vs ∧
      AnswerSupport.select a.mask vs.toList = k) (ts) :
    SwapRemove.draw (rows.map (·.map Cell.value)).toArray ts = AffineLine.order a p ts :=
  SwapRemove.sorted_table ok ((ordered typed).mp sorted) support ts

-- A high and low half, zero padding, and the same value in both
-- storage forms. The last field is the first distinguishing field.
#guard Id.run do
  let z : Cell := ⟨.nat,.inline [0,0,0,0]⟩
  let x : Cell := ⟨.nonnegative,.inline [2^32+1,0,0,0]⟩
  let y : Cell := ⟨.nonnegative,.pooled [1,1]⟩
  let n : Cell := ⟨.negative,.pooled [1,0,0,0,0,0,0,0,1]⟩
  let m : Cell := ⟨.negative,.pooled [0,0,0,0,0,0,0,0,1]⟩
  return cmp (encode [z,x,n]) (encode [z,y,m]) == .lt &&
    cmp (encode [z,x]) (encode [z,y]) == .eq &&
    cmp (encode [z,x]) (encode [z,y,m]) == .lt &&
    cmp (encode [z]) (encode [⟨.nonnegative,z.digits⟩]) == .lt

#print axioms unpad
#print axioms Digits.exact
#print axioms frame_cmp
#print axioms encoded
#print axioms arguments_eq
#print axioms cmp_eq
#print axioms tie
#print axioms injective
#print axioms numeric
#print axioms aliases
#print axioms ordered
#print axioms sorted_table
end No.AnswerKey
