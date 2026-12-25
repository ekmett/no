import AnswerKey

/- Decimal output in numbers/src/nat.rs and decoder/answers.rs.
   The producer has no record-width or input-token bound. -/
namespace No.AnswerKey

abbrev Limbs32 := List UInt32

def magnitude (xs : Limbs32) := Limbs.value base (xs.map UInt32.toNat)

def normalize (xs : Limbs32) := (xs.reverse.dropWhile (· == 0)).reverse

theorem normalized (xs : Limbs32) :
    LimbOrder.Trimmed ((normalize xs).map UInt32.toNat) ∧
      magnitude (normalize xs) = magnitude xs := by
  simpa [normalize,magnitude] using unpad xs.reverse

private theorem empty_iff {xs : Limbs32}
    (trim : LimbOrder.Trimmed (xs.map UInt32.toNat)) : xs = [] ↔ magnitude xs = 0 := by
  constructor
  · rintro rfl; rfl
  intro zero
  by_cases empty : xs = []
  · exact empty
  have pos : 1 ≤ magnitude xs := LimbOrder.lower (base:=base) (i:=0) (by decide) trim
    (by simpa [List.length_pos_iff] using empty)
  omega

private def combine (x : UInt32) (r : UInt64) := (r <<< 32) + x.toUInt64

-- For a nonzero limb divisor, the incoming remainder and the next
-- limb fit in a UInt64. The quotient fits in the vacated UInt32 slot.
theorem combine_ok (d x : UInt32) {r : UInt64} (small : r.toNat < d.toNat) :
    let c := combine x r
    c.toNat = base*r.toNat + x.toNat ∧
    (c/d.toUInt64).toUInt32.toNat = c.toNat/d.toNat ∧
    (c%d.toUInt64).toNat = c.toNat%d.toNat := by
  have lo := x.toNat_lt
  have hi := d.toNat_lt
  have pos : 0 < d.toNat := by omega
  have same : (combine x r).toNat = base*r.toNat + x.toNat := by
    rw [combine,UInt64.toNat_add,UInt64.toNat_shiftLeft,UInt32.toNat_toUInt64,Nat.shiftLeft_eq]
    change (r.toNat*base % 2^64 + x.toNat) % 2^64 = _
    unfold base
    rw [Nat.mod_eq_of_lt (by omega : r.toNat * 2^32 < 2^64),Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm r.toNat]
  refine ⟨same,?_,?_⟩
  · rw [UInt64.toNat_toUInt32,UInt64.toNat_div,UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul pos).2 (by rw [same]; unfold base; omega))
  · rw [UInt64.toNat_mod,UInt32.toNat_toUInt64]

-- The high suffix is processed first. Its remainder is the carry
-- into the current limb, and all lower input limbs are untouched.
def divideLimb (d : UInt32) : Limbs32 → Limbs32 × UInt64
  | [] => ([],0)
  | x::xs =>
    let (qs,r) := divideLimb d xs
    let c := combine x r
    ((c/d.toUInt64).toUInt32::qs,c%d.toUInt64)

theorem division_limb (d : UInt32) (pos : 0 < d.toNat) (xs : Limbs32) :
    let (qs,r) := divideLimb d xs
    qs.length = xs.length ∧ r.toNat < d.toNat ∧
    magnitude xs = d.toNat*magnitude qs + r.toNat := by
  induction xs with
  | nil => exact ⟨rfl,pos,by simp [magnitude, Limbs.value]⟩
  | cons x xs ih =>
    rw [divideLimb]
    cases result : divideLimb d xs with
    | mk qs r =>
      rw [result] at ih
      obtain ⟨size,small,eq⟩ := ih
      obtain ⟨same,q,rem⟩ := combine_ok d x small
      have value (x : UInt32) (xs) : magnitude (x::xs) = x.toNat + base*magnitude xs := rfl
      dsimp only
      rw [List.length_cons,List.length_cons,size,value,value,eq,q,rem,same]
      refine ⟨rfl,Nat.mod_lt _ pos,?_⟩
      rw [Nat.mul_add base, Nat.mul_add d.toNat, Nat.mul_left_comm base d.toNat]
      have qr := Nat.div_add_mod (base*r.toNat + x.toNat) d.toNat
      omega

theorem divideLimb_exact (d : UInt32) (pos : 0 < d.toNat) (xs : Limbs32) :
    let (qs,r) := divideLimb d xs
    LimbOrder.Trimmed ((normalize qs).map UInt32.toNat) ∧
    magnitude (normalize qs) = magnitude xs / d.toNat ∧
    r.toNat = magnitude xs % d.toNat ∧ r.toUInt32.toNat = r.toNat := by
  have facts := division_limb d pos xs
  cases result : divideLimb d xs with
  | mk qs r =>
    rw [result] at facts
    obtain ⟨_,small,eq⟩ := facts
    obtain ⟨trim,same⟩ := normalized qs
    dsimp only
    rw [same,eq,Nat.add_comm (d.toNat * magnitude qs)]
    refine ⟨trim,?_,?_,?_⟩
    · rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
    · rw [UInt64.toNat_toUInt32]
      exact Nat.mod_eq_of_lt (Nat.lt_trans small d.toNat_lt)

-- Saturate the intermediate carry and the quotient limb at once.
#guard Id.run do
  let d : UInt32 := 0xffffffff
  let (qs,r) := divideLimb d [d,d-1]
  return normalize qs == [d] && r.toUInt32 == d-1

def divide := divideLimb 10

theorem division (xs : Limbs32) :
    let (qs,r) := divide xs
    qs.length = xs.length ∧ r.toNat < 10 ∧ magnitude xs = 10*magnitude qs + r.toNat :=
  division_limb 10 (by decide) xs

private def digit (r : UInt64) := Char.ofNat ((48 : UInt8) + r.toUInt8).toNat

private theorem symbol {r : UInt64} (small : r.toNat < 10) :
    digit r = Nat.digitChar r.toNat := by
  have all : ∀ i : Fin 10, digit i.val.toUInt64 = Nat.digitChar i.val := by decide
  simpa using all ⟨r.toNat,small⟩

-- A nonzero quotient requires another division. The supplied bound
-- is only for totality and cannot truncate a positive suffix.
private def loop : Nat → Limbs32 → List Char → List Char
  | 0,_,rev => rev
  | _+1,[],rev => rev
  | n+1,x::xs,rev =>
    let (qs,r) := divide (x::xs)
    loop n (normalize qs) (rev ++ [digit r])

private theorem loop_eq {n xs} (trim : LimbOrder.Trimmed (List.map UInt32.toNat xs))
    (pos : magnitude xs ≠ 0) (room : magnitude xs < n) (rev) :
    (loop n xs rev).reverse = Nat.toDigitsCore 10 n (magnitude xs) rev.reverse := by
  induction n generalizing xs rev with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [loop,Nat.toDigitsCore]
      have facts := division (x::xs)
      cases result : divide (x::xs) with
      | mk qs r =>
        rw [result] at facts
        obtain ⟨_,small,eq⟩ := facts
        obtain ⟨clean,same⟩ := normalized qs
        have quot : magnitude (x::xs) / 10 = magnitude (normalize qs) := by omega
        have rem : magnitude (x::xs) % 10 = r.toNat := by omega
        dsimp only
        rw [quot,rem,← symbol small]
        split
        · next zero =>
          rw [(empty_iff clean).mpr zero]
          cases n <;> simp [loop]
        · next nonzero =>
          rw [ih clean nonzero (by omega)]
          simp

def decimal (xs : Limbs32) :=
  let ds := normalize xs
  if ds.isEmpty then "0" else String.mk (loop (magnitude ds+1) ds []).reverse

theorem decimal_eq (xs : Limbs32) : decimal xs = toString (magnitude xs) := by
  obtain ⟨clean,same⟩ := normalized xs
  simp only [decimal,List.isEmpty_iff]
  split
  · next empty =>
    rw [← same,(empty_iff clean).mp empty]
    rfl
  · next nonempty =>
    have pos := mt (empty_iff clean).mpr nonempty
    rw [loop_eq clean pos (Nat.lt_succ_self _),same]
    rfl

-- Only multi-limb arguments enter the long division loop.
private def text : Limbs32 → String
  | [] => "0"
  | [x] => toString x.toNat
  | xs => decimal xs

private theorem text_eq (xs : Limbs32) : text xs = toString (magnitude xs) := by
  match xs with
  | [] => rfl
  | [x] => simp [text,magnitude,Limbs.value]
  | _::_::_ => exact decimal_eq _

def Frame.spell (hidden : Bool) (f : Frame) : String :=
  let body := if f.tag = .negative then "-" ++ text f.limbs else text f.limbs
  if hidden then "{" ++ body ++ "}"
  else if f.tag = .negative then "(" ++ body ++ ")"
  else body

theorem spell_eq {x : Cell} (valid : x.Valid) (hidden : Bool) :
    Frame.spell hidden x.frame = AnswerSupport.argument hidden x.value := by
  have value : magnitude x.frame.limbs = x.digits.magnitude := (Digits.exact valid.1).2
  have sign : x.tag = .negative ↔ x.value < 0 := by
    have pos := valid.2
    unfold Cell.value
    split <;> simp_all
  have abs : x.value.natAbs = x.digits.magnitude := by
    unfold Cell.value
    split <;> simp
  rw [Frame.spell,text_eq,value,AnswerSupport.argument,abs]
  simp only [Cell.frame,sign]
  cases hidden <;> by_cases neg : x.value < 0 <;> simp [neg,String.append_assoc]
  all_goals rw [← String.append_assoc]; rfl

-- The output builder visits the source spine in order. Implicit
-- fields keep braces even when the contained integer is negative.
def writeKey (head : String) (hidden : Nat → Bool) (parts : List Part) :=
  String.intercalate " " (head :: (arguments parts).mapIdx (fun i => Frame.spell (hidden i)))

theorem write_eq {xs : List Cell} (valid : Valid xs) (head : String) (hidden : Nat → Bool) :
    writeKey head hidden (encode xs) =
      String.intercalate " " (head :: (xs.map Cell.value).mapIdx (fun i => AnswerSupport.argument (hidden i))) := by
  rw [writeKey,arguments_eq]
  congr 2
  induction xs generalizing hidden with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    simp only [List.map_cons,List.mapIdx_cons,spell_eq ok,ih rest (fun i => hidden (i+1))]

theorem explicit {xs : List Cell} (valid : Valid xs) (q : SignedText.Query) :
    writeKey q.name (fun _ => false) (encode xs) =
      AnswerSupport.render q (xs.map Cell.value) := by
  have fields (xs : List Int) : xs.mapIdx (fun _ => AnswerSupport.argument false) =
      xs.map (AnswerSupport.argument false) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.mapIdx_cons,ih]; rfl
  rw [write_eq valid,fields]
  rfl

#guard Id.run do
  let n : Cell := ⟨.negative,.pooled ([1] ++ List.replicate 18 0 ++ [1])⟩
  let x : Cell := ⟨.nonnegative,.inline [10000000001,0,0,0]⟩
  let z : Cell := ⟨.nat,.inline [0,0,0,0]⟩
  let mag := toString ((2:Nat)^608+1)
  return writeKey "p" (· == 0) (encode [n,z,x,n]) ==
    "p {-" ++ mag ++ "} 0 10000000001 (-" ++ mag ++ ")"

#print axioms normalized
#print axioms combine_ok
#print axioms divideLimb_exact
#print axioms division
#print axioms decimal_eq
#print axioms spell_eq
#print axioms write_eq
#print axioms explicit
end No.AnswerKey
