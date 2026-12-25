import IntegerWords
import PoolChains

/- Exact signed updates of numbers/src/lib.rs. Public operations
   resolve operands in one live store. The specification fixes both
   the returned word and the new store including bucket links. -/
namespace No.WordPool.Arithmetic
open AnswerKey

-- Split an exact magnitude into minimal little-endian digits before
-- assigning an inline word or interning the signed value.
def digits (n : Nat) : Magnitude :=
  if n = 0 then [] else n.toUInt32 :: digits (n/AnswerKey.base)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem digits_exact (n : Nat) :
    (AnswerKey.Digits.pooled (digits n)).Valid ∧ number (digits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · next zero =>
      subst n
      exact ⟨by simp [AnswerKey.Digits.Valid,LimbOrder.Trimmed],rfl⟩
    next nz =>
      obtain ⟨trim,value⟩ := ih (n/AnswerKey.base) (Nat.div_lt_self (by omega) (by decide))
      have low : n.toUInt32.toNat = n%AnswerKey.base := by rw [Nat.toUInt32,UInt32.toNat_ofNat']
      constructor
      · simp only [AnswerKey.Digits.Valid,LimbOrder.Trimmed,List.map_cons,List.reverse_cons] at trim ⊢
        cases e : (digits (n/AnswerKey.base)).map UInt32.toNat |>.reverse with
        | nil =>
          have noTail : digits (n/AnswerKey.base) = [] := by simpa using e
          rw [noTail] at value
          change 0 = _ at value
          simp [low]
          unfold AnswerKey.base at *
          omega
        | cons x xs => simpa [e] using trim
      · change n.toUInt32.toNat + AnswerKey.base * number (digits (n/AnswerKey.base)) = _
        rw [low,value,Nat.mod_add_div]

def issue (h : Hash) (s : Store) (n : Int) :=
  s.assign h (digits n.natAbs) (decide (n < 0))

variable {h : Hash} {s : Store} {a b : Word} {x y : Cell}

-- Reissuing any old word, including a pooled value hidden behind
-- other entries in its hash chain, cannot append a fresh address.
private theorem fresh_or_same (s : Store) (h ds sign) :
    let result := s.assign h ds sign
    result.2 = s ∨ result.1 = index s.values.size := by
  have step (e : Entry) :
      let p := intern s.values (chain s (h ds)) e
      p.2 = s.values ∨ p.1 = index s.values.size := by
    rw [intern]
    split
    · exact .inl rfl
    · exact .inr rfl
  have choice :
      let p := signed s.values (chain s (h ds)) ds sign
      p.2 = s.values ∨ p.1 = index s.values.size := by
    rw [signed]
    split
    · exact .inl rfl
    split
    · exact step _
    split
    · exact .inl rfl
    · exact step _
  rw [Store.assign]
  cases call : signed s.values (chain s (h ds)) ds sign with
  | mk w p =>
    rw [call] at choice
    rcases choice with same|new
    · change p = _ at same
      simp [same]
    · dsimp only
      split <;> exact .inr new

theorem reuse (live : History h s) (room : s.values.size < radix)
    (size : a.length = 4) (old : read s.values a false = some x) :
    issue h s x.value = (a,s) := by
  obtain ⟨trim,value⟩ := digits_exact x.value.natAbs
  have issued := live.assign_ok room trim (decide (x.value < 0))
  generalize step : s.assign h (digits x.value.natAbs) (decide (x.value < 0)) = made at issued
  obtain ⟨w,t⟩ := made
  obtain ⟨ok,_,kept,width,reads,_⟩ := issued
  obtain ⟨z,found,_,_,same⟩ := reads false (by simp)
  have word : w = a := (ok.same width size found (retained kept old)).mpr (by
    rw [same,integer,value]
    simp only [decide_eq_true_eq]
    split <;> omega)
  rw [issue,step]
  have origin := fresh_or_same s h (digits x.value.natAbs) (decide (x.value < 0))
  rw [step] at origin
  refine Prod.ext word (origin.resolve_right ?_)
  intro conflict
  have address : a = index s.values.size := word.symm.trans conflict
  have exact : s.values.size.toUInt64.toNat = s.values.size := Nat.mod_eq_of_lt room
  simp [address,read,index,escaped,exact] at old

theorem immediate (live : History h s) (room : s.values.size < radix)
    (size : a.length = 4) (plain : escaped a = false) :
    issue h s (value a) = (a,s) :=
  reuse live room (x:=field false false (.inline a)) size (by simp [read,plain])

theorem assign_eq (h s) {ds : Magnitude} (valid : (Digits.pooled ds).Valid) (sign : Bool) :
    s.assign h ds sign = issue h s (integer ds sign) := by
  obtain ⟨trim,exact⟩ := digits_exact (integer ds sign).natAbs
  have eq : ds = digits (integer ds sign).natAbs := by
    apply magnitude_unique valid trim
    rw [exact]
    cases sign <;> simp [integer]
  rw [issue,← eq]
  by_cases zero : ds = []
  · simp [zero,Store.assign,signed]
  have pos : 0 < number ds := LimbOrder.lower (base:=base) (i:=0) (by decide)
    valid (by simpa [List.length_pos_iff] using zero)
  have sign_eq : decide (integer ds sign < 0) = sign := by
    cases sign <;> simp [integer,pos]
  rw [sign_eq]

def negative (x : Cell) := decide (x.tag = .negative)
def unpack (x : Cell) := x.digits.append.reverse

theorem unpack_ok (ok : x.Valid) :
    (Digits.pooled (unpack x)).Valid ∧ integer (unpack x) (negative x) = x.value := by
  obtain ⟨trim,same⟩ := Digits.exact ok.1
  change number (unpack x) = x.digits.magnitude at same
  exact ⟨trim,by simp [integer,same,negative,Cell.value]⟩

-- The compact path splits a four-word magnitude into eight borrowed
-- little-endian limbs. Stopping after its last nonzero limb also
-- handles cancellation, for which the slice is empty.
def limbs (w : Word) : Magnitude :=
  (List.range 8).map fun i => (w[i / 2]?.getD 0 >>> (32 * (i % 2)).toUInt64).toUInt32

def borrowed (w : Word) := ((limbs w).reverse.dropWhile (· == 0)).reverse

theorem borrowed_eq (size : a.length = 4) :
    borrowed a = (Digits.inline a).append.reverse := by
  match a with
  | [x,y,z,t] =>
    let split := fun n : UInt64 => [(n >>> 0).toUInt32,(n >>> 32).toUInt32]
    change (((split x ++ split y ++ split z ++ split t).reverse.dropWhile (· == 0)).reverse) = _
    simp only [split,UInt64.shiftRight_zero]
    rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at size

-- Packed magnitudes are used as numbers, never as pool addresses.
def compact (x : Cell) : Option Word :=
  match x.digits with
  | .inline w => if w.length = 4 ∧ escaped w = false then some w else none
  | .pooled ds => inline ds

private theorem compact_ok (ok : x.Valid) (found : compact x = some a) :
    a.length = 4 ∧ escaped a = false ∧ value a = number (unpack x) := by
  have exact : number (unpack x) = x.digits.magnitude := (Digits.exact ok.1).2
  rw [exact]
  rw [compact] at found
  cases kind : x.digits with
  | inline w =>
    rw [kind] at found
    simp only at found
    split at found <;> try contradiction
    next fits => cases found; exact ⟨fits.1,fits.2,rfl⟩
  | pooled ds =>
    rw [kind] at found
    obtain ⟨fits,small,rfl⟩ := (inline_iff ..).mp found
    have size := pack_length 4 ds
    have total : value (pack 4 ds) = number ds := pack_value fits
    rw [← total] at small
    exact ⟨size,Bool.eq_false_iff.mpr (mt (reserved size).mp (by omega)),total⟩

theorem compact_iff (live : History h s) (size : a.length = 4)
    (ra : read s.values a false = some x) :
    (compact x).isSome ↔ x.value.natAbs < 2^256 - 2^64 := by
  have mag : x.value.natAbs = x.digits.magnitude := by
    rw [Cell.value];split <;> simp
  rw [mag]
  have valid := (live.canonical ra).1
  rw [compact]
  cases kind : x.digits with
  | pooled ds =>
    rw [kind] at valid
    exact inline_some valid
  | inline w =>
    have plain : escaped a = false := by
      cases esc : escaped a with
      | false => rfl
      | true =>
        cases ref : s.values[(a.head?.getD 0).toNat]? <;> simp [read,esc,ref] at ra
        subst x
        contradiction
    simp [read,plain] at ra
    subst x
    obtain rfl : a = w := by simpa [field] using kind
    have limit := mt (reserved size).mpr (Bool.eq_false_iff.mp plain)
    simp [size,plain]
    exact Nat.lt_of_not_ge limit

def storeWord (h : Hash) (s : Store) (w : Word) (sign : Bool) :=
  if sign then s.assign h (borrowed w) true else (w,s)

private theorem native_eq (live : History h s)
    (size : a.length = 4) (plain : escaped a = false) {ds}
    (valid : (Digits.pooled ds).Valid) (eq : value a = number ds) (sign : Bool) :
    storeWord h s a sign = s.assign h ds sign := by
  cases sign with
  | true =>
    rw [storeWord,if_pos rfl,borrowed_eq size]
    obtain ⟨trim,exact⟩ := Digits.exact (d:=.inline a) trivial
    have same := magnitude_unique (a:=(Digits.inline a).append.reverse) trim valid
      (Eq.trans exact eq)
    rw [same]
  | false =>
    have ra : read s.values a false = some (field false false (.inline a)) := by simp [read,plain]
    have bound := mt (reserved size).mpr (Bool.eq_false_iff.mp plain)
    have fits := (inline_some valid).mpr (by omega)
    obtain ⟨w,word⟩ := Option.isSome_iff_exists.mp fits
    have signedEq : signed s.values (chain s (h ds)) ds false = (w,s.values) := by
      rw [signed]
      split
      · next clear =>
        have empty : ds = [] := by simpa using clear
        subst ds
        have same : w = single 0 := by
          have equal := ((inline_iff ..).mp word).2.2
          exact equal
        rw [same]
      · simp [word]
    obtain ⟨fit,_,rfl⟩ := (inline_iff ..).mp word
    have same : value (pack 4 ds) = number ds := pack_value fit
    have unused : escaped (pack 4 ds) = false := by
      rw [Bool.eq_false_iff,Ne,reserved (pack_length 4 ds),same]
      omega
    have rb : read s.values (pack 4 ds) false = some (field false false (.inline (pack 4 ds))) := by
      simp [read,unused]
    have equal := (live.same size (pack_length 4 ds) ra rb).mpr
      (show (value a : Int) = value (pack 4 ds) by omega)
    simp [storeWord,Store.assign,signedEq,equal]

def combineWords (h : Hash) (s : Store) (x y : Cell) (subtract : Bool) : Option (Word × Store) := do
  let a ← compact x
  let b ← compact y
  let sx := negative x
  let sy := negative y != subtract
  if sx == sy then return storeWord h s (← wordSum a b) sx
  return storeWord h s (wordGap a b) (if less a b then sy else sx)

-- The compact path succeeds exactly when the two magnitudes and
-- their result all avoid both carry-out and the reserved suffix.
theorem combineWords_iff (live : History h s) (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) (sub) :
    (combineWords h s x y sub).isSome ↔
      x.value.natAbs < 2^256 - 2^64 ∧ y.value.natAbs < 2^256 - 2^64 ∧
      (if sub then x.value - y.value else x.value + y.value).natAbs < 2^256 - 2^64 := by
  rw [← compact_iff live sa ra,← compact_iff live sb rb]
  cases first : compact x with
  | none => simp [combineWords,first]
  | some u =>
    cases second : compact y with
    | none => simp [combineWords,first,second]
    | some v =>
      obtain ⟨su,pu,vu⟩ := compact_ok (live.canonical ra) first
      obtain ⟨sv,pv,vv⟩ := compact_ok (live.canonical rb) second
      have lx := (unpack_ok (live.canonical ra)).2
      have ly := (unpack_ok (live.canonical rb)).2
      rw [integer,← vu] at lx
      rw [integer,← vv] at ly
      have magnitude : (if sub then x.value - y.value else x.value + y.value).natAbs =
          if negative x == (negative y != sub) then value u + value v
          else (value u - value v) + (value v - value u) := by
        rw [← lx,← ly]
        cases sub <;> cases negative x <;> cases negative y <;> simp <;> omega
      rw [magnitude,combineWords,first,second]
      simp only [bind,Option.bind,pure,Option.isSome_some,true_and]
      split
      · have sum := wordSum_ok su sv
        cases hit : wordSum u v with
        | none =>
          rw [hit,InlineResult] at sum
          exact iff_of_false Bool.false_ne_true (Nat.not_lt_of_ge sum)
        | some w =>
          rw [hit,InlineResult] at sum
          obtain ⟨size,plain,total⟩ := sum
          have bound := mt (reserved size).mpr (Bool.eq_false_iff.mp plain)
          exact iff_of_true rfl (by omega)
      · obtain ⟨size,plain,total⟩ := wordGap_ok su sv pu pv
        have bound := mt (reserved size).mpr (Bool.eq_false_iff.mp plain)
        exact iff_of_true rfl (by omega)

def fallback (h : Hash) (s : Store) (x y : Cell) (subtract : Bool) : Word × Store :=
  let u := unpack x
  let v := unpack y
  let sx := negative x
  let sy := negative y != subtract
  if sx == sy then s.assign h (sum u v) sx
  else s.assign h (difference u v) (if smaller u v then sy else sx)

-- The compact branch uses the very same address on a cache hit and
-- adds exactly the same chain entry on a miss. No fresh allocation
-- is assumed for an existing signed magnitude.
theorem combineWords_eq (live : History h s) (left : x.Valid) (right : y.Valid)
    {sub out} (chosen : combineWords h s x y sub = some out) :
    out = fallback h s x y sub := by
  obtain ⟨a,first,rest⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨b,second,result⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨sa,pa,va⟩ := compact_ok left first
  obtain ⟨sb,pb,vb⟩ := compact_ok right second
  have tx := (unpack_ok left).1
  have ty := (unpack_ok right).1
  dsimp only at result
  rw [fallback]
  split
  · next same =>
    rw [if_pos same] at result
    obtain ⟨z,hit,done⟩ := Option.bind_eq_some_iff.mp result
    cases done
    have spec := wordSum_ok sa sb
    rw [hit,InlineResult] at spec
    obtain ⟨size,plain,total⟩ := spec
    obtain ⟨valid,eq⟩ := sum_ok tx ty
    exact native_eq live size plain valid (by rw [eq,total,va,vb]) _
  · next other =>
    rw [if_neg other] at result
    cases result
    obtain ⟨size,plain,total⟩ := wordGap_ok sa sb pa pb
    obtain ⟨valid,eq⟩ := difference_ok tx ty
    have order : less a b = smaller (unpack x) (unpack y) := by
      apply Bool.eq_iff_iff.mpr
      rw [less_iff sa sb,smaller_iff tx ty,va,vb]
    rw [order]
    exact native_eq live size plain valid (by rw [eq,total,va,vb]) _

def combine (h : Hash) (s : Store) (a b : Word) (subtract : Bool) : Option (Word × Store) := do
  let x ← read s.values a false
  let y ← read s.values b false
  if let some out := combineWords h s x y subtract then return out
  return fallback h s x y subtract

private theorem exact_fallback (live : History h s)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) (sub) :
    combine h s a b sub = some (fallback h s x y sub) := by
  rw [combine,ra,rb]
  simp only [bind,Option.bind,pure]
  cases chosen : combineWords h s x y sub with
  | none => rfl
  | some out =>
    exact congrArg some (combineWords_eq live (live.canonical ra) (live.canonical rb) chosen)

private theorem signed_sum {u v : Magnitude} (a b : Bool) (same : a = b)
    (eq : number (sum u v) = number u + number v) :
    integer (sum u v) a = integer u a + integer v b := by
  subst b
  cases a <;> simp [integer,eq] <;> omega

private theorem signed_gap {u v : Magnitude} (a b : Bool) (opp : a ≠ b)
    (small : smaller u v = true ↔ number u < number v)
    (eq : number (difference u v) = (number u - number v) + (number v - number u)) :
    integer (difference u v) (if smaller u v then b else a) =
      integer u a + integer v b := by
  cases a <;> cases b <;> simp [integer,eq,small] at opp ⊢ <;> split <;> omega

theorem combine_eq (live : History h s)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) (sub) :
    combine h s a b sub =
      some (issue h s (if sub then x.value - y.value else x.value + y.value)) := by
  obtain ⟨tx,vx⟩ := unpack_ok (live.canonical ra)
  obtain ⟨ty,vy⟩ := unpack_ok (live.canonical rb)
  have signed : (if sub then x.value - y.value else x.value + y.value) =
      integer (unpack x) (negative x) + integer (unpack y) (negative y != sub) := by
    rw [← vx,← vy]
    cases sub <;> cases negative y <;> simp [integer] <;> omega
  rw [signed,exact_fallback live ra rb,fallback]
  simp only [beq_iff_eq]
  split
  · next same =>
    obtain ⟨valid,total⟩ := sum_ok tx ty
    rw [assign_eq h s valid,signed_sum _ _ same total]
  · next diff =>
    obtain ⟨valid,total⟩ := difference_ok tx ty
    rw [assign_eq h s valid,signed_gap _ _ diff (smaller_iff tx ty) total]

def add (h : Hash) (s : Store) (a b : Word) : Option (Word × Store) :=
  if b = single 0 then some (a,s)
  else if a = single 0 then some (b,s)
  else if !escaped a && !escaped b then
    match wordSum a b with
    | some v => some (v,s)
    | none => combine h s a b false
  else combine h s a b false

def sub (h : Hash) (s : Store) (a b : Word) : Option (Word × Store) :=
  if a = b then some (single 0,s)
  else if !escaped a && !escaped b && !less a b then some (wordGap a b,s)
  else combine h s a b true

theorem plain_value (ra : read s.values a false = some x) (plain : escaped a = false) :
    x.value = (value a : Int) := by
  simp [read,plain] at ra
  subst x
  rfl

theorem single_value {n} (ra : read s.values (single n) false = some x) :
    x.value = (n.toNat : Int) := by
  rw [plain_value ra rfl,(single_exact _).1]

theorem add_eq (live : History h s) (room : s.values.size < radix)
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    add h s a b = some (issue h s (x.value + y.value)) := by
  rw [add]
  split
  · next zero =>
    subst b
    rw [single_value rb,show (0 : UInt64).toNat = 0 from rfl,Int.natCast_zero,
      Int.add_zero,reuse live room sa ra]
  split
  · next zero =>
    subst a
    rw [single_value ra,show (0 : UInt64).toNat = 0 from rfl,Int.natCast_zero,
      Int.zero_add,reuse live room sb rb]
  split
  · next both =>
    cases result : wordSum a b with
    | none => exact combine_eq live ra rb false
    | some v =>
      have ok := wordSum_ok sa sb
      rw [result,InlineResult] at ok
      obtain ⟨width,plain,eq⟩ := ok
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
      rw [plain_value ra both.1,plain_value rb both.2,← Int.natCast_add,
        ← eq,immediate live room width plain]
  · exact combine_eq live ra rb false

theorem sub_eq (live : History h s) (room : s.values.size < radix)
    (sa : a.length = 4) (sb : b.length = 4)
    (ra : read s.values a false = some x) (rb : read s.values b false = some y) :
    sub h s a b = some (issue h s (x.value - y.value)) := by
  rw [sub]
  split
  · next same =>
    rw [(live.same sa sb ra rb).mp same,Int.sub_self]
    exact congrArg some (immediate live room (a:=single 0) rfl rfl).symm
  split
  · next inline =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at inline
    obtain ⟨⟨pa,pb⟩,ge⟩ := inline
    have le := Nat.le_of_not_gt (mt (less_iff sa sb).mpr (by simp [ge]))
    obtain ⟨width,plain,eq⟩ := wordGap_ok sa sb pa pb
    rw [Nat.sub_eq_zero_of_le le,Nat.add_zero] at eq
    rw [plain_value ra pa,plain_value rb pb,← Int.ofNat_sub le,← eq,
      immediate live room width plain]
  · exact combine_eq live ra rb true

#print axioms digits_exact
#print axioms reuse
#print axioms borrowed_eq
#print axioms compact_iff
#print axioms combineWords_iff
#print axioms combineWords_eq
#print axioms combine_eq
#print axioms add_eq
#print axioms sub_eq
end No.WordPool.Arithmetic
