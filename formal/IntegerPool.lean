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

def combine (h : Hash) (s : Store) (a b : Word) (subtract : Bool) : Option (Word × Store) := do
  let x ← read s.values a false
  let y ← read s.values b false
  let u := unpack x
  let v := unpack y
  let sx := negative x
  let sy := negative y != subtract
  if sx == sy then return s.assign h (sum u v) sx
  else return s.assign h (difference u v) (if smaller u v then sy else sx)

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
  rw [signed,combine,ra,rb]
  simp only [bind,Option.bind,pure,beq_iff_eq]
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
#print axioms combine_eq
#print axioms add_eq
#print axioms sub_eq
end No.WordPool.Arithmetic
