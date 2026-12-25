import WordViews

/- A failed arithmetic or allocation check returns its unused credit.
   An unaffordable debit spends the entire remaining allowance. -/
namespace No.Separator.Forms

abbrev Attempt (α : Type) := Except Nat (α × Nat)

def balance {α : Type} : Attempt α → Nat
  | .ok (_,n) | .error n => n

def pay (remaining cost : Nat) : Except Nat Nat :=
  if cost ≤ remaining then .ok (remaining-cost) else .error 0

theorem pay_ok {remaining cost left : Nat} (hit : pay remaining cost = .ok left) :
    remaining = cost+left := by
  rw [pay] at hit
  split at hit <;> first | contradiction | cases hit;omega

theorem pay_failed {remaining cost left : Nat} (hit : pay remaining cost = .error left) :
    remaining < cost ∧ left = 0 := by
  rw [pay] at hit
  split at hit <;> first | contradiction | cases hit;omega

variable {α β : Type} {n cost : Nat} {r : Attempt α} {P : α → Prop} {Q : β → Prop}

-- The callback is entered only after the whole requested debit.
def debit (n cost : Nat) (next : Nat → Attempt α) : Attempt α :=
  match pay n cost with
  | .error left => .error left
  | .ok left => next left

def chain (r : Attempt α) (next : α → Nat → Attempt β) : Attempt β :=
  match r with
  | .error left => .error left
  | .ok (x,left) => next x left

structure Paid (n : Nat) (r : Attempt α) (P : α → Prop) : Prop where
  limit : balance r ≤ n
  done : ∀ {x left}, r = .ok (x,left) → P x

theorem declined (n : Nat) (P : α → Prop) : Paid n (.error n) P :=
  ⟨Nat.le_refl _,fun impossible => nomatch impossible⟩

theorem delivered {a : α} (n : Nat) (ok : P a) : Paid n (.ok (a,n)) P :=
  ⟨Nat.le_refl _,by rintro _ _ call;cases call;exact ok⟩

theorem Paid.relax {Q' : α → Prop} (step : Paid n r P) {m} (hi : n ≤ m) (ok : ∀ x, P x → Q' x) :
    Paid m r Q' := ⟨Nat.le_trans step.limit hi,fun call => ok _ (step.done call)⟩

theorem Paid.thenDo (step : Paid n r P) {next : α → Nat → Attempt β}
    (ok : ∀ x, P x → ∀ left ≤ n, Paid left (next x left) Q) :
    Paid n (chain r next) Q := by
  cases r with
  | error left => exact ⟨step.limit,fun impossible => nomatch impossible⟩
  | ok output =>
    obtain ⟨x,left⟩ := output
    exact (ok x (step.done rfl) left step.limit).relax step.limit (fun _ h => h)

theorem debit_ok {next : Nat → Attempt α}
    (ok : ∀ left, n = cost+left → Paid left (next left) P) :
    Paid n (debit n cost next) P := by
  rw [debit]
  cases hit : pay n cost with
  | error left =>
    obtain ⟨_,rfl⟩ := pay_failed hit
    exact ⟨Nat.zero_le _,fun impossible => nomatch impossible⟩
  | ok left =>
    have exact := pay_ok hit
    exact (ok left exact).relax (by omega) (fun _ h => h)

theorem debit_spent {next : Nat → Attempt α}
    (ok : ∀ left, n = cost+left → balance (next left) ≤ left) :
    balance (debit n cost next) ≤ n-cost := by
  rw [debit]
  cases hit : pay n cost with
  | error left =>
    obtain ⟨_,rfl⟩ := pay_failed hit
    exact Nat.zero_le _
  | ok left =>
    have exact := pay_ok hit
    have limited := ok left exact
    dsimp only
    omega

theorem denied {next : Nat → Attempt α} (short : n < cost) :
    debit n cost next = .error 0 := by simp [debit,pay,Nat.not_le.mpr short]

end No.Separator.Forms

/- Reading the two-row test's signed coefficients borrows the actual
   limbs. The magnitude must fit i128 before the sign is applied. -/
namespace No.Separator.Forms
open WordPool AnswerKey

private def prepend (bits : Nat) (n : BitVec 128) (d : Nat) :=
  (n <<< bits) ||| BitVec.ofNat 128 d

private theorem prepend_ok {bits d : Nat} {n : BitVec 128} (fit : d < 2^bits)
    (room : d + 2^bits * n.toNat < 2^128) :
    (prepend bits n d).toNat = d + 2^bits * n.toNat := by
  rw [prepend,BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.mul_comm n.toNat,Nat.mod_eq_of_lt (show 2^bits*n.toNat < 2^128 by omega),
    Nat.mod_eq_of_lt (show d < 2^128 by omega),← Nat.two_pow_add_eq_or_of_lt fit,Nat.add_comm]

private def fold (xs : List UInt32) :=
  xs.reverse.foldl (fun n d => prepend 32 n d.toNat) (0 : BitVec 128)

private theorem folded (xs : List UInt32) (short : xs.length ≤ 4) :
    (fold xs).toNat = (Digits.pooled xs).magnitude := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (by simp at short; omega)
    have bound := Limbs.fits _ (AnswerKey.fit (x::xs))
    rw [List.length_map] at bound
    have fit := Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right (by decide : 0 < base) short)
    change x.toNat + base * (Digits.pooled xs).magnitude < 2^128 at fit
    rw [← rest] at fit
    have eq : fold (x::xs) = prepend 32 (fold xs) x.toNat := by
      simp [fold,List.foldl_append]
    rw [eq,prepend_ok x.toNat_lt fit,rest]
    rfl

private def small : Digits → Option (BitVec 128)
  | .inline [lo,hi,a,b] =>
    if a = 0 ∧ b = 0 then some (prepend 64 (BitVec.ofNat 128 hi.toNat) lo.toNat)
    else none
  | .pooled xs => if xs.length ≤ 4 then some (fold xs) else none
  | _ => none

private theorem small_eq {d : Digits} (ok : d.Valid)
    (shape : ∀ ws, d = .inline ws → ws.length = 4) :
    (small d).map BitVec.toNat = if d.magnitude < 2^128 then some d.magnitude else none := by
  cases d with
  | inline ws =>
    have four := shape ws rfl
    match ws with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four
    | [lo,hi,a,b] =>
      have l := lo.toNat_lt
      have h := hi.toNat_lt
      have high : (BitVec.ofNat 128 hi.toNat).toNat = hi.toNat := by
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      simp only [small,Digits.magnitude,List.map_cons,List.map_nil,Limbs.value,Nat.mul_zero,Nat.add_zero]
      split
      · next clear =>
        obtain ⟨rfl,rfl⟩ := clear
        simp [prepend_ok lo.toNat_lt (by omega : lo.toNat + 2^64 * (BitVec.ofNat 128 hi.toNat).toNat < 2^128),high]
        omega
      · next large =>
        simp only [←UInt64.toNat_inj,show UInt64.toNat 0 = 0 by rfl] at large
        rw [if_neg (by omega)]
        rfl
  | pooled xs =>
    rw [small]
    split
    · next short =>
      have exact := folded xs short
      rw [Option.map_some,exact,if_pos (by rw [← exact]; exact BitVec.isLt _)]
    · next long =>
      have huge := LimbOrder.lower (by decide : 0 < base) ok
        (by rw [List.length_map];omega : 4 < (xs.map UInt32.toNat).length)
      exact (if_neg (Nat.not_lt.mpr huge)).symm

private def extra : Digits → Nat
  | .pooled xs => if xs.length ≤ 4 then xs.length else 0
  | _ => 0

private def signed (x : Cell) : Option Int := do
  let n ← (small x.digits).map BitVec.toNat
  guard (n < 2^127)
  return if x.tag = .negative then -(n : Int) else n

def integer (s : Store) (w : Word) (credit : Nat) : Attempt Int :=
  match pay credit 2 with
  | .error n => .error n
  | .ok n =>
    match read s.values w false with
    | none => .error n
    | some x =>
      match pay n (extra x.digits) with
      | .error left => .error left
      | .ok left =>
        match signed x with
        | none => .error left
        | some z => .ok (z,left)

def integerCost (s : Store) (w : Word) : Nat :=
  2 + ((read s.values w false).map fun x => extra x.digits).getD 0

variable {s : Store} {w : Word} {x : Cell} {h : Hash} {credit left : Nat} {z result : Int}

private theorem signed_eq (width : w.length = 4) (readback : read s.values w false = some x)
    (live : History h s) :
    signed x = if x.value.natAbs < 2^127 then some x.value else none := by
  have shape : ∀ ws, x.digits = .inline ws → ws.length = 4 := by
    unfold WordPool.read at readback
    split at readback
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp readback
      cases eq
      simp [field]
    · cases readback
      simp [field,width]
  rw [signed,small_eq (live.canonical readback).1 shape]
  have abs : x.value.natAbs = x.digits.magnitude := by rw [Cell.value]; split <;> simp
  rw [abs]
  by_cases low : x.digits.magnitude < 2^127
  · rw [if_pos low,if_pos (by omega)]
    simp [guard,low,Cell.value]
  · rw [if_neg low]
    split <;> simp [guard,low]

theorem integer_cost (s : Store) (w : Word) (credit : Nat) :
    balance (integer s w credit) = credit - integerCost s w := by
  unfold integer integerCost
  by_cases first : 2 ≤ credit
  · cases found : WordPool.read s.values w false with
    | none => simp [pay,first,balance]
    | some x =>
      by_cases enough : extra x.digits ≤ credit-2 <;> cases ad : signed x <;>
        simp [pay,first,enough,ad,balance] <;> omega
  · simp [pay,first,balance]
    omega

theorem integer_le (s : Store) (w : Word) (credit : Nat) :
    balance (integer s w credit) ≤ credit := by rw [integer_cost]; omega

theorem integer_eq (live : History h s) (held : Centered.Live s w z) (credit : Nat) :
    integer s w credit =
      if integerCost s w ≤ credit ∧ z.natAbs < 2^127 then .ok (z,credit-integerCost s w)
      else .error (credit-integerCost s w) := by
  obtain ⟨width,x,readback,eq⟩ := held
  have value : x.value = z := congrArg Prod.fst eq
  have exact := signed_eq width readback live
  rw [value] at exact
  change WordPool.read s.values w false = some x at readback
  simp only [integer,integerCost,readback,Option.map_some,Option.getD_some,pay]
  by_cases first : 2 ≤ credit
  · by_cases enough : extra x.digits ≤ credit-2
    · have all : 2 + extra x.digits ≤ credit := by omega
      by_cases low : z.natAbs < 2^127 <;> simp [first,enough,all,exact,low,Nat.sub_sub]
    · have all : ¬(2 + extra x.digits ≤ credit) := by omega
      simp [first,enough,all,show credit - (2+extra x.digits) = 0 by omega]
  · rw [if_neg first,if_neg (by omega)]
    simp [show credit - (2+extra x.digits) = 0 by omega]

theorem integer_ok (live : History h s) (held : Centered.Live s w z)
    (hit : integer s w credit = .ok (result,left)) : result = z := by
  rw [integer_eq live held] at hit
  split at hit <;> cases hit
  rfl

-- The fixed cost covers the header and inline word. A pooled value
-- incurs one more unit per inspected limb, at most four. A longer
-- slice is rejected directly by its length.
theorem integer_budget (s : Store) (w : Word) (credit : Nat) :
    credit - balance (integer s w credit) = min credit (integerCost s w) ∧
    2 ≤ integerCost s w ∧ integerCost s w ≤ 6 := by
  rw [integer_cost]
  refine ⟨by omega,?_⟩
  unfold integerCost
  cases WordPool.read s.values w false with
  | none => decide
  | some v =>
    simp only [Option.map_some,Option.getD_some]
    cases v.digits <;> simp only [extra] <;> first | omega | split <;> omega

#print axioms integer_eq
#print axioms integer_budget
end No.Separator.Forms

/- The expansion phase can use only its local balance. A coordinate walk
   sees the full remainder, then restores the suspended phase clipped by
   that remainder. The last four fields record proof data only. -/
namespace No.Separator.Forms

structure Credit where
  remaining : Nat
  phase : Nat
  rowWork : Nat
  unitWork : Nat
  cap : Nat
  writers : List Nat

def Credit.start (n cap : Nat) : Credit := ⟨n,min 64 n,0,0,cap,[]⟩

def Credit.write (c : Credit) (k : Nat) : Credit :=
  {c with phase := min (c.phase+48) c.remaining, cap := k, writers := k::c.writers}

def Credit.localLeft (c : Credit) (left : Nat) : Credit :=
  let cost := c.phase - left
  {c with remaining := c.remaining-cost, phase := left, rowWork := c.rowWork+cost}

def Credit.unitLeft (c : Credit) (left : Nat) : Credit :=
  {c with remaining := left, phase := min c.phase left, unitWork := c.unitWork+(c.remaining-left)}

structure Funded (n : Nat) (c : Credit) : Prop where
  global : c.remaining+c.rowWork+c.unitWork = n
  clipped : c.phase ≤ c.remaining
  expansion : c.rowWork+c.phase ≤ 64 + 48*c.writers.length
  once : c.writers.Pairwise (· < ·)
  later : ∀ j ∈ c.writers, c.cap ≤ j

variable {n k left : Nat} {c : Credit}

theorem start_funded (n cap : Nat) : Funded n (Credit.start n cap) := by
  constructor <;> simp [Credit.start] <;> omega

theorem Funded.write (f : Funded n c) (lt : k < c.cap) : Funded n (c.write k) := by
  obtain ⟨total,_,bound,once,later⟩ := f
  refine ⟨total,Nat.min_le_right ..,?_,List.pairwise_cons.mpr
    ⟨fun j mem => Nat.lt_of_lt_of_le lt (later j mem),once⟩,?_⟩
  · simp only [Credit.write,List.length_cons];omega
  · exact List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun j mem =>
      Nat.le_trans (Nat.le_of_lt lt) (later j mem)⟩

theorem Funded.localLeft (f : Funded n c) (le : left ≤ c.phase) :
    Funded n (c.localLeft left) := by
  obtain ⟨total,clip,bound,once,later⟩ := f
  exact ⟨by simp only [Credit.localLeft];omega,by simp only [Credit.localLeft];omega,
    by simp only [Credit.localLeft];omega,once,later⟩

theorem Funded.unitLeft (f : Funded n c) (le : left ≤ c.remaining) :
    Funded n (c.unitLeft left) := by
  obtain ⟨total,_,bound,once,later⟩ := f
  exact ⟨by simp only [Credit.unitLeft];omega,Nat.min_le_right ..,
    by simp only [Credit.unitLeft];omega,once,later⟩

structure Outcome (α : Type) where
  credit : Credit
  answer : Option α

variable {α β : Type}

-- Retain the ledger on every early return, even when there is no answer.
def onRow (c : Credit) (a : Attempt α) (next : α → Credit → Outcome β) : Outcome β :=
  match a with
  | .error left => ⟨c.localLeft left,none⟩
  | .ok (x,left) => next x (c.localLeft left)

def onUnit (c : Credit) (a : Attempt α) (next : α → Credit → Outcome β) : Outcome β :=
  match a with
  | .error left => ⟨c.unitLeft left,none⟩
  | .ok (x,left) => next x (c.unitLeft left)

structure Checked (n : Nat) (r : Outcome α) (P : Credit → α → Prop) : Prop where
  cost : Funded n r.credit
  success : ∀ {a}, r.answer = some a → P r.credit a

variable {a : Attempt α} {P : α → Prop} {R : Credit → β → Prop}
  {next : α → Credit → Outcome β}

theorem finishChecked {x : β} (f : Funded n c) (ok : R c x) :
    Checked n ⟨c,some x⟩ R := ⟨f,by rintro y eq;cases eq;exact ok⟩

theorem stopChecked (f : Funded n c) (R : Credit → β → Prop) :
    Checked n ⟨c,none⟩ R := ⟨f,fun eq => nomatch eq⟩

theorem onRow_ok (f : Funded n c) (p : Paid c.phase a P)
    (cont : ∀ x, P x → ∀ l ≤ c.phase, Funded n (c.localLeft l) →
      Checked n (next x (c.localLeft l)) R) : Checked n (onRow c a next) R := by
  cases a with
  | error _ => exact stopChecked (f.localLeft p.limit) _
  | ok output =>
    obtain ⟨x,l⟩ := output
    exact cont x (p.done rfl) l p.limit (f.localLeft p.limit)

theorem onUnit_ok (f : Funded n c) (p : Paid c.remaining a P)
    (cont : ∀ x, P x → ∀ l ≤ c.remaining, Funded n (c.unitLeft l) →
      Checked n (next x (c.unitLeft l)) R) : Checked n (onUnit c a next) R := by
  cases a with
  | error _ => exact stopChecked (f.unitLeft p.limit) _
  | ok output =>
    obtain ⟨x,l⟩ := output
    exact cont x (p.done rfl) l p.limit (f.unitLeft p.limit)

-- This formulation models saturating arithmetic before clipping by a
-- machine-sized remaining budget.
theorem saturate_before_min {amount maximum : Nat} (fits : c.remaining ≤ maximum) :
    min (min amount maximum) c.remaining = min amount c.remaining := by omega

#print axioms Funded.write
#print axioms onRow_ok
#print axioms onUnit_ok
end No.Separator.Forms
