import LFRelativeReadback

/- For a trailing implicit argument, compare the remaining products
   before inserting any holes. Ordinary opaque declarations have no
   body to expose. A flexible result supplies no upper bound. -/
namespace No.LFRelative.Readback
set_option autoImplicit false
open Explicit (Raw)
open Eliminators (telescope aliases instantiate contract)

private def rigidHead : Raw → Bool
  | .atom i => i != 1
  | .num _ | .lt | .ne | .nat | .universe => true
  | .app f _ => rigidHead f
  | _ => false

private def arity (t : Raw) := (telescope t).1.length

-- The arity scan used after all written arguments are consumed.
-- A Pi on each side cancels one position. Once the expected type
-- runs out, count every remaining product on the actual side.
def insertionRoom (actual expected : Raw) : Option Nat :=
  if rigidHead (telescope actual).2 then some (arity actual - arity expected) else none

private theorem spine {t : Raw} {tags : List String} {v : Shape} (h : Marked t tags v) :
    arity t = v.arity ∧ rigidHead (telescope t).2 = v.fixed ∧
    (rigidHead t = true ↔ v = .rigid) := by
  induction h with
  | atom i =>
    by_cases e : i = 1 <;> simp [e,arity,telescope,rigidHead,Shape.global,Shape.arity,Shape.fixed]
  | pi valid _ _ _ ih =>
    simp [arity,telescope,rigidHead,Shape.arity,Shape.fixed] at ih ⊢
    exact ⟨ih.1,ih.2.1⟩
  | @app f _ _ _ x _ _ _ ih _ =>
    have fn := ih.2.2
    cases x <;> simp [arity,telescope,rigidHead,Shape.arity,Shape.fixed,Shape.applied] at fn ⊢
    all_goals simp [fn]
  | _ => simp [arity,telescope,rigidHead,Shape.arity,Shape.fixed]

theorem compatible_iff_room {actual expected : Raw} {as es : List String}
    {a b x y : Shape} (ha : Marked actual as (.pi true a b))
    (he : Marked expected es (.pi false x y)) :
    compatible (some (.pi false x y)) (.pi true a b) = true ↔
      insertionRoom actual expected = some 0 := by
  rw [insertionRoom,(spine ha).1,(spine he).1,(spine ha).2.1]
  simp [compatible,Shape.fixed,Shape.arity,Nat.sub_eq_zero_iff_le]

private theorem head_after (t : Raw) (args : List Raw) (d : Nat) (ok : rigidHead t) :
    rigidHead (aliases primitive 1 (instantiate args d t)) := by
  induction t with
  | atom i =>
    have h : i ≠ 1 := by simpa [rigidHead] using ok
    simp [instantiate,aliases,Eliminators.expose,primitive,Eliminators.spine,h,rigidHead]
  | app f x ih _ =>
    rw [instantiate,aliases]
    have left := ih ok
    generalize aliases primitive 1 (instantiate args d f) = y at left ⊢
    cases y <;> first | contradiction | exact left
  | _ => first | contradiction | rfl

private theorem result {x : Raw} (ok : rigidHead x) :
    arity x = 0 ∧ rigidHead (telescope x).2 := by
  cases x <;> first | contradiction | exact ⟨rfl,ok⟩

private theorem arities (t : Raw) (args : List Raw) (d : Nat) :
    let actual := aliases primitive 1 (instantiate args d t)
    arity t ≤ arity actual ∧ (rigidHead (telescope t).2 →
      arity actual = arity t ∧ rigidHead (telescope actual).2) := by
  induction t generalizing d with
  | pi q a b _ ih =>
    simp [arity,telescope,aliases,instantiate] at ih ⊢
    exact ih (d+1)
  | _ => exact ⟨Nat.zero_le _,fun h => result (head_after _ args d h)⟩


-- Substitution into the expected type may expose more products. It
-- cannot remove the visible ones. A rigid actual type retains exactly
-- the same arity after substitution and primitive conversion.
theorem room_stable {actual expected : Raw} (stop : insertionRoom actual expected = some 0)
    (args want : List Raw) (d k : Nat) :
    insertionRoom (aliases primitive 1 (instantiate args d actual))
      (aliases primitive 1 (instantiate want k expected)) = some 0 := by
  unfold insertionRoom at stop ⊢
  split at stop
  · rename_i fixed
    obtain ⟨same,ready⟩ := (arities actual args d).2 fixed
    rw [if_pos ready,same]
    have initial := Nat.sub_eq_zero_iff_le.mp (Option.some.inj stop)
    exact congrArg some (Nat.sub_eq_zero_of_le
      (Nat.le_trans initial (arities expected want k).1))
  · contradiction

-- Removing the first binder now makes the result too short for the
-- requested type, whatever argument would have filled the hole.
theorem no_insertion {q : Kernel.Grade} {a b expected : Raw}
    (stop : insertionRoom (.pi q a b) expected = some 0)
    (arg : Raw) (args want : List Raw) :
    aliases primitive 1 (instantiate (arg::args) 0 b) ≠
      aliases primitive 1 (instantiate want 0 expected) := by
  unfold insertionRoom at stop
  split at stop
  · rename_i fixed
    have count := Nat.sub_eq_zero_iff_le.mp (Option.some.inj stop)
    have shorter := (arities b (arg::args) 0).2 fixed
    have longer := (arities expected want 0).1
    intro equal
    rw [equal] at shorter
    change arity b + 1 ≤ arity expected at count
    omega
  · contradiction

-- Neither a substituted variable nor the definition of void has a
-- rigid terminal. The expected and actual binders may have different
-- visibility even when the types are otherwise identical.
#guard Id.run do
  let arg := Raw.atom 3
  let family := Raw.pi .zero arg .universe
  let polymorphic := Raw.pi .zero .universe (.var 0)
  let indexed := Raw.pi .one arg (.app (.atom 4) (.var 0))
  return insertionRoom family family == some 0 &&
    insertionRoom indexed family == some 0 &&
    insertionRoom (.pi .one .nat indexed) family == some 1 &&
    (insertionRoom polymorphic family).isNone &&
    (insertionRoom (.pi .zero arg voidTy) family).isNone

#print axioms compatible_iff_room
#print axioms room_stable
#print axioms no_insertion

-- An ambient head stays a variable under each application, so
-- contracting the spine cannot add any products to the type.
private theorem outer_head {outer : Nat} (t : Raw) (args : List Raw) (d : Nat)
    (ok : ambientHead (d+args.length) outer t) :
    ambientHead d outer (aliases primitive 1 (instantiate args d t)) := by
  induction t with
  | var i =>
    simp only [ambientHead,decide_eq_true_eq] at ok
    rw [instantiate,if_neg (by omega),Eliminators.read,
      List.getElem?_eq_none (by omega),Option.getD_none,Eliminators.lift,if_neg (by omega)]
    simp only [aliases,ambientHead,decide_eq_true_eq]
    omega
  | app f x ih _ =>
    rw [instantiate,aliases]
    have left := ih ok
    generalize aliases primitive 1 (instantiate args d f) = y at left ⊢
    cases y <;> first | contradiction | exact left
  | _ => contradiction

private theorem outer_lift {outer : Nat} (t : Raw) (n d : Nat) (ok : ambientHead d outer t) :
    ambientHead d (outer+n) (Eliminators.lift n d t) := by
  induction t with
  | var i =>
    simp only [ambientHead,decide_eq_true_eq] at ok
    simp only [Eliminators.lift,if_neg (show ¬i < d by omega),ambientHead,decide_eq_true_eq]
    omega
  | app _ _ ih _ => exact ih ok
  | _ => contradiction

private theorem outside {x : Raw} {n d : Nat} (ok : ambientHead d n x) :
    arity x = 0 ∧ ambientHead d n (telescope x).2 := by
  cases x <;> first | contradiction | exact ⟨rfl,ok⟩

private def localTail (n d : Nat) (t : Raw) :=
  ambientHead (d+arity t) n (telescope t).2

private theorem zeroTail {x : Raw} {n d : Nat} (ok : ambientHead d n x) :
    arity x = 0 ∧ localTail n d x := by
  obtain ⟨count,hit⟩ := outside ok
  exact ⟨count, by simpa only [localTail,count,Nat.add_zero] using hit⟩

private theorem ambient_apply {n : Nat} (t : Raw) (args : List Raw) (d : Nat)
    (ok : localTail n (d+args.length) t) :
    let current := aliases primitive 1 (instantiate args d t)
    arity current = arity t ∧ localTail n d current := by
  induction t generalizing d with
  | pi q a b _ ih =>
    have prior : localTail n (d+1+args.length) b := by
      simp only [localTail,arity,telescope,List.length_cons] at ok ⊢
      rw [show d+1+args.length+_ = d+args.length+((telescope b).1.length+1) by omega]
      exact ok
    obtain ⟨eq,keep⟩ := ih (d+1) prior
    simp only [localTail,arity,telescope,instantiate,aliases,List.length_cons] at keep eq ⊢
    rw [eq] at keep ⊢
    rw [show d+1+(telescope b).1.length = d+((telescope b).1.length+1) by omega] at keep
    exact ⟨rfl,keep⟩
  | _ => exact zeroTail (outer_head _ args d ok)

theorem ambient_lift {n : Nat} (t : Raw) (m : Nat) (ok : ambient n t) :
    ambient (n+m) (Eliminators.lift m 0 t) := by
  suffices ∀ d, localTail n d t → localTail (n+m) d (Eliminators.lift m d t) by
    simpa only [localTail,ambient,arity,Nat.zero_add] using
      this 0 (by simpa only [localTail,ambient,arity,Nat.zero_add] using ok)
  clear ok
  induction t with
  | pi q a b _ ih =>
    intro d h
    rw [Eliminators.lift]
    simp only [localTail,arity,telescope,List.length_cons] at h ⊢
    rw [show ∀ i, d+(i+1) = d+1+i by intro i; omega] at h ⊢
    exact ih (d+1) h
  | _ =>
    intro d h
    exact (zeroTail (outer_lift _ m d h)).2

open Eliminators (Telescope products)

private theorem prefix_length {n : Nat} {t : Raw} (bs : Telescope) (d : Nat) :
    localTail n d (products bs t) = localTail n (d+bs.length) t := by
  induction bs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change localTail n d (.pi x.1 x.2 (products xs t)) = _
    simp only [localTail,arity,telescope,List.length_cons] at ih ⊢
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (d+1)

-- The actual length of the applied prefix matters. An outer head is
-- outside the entire telescope, not just its remaining binders.
theorem ambient_remaining {n : Nat} {t : Raw} (bs : Telescope) (args : List Raw)
    (count : args.length = bs.length) (outside : ambient n (products bs t)) :
    let rest := aliases primitive 1 (instantiate args 0 t)
    (telescope rest).1.length = (telescope t).1.length ∧ ambient n rest := by
  have ok : localTail n 0 (products bs t) := by
    simpa only [localTail,ambient,arity,Nat.zero_add] using outside
  rw [prefix_length,← count] at ok
  simpa only [localTail,ambient,arity,Nat.zero_add] using ambient_apply t args 0 ok

private theorem pinned (s : Shape) :
    s.pin.fixed = true ∧ s.pin.arity = s.arity := by
  induction s <;> simp_all [Shape.pin,Shape.arity,Shape.fixed]

-- If the reader permits an ambient function at an explicit product,
-- inserting even one more argument would make its result too short.
theorem ambient_no_insertion {n : Nat} {q : Kernel.Grade} {a b expected : Raw}
    {as es : List String} {u v x y : Shape}
    (bs : Telescope) (args : List Raw) (count : args.length = bs.length)
    (outside : ambient n (products bs (.pi q a b)))
    (ha : Marked (.pi q a b) as (.pi true u v))
    (he : Marked expected es (.pi false x y))
    (ok : compatible (some (.pi false x y)) (Shape.pi true u v).pin)
    (arg : Raw) (want : List Raw) :
    aliases primitive 1 (instantiate (arg::args) 0 b) ≠
      aliases primitive 1 (instantiate want 0 expected) := by
  have length : (arg::args).length = (bs ++ [(q,a)]).length := by simp [count]
  have all : ambient n (products (bs ++ [(q,a)]) b) := by
    simpa only [products,List.foldr_append,List.foldr_cons,List.foldr_nil] using outside
  have equal := (ambient_remaining _ _ length all).1
  have left := (spine ha).1
  have right := (spine he).1
  have minimum := (arities expected want 0).1
  simp only [Shape.pin,compatible,(pinned v).1,(pinned v).2,Bool.true_and,decide_eq_true_eq] at ok
  simp only [arity,Shape.arity,telescope,List.length_cons] at left right minimum
  intro e
  rw [e] at equal
  omega

-- In the first domain the terminal is an earlier goal binder.
-- In the second it belongs to the function's own prefix. The two
-- codomains overlap syntactically after removing the outer product.
#guard Id.run do
  let tail := Raw.pi .zero .nat (.var 1)
  let inner := Raw.pi .zero .universe tail
  let expected := Shape.pi false .rigid .leaf
  let actual := Shape.pi true .rigid .leaf
  let code := Raw.pi .many tail .nat
  let seen := Shape.pi false actual .rigid
  return ambient 1 tail && !ambient 0 tail && !ambient 1 inner &&
    localShapes 1 code seen == Shape.pi false actual.pin .rigid &&
    !compatible (some expected) actual && compatible (some expected) actual.pin

#print axioms ambient_lift
#print axioms ambient_remaining
#print axioms ambient_no_insertion
end No.LFRelative.Readback
