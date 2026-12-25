import PermutationTape

/- A public row lists alternatives in declaration order. Its private
   ordinal and slack add to the last legal ordinal. A forced choice
   contributes neither a gate nor a word. -/
namespace No.ChoiceTape
open Record
open PermutationTape (payload)

variable {α : Type} {tables : List (List α)} {selected : List α}

inductive Picks : List (List α) → List α → Prop where
  | nil : Picks [] []
  | cons : x ∈ row → Picks rest xs → Picks (row::rest) (x::xs)

theorem Picks.length_eq (h : Picks tables selected) : selected.length = tables.length := by
  induction h <;> simp_all

theorem Picks.append {a b : List (List α)} {x y : List α}
    (left : Picks a x) (right : Picks b y) : Picks (a ++ b) (x ++ y) := by
  induction left with
  | nil => exact right
  | cons first _ ih => exact .cons first ih

theorem Picks.append_iff {a b : List (List α)} :
    Picks (a ++ b) selected ↔ ∃ x y, selected = x ++ y ∧ Picks a x ∧ Picks b y := by
  constructor
  · intro h
    induction a generalizing selected with
    | nil => exact ⟨[],selected,rfl,.nil,h⟩
    | cons _ _ ih =>
      cases h with
      | cons first tail =>
        obtain ⟨x,y,rfl,left,right⟩ := ih tail
        exact ⟨_::x,y,rfl,.cons first left,right⟩
  · rintro ⟨x,y,rfl,l,r⟩
    exact l.append r

structure Block (α : Type) where
  slots : Slots
  gates : List Gate
  choices : Values → List α
  inputs : List α → Option (List Nat)

-- Both words are supplied. The destination is already a literal, so
-- the addition remains a residual check on the field tape.
def count (rows : List (List α)) := rows.countP fun r => decide (1 < r.length)

def required (rows : List (List α)) := 3 * count rows

variable [DecidableEq α] {b : Block α} {i : Nat}

private def emit : List (List α) → Nat → Block α
  | [],_ | []::_,_ => ⟨[],[],fun _ => [],fun | [] => some [] | _ => none⟩
  | [x]::rs,i =>
    let rest := emit rs i
    { rest with
      choices := fun v => x :: rest.choices v
      inputs := fun
        | y::ys => if x = y then rest.inputs ys else none
        | [] => none }
  | (x::y::xs)::rs,i =>
    let rest := emit rs (i+3)
    let row := x::y::xs
    let last := xs.length+1
    ⟨some last :: none :: none :: rest.slots, .add (i+1) (i+2) i :: rest.gates,
      fun v => row[v (i+1)]?.getD x :: rest.choices v,
      fun
        | [] => none
        | z::zs => do
          let j ← row.idxOf? z
          return j :: (last-j) :: (← rest.inputs zs)⟩

private abbrev valid (row : List α) := row ≠ [] ∧ row.Nodup ∧ row.length < 2^256

-- The caller provides a stable declaration rank. Adjacent comparisons
-- suffice to check the order and uniqueness in one pass, even when
-- structural equality of the selected terms is expensive.
private def ordered (key : α → Nat) : List α → Bool
  | [] | [_] => true
  | x::y::xs => key x < key y && ordered key (y::xs)

variable {key : α → Nat}

omit [DecidableEq α] in
private theorem sorted {row : List α} (ok : ordered key row) :
    row.Pairwise (fun x y => key x < key y) := by
  induction row with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at ok
      have rest := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_,rest⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq | tail
      · exact eq.symm ▸ ok.1
      · exact Nat.lt_trans ok.1 ((List.pairwise_cons.mp rest).1 z tail)

def build (key : α → Nat) (tables : List (List α)) (i : Nat) : Option (Block α) := do
  guard (i + required tables ≤ 4096)
  guard (tables.all fun row => ordered key row && decide (row ≠ [] ∧ row.length < 2^256))
  return emit tables i

private theorem built (emitted : build key tables i = some b) :
    i + 3 * count tables ≤ 4096 ∧ (∀ row ∈ tables, valid row) ∧ b = emit tables i := by
  simp [build,required,guard,Option.bind_eq_some_iff,List.all_eq_true] at emitted
  obtain ⟨size,ok,rfl⟩ := emitted
  refine ⟨size,?_,rfl⟩
  intro row mem
  obtain ⟨order,pos,width⟩ := ok row mem
  exact ⟨pos,(sorted order).imp fun h eq => (Nat.ne_of_lt h) (congrArg key eq),width⟩

-- Duplicate labels would admit two ordinal encodings of one choice.
private theorem rank {row : List α} {j x} (nd : row.Nodup) (hit : row[j]? = some x) :
    row.idxOf? x = some j := by
  induction row generalizing j with
  | nil => simp at hit
  | cons y ys ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    cases j with
    | zero => simp at hit; subst x; simp [List.idxOf?_cons]
    | succ j =>
      have h : ys[j]? = some x := hit
      have diff : y ≠ x := fun eq => absent (eq ▸ List.mem_of_getElem? h)
      simp [List.idxOf?_cons,diff,ih tail h]

theorem ordinal_iff {n j slack : Nat} (nonempty : 0 < n) :
    j + slack = n-1 ↔ j < n ∧ slack = n-1-j := by omega

private theorem replay {v : Values} (ok : ∀ row ∈ tables, valid row)
    (fixed : ∀ j k, (emit tables i).slots[j]? = some (some k) → v (i+j) = k)
    (pass : Accept (emit tables i).gates v) :
    Picks tables ((emit tables i).choices v) ∧
    (emit tables i).inputs ((emit tables i).choices v) = some (payload v i (emit tables i).slots) := by
  induction tables generalizing i with
  | nil => exact ⟨.nil,rfl⟩
  | cons row rs ih =>
    obtain ⟨⟨nonempty,nd,_⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match row with
    | [] => contradiction
    | [x] =>
      obtain ⟨chosen,canonical⟩ := ih validTail fixed pass
      exact ⟨.cons (by simp) chosen,by simpa [emit] using canonical⟩
    | x::y::xs =>
      have pinned : v i = xs.length+1 := fixed 0 _ rfl
      have eq : v (i+1) + v (i+2) = v i :=
        pass _ (show Gate.add (i+1) (i+2) i ∈ _ from List.mem_cons_self)
      obtain ⟨bound,slack⟩ := (ordinal_iff (n:=(x::y::xs).length) (by simp)).mp (eq.trans pinned)
      change v (i+2) = xs.length+1-v (i+1) at slack
      have pinTail : ∀ j k, (emit rs (i+3)).slots[j]? = some (some k) → v (i+3+j) = k := by
        intro j k h
        rw [Nat.add_assoc,Nat.add_comm 3]
        exact fixed (j+3) k h
      obtain ⟨chosen,canonical⟩ := ih validTail pinTail (fun g h => pass g (List.mem_cons_of_mem _ h))
      have hit := List.getElem?_eq_getElem bound
      simp only [emit,hit,Option.getD_some]
      refine ⟨.cons (List.getElem_mem bound) chosen,?_⟩
      rw [rank nd hit]
      simp [canonical,slack,payload]

theorem sound {v : Values} (emitted : build key tables i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) : Picks tables (b.choices v) := by
  obtain ⟨_,validRows,rfl⟩ := built emitted
  exact (replay validRows fixed ok).1

theorem canonical {v : Values} (emitted : build key tables i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) : b.inputs (b.choices v) = some (payload v i b.slots) := by
  obtain ⟨_,validRows,rfl⟩ := built emitted
  exact (replay validRows fixed ok).2


-- An admissible sequence of head choices determines all private words.
-- Every placement of those words gives the same selections.
private theorem realize (h : Picks tables selected)
    (ok : ∀ row ∈ tables, valid row) (i : Nat) :
    let b := emit tables i
    ∃ full xs, b.inputs selected = some full ∧ Binds b.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.choices v = selected := by
  induction h generalizing i with
  | nil => exact ⟨[],[],rfl,.nil,by simp,fun _ _ => ⟨by simp [Accept,emit],rfl⟩⟩
  | @cons row x rest xs chosen tail ih =>
    obtain ⟨⟨nonempty,nd,small⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match row with
    | [] => contradiction
    | [y] =>
      obtain rfl : x = y := by simpa using chosen
      obtain ⟨words,cells,encode,layout,ranges,recovered⟩ := ih validTail i
      refine ⟨words,cells,by simp [emit,encode],layout,ranges,?_⟩
      intro v stored
      obtain ⟨pass,read⟩ := recovered v stored
      exact ⟨pass,by simp [emit,read]⟩
    | y::z::ys =>
      obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp chosen
      have pos := (List.getElem?_eq_some_iff.mp hit).choose
      simp only [List.length_cons] at pos small
      obtain ⟨words,cells,encode,layout,ranges,recovered⟩ := ih validTail (i+3)
      let last := ys.length+1
      refine ⟨j::(last-j)::words,last::j::(last-j)::cells,?_,
        .constant (.variableSlot (.variableSlot layout)),?_,?_⟩
      · simp only [emit]
        rw [rank nd hit]
        simp [encode,last]
      · simp only [List.forall_mem_cons]
        exact ⟨by unfold last; omega,by omega,by unfold last; omega,ranges⟩
      · intro v stored
        obtain ⟨pin,pick,slack,later⟩ := stored
        obtain ⟨pass,read⟩ := recovered v later
        simp only [emit,Accept,List.forall_mem_cons,Gate.holds] at *
        exact ⟨⟨by rw [pin,pick,slack]; unfold last; omega,pass⟩,by simp [pick,hit,read]⟩

theorem complete (emitted : build key tables i = some b) (h : Picks tables selected) :
    ∃ full xs, b.inputs selected = some full ∧ Binds b.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.choices v = selected := by
  obtain ⟨_,validRows,rfl⟩ := built emitted
  exact realize h validRows i

private theorem defined (ok : ∀ row ∈ tables, valid row) (i : Nat)
    {full : List Nat} (encoded : (emit tables i).inputs selected = some full) :
    Picks tables selected := by
  induction tables generalizing selected i full with
  | nil =>
    cases selected with
    | nil => exact .nil
    | cons => contradiction
  | cons row rs ih =>
    obtain ⟨⟨nonempty,_⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match row,selected with
    | [],_ => contradiction
    | [_],[] | _::_::_,[] => contradiction
    | [x],y::ys =>
      simp only [emit] at encoded
      split at encoded
      · subst y; exact .cons (by simp) (ih validTail i encoded)
      · contradiction
    | a::b::xs,y::ys =>
      simp [emit,Option.bind_eq_some_iff] at encoded
      obtain ⟨j,found,_,tail,_⟩ := encoded
      have mem := List.isSome_idxOf?.mp (Option.isSome_iff_exists.mpr ⟨j,found⟩)
      exact .cons mem (ih validTail _ tail)

theorem encodable (emitted : build key tables i = some b) :
    (b.inputs selected).isSome ↔ Picks tables selected := by
  constructor
  · obtain ⟨_,ok,rfl⟩ := built emitted
    intro someWords
    obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp someWords
    exact defined ok i h
  · intro picks
    obtain ⟨full,_,ok,_⟩ := complete emitted picks
    exact Option.isSome_iff_exists.mpr ⟨full,ok⟩

private theorem store {v : Values} {ws full xs}
    (bind : Binds ws full xs)
    (fixed : ∀ j k, ws[j]? = some (some k) → v (i+j) = k)
    (data : payload v i ws = full) : Compare.Stores v i xs := by
  induction bind generalizing i with
  | nil => trivial
  | constant _ ih =>
    refine ⟨fixed 0 _ rfl,ih ?_ data⟩
    intro j k hit
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact fixed (j+1) k hit
  | variableSlot _ ih =>
    rw [payload] at data
    obtain ⟨head,tail⟩ := List.cons.inj data
    refine ⟨head,ih ?_ tail⟩
    intro j k hit
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact fixed (j+1) k hit

-- With the public words fixed, the private words accepted for a
-- selection are exactly those generated by its encoder.
theorem exact_iff {v : Values} (emitted : build key tables i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k) :
    Accept b.gates v ∧ b.choices v = selected ↔
      b.inputs selected = some (payload v i b.slots) := by
  constructor
  · rintro ⟨ok,rfl⟩
    exact canonical emitted fixed ok
  · intro data
    have choices := (encodable (selected:=selected) emitted).mp (by simp [data])
    obtain ⟨_,_,enc,bind,_,recover⟩ := complete emitted choices
    exact recover v (store bind fixed (Option.some.inj (data.symm.trans enc)))

private theorem shape (ok : ∀ row ∈ tables, valid row) (i : Nat) :
    let b := emit tables i
    b.slots.length = 3 * count tables ∧ b.gates.length = count tables ∧
    (∀ x, some x ∈ b.slots → x < 2^256) ∧
    (∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length) := by
  induction tables generalizing i with
  | nil => simp [emit,count]
  | cons row rs ih =>
    obtain ⟨⟨nonempty,_,small⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match row with
    | [] => contradiction
    | [_] => simpa [emit,count,List.countP_cons] using ih validTail i
    | _::_::xs =>
      obtain ⟨slots,gates,width,inside⟩ := ih validTail (i+3)
      have next : ∀ r : List α, ∀ x y : α,
          count ((x::y::r)::rs) = count rs + 1 := by
        simp [count]
      simp only [emit,next,List.length_cons] at small ⊢
      refine ⟨by omega,by omega,?_,?_⟩
      · intro x member
        simp only [List.mem_cons,Option.some.injEq,reduceCtorEq,false_or] at member
        exact member.elim (by omega) (width x)
      · intro g h j bound
        rcases List.mem_cons.mp h with rfl | mem
        · simp [Gate.reads] at bound; omega
        · have hit := inside _ mem j bound
          omega

theorem cost (emitted : build key tables i = some b) :
    b.slots.length = 3 * count tables ∧ b.gates.length = count tables := by
  obtain ⟨_,ok,rfl⟩ := built emitted
  have h := shape ok i
  exact ⟨h.1,h.2.1⟩

theorem limits (emitted : build key tables i = some b) :
    i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧
      ∀ x, some x ∈ b.slots → x < 2^256 := by
  obtain ⟨room,ok,rfl⟩ := built emitted
  obtain ⟨slots,gates,width,_⟩ := shape ok i
  exact ⟨by omega,by omega,width⟩

theorem local_addresses (emitted : build key tables i = some b) :
    ∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length := by
  obtain ⟨_,ok,rfl⟩ := built emitted
  exact (shape ok i).2.2.2

-- A reusable read is a single choice with a possible activation.
-- De Bruijn ranks need not be consecutive. Rank zero within the table
-- refers to the nearest eligible binder, wherever that binder occurs.
structure Lookup where
  slots : Slots
  gates : List Gate
  pick : Values → Nat
  inputs : Option Nat → Option (List Nat)

def lookup (row : List Nat) (on i : Nat) : Lookup :=
  match row with
  | [] => ⟨[],[.eq on 0],fun _ => 0,fun rank => if rank.isSome then none else some []⟩
  | [x] => ⟨[],[],fun _ => x,fun rank => if rank.getD x = x then some [] else none⟩
  | x::y::xs =>
    let row := x::y::xs
    if on = 1 then
      let b := emit [row] i
      ⟨b.slots,b.gates,fun v => (b.choices v).headD x,fun rank => rank.bind fun j => b.inputs [j]⟩
    else
      let last := xs.length+1
      ⟨[some last,none,none,none],[.mul on i (i+1),.add (i+2) (i+3) (i+1)],
        fun v => row[v (i+2)]?.getD x, fun rank => match rank with
        | none => some [0,0,0]
        | some z => do
          let j ← row.idxOf? z
          return [last,j,last-j]⟩

-- Inactivity has a single possible pair of values. Activation reduces
-- to the same ordinal equation used for mixed declaration choices.
theorem activated {n on j slack : Nat} (positive : 0 < n) (bit : on = 0 ∨ on = 1) :
    j + slack = on * (n-1) ↔
      (on = 0 ∧ j = 0 ∧ slack = 0) ∨
      (on = 1 ∧ j < n ∧ slack = n-1-j) := by
  rcases bit with rfl | rfl <;> simp [ordinal_iff positive]

theorem lookup_exact {row on i} {v : Values} (nd : List.Nodup row)
    (zero : v 0 = 0) (unit : v 1 = 1)
    (fixed : ∀ j k, (lookup row on i).slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept (lookup row on i).gates v) :
    let q := lookup row on i
    (v on = 0 → q.inputs none = some (payload v i q.slots)) ∧
    (v on = 1 → q.pick v ∈ row ∧ q.inputs (some (q.pick v)) = some (payload v i q.slots)) := by
  match row with
  | [] =>
    have off : v on = 0 := (show v on = v 0 from ok _ List.mem_cons_self).trans zero
    simp [lookup,payload,off]
  | [x] => simp [lookup,payload]
  | x::y::xs =>
    by_cases h : on = 1
    · subst on
      have pinned : v i = xs.length+1 := fixed 0 _ rfl
      have eq : v (i+1) + v (i+2) = v i := ok _ List.mem_cons_self
      obtain ⟨bound,slack⟩ := (ordinal_iff (n:=(x::y::xs).length) (by simp)).mp (eq.trans pinned)
      change v (i+2) = xs.length+1-v (i+1) at slack
      have hit := List.getElem?_eq_getElem bound
      simp only [lookup,if_true,emit,hit,Option.getD_some,List.headD_cons]
      simp [unit,rank nd hit,payload,slack,List.getElem_mem bound]
    · simp only [lookup,if_neg h] at fixed ok ⊢
      have pinned : v i = xs.length+1 := fixed 0 _ rfl
      simp [Accept,Gate.holds,pinned] at ok
      have eq : v (i+2) + v (i+3) = v on * ((x::y::xs).length - 1) := ok.2.trans ok.1.symm
      constructor
      · intro off
        have z := ok.1
        rw [off,Nat.zero_mul] at eq z
        obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp eq
        simp [payload,a,b,← z]
      · intro active
        obtain ⟨bound,slack⟩ :=
          (((activated (by simp) (Or.inr active)).mp eq).resolve_left (by simp [active])).2
        change v (i+3) = xs.length+1-v (i+2) at slack
        have hit := List.getElem?_eq_getElem bound
        have cap := ok.1
        rw [active,Nat.one_mul] at cap
        simp only [hit,Option.getD_some]
        simp [rank nd hit,payload,slack,← cap,List.getElem_mem bound]

#print axioms activated
#print axioms lookup_exact

#guard (build id ([] : List (List Nat)) 4096).isSome
#guard (build id [[1],[2]] 4096).isSome
#guard (build id [[1],[]] 0).isNone
#guard (build id [[1,2,1]] 0).isNone
#guard (build id [[2,1]] 0).isNone
#guard
  let rows := [[1],[2,3]]
  let i := 4096 - required rows
  (build id rows i).isSome && (build id rows (i+1)).isNone

#print axioms ordinal_iff
#print axioms exact_iff
#print axioms sound
#print axioms complete
#print axioms canonical
#print axioms cost
#print axioms limits
#print axioms local_addresses
end No.ChoiceTape
