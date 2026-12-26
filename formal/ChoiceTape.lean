import PermutationTape

/- Symbolic alternatives require one bounded ordinal per selected row.
   A forced choice contributes neither a gate nor a word. -/
namespace No.ChoiceTape
open Record
open PermutationTape (payload)

variable {α : Type} {sizes selected : List Nat}

inductive Within : List Nat → List Nat → Prop where
  | nil : Within [] []
  | cons : j < n → Within ns js → Within (n::ns) (j::js)

theorem Within.length_eq (h : Within sizes selected) : selected.length = sizes.length := by
  induction h <;> simp_all

theorem Within.append {a b x y}
    (left : Within a x) (right : Within b y) : Within (a ++ b) (x ++ y) := by
  induction left with
  | nil => exact right
  | cons first _ ih => exact .cons first ih

theorem Within.append_iff {a b} :
    Within (a ++ b) selected ↔ ∃ x y, selected = x ++ y ∧ Within a x ∧ Within b y := by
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

-- The first row supplies the least significant digit. No table of
-- possible tuples is needed. The empty tuple has exactly one rank.
def count : List Nat → Nat
  | [] => 1
  | n :: ns => n * count ns

theorem count_append (xs ys : List Nat) : count (xs ++ ys) = count xs * count ys := by
  induction xs <;> simp_all [count,Nat.mul_assoc]

def pack : List Nat → List Nat → Nat
  | n::ns,j::js => j + n * pack ns js
  | _,_ => 0

def unpack : List Nat → Nat → List Nat
  | [],_ => []
  | n::ns,i => i % n :: unpack ns (i / n)

theorem unpack_pack (h : Within sizes selected) :
    pack sizes selected < count sizes ∧ unpack sizes (pack sizes selected) = selected := by
  induction h with
  | nil => exact ⟨by decide,rfl⟩
  | @cons j n ns js lt _ ih =>
    have pos := Nat.zero_lt_of_lt lt
    constructor
    · have height := Nat.mul_le_mul_left n ih.1
      rw [Nat.mul_succ] at height
      rw [pack,count]
      omega
    · simp only [pack,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,
        Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add,ih.2]

theorem pack_unpack {i} (h : i < count sizes) :
    Within sizes (unpack sizes i) ∧ pack sizes (unpack sizes i) = i := by
  induction sizes generalizing i with
  | nil => exact ⟨.nil,by simp [count] at h; simp [pack,h]⟩
  | cons n ns ih =>
    rw [count] at h
    have pos := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
    rw [Nat.mul_comm] at h
    obtain ⟨within,packed⟩ := ih ((Nat.div_lt_iff_lt_mul pos).mpr h)
    rw [unpack]
    exact ⟨.cons (Nat.mod_lt _ pos) within,by rw [pack,packed,Nat.mod_add_div]⟩

-- The caller provides a stable declaration rank. Adjacent comparisons
-- suffice to check the order and uniqueness in one pass, even when
-- structural equality of the selected terms is expensive.
def ordered (key : α → Nat) : List α → Bool
  | [] | [_] => true
  | x::y::xs => key x < key y && ordered key (y::xs)

variable {key : α → Nat}

theorem sorted {row : List α} (ok : ordered key row) :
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

-- Duplicate labels would admit two ordinal encodings of one choice.
theorem rank [DecidableEq α] {row : List α} {j x} (nd : row.Nodup) (hit : row[j]? = some x) :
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

structure Block where
  slots : Slots
  gates : List Gate
  choices : Values → List Nat
  inputs : List Nat → Option (List Nat)

-- Both words are supplied. The destination is already a literal, so
-- the addition remains a residual check on the field tape.
def variableCount (ns : List Nat) := ns.countP fun n => decide (1 < n)

def required (ns : List Nat) := 3 * variableCount ns

variable {b : Block} {i : Nat}

private def emit : List Nat → Nat → Block
  | [],_ | 0::_,_ => ⟨[],[],fun _ => [],fun | [] => some [] | _ => none⟩
  | 1::ns,i =>
    let rest := emit ns i
    { rest with
      choices := fun v => 0 :: rest.choices v
      inputs := fun
        | 0::js => rest.inputs js
        | _ => none }
  | (n+2)::ns,i =>
    let rest := emit ns (i+3)
    ⟨some (n+1) :: none :: none :: rest.slots, .add (i+1) (i+2) i :: rest.gates,
      fun v => v (i+1) :: rest.choices v,
      fun
        | [] => none
        | j::js => do
          guard (j < n+2)
          return j :: (n+1-j) :: (← rest.inputs js)⟩

private abbrev valid (n : Nat) := 0 < n ∧ n ≤ 2^256

-- The largest constant is the last legal ordinal, one less than the
-- cardinality. A single row can therefore encode all 256-bit words.
def build (sizes : List Nat) (i : Nat) : Option Block := do
  guard (i + required sizes ≤ 4096)
  guard (sizes.all fun n => decide (valid n))
  return emit sizes i

private theorem built (emitted : build sizes i = some b) :
    i + 3 * variableCount sizes ≤ 4096 ∧ (∀ n ∈ sizes, valid n) ∧ b = emit sizes i := by
  simp [build,required,guard,Option.bind_eq_some_iff,List.all_eq_true] at emitted
  obtain ⟨size,ok,rfl⟩ := emitted
  exact ⟨size,ok,rfl⟩

theorem ordinal_iff {n j slack : Nat} (nonempty : 0 < n) :
    j + slack = n-1 ↔ j < n ∧ slack = n-1-j := by omega

private theorem replay {v : Values} (ok : ∀ n ∈ sizes, valid n)
    (fixed : ∀ j k, (emit sizes i).slots[j]? = some (some k) → v (i+j) = k)
    (pass : Accept (emit sizes i).gates v) :
    Within sizes ((emit sizes i).choices v) ∧
    (emit sizes i).inputs ((emit sizes i).choices v) = some (payload v i (emit sizes i).slots) := by
  induction sizes generalizing i with
  | nil => exact ⟨.nil,rfl⟩
  | cons n ns ih =>
    obtain ⟨⟨nonempty,_⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match n with
    | 0 => contradiction
    | 1 =>
      obtain ⟨chosen,canonical⟩ := ih validTail fixed pass
      exact ⟨.cons (by decide) chosen,by simpa [emit] using canonical⟩
    | n+2 =>
      have pinned : v i = n+1 := fixed 0 _ rfl
      have eq : v (i+1) + v (i+2) = v i :=
        pass _ (show Gate.add (i+1) (i+2) i ∈ _ from List.mem_cons_self)
      obtain ⟨bound,slack⟩ := (ordinal_iff nonempty).mp (eq.trans pinned)
      have pinTail : ∀ j k, (emit ns (i+3)).slots[j]? = some (some k) → v (i+3+j) = k := by
        intro j k h
        rw [Nat.add_assoc,Nat.add_comm 3]
        exact fixed (j+3) k h
      obtain ⟨chosen,canonical⟩ := ih validTail pinTail (fun g h => pass g (List.mem_cons_of_mem _ h))
      refine ⟨.cons bound chosen,?_⟩
      simp [emit,guard,bound,canonical,slack,payload,Nat.add_assoc]

theorem sound {v : Values} (emitted : build sizes i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) : Within sizes (b.choices v) := by
  obtain ⟨_,validRows,rfl⟩ := built emitted
  exact (replay validRows fixed ok).1

theorem canonical {v : Values} (emitted : build sizes i = some b)
    (fixed : ∀ j k, b.slots[j]? = some (some k) → v (i+j) = k)
    (ok : Accept b.gates v) : b.inputs (b.choices v) = some (payload v i b.slots) := by
  obtain ⟨_,validRows,rfl⟩ := built emitted
  exact (replay validRows fixed ok).2

-- Every legal selection determines a canonical sequence of private
-- words. Any placement of those words gives the same selection.
private theorem realize (h : Within sizes selected)
    (ok : ∀ n ∈ sizes, valid n) (i : Nat) :
    let b := emit sizes i
    ∃ full xs, b.inputs selected = some full ∧ Binds b.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.choices v = selected := by
  induction h generalizing i with
  | nil => exact ⟨[],[],rfl,.nil,by simp,fun _ _ => ⟨by simp [Accept,emit],rfl⟩⟩
  | @cons j n ns js lt _ ih =>
    obtain ⟨⟨pos,small⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match n with
    | 0 => contradiction
    | 1 =>
      obtain rfl : j = 0 := by omega
      obtain ⟨words,cells,encode,layout,ranges,recovered⟩ := ih validTail i
      refine ⟨words,cells,by simp [emit,encode],layout,ranges,?_⟩
      intro v stored
      obtain ⟨pass,read⟩ := recovered v stored
      exact ⟨pass,by simp [emit,read]⟩
    | n+2 =>
      obtain ⟨words,cells,encode,layout,ranges,recovered⟩ := ih validTail (i+3)
      refine ⟨j::(n+1-j)::words,(n+1)::j::(n+1-j)::cells,?_,
        .constant (.variableSlot (.variableSlot layout)),?_,?_⟩
      · simp [emit,guard,lt,encode]
      · simp only [List.forall_mem_cons]
        exact ⟨by omega,by omega,by omega,ranges⟩
      · intro v stored
        obtain ⟨pin,pick,slack,later⟩ := stored
        obtain ⟨pass,read⟩ := recovered v later
        simp only [emit,Accept,List.forall_mem_cons,Gate.holds] at *
        exact ⟨⟨by rw [pin,pick,slack]; omega,pass⟩,by simp [pick,read]⟩

theorem complete (emitted : build sizes i = some b) (h : Within sizes selected) :
    ∃ full xs, b.inputs selected = some full ∧ Binds b.slots full xs ∧
      (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v i xs → Accept b.gates v ∧ b.choices v = selected := by
  obtain ⟨_,validRows,rfl⟩ := built emitted
  exact realize h validRows i

private theorem defined {full}
    (ok : ∀ n ∈ sizes, valid n) (i : Nat)
    (encoded : (emit sizes i).inputs selected = some full) :
    Within sizes selected := by
  induction sizes generalizing selected i full with
  | nil =>
    cases selected with
    | nil => exact .nil
    | cons => contradiction
  | cons n ns ih =>
    obtain ⟨⟨pos,_⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match n,selected with
    | 0,_ => contradiction
    | 1,0::js => exact .cons (by decide) (ih validTail i encoded)
    | 1,(_+1)::_ | 1,[] | _+2,[] => contradiction
    | n+2,j::js =>
      simp [emit,guard,Option.bind_eq_some_iff] at encoded
      obtain ⟨lt,_,tail,_⟩ := encoded
      exact .cons lt (ih validTail (i+3) tail)

theorem encodable (emitted : build sizes i = some b) :
    (b.inputs selected).isSome ↔ Within sizes selected := by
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
theorem exact_iff {v : Values} (emitted : build sizes i = some b)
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

private theorem shape (ok : ∀ n ∈ sizes, valid n) (i : Nat) :
    let b := emit sizes i
    b.slots.length = 3 * variableCount sizes ∧ b.gates.length = variableCount sizes ∧
    (∀ x, some x ∈ b.slots → x < 2^256) ∧
    (∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length) := by
  induction sizes generalizing i with
  | nil => simp [emit,variableCount]
  | cons n ns ih =>
    obtain ⟨⟨positive,small⟩,validTail⟩ := List.forall_mem_cons.mp ok
    match n with
    | 0 => contradiction
    | 1 => simpa [emit,variableCount,List.countP_cons] using ih validTail i
    | n+2 =>
      obtain ⟨slots,gates,width,inside⟩ := ih validTail (i+3)
      have next : variableCount ((n+2)::ns) = variableCount ns + 1 := by
        simp [variableCount]
      simp only [emit,next,List.length_cons]
      refine ⟨by omega,by omega,?_,?_⟩
      · intro x member
        simp only [List.mem_cons,Option.some.injEq,reduceCtorEq,false_or] at member
        exact member.elim (by omega) (width x)
      · intro g h j bound
        rcases List.mem_cons.mp h with rfl | mem
        · simp [Gate.reads] at bound; omega
        · have hit := inside _ mem j bound
          omega

theorem cost (emitted : build sizes i = some b) :
    b.slots.length = 3 * variableCount sizes ∧ b.gates.length = variableCount sizes := by
  obtain ⟨_,ok,rfl⟩ := built emitted
  have h := shape ok i
  exact ⟨h.1,h.2.1⟩

theorem limits (emitted : build sizes i = some b) :
    i+b.slots.length ≤ 4096 ∧ b.gates.length ≤ 16384 ∧
      ∀ x, some x ∈ b.slots → x < 2^256 := by
  obtain ⟨room,ok,rfl⟩ := built emitted
  obtain ⟨slots,gates,width,_⟩ := shape ok i
  exact ⟨by omega,by omega,width⟩

theorem local_addresses (emitted : build sizes i = some b) :
    ∀ g ∈ b.gates, ∀ j ∈ g.reads, i ≤ j ∧ j < i+b.slots.length := by
  obtain ⟨_,ok,rfl⟩ := built emitted
  exact (shape ok i).2.2.2

-- Choose ordinal zero at every row, including forced rows. On an
-- emitted block the encoder below avoids constructing any proof term.
-- Its input is only the block, before framing or public extension.
def first (slots : Slots) : List Nat :=
  slots.flatMap fun
    | some last => [0,last]
    | none => []

def zeros (sizes : List Nat) : List Nat := List.replicate sizes.length 0

theorem first_ok (emitted : build sizes i = some b) :
    Within sizes (zeros sizes) ∧ b.inputs (zeros sizes) = some (first b.slots) := by
  obtain ⟨room,ok,rfl⟩ := built emitted
  clear emitted room
  induction sizes generalizing i with
  | nil => exact ⟨.nil,rfl⟩
  | cons n ns ih =>
    obtain ⟨⟨positive,_⟩,tail⟩ := List.forall_mem_cons.mp ok
    rw [show zeros (n::ns) = 0::zeros ns by simp [zeros,List.replicate_succ]]
    refine ⟨.cons positive (ih (i:=i) tail).1,?_⟩
    match n with
    | 0 => contradiction
    | 1 => exact (ih (i:=i) tail).2
    | n+2 =>
      simp [emit,guard,(ih (i:=i+3) tail).2,first]

#print axioms first_ok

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
      let b := emit [row.length] i
      ⟨b.slots,b.gates,fun v => row[(b.choices v).headD 0]?.getD x,
        fun rank => do b.inputs [← row.idxOf? (← rank)]⟩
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
      simp only [lookup,if_true,emit,List.length_cons,List.headD_cons,hit,Option.getD_some]
      have mem := List.getElem_mem bound
      simp only [List.length_cons] at bound
      simp [unit,rank nd hit,payload,slack,mem,guard,bound]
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

-- A selected rank names an entry, not its ordinal in the row. The
-- ordinal and slack always fit even when the rank itself is large.
theorem lookup_complete {row : List Nat} {on i : Nat} {rank : Option Nat}
    (nd : row.Nodup) (small : row.length ≤ 2^256)
    (off : rank = none → on ≠ 1) (pick : ∀ j, rank = some j → j ∈ row) :
    let q := lookup row on i
    ∃ words cells, q.inputs rank = some words ∧ Binds q.slots words cells ∧
      (∀ n ∈ cells, n < 2^256) ∧
      ∀ v : Values, v 0 = 0 → v 1 = 1 → v on = (if rank.isSome then 1 else 0) →
        Compare.Stores v i cells → Accept q.gates v ∧ (∀ j, rank = some j → q.pick v = j) := by
  match row with
  | [] =>
    cases rank with
    | some j => exact False.elim (List.not_mem_nil (pick j rfl))
    | none =>
      refine ⟨[],[],rfl,.nil,by simp,?_⟩
      intro v zero _ inactive _
      simp [lookup,Accept,Gate.holds,zero,inactive]
  | [x] =>
    refine ⟨[],[],?_,.nil,by simp,?_⟩
    · cases rank with
      | none => simp [lookup]
      | some j => simp [lookup,List.mem_singleton.mp (pick j rfl)]
    · intro v _ _ _ _
      exact ⟨by simp [Accept,lookup],fun j h => (List.mem_singleton.mp (pick j h)).symm⟩
  | x::y::xs =>
    let last := xs.length+1
    have cap : last < 2^256 := small
    cases rank with
    | none =>
      simp only [lookup,if_neg (off rfl)]
      refine ⟨[0,0,0],[last,0,0,0],rfl,
        .constant (.variableSlot (.variableSlot (.variableSlot .nil))),?_,?_⟩
      · simp [cap]
      · intro v _ _ inactive stored
        obtain ⟨_,a,b,c,_⟩ := stored
        simp [Accept,Gate.holds,inactive,a,b,c]
    | some z =>
      obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp (pick z rfl)
      have lt := (List.getElem?_eq_some_iff.mp hit).choose
      have found := ChoiceTape.rank nd hit
      by_cases active : on = 1
      · obtain ⟨words,cells,enc,bind,ranges,read⟩ :=
          realize (selected := [k]) (.cons lt .nil)
            (List.forall_mem_singleton.mpr
              (show valid (x::y::xs).length from ⟨by simp,small⟩)) i
        simp only [lookup,if_pos active]
        refine ⟨words,cells,by simp [found]; exact enc,bind,ranges,?_⟩
        intro v _ _ _ stored
        obtain ⟨pass,recovered⟩ := read v stored
        exact ⟨pass,by rw [recovered]; simp [hit]⟩
      · simp only [lookup,if_neg active]
        have bound : k ≤ last := Nat.le_of_lt_succ lt
        refine ⟨[last,k,last-k],[last,last,k,last-k],by simp [found,last],
          .constant (.variableSlot (.variableSlot (.variableSlot .nil))),?_,?_⟩
        · simp only [List.forall_mem_cons]
          exact ⟨cap,cap,Nat.lt_of_le_of_lt bound cap,
            Nat.lt_of_le_of_lt (Nat.sub_le last k) cap,by simp⟩
        · intro v _ _ enabled stored
          obtain ⟨pin,a,b,c,_⟩ := stored
          simp [Accept,Gate.holds,enabled,pin,a,b,c,hit,Nat.add_sub_of_le bound]

#print axioms lookup_complete
#print axioms activated
#print axioms lookup_exact

#guard (build [] 4096).isSome
#guard (build [1,1] 4096).isSome
#guard (build [1,0] 0).isNone
#guard (build [2^256 + 1] 0).isNone
#guard
  let ns := [1,2^256,1]
  let i := 4096 - required ns
  match build ns i with
  | none => false
  | some b =>
    let max := 2^256 - 1
    b.inputs [0,max,0] == some [max,0] && (b.inputs [0,max+1,0]).isNone &&
      (build ns (i+1)).isNone

#print axioms unpack_pack
#print axioms pack_unpack
#print axioms ordinal_iff
#print axioms exact_iff
#print axioms sound
#print axioms complete
#print axioms canonical
#print axioms cost
#print axioms limits
#print axioms local_addresses
end No.ChoiceTape
