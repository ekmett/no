import AnswerShuffle
import ComputedSupport

/- A reservation fixes the visible key, rank and remaining deck.
   Only its private cursor advances until a row succeeds
   or every private assignment has been checked. -/
namespace No.AnswerShuffle
open AnswerSupport SignedText

inductive Reply where
  | blocked (next : Nat)
  | done (answer : Option Key)
  deriving DecidableEq

variable (rows : KeyedRows) (key : Key)

private def seek (c : PrivateCursor) : Nat → Nat → Reply
  | i, 0 => if i < c.size then .blocked i else .done none
  | i, n+1 =>
    if i < c.size then
      match c.inspect i with
      | some row => .done (some row)
      | none => seek c (i+1) n
    else .done none

-- Resolve the reserved key once per slice, independently of its width.
def advance (i fuel : Nat) := seek (rows.cursor key) i fuel

theorem advance_zero (i) :
    advance rows key i 0 = if i < rows.size key then .blocked i else .done none := rfl

theorem advance_succ (i n) :
    advance rows key i (n+1) =
      if i < rows.size key then
        match rows.inspect key i with
        | some row => .done (some row)
        | none => advance rows key (i+1) n
      else .done none := rfl

def continueWith (extra : Nat) : Reply → Reply
  | .blocked i => advance rows key i extra
  | .done value => .done value

-- A sequence of slices issues the same inspections as one combined
-- allowance, even if the first slice already found a witness.
theorem advance_add (i n extra) :
    advance rows key i (n+extra) = continueWith rows key extra (advance rows key i n) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.zero_add,advance_zero]
    split
    · rfl
    · next out =>
      cases extra
      · rw [advance_zero,if_neg out]; rfl
      · rw [advance_succ,if_neg out]; rfl
  | succ n ih =>
    rw [Nat.succ_add]
    conv => lhs; rw [advance_succ]
    conv => rhs; rw [advance_succ]
    split
    · cases rows.inspect key i <;> simp [continueWith,ih]
    · rfl

theorem advance_finite (i fuel) (enough : rows.size key ≤ i+fuel) :
    ∃ value, advance rows key i fuel = .done value := by
  induction fuel generalizing i with
  | zero => exact ⟨none,by simp [advance_zero,Nat.not_lt_of_ge (by omega : rows.size key ≤ i)]⟩
  | succ fuel ih =>
    rw [advance_succ]
    split
    · cases rows.inspect key i with
      | none => exact ih _ (by omega)
      | some row => exact ⟨some row,rfl⟩
    · exact ⟨none,rfl⟩

variable {rows key}

-- A pause means every paid position failed. The saved offset is the
-- first unread position, strictly inside this key's own group.
theorem blocked_iff {i fuel next} :
    advance rows key i fuel = .blocked next ↔
      next = i + fuel ∧ next < rows.size key ∧
        ∀ j, i ≤ j → j < next → rows.inspect key j = none := by
  induction fuel generalizing i with
  | zero =>
    rw [advance_zero]
    split <;> simp <;> grind
  | succ n ih =>
    rw [advance_succ]
    split
    · cases seen : rows.inspect key i with
      | some row =>
        simp only [reduceCtorEq,false_iff]
        rintro ⟨eq,_,earlier⟩
        have := earlier i (Nat.le_refl _) (by omega)
        simp [seen] at this
      | none =>
        rw [ih]
        constructor
        · rintro ⟨eq,lt,prior⟩
          refine ⟨by omega,lt,fun j lo hi => ?_⟩
          by_cases h : i = j
          · exact h ▸ seen
          · exact prior _ (by omega) hi
        · rintro ⟨eq,lt,prior⟩
          exact ⟨by omega,lt,fun j lo hi => prior j (by omega) hi⟩
    · simp only [reduceCtorEq,false_iff]; omega

-- The first success at j consumes exactly j-i+1 positions.
theorem found_iff {i fuel row} :
    advance rows key i fuel = .done (some row) ↔
      ∃ j, i ≤ j ∧ j < i + fuel ∧ j < rows.size key ∧
        rows.inspect key j = some row ∧
        ∀ k, i ≤ k → k < j → rows.inspect key k = none := by
  constructor
  · intro hit
    induction fuel generalizing i with
    | zero => rw [advance_zero] at hit; split at hit <;> cases hit
    | succ n ih =>
      rw [advance_succ] at hit
      split at hit
      next inside =>
        cases seen : rows.inspect key i with
        | some r =>
          simp [seen] at hit
          exact ⟨i,Nat.le_refl _,by omega,inside,by rw [seen,hit],by intros; omega⟩
        | none =>
          obtain ⟨j,lo,hi,lt,found,prior⟩ := ih (by simpa [seen] using hit)
          refine ⟨j,by omega,by omega,lt,found,fun k lower upper => ?_⟩
          by_cases h : i = k
          · exact h ▸ seen
          · exact prior k (by omega) upper
      next _ => cases hit
  · rintro ⟨j,lo,hi,lt,found,prior⟩
    have wait : advance rows key i (j-i) = .blocked j :=
      blocked_iff.mpr ⟨by omega,lt,prior⟩
    rw [show fuel = j-i + ((i+fuel-j-1)+1) by omega,advance_add,wait,continueWith,
      advance_succ,if_pos lt,found]

private theorem inspected {i fuel row} (hit : advance rows key i fuel = .done (some row)) :
    ∃ j < rows.size key, rows.inspect key j = some row := by
  obtain ⟨j,_,_,lt,seen,_⟩ := found_iff.mp hit
  exact ⟨j,lt,seen⟩

private theorem exhausted {i fuel} (miss : advance rows key i fuel = .done none)
    (j) (lower : i ≤ j) (upper : j < rows.size key) : rows.inspect key j = none := by
  have inside := Nat.lt_of_le_of_lt lower upper
  induction fuel generalizing i with
  | zero => simp [advance_zero,inside] at miss
  | succ fuel ih =>
    rw [advance_succ,if_pos inside] at miss
    split at miss
    · cases miss
    next absent =>
      by_cases h : i = j
      · exact h ▸ absent
      · exact ih miss (by omega) (by omega)

def ExactProbe (q : Query) (mask : List Bool) (allow : Array Int → Bool) (rows : KeyedRows) :=
  ∀ key row, (∃ i < rows.size key, rows.inspect key i = some row) ↔
    Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key

-- Private scheduling may depend on the reserved key. Only successful
-- original rows matter, including when no private assignment succeeds.
def reorder (rows : KeyedRows) (order : Key → Nat → Nat) : KeyedRows :=
  ⟨fun k =>
    let c := rows.cursor k
    ⟨c.size,fun i => c.inspect (order k i)⟩⟩

theorem permuted {q mask allow} (ok : ExactProbe q mask allow rows)
    {order : Key → Nat → Nat}
    (perm : ∀ k, ((List.range (rows.size k)).map (order k)).Perm (List.range (rows.size k))) :
    ExactProbe q mask allow (reorder rows order) := by
  intro k row
  rw [← ok]
  constructor
  · rintro ⟨i,h,hit⟩
    exact ⟨order k i,List.mem_range.mp ((perm k).mem_iff.mp
      (List.mem_map_of_mem (List.mem_range.mpr h))),hit⟩
  · rintro ⟨j,h,hit⟩
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp ((perm k).mem_iff.mpr (List.mem_range.mpr h))
    exact ⟨i,List.mem_range.mp lt,hit⟩

theorem probe_witness {q mask allow fuel row}
    (ok : ExactProbe q mask allow rows)
    (hit : advance rows key 0 fuel = .done (some row)) :
    Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key :=
  (ok key row).mp (inspected hit)

theorem probe_absent {q mask allow fuel}
    (ok : ExactProbe q mask allow rows)
    (miss : advance rows key 0 fuel = .done none) :
    ¬ ∃ row, Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  rintro ⟨row,h⟩
  obtain ⟨j,upper,hit⟩ := (ok key row).mpr h
  rw [exhausted miss j (Nat.zero_le _) upper] at hit
  contradiction

-- A negative answer uses the entire private range. Running out
-- of fuel sooner leaves a reservation, including when no row exists.
theorem negative_iff {q mask allow fuel} (ok : ExactProbe q mask allow rows) :
    advance rows key 0 fuel = .done none ↔ rows.size key ≤ fuel ∧
    ¬ ∃ row, Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  constructor
  · intro miss
    refine ⟨?_,probe_absent ok miss⟩
    suffices ∀ i n, advance rows key i n = .done none → rows.size key ≤ i+n by
      simpa using this 0 fuel miss
    intro i n
    induction n generalizing i with
    | zero =>
      rw [advance_zero]
      split <;> simp <;> omega
    | succ n ih =>
      intro h
      rw [advance_succ] at h
      split at h
      · split at h
        · cases h
        · have := ih _ h
          omega
      · omega
  · rintro ⟨enough,no⟩
    obtain ⟨_|row,done⟩ := advance_finite rows key 0 fuel (by omega)
    · exact done
    · exact (no ⟨row,probe_witness ok done⟩).elim

def probe (rows : KeyedRows) (fuel : Nat) : Probe := fun u =>
  match advance rows u.key 0 fuel with
  | .blocked _ => none
  | .done result => some result

-- The projection's chosen witness can differ from the first private
-- row in mixed-radix order. Every definitive reply agrees on membership.
theorem probe_agrees {q mask allow p fuel}
    (ok : ExactProbe q mask allow rows) (valid : Valid q mask allow p)
    (u answer) (reply : probe rows fuel u = some answer) :
    answer.isSome = p.accepts u.key := by
  unfold probe at reply
  split at reply
  · contradiction
  next found =>
    cases reply
    cases answer with
    | none =>
      have absent := probe_absent ok found
      cases h : p.witness u.key with
      | none => simp [Projection.accepts,h]
      | some row => exact (absent ⟨row,valid.witness h⟩).elim
    | some row =>
      exact (List.mem_filter.mp ((valid.exact _).mpr ⟨row,probe_witness ok found⟩)).2.symm

theorem probe_keys {q mask allow p}
    (ok : ExactProbe q mask allow rows) (valid : Valid q mask allow p)
    (fuel ts) :
    (resume p (run p (probe rows fuel) ts)).keys? = sample p ts :=
  same_keys p _ (probe_agrees ok valid) ts

-- Analyze the input expressions with the same extra comparisons as
-- computed support. These deductions only affect the private search.
theorem analysis_valid {d : Application} {p allow} (ok : support d allow = some p) :
    Valid (analysis d) (display d) allow p := by
  have original := support_ok ok
  refine ⟨original.distinct,fun key => ?_,?_⟩
  · simp only [original.exact,analysis_iff]
  · intro key row hit
    obtain ⟨valid,rest⟩ := original.witness hit
    exact ⟨(analysis_iff ..).mpr valid,rest⟩

theorem permuted_keys {rows : PrivateRows} {d : Application} {p allow order}
    (plan : support d allow = some p)
    (ok : privateRows (analysis d) (display d) allow = some rows)
    (perm : ∀ k : Key, ((List.range rows.size).map (order k)).Perm (List.range rows.size))
    (fuel ts) :
    (resume p (run p (probe (reorder rows order) fuel) ts)).keys? = sample p ts :=
  probe_keys (permuted (rows:=rows.keyed) (private_exact ok) perm) (analysis_valid plan) fuel ts

theorem computed_probe {rows : PrivateRows} {d : Application} {full allow}
    (box : computed d = some full)
    (ok : privateRows (analysis d) (display d) allow = some rows) (key row) :
    (∃ i < rows.size, rows.inspect key i = some row) ↔
      row ∈ preimages d full key ∧ allow row.toArray = true := by
  rw [private_exact ok,(preimages_exact box key).2,display_eq,analysis_iff]
  grind

-- A draw can return as soon as one key succeeds. The pending case
-- retains the exact private offset and every unused public slot.
inductive First where
  | invalid
  | empty
  | waiting (reserved : Pending) (next : Nat) (slots : List Nat)
  | found (key row : Key)

def first (p : Projection) (rows : KeyedRows) (fuel : Nat) : Deck → List Nat → First
  | d, [] => if d.left = 0 then .empty else .invalid
  | d, i::ts =>
    match reserve p d i with
    | none => .invalid
    | some u =>
      match advance rows u.key 0 fuel with
      | .blocked next => .waiting u next ts
      | .done none => first p rows fuel u.tail ts
      | .done (some row) => .found u.key row

-- Keep the held rank, the deck after removing it, and the remaining
-- public choices. Only the pending cursor gets an incremental allowance.
def retry (p : Projection) (rows : KeyedRows) (fuel extra : Nat) : First → First
  | .waiting u i ts =>
    match advance rows u.key i extra with
    | .blocked next => .waiting u next ts
    | .done none => first p rows (fuel+extra) u.tail ts
    | .done (some row) => .found u.key row
  | result => result

theorem first_add (p rows fuel extra d ts) :
    retry p rows fuel extra (first p rows fuel d ts) =
      first p rows (fuel+extra) d ts := by
  induction ts generalizing d with
  | nil => rw [first,first]; split <;> rfl
  | cons slot ts ih =>
    cases held : reserve p d slot with
    | none => simp [first,held,retry]
    | some u =>
      simp only [first,held,advance_add]
      cases old : advance rows u.key 0 fuel with
      | blocked i => rfl
      | done answer =>
        cases answer
        · exact ih _
        · rfl

private theorem first_visit {q mask allow p fuel d ts later keys row}
    (ok : ExactProbe q mask allow rows) (valid : Valid q mask allow p)
    (hit : first p rows fuel d ts = .found key row)
    (visited : visit p d (ts ++ later) = some keys) :
    (keys.filter p.accepts).head? = some key ∧
      Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  induction ts generalizing d keys with
  | nil => rw [first] at hit; split at hit <;> contradiction
  | cons i ts ih =>
    rw [first] at hit
    rw [List.cons_append,visit_step] at visited
    cases held : reserve p d i with
    | none => simp [held] at hit
    | some u =>
      simp [held,Option.bind_eq_some_iff] at visited
      obtain ⟨rest,visitTail,rfl⟩ := visited
      simp only [held] at hit
      cases answer : advance rows u.key 0 fuel with
      | blocked => simp [answer] at hit
      | done result =>
        have agree := probe_agrees ok valid (fuel:=fuel) u result (by simp [probe,answer])
        simp only [answer] at hit
        cases result with
        | none =>
          have prior := ih hit visitTail
          simpa [← agree] using prior
        | some value =>
          cases hit
          exact ⟨by simp [← agree],probe_witness ok answer⟩

-- No later slot has to be read. Every completion of this live slot
-- prefix produces the same first key, with an original checked witness.
theorem first_prefix {q mask allow p fuel ts later row}
    (ok : ExactProbe q mask allow rows) (valid : Valid q mask allow p)
    (hit : first p rows fuel (start p.size) ts = .found key row)
    (live : ts ++ later ∈ transcripts p.size) :
    (∃ tail, sample p (ts ++ later) = some (key :: tail)) ∧
      Statement q row.toArray ∧ allow row.toArray = true ∧ select mask row = key := by
  obtain ⟨ks,seen,_⟩ := exhaustive valid live
  rw [sampled] at seen
  obtain ⟨keys,got,rfl⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨head,accepted⟩ := first_visit ok valid hit got
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp head
  exact ⟨⟨tail,by rw [sampled,got,Option.map_some,eq]⟩,accepted⟩

private theorem empty_visit {q mask allow p fuel d ts keys}
    (ok : ExactProbe q mask allow rows) (valid : Valid q mask allow p)
    (enough : ∀ k, rows.size k ≤ fuel) (visited : visit p d ts = some keys) :
    first p rows fuel d ts = .empty ↔ keys.filter p.accepts = [] := by
  induction ts generalizing d keys with
  | nil =>
    rw [visit_nil] at visited
    split at visited
    next h => cases visited; simp [first,h]
    · contradiction
  | cons i ts ih =>
    simp [visit_step,Option.bind_eq_some_iff] at visited
    obtain ⟨u,held,rest,tail,rfl⟩ := visited
    obtain ⟨result,done⟩ := advance_finite rows u.key 0 fuel (by simpa using enough u.key)
    have agree := probe_agrees ok valid (fuel:=fuel) u result (by simp [probe,done])
    cases result <;> simp [first,held,done,← agree,ih tail]

-- Globally empty support requires completing every public reservation.
-- With full private slices this is equivalent to absence of any
-- permitted original witness, independent of its visible key.
theorem first_empty {q mask allow p fuel ts}
    (ok : ExactProbe q mask allow rows) (valid : Valid q mask allow p)
    (enough : ∀ k, rows.size k ≤ fuel) (live : ts ∈ transcripts p.size) :
    first p rows fuel (start p.size) ts = .empty ↔
      ¬ ∃ row : Key, Statement q row.toArray ∧ allow row.toArray = true := by
  obtain ⟨ks,seen,_,all⟩ := exhaustive valid live
  rw [sampled] at seen
  obtain ⟨keys,got,rfl⟩ := Option.map_eq_some_iff.mp seen
  rw [empty_visit ok valid enough got]
  constructor
  · rintro empty ⟨row,h,extra⟩
    have found := (all _).mpr ⟨row,h,extra,rfl⟩
    simp [empty] at found
  · intro absent
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨row,h,extra,_⟩ := (all k).mp hk
    exact absent ⟨row,h,extra⟩

theorem application_first {rows : PrivateRows} {source all d allow p fuel ts later row}
    (read : Application.parse source all = some d)
    (plan : support d allow = some p)
    (ok : privateRows (analysis d) (display d) allow = some rows)
    (hit : first p rows fuel (start p.size) ts = .found key row)
    (live : ts ++ later ∈ transcripts p.size) :
    (∃ tail, sample p (ts ++ later) = some (key :: tail)) ∧
      d.Realizes row.toArray ∧ allow row.toArray = true ∧
      key ++ (d.hidden row.toArray).toList = row := by
  obtain ⟨prefixOk,stmt,extra,shown⟩ := first_prefix (rows:=rows.keyed) (private_exact ok) (analysis_valid plan) hit live
  exact ⟨prefixOk,(Application.realizes_iff read).mp ((analysis_iff ..).mp stmt),extra,
    by rw [← shown,display_eq,← Array.toList_append,d.rejoin,List.toList_toArray]⟩

-- Three private misses precede the permitted preimage of sum 3.
#guard Id.run do
  let some d := Application.parse "p : nat -> type = z => lt z 4. %query p (X+Y)." | return false
  let allow := fun a : Array Int => a[1]? == some 3
  let some rows := privateRows (analysis d) (display d) allow | return false
  let some p := support d allow | return false
  let .waiting u i rest := first p rows 3 (start p.size) [3,0,0,0] | return false
  unless u.key == [3] && i == 3 && rest == [0,0,0] do return false
  let .done (some row) := advance rows u.key i 1 | return false
  let .found key witness := first p rows 4 (start p.size) [3] | return false
  return row == [3,3,0] && key == u.key && witness == row

-- A fixed sum bounds the remaining factor when a product is zero.
-- Either preimage can be permitted without changing the public rank.
#guard Id.run do
  let some d := Application.parse ("p : int -> int -> type = z h => not (ne z 0) & " ++
    "not (ne h 3). %query p (int_mul X Y) (X+Y).") | return false
  for x in [0,3] do
    let allow := fun a : Array Int => a[2]? == some x
    let some rows := privateRows (analysis d) (display d) allow | return false
    let some p := support d allow | return false
    let .found key witness := first p rows rows.size (start p.size) [0] | return false
    unless key == [0,3] && witness == [0,3,x,3-x] do return false
    let reverse := reorder rows fun _ i => rows.size-1-i
    let .found k other := first p reverse rows.size (start p.size) [0] | return false
    unless k == key && witness == other do return false
  let deny := fun _ : Array Int => false
  let some rows := privateRows (analysis d) (display d) deny | return false
  let some p := support d deny | return false
  let .waiting .. := first p rows 1 (start p.size) [0] | return false
  let .empty := first p rows rows.size (start p.size) [0] | return false
  return true

#print axioms permuted
#print axioms permuted_keys
#print axioms negative_iff
#print axioms first_empty
#print axioms application_first
#print axioms first_prefix

#print axioms blocked_iff
#print axioms found_iff
#print axioms first_add
#print axioms advance_add
#print axioms advance_finite
#print axioms probe_witness
#print axioms probe_absent
#print axioms probe_keys
#print axioms computed_probe

end No.AnswerShuffle
