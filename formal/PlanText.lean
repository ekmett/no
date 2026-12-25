import Record

/- Independent reader for the canonical ASCII files emitted by No.
   The theorems in Record.lean begin at the decoded plan and record. -/
open No No.Record

namespace No.TextRecord

def lines (s : String) : List String :=
  let raw := s.splitOn "\n"
  if s.endsWith "\n" then raw.dropLast else raw

def number (s : String) : Option Nat := do
  guard (s.length ≤ 160)
  s.toNat?

def decodeGate (fields : List String) : Option Gate := do
  match fields with
  | ["eq", a, b] => return .eq (← number a) (← number b)
  | ["lt", a, b] => return .lt (← number a) (← number b)
  | ["le", a, b] => return .le (← number a) (← number b)
  | ["ne", a, b] => return .ne (← number a) (← number b)
  | ["mul", a, b, c] => return .mul (← number a) (← number b) (← number c)
  | ["add", a, b, c] => return .add (← number a) (← number b) (← number c)
  | _ => failure

def decodePlan (s : String) : Option Plan := do
  guard (s.utf8ByteSize ≤ 262144)
  let header :: rest := lines s | failure
  let ["NO-NAT-1", width] := header.splitOn " " | failure
  let w ← number width
  guard (16 ≤ w ∧ w ≤ 512 ∧ w % 16 = 0)
  let mut slots : Array (Option Nat) := #[]
  let mut gates : Array Gate := #[]
  for line in rest do
    match line.splitOn " " with
    | ["v"] => slots := slots.push none
    | ["k", k] =>
      let value ← number k
      guard (value < 2^w)
      slots := slots.push (some value)
    | fields =>
      let gate ← decodeGate fields
      guard (gate.reads.all fun i => decide (i < slots.size))
      gates := gates.push gate
    guard (slots.size ≤ 4096 ∧ gates.size ≤ 16384)
  guard (slots.any Option.isNone && !gates.isEmpty)
  return ⟨w, slots.toList, gates.toList⟩

-- The invariant grows with both arrays. A later slot declaration
-- preserves the scope of every earlier gate.
private theorem loop_bound {xs : List α} {init out : β} {step : α → β → Option (ForInStep β)}
    {P : β → Prop} (ok : forIn xs init step = some out)
    (start : P init) (next : ∀ x b s, P b → step x b = some s → P s.value) : P out := by
  induction xs generalizing init with
  | nil => simp at ok; exact ok ▸ start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨s,read,more⟩ := Option.bind_eq_some_iff.mp ok
    have bound := next _ _ _ start read
    cases s with
    | done b => cases more; exact bound
    | yield b => exact ih more bound

private theorem decoded {source p} (parsed : decodePlan source = some p) :
    (∃ n : Nat, p.width = 16*n ∧ 1 ≤ n ∧ n ≤ 32) ∧ p.slots.length ≤ 4096 ∧
    p.gates.length ≤ 16384 ∧ (∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length) ∧
    ∀ v, some v ∈ p.slots → v < 2^p.width := by
  unfold decodePlan at parsed
  obtain ⟨_,_,body⟩ := Option.bind_eq_some_iff.mp parsed
  split at body <;> try contradiction
  split at body <;> try contradiction
  obtain ⟨w,_,steps⟩ := Option.bind_eq_some_iff.mp body
  obtain ⟨_,fits,steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨r,read,steps⟩ := Option.bind_eq_some_iff.mp steps
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp steps
  cases eq
  simp [guard] at fits
  refine ⟨⟨w/16,by dsimp; omega,by omega,by omega⟩,?_⟩
  simp only [Array.length_toList,Array.mem_toList_iff]
  refine loop_bound (P:=fun t => t.2.size ≤ 4096 ∧ t.1.size ≤ 16384 ∧
    (∀ g ∈ t.1, ∀ i ∈ g.reads, i < t.2.size) ∧
    ∀ v, some v ∈ t.2 → v < 2^w) read (by simp) ?_
  intro line b s prior ok
  dsimp at ok
  split at ok <;> simp [Option.bind_eq_some_iff,guard,List.all_eq_true] at ok
  · obtain ⟨good,rfl⟩ := ok
    refine ⟨by simpa [ForInStep.value] using good.1,good.2,fun g mem i hit => ?_,?_⟩
    · simpa [ForInStep.value] using Nat.lt_succ_of_lt (prior.2.2.1 g mem i hit)
    · exact fun v mem => prior.2.2.2 v ((Array.mem_push.mp mem).resolve_right (by simp))
  · obtain ⟨k,_,bound,good,rfl⟩ := ok
    refine ⟨by simpa [ForInStep.value] using good.1,good.2,fun g mem i hit => ?_,?_⟩
    · simpa [ForInStep.value] using Nat.lt_succ_of_lt (prior.2.2.1 g mem i hit)
    · intro value mem
      rcases Array.mem_push.mp mem with old | eq
      · exact prior.2.2.2 _ old
      · cases eq; exact bound
  · obtain ⟨gate,_,valid,good,rfl⟩ := ok
    refine ⟨good.1,by simpa [ForInStep.value] using good.2,?_,prior.2.2.2⟩
    intro g mem
    rcases Array.mem_push.mp mem with earlier | rfl
    · exact prior.2.2.1 g earlier
    · exact valid

theorem decoded_layout {source p} (parsed : decodePlan source = some p) :
    ∃ n : Nat, p.width = 16*n ∧ 1 ≤ n ∧ n ≤ 32 ∧ p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384 := by
  obtain ⟨⟨n,width,lo,hi⟩,slots,gates,_⟩ := decoded parsed
  exact ⟨n,width,lo,hi,slots,gates⟩

theorem decoded_scope {source p} (parsed : decodePlan source = some p) :
    ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length :=
  (decoded parsed).2.2.2.1

theorem decoded_literal {source p} (parsed : decodePlan source = some p) :
    ∀ v, some v ∈ p.slots → v < 2^p.width :=
  (decoded parsed).2.2.2.2

#print axioms decoded_literal
#print axioms decoded_scope
#print axioms decoded_layout

def decodeValues (s : String) : Option (List Nat) := do
  let "$values" :: cells := s.splitOn " " | failure
  cells.mapM number

def validate (src record : String) : Option Nat := do
  let p ← decodePlan src
  let revisions := lines record
  guard (!revisions.isEmpty)
  for revision in revisions do
    guard (check p (← decodeValues revision))
  return Bridge.bits p.width p.gates

end No.TextRecord
