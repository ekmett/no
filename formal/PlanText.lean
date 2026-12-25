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

-- Each successful row returns both size guards, including the last row.
private theorem loop_bound {xs : List α} {init out : β} {step : α → β → Option (ForInStep β)}
    {P : β → Prop} (ok : forIn xs init step = some out)
    (start : P init) (next : ∀ x b s, step x b = some s → P s.value) : P out := by
  induction xs generalizing init with
  | nil => simp at ok; exact ok ▸ start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨s,read,more⟩ := Option.bind_eq_some_iff.mp ok
    have bound := next _ _ _ read
    cases s with
    | done b => cases more; exact bound
    | yield b => exact ih more bound

theorem decoded_layout {source p} (parsed : decodePlan source = some p) :
    ∃ n : Nat, p.width = 16*n ∧ 1 ≤ n ∧ n ≤ 32 ∧ p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384 := by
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
  refine ⟨w/16,by dsimp; omega,by omega,by omega,?_⟩
  simp only [Array.length_toList]
  refine loop_bound (P:=fun t => t.2.size ≤ 4096 ∧ t.1.size ≤ 16384) read (by decide) ?_
  intro line b s ok
  dsimp at ok
  split at ok <;> simp [Option.bind_eq_some_iff,guard] at ok
  · obtain ⟨good,rfl⟩ := ok
    simpa [ForInStep.value] using good
  all_goals
    obtain ⟨_,_,_,good,rfl⟩ := ok
    simpa [ForInStep.value] using good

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
