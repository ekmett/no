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

private def run : List String → IO UInt32
  | [] => return 0
  | plan :: record :: rest => do
    let result := No.TextRecord.validate (← IO.FS.readFile plan) (← IO.FS.readFile record)
    match result with
    | none => IO.println "reject"
    | some b => IO.println s!"accept B={b}"
    let status ← run rest
    return if result.isSome then status else 1
  | _ => return 2

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.length % 2 != 0 then
    IO.eprintln "usage: no-check PLAN RECORD [PLAN RECORD ...]"
    return 2
  run args
