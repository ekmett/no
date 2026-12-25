import Std

/- Keep interior blank lines and CR bytes intact. A terminating LF
   closes the last row, without contributing another empty row. -/
namespace No.TextRecord

def lines (s : String) : List String :=
  let raw := s.splitOn "\n"
  if s.endsWith "\n" then raw.dropLast else raw

def framed (header text : String) (cap : Nat) : Option (List String) := do
  guard (text.utf8ByteSize ≤ cap ∧ text.endsWith "\n")
  let h :: rest := lines text | failure
  guard (h == header)
  return rest

theorem framed_iff {header text cap rows} :
    framed header text cap = some rows ↔
      text.utf8ByteSize ≤ cap ∧ text.endsWith "\n" ∧ lines text = header :: rows := by
  unfold framed
  cases lines text <;> simp [guard,Option.bind_eq_some_iff,and_assoc]

#guard lines "a\n\nb\n\n" == ["a","","b",""]
#guard lines "a\r\nb" == ["a\r","b"]
#guard (framed "a" "a\r\n" 3).isNone
#guard (framed "a" "a\nb" 3).isNone

#print axioms framed_iff
end No.TextRecord
