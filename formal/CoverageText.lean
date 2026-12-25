import CoverageMatrix

/- Reader of the public projection. The family selection, enumeration
   of opaque signatures, and translation into this grammar are trusted
   inputs. The verifier computes its own cases and refinements. -/
namespace No.Coverage

private def readTerms (words : List String) : Option Row := do
  guard (words.length ≤ 512)
  let mut stack := []
  for w in words.reverse do
    if w == "@" then
      let f :: x :: tail := stack | failure
      stack := P.app f x :: tail
    else
      guard (w.length > 1 && w.length ≤ 161)
      let n ← (w.drop 1).toNat?
      match w.front with
      | 'v' =>
        guard (n < 4096)
        stack := .var n :: stack
      | 'c' => stack := .symbol (2*n) :: stack
      | 'n' => stack := .symbol (2*n+1) :: stack
      | _ => failure
  return stack

def decode (s : String) : Option Matrix := do
  guard (s.utf8ByteSize ≤ 262144)
  let hdr :: args :: rest := s.trim.splitOn "\n" | failure
  let ["NO-COVER-1",a,r] := hdr.splitOn " " | failure
  let count ← a.toNat?
  let rows ← r.toNat?
  guard (count ≤ 16 && rows ≤ 4096)
  let "inputs" :: ts := args.splitOn " " | failure
  let inputs ← readTerms ts
  let mut lines := rest
  let mut axes := []
  for _ in [:count] do
    let h :: tail := lines | failure
    let "axis" :: n :: fields := h.splitOn " " | failure
    let [x,t] ← readTerms fields | failure
    guard (inputs.contains x)
    let size ← n.toNat?
    guard (0 < size && size ≤ 4096)
    lines := tail
    let mut choices := []
    for _ in [:size] do
      let c :: more := lines | failure
      let "choice" :: body := c.splitOn " " | failure
      let [term,ty] ← readTerms body | failure
      choices := (term,ty) :: choices
      lines := more
    axes := Axis.mk x t choices.reverse :: axes
  guard (lines.length = rows)
  let mut rules := []
  for line in lines do
    let "rule" :: terms := line.splitOn " " | failure
    let row ← readTerms terms
    guard (row.length = inputs.length)
    rules := row :: rules
  return ⟨inputs,axes.reverse,rules.reverse⟩
end No.Coverage
