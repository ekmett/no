import Sudoku

/- Direct executable checker independent of the polynomial representation.
   Decode the three 9x9 result formats used by the production prover. -/
namespace No.Sudoku

def check (n b : Nat) (clues v : Grid) :=
  let target := List.range n
  let bands := List.range b
  (target.all fun i => decide ((line n (v i)).Perm target)) &&
  (target.all fun j => decide ((line n (fun i => v i j)).Perm target)) &&
  (bands.all fun i => bands.all fun j => decide ((box b v i j).Perm target)) &&
  (target.all fun i => target.all fun j => decide (clues i j ≠ 0 → v i j + 1 = clues i j))

theorem check_iff {n b clues v} : check n b clues v = true ↔ Solution n b clues v := by
  simp only [check,Solution,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,and_assoc]

theorem accepts_trace {F : Type} [Lean.Grind.Field F] (f : Air.Encoding F Digits.prime)
    {n b publicClues bits acc} (h : Trace f n b publicClues bits acc) :
    check n b publicClues (fun i j => digit (bits i j)) = true :=
  check_iff.mpr (solution f h)

def clues (text : String) : Option (Array Nat) := do
  let cells := text.toList.filter (fun c => !c.isWhitespace)
  guard (cells.length = 81 ∧ ∀ c ∈ cells, c.isDigit = true)
  return (cells.map (fun c => c.toNat - '0'.toNat)).toArray

private def parseCells (body rows sep : String) (width : Nat) : Option (Array Nat) := do
  let mut out := #[]
  for row in body.splitOn rows do
    let cells := row.splitOn sep
    guard (cells.length = width)
    for word in cells do
      let d ← word.toNat?
      guard (word.length = 1 ∧ 1 ≤ d ∧ d ≤ 9)
      out := out.push (d-1)
  guard (out.size = 81)
  return out

def grid (text : String) : Option (Array Nat) := do
  let s := text.trim
  if let some rows := s.dropPrefix? "sudoku [[" then
    let cells ← rows.toString.dropSuffix? "]]"
    parseCells cells.toString "], [" ", " 9
  else if let some rows := s.dropPrefix? "puzzle (board (digits " then
    let cells ← rows.toString.dropSuffix? "))"
    parseCells cells.toString ") (digits " " " 9
  else
    let cells ← s.dropPrefix? "puzzle "
    parseCells cells.toString "\n" " " 81

def view (a : Array Nat) : Grid := fun i j => a[i*9+j]?.getD 0

def validate (puzzle answer : String) :=
  match clues puzzle, grid answer with
  | some c, some v => check 9 3 (view c) (view v)
  | _, _ => false

#print axioms check_iff
#print axioms accepts_trace
end No.Sudoku
