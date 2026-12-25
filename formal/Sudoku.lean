import Std

/- Use the same 1..n digits and row-major box order as the LF board rules.
   Only the clues may contain a zero, representing a blank. -/
namespace No.Sudoku

abbrev Grid := Nat → Nat → Nat

def line (n : Nat) (f : Nat → Nat) := (List.range n).map f

def box (b : Nat) (v : Grid) (r s : Nat) :=
  (List.range b).flatMap (fun i => line b (fun j => v (r*b+i) (s*b+j)))

def Solution (n b : Nat) (clues v : Grid) :=
  (∀ i < n, (line n (v i)).Perm (List.range' 1 n)) ∧
  (∀ j < n, (line n (fun i => v i j)).Perm (List.range' 1 n)) ∧
  (∀ r < b, ∀ s < b, (box b v r s).Perm (List.range' 1 n)) ∧
  (∀ i < n, ∀ j < n, clues i j ≠ 0 → v i j = clues i j)

def check (n b : Nat) (clues v : Grid) :=
  let target := List.range' 1 n
  let indices := List.range n
  let bands := List.range b
  (indices.all fun i => decide ((line n (v i)).Perm target)) &&
  (indices.all fun j => decide ((line n (fun i => v i j)).Perm target)) &&
  (bands.all fun i => bands.all fun j => decide ((box b v i j).Perm target)) &&
  (indices.all fun i => indices.all fun j => decide (clues i j ≠ 0 → v i j = clues i j))

theorem check_iff {n b clues v} : check n b clues v = true ↔ Solution n b clues v := by
  simp only [check,Solution,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq,and_assoc]

-- The scalar, vector and list examples all produce 9×9 grids.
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
      out := out.push d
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
end No.Sudoku
