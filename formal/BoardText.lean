import Perm9

/- A certificate for the particular LF signature of list-sudoku.no.
   Constructor indices are implicit. Only the conclusion carries the grid.
   The target kernel elaborates and checks the text against its own source. -/
namespace No.Board
open No.Sudoku

private def nest (step base : String) (n : Nat) : String :=
  Nat.rec (motive := fun _ => String) base (fun _ tail => "(" ++ step ++ " " ++ tail ++ ")") n

def render (v : Grid) : String :=
  let col := nest "columnCons" "columnNil" 9
  let band := nest "bandCons" "bandNil" 3
  let grouped := s!"(boxes3 {band} {band} {band})"
  let groups := nest "eachCons (perm9_intro decide)" "eachNil" 9
  s!"%check (board {col} {grouped} {groups} {groups} {groups}) : (sudoku {rows v})."

def certificate (given v : Grid) : Option String :=
  if check 9 3 given v then some (render v) else none

theorem certificate_iff {given v text} :
    certificate given v = some text ↔
      text = render v ∧ Puzzle (rows v) ∧ matchesClues given v := by
  unfold certificate
  split <;> rename_i h
  · simp [check_board_iff.mp h, eq_comm]
  · rw [← check_board_iff]
    simp [h]

theorem certificate_rows {given v text} (h : certificate given v = some text) :
    ∀ xs ∈ rows v ++ cols v ++ blocks v,
      xs.length = 9 ∧ Quantitative.closed (permType xs) .decide = true :=
  group_certificates (certificate_iff.mp h).2.1

def emit (puzzle answer : String) : Option String := do
  let c ← clues puzzle
  let v ← grid answer
  certificate (view c) (view v)

theorem emit_iff {puzzle answer text} :
    emit puzzle answer = some text ↔
    ∃ c v, clues puzzle = some c ∧ grid answer = some v ∧
      text = render (view v) ∧ Puzzle (rows (view v)) ∧ matchesClues (view c) (view v) := by
  cases hc : clues puzzle <;> cases hv : grid answer <;>
    simp [emit,hc,hv,certificate_iff]

#print axioms certificate_iff
#print axioms certificate_rows
#print axioms emit_iff
end No.Board
