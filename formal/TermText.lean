import PlanText
import Postfix

/- Canonical NO-TERM-1 signatures and postfix instruction text.
   Parsing is separate from the theorem about decoded instructions. -/
namespace No.TermText
open No.Core No.Postfix
open No.Kernel (Grade)

private def name (s : String) : Bool :=
  let parts := s.splitOn "::"
  parts.length ≤ 2 && parts.all fun part =>
    !part.isEmpty && !part.front.isDigit &&
      part.toList.all (fun ch => ch.isAlphanum || ch = '_' || ch = '\'')

private def grade : String → Option Grade
  | "1" => some .one
  | "2" => some .many
  | _ => none

private def index (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (0 < n)
  return n-1

private def lookup (ts : Array Ty) (s : String) : Option Ty := do
  ts[← index s]?

def signature (text : String) : Option Signature := do
  guard (text.utf8ByteSize ≤ 65536)
  let "NO-TERM-1" :: lines := TextRecord.lines text | failure
  let mut types : Array Ty := #[]
  let mut args : List Ty := []
  let mut grades : List Grade := []
  let mut objects : Array Ty := #[]
  let mut names : List String := []
  let mut target : Option Ty := none
  let mut arrows := 0
  let mut pairs := 0
  for line in lines do
    guard target.isNone
    let early := args.isEmpty && objects.isEmpty
    match line.splitOn " " with
    | ["sort", a] =>
      guard (early && name a && !(names.contains a))
      types := types.push (.atom types.size)
      names := a :: names
    | ["arrow", q, x, y] =>
      let ty := Ty.arr (← lookup types x) (← lookup types y) (← grade q)
      guard (early && !(types.contains ty))
      arrows := arrows + 1
      types := types.push ty
    | ["with", x, y] =>
      let ty := Ty.both (← lookup types x) (← lookup types y)
      guard (early && !(types.contains ty))
      pairs := pairs + 1
      types := types.push ty
    | ["object", a, t] =>
      guard (args.isEmpty && name a && !(names.contains a))
      objects := objects.push (← lookup types t)
      names := a :: names
    | ["arg", a, q, t] =>
      guard (name a && !(names.contains a))
      args := (← lookup types t) :: args
      grades := (← grade q) :: grades
      names := a :: names
    | ["goal", a, t] =>
      guard (name a)
      target := some (← lookup types t)
    | _ => failure
    guard (types.size ≤ 1024 ∧ args.length + objects.size ≤ 48)
  let some goal := target | failure
  let count := args.length + objects.size
  let stride := if pairs = 0 then 1 else 12
  guard (0 < count ∧ 25 + count + arrows + 3*pairs +
      stride * grades.countP Quantitative.linear < 255)
  match goal with
  | .atom _ | .both .. =>
    return ⟨types.toList, args ++ objects.toList, grades ++ List.replicate objects.size .many, goal⟩
  | _ => failure

def instruction (line : String) : Option Op := do
  match line.splitOn " " with
  | ["push", n] => return .push (← index n)
  | ["apply"] => return .apply
  | ["pair"] => return .pair
  | ["fst"] => return .fst
  | ["snd"] => return .snd
  | _ => failure

def validate (plan witness : String) : Bool :=
  match signature plan, (TextRecord.lines witness).mapM instruction with
  | some sig, some code => accept sig code
  | _, _ => false

end No.TermText
