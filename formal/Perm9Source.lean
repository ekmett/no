import Perm9

/- Distinct placeholders outside the literal range let the comparison
   distinguish every occurrence of every parameter in the LF source. -/
open No.Board No.Core

private def cell (x : Nat) :=
  if x >= 11 then String.singleton (Char.ofNat ('a'.toNat + (x - 11))) else toString x

private def render : Ty → String
  | .lt x y => s!"lt {cell x} {cell y}"
  | .ne x y => s!"ne {cell x} {cell y}"
  | .both a b => "(" ++ render a ++ " & " ++ render b ++ ")"
  | _ => "unexpected type"

def main : IO Unit := IO.println (render (permType [11,12,13,14,15,16,17,18,19]))
