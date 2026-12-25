import Totality

/- Compare the derivation trees for nested applications of the identity
   and an application of a higher-order function in both LF encodings. -/
open No.Stlc No.Core

private def spine (name : String) (xs : List String) :=
  String.intercalate " " (name :: xs.map fun x => if x.contains ' ' then "(" ++ x ++ ")" else x)

private def render {m v} (suffix : String) : Eval m v → String
  | .lit => suffix ++ "Lit"
  | .lam => suffix ++ "Lam"
  | .app f x b => spine (suffix ++ "App") [render suffix f, render suffix x, render suffix b]

private def output {v} : Of [] v .base → String
  | .lit (n:=n) => "ofLit {" ++ toString n ++ "}"
  | .app .. => "unexpected application"

private def emit {m v} (source : String) (e : Eval m v) (d : Of [] m .base) : IO Unit := do
  let result := preserve e d
  let i := Schedule.goal e d
  let some out := No.Totality.run Schedule.rules (Schedule.rank i + 1) i |
    throw (IO.userError "covered schedule got stuck")
  unless output out == output result.val do
    throw (IO.userError "result typing mismatch")
  for q in [No.Kernel.Grade.one,.many] do
    unless No.Levels.accepts (translate q .base) (d.cert q) &&
        No.Levels.accepts (translate q .base) (out.cert q) do
      throw (IO.userError "rejected input or output evidence")
  IO.println (String.intercalate "\t"
    [source,render "ev" e,render "pres" e,output result.val])

private def nested (n : Nat) : Nat → (m : Term) × Eval m (.num n) × Of [] m .base
  | 0 => ⟨_,.lit,.lit⟩
  | i+1 =>
    let ⟨m,e,d⟩ := nested n i
    ⟨.app (.lam (.var 0)) m, .app .lam e .lit, .app (.lam (.hyp rfl)) d⟩

def main : IO Unit := do
  for i in [1:6] do
    let n := i*11
    let ⟨_,e,d⟩ := nested n i
    let source := (List.range i).foldl (fun s _ => "app id (" ++ s ++ ")") s!"lit {n}"
    emit source e d
  let term := Term.app (.lam (.app (.var 0) (.num 0))) (.lam (.var 0))
  let ev : Eval term (.num 0) := .app .lam .lam (.app .lam .lit .lit)
  let d : Of [] term .base :=
    .app (a:=.arr .base .base) (.lam (.app (.hyp rfl) .lit)) (.lam (.hyp rfl))
  emit "app (lam (fn f => app f (lit 0))) id" ev d
