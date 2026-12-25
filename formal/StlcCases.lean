import Adequacy

/- Compare the derivation trees for nested applications of the identity
   and an application of a higher-order function in both LF encodings. -/
open No.Stlc No.Core No.Stlc.Hoas

private def spine (name : String) (xs : List String) :=
  String.intercalate " " (name :: xs.map fun x => if x.contains ' ' then "(" ++ x ++ ")" else x)

private def render {m v} (suffix : String) :
    (e : Eval m v) → e.Licensed (fun _ => False) → String
  | .hyp, h => False.elim h
  | .lit, _ => suffix ++ "Lit"
  | .lam, _ => suffix ++ "Lam"
  | .app f x b,h => spine (suffix ++ "App")
      [render suffix f h.1, render suffix x h.2.1, render suffix b h.2.2]

private def output {v} : Of [] v .base → String
  | .lit (n:=n) => "ofLit {" ++ toString n ++ "}"
  | .app .. => "unexpected application"

-- Print the actual LF constructor syntax, including both binders
-- in a hypothetical derivation. The comparison checks the full tree.
private def objectText (depth : Nat) : Raw → String
  | .var i => s!"x{depth-1-i}"
  | .call .lit (.num n) => s!"lit {n}"
  | .call .lam (.abs b) => s!"lam (x{depth} => {objectText (depth+1) b})"
  | .call (.call .app f) x => spine "app" [objectText depth f,objectText depth x]
  | _ => "invalid object"

private def derivationText (depth : Nat) : Raw → String
  | .var i => s!"hyp{depth-1-i}"
  | .ofLit => "ofLit"
  | .call .ofLam (.abs (.abs b)) =>
    s!"ofLam (hyp{depth} hyp{depth+1} => {derivationText (depth+2) b})"
  | .call (.call .ofApp f) x => spine "ofApp" [derivationText depth f,derivationText depth x]
  | _ => "invalid proof"

private def emit {m v} (e : Eval m v) (d : Of [] m .base) : IO Unit := do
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
    [objectText 0 (encode object m),derivationText 0 (proof d),
     render "ev" e (e.closed d),render "pres" e (e.closed d),output result.val])

private def nested (n : Nat) : Nat → (m : Term) × Eval m (.num n) × Of [] m .base
  | 0 => ⟨_,.lit,.lit⟩
  | i+1 =>
    let ⟨m,e,d⟩ := nested n i
    ⟨.app (.lam (.var 0)) m, .app .lam e .lit, .app (.lam (.hyp rfl)) d⟩

def main : IO Unit := do
  for i in [1:6] do
    let n := i*11
    let ⟨_,e,d⟩ := nested n i
    emit e d
  let term := Term.app (.lam (.app (.var 0) (.num 0))) (.lam (.var 0))
  let ev : Eval term (.num 0) := .app .lam .lam (.app .lam .lit .lit)
  let d : Of [] term .base :=
    .app (a:=.arr .base .base) (.lam (.app (.hyp rfl) .lit)) (.lam (.hyp rfl))
  emit ev d
