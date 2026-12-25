import Multiplicity

/- Render every specialization of four fixed terms as an ordinary LF
   signature and proof. No new source syntax is assumed. -/
open No.Kernel (Grade)
open No.Core No.Core.Ty No.Multiplicity

private def showGrade : Grade → String
  | .zero => "0"
  | .one => "1"
  | .many => "w"

private def render : Ty → String
  | .nat => "nat"
  | .arr a b q => s!"(pi ({showGrade q} x : {render a}). {render b})"
  | .both a b => s!"({render a} & {render b})"
  | _ => "unexpected"

private def emit (label : String) (ty : Ty) (term : Evidence) (body : String) : IO Unit := do
  let verdict := if No.Levels.accepts ty term then "accept" else "reject"
  IO.println s!"{label}\t{verdict}\t{render ty}\t{body}"

def main : IO Unit := do
  for p in [Grade.zero,.one,.many] do
    emit "identity" (identityFamily.goal [p]) (identityFamily.evidence [p]) "fn x => x"
  for xs in assignments 4 do
    let [p,q,s,r] := xs | throw (IO.userError "invalid assignment")
    emit "compose" (composeTy p q s r) (compose p q) "fn g f x => g (f x)"
  for xs in assignments 3 do
    let [p,q,r] := xs | throw (IO.userError "invalid assignment")
    emit "split" (splitTy p q r) (No.Multiplicity.split p q) "fn k f g x => k (f x) (g x)"
    emit "offer" (offerTy p q r) (offer p q) "fn f g x => <f x, g x>"
