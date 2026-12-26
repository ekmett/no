import Multiplicity

/- Render every specialization of four fixed terms as an ordinary LF
   signature and proof. No new source syntax is assumed. -/
open No.Kernel (Grade)
open No.Core No.Core.Ty No.Multiplicity

private def binder : Grade → String
  | .zero => "0 x"
  | .one => "1 x"
  | .many => "x"

private def render (t : Ty) (nested := false) (groups : List String := []) : String :=
  let wrap := fun (result : String) => if groups.isEmpty then result else
    let ty := String.intercalate ", " groups.reverse ++ ". " ++ result
    if nested then "(" ++ ty ++ ")" else ty
  match t with
  | .nat => wrap "nat"
  | .arr a b q => render b nested (s!"{binder q}{groups.length} : {render a true []}" :: groups)
  | .both a b => wrap s!"({render a true []} & {render b true []})"
  | _ => "unexpected"

private def emit (label : String) (ty : Ty) (term : Evidence) (body : String) : IO Unit := do
  let verdict := if No.Levels.accepts ty term then "accept" else "reject"
  IO.println s!"{label}\t{verdict}\t{render ty}\t{body}"

def main : IO Unit := do
  for p in [Grade.zero,.one,.many] do
    emit "identity" (identityFamily.goal [p]) (identityFamily.evidence [p]) "x => x"
  for xs in assignments 4 do
    let [p,q,s,r] := xs | throw (IO.userError "invalid assignment")
    emit "compose" (composeTy p q s r) (compose p q) "g f x => g (f x)"
  for xs in assignments 3 do
    let [p,q,r] := xs | throw (IO.userError "invalid assignment")
    emit "split" (splitTy p q r) (No.Multiplicity.split p q) "k f g x => k (f x) (g x)"
    emit "offer" (offerTy p q r) (offer p q) "f g x => <f x, g x>"
