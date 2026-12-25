import Find

/- The first field is Lean's answer. Everything after the tab is ordinary
   No source. Include arithmetic across the inline natural boundary. -/
open No.Index

private def emitIx : Ix → String
  | .var _ => "n"
  | .lit n => toString n
  | .add a b => s!"(add {emitIx a} {emitIx b})"
  | .mul a b => s!"(mul {emitIx a} {emitIx b})"

private def render : Ty → String
  | .lt a b => s!"LT {emitIx a} {emitIx b}"
  | .ne a b => s!"NE {emitIx a} {emitIx b}"
  | .both p q => s!"({render p} & {render q})"
  | .neg p => s!"not ({render p})"
  | _ => ""

private def casesAt (j : Nat) : List Ty :=
  let x := Ix.var 0
  let k := Ix.lit j
  let big := Ix.lit (2^256+375)
  [ .lt x k, .ne x k, .neg (.lt k x),
    .both (.lt x (.lit 8)) (.ne x k),
    .lt (.mul x x) k, .ne (.add x big) (.add k big),
    .lt (.mul big x) (.mul big k), .neg (.ne (.mul x k) (.lit 0)) ]

def main : IO Unit := do
  let grades : List (No.Kernel.Grade × String) := [(.zero,"0"), (.one,"1"), (.many,"w")]
  for (q,grade) in grades do
    for bound in [0,7,16] do
      for j in [0,1,7,8,16,19] do
        for body in casesAt j do
          let result := find body bound
          let answer ← match result with
            | .stuck => throw (IO.userError "unexpected stuck formula")
            | .exhausted => pure "-"
            | .found n => do
              unless verify [] (.neg (.pi q body)) (.counter q (.lit n) .decide) do
                throw (IO.userError "unverified counterexample")
              pure (toString n)
          IO.println s!"{answer}\t%find answer through {bound} : not (pi ({grade} n : nat). {render body})."
