import Injectivity

/- Probe a family at nat and void. family_iff proves that disagreement
   on this one pair characterizes cancellation in the core grammar. -/
open No.Core No.Core.Ty

private def render (depth : Nat) : Ty → String
  | .atom i => if i = depth then "a" else s!"t{depth-i-1}"
  | .allTy t => s!"(pi (0 t{depth} : type). {render (depth+1) t})"
  | .arr a b q =>
      let g := match q with | .zero => "0" | .one => "1" | .many => "w"
      s!"(pi ({g} x : {render depth a}). {render depth b})"
  | .both a b => s!"({render depth a} & {render depth b})"
  | .neg t => s!"not ({render depth t})"
  | .nat => "nat"
  | .lt x y => s!"lt {x} {y}"
  | .ne x y => s!"ne {x} {y}"

private def extend (t : Ty) : List Ty :=
  [neg t, both t nat, arr nat t, arr t nat .zero, arr t t .many,
    allTy (arr (atom 0) (raiseTy t)), allTy (arr (raiseTy t) (atom 0))]

def main : IO Unit := do
  let seed := [atom 0, nat]
  let next := seed.flatMap extend
  for t in seed ++ next ++ next.flatMap extend do
    let left := inst t nat
    let right := inst t void
    let result := if decide (Conv left right) then "constant" else "injective"
    IO.println s!"{result}\t{render 0 t}"
