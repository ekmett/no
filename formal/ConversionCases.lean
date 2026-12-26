import Injectivity

/- Probe a family at nat and void. family_iff proves that disagreement
   on this one pair characterizes cancellation in the core grammar. -/
open No.Core No.Core.Ty

private def render (depth : Nat) (t : Ty) (nested := false) (groups : List String := []) : String :=
  let wrap := fun (result : String) => if groups.isEmpty then result else
    let ty := String.intercalate ", " groups.reverse ++ ". " ++ result
    if nested then "(" ++ ty ++ ")" else ty
  match t with
  | .atom i => wrap (if i = depth then "a" else s!"t{depth-i-1}")
  | .allTy t => render (depth+1) t nested (s!"0 t{depth} : type" :: groups)
  | .arr a b q =>
      let binder := match q with | .zero => "0 x" | .one => "1 x" | .many => "x"
      render depth b nested (s!"{binder}{groups.length} : {render depth a true []}" :: groups)
  | .both a b => wrap s!"({render depth a true []} & {render depth b true []})"
  | .neg t => wrap s!"not ({render depth t false []})"
  | .nat => wrap "nat"
  | .lt x y => wrap s!"lt {x} {y}"
  | .ne x y => wrap s!"ne {x} {y}"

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
