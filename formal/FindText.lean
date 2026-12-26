import Counterexample
import ScalarNames

/- Reader for a single %find over an explicit natural product.
   Unsupported declarations, free variables and trailing tokens fail. -/
namespace No.FindText
open No.Index No.LFSyntax

private def ix (binders : Slots) : Nat → List String → Option (Ix × List String)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, "(" :: op :: rest => do
    guard (!binders.contains op && (op == "add" || op == "mul"))
    let (a, more) ← ix binders fuel rest
    let (b, ")" :: after) ← ix binders fuel more | failure
    return (if op == "add" then .add a b else .mul a b, after)
  | _+1, op :: rest => do
    if let some i := binders[op]? then return (.var i, rest)
    return (.lit (← op.toNat?), rest)

-- The natural source reader supplies its scoped operand reader here.
-- The comparison, negation and conjunction grammar is common to both.
section
variable {m : Type → Type} [Monad m] [Alternative m]
variable (bound : String → Bool) (operand : Nat → List String → m (Ix × List String))

mutual
private def atom : Nat → List String → m (Ty × List String)
  | 0, _ | _+1, [] => failure
  | fuel+1, "(" :: rest => do
    let (a, ")" :: more) ← formulaWith fuel rest | failure
    return (a,more)
  | fuel+1, "not" :: "(" :: rest => do
    let (a, ")" :: tail) ← formulaWith fuel rest | failure
    return (.neg a, tail)
  | fuel+1, op :: rest => do
    guard (!bound op && (op == "lt" || op == "ne"))
    let (x, tail) ← operand fuel rest
    let (y, after) ← operand fuel tail
    return (if op == "lt" then .lt x y else .ne x y, after)

def formulaWith : Nat → List String → m (Ty × List String)
  | 0, _ => failure
  | fuel+1, src => do
    let (first, rest) ← atom fuel src
    more fuel first rest

private def more : Nat → Ty → List String → m (Ty × List String)
  | 0, _, _ => failure
  | fuel+1, left, "&" :: rest => do
    let (right, tail) ← atom fuel rest
    more fuel (.both left right) tail
  | _+1, left, rest => pure (left,rest)
end

end

def formula (binders : Slots) := formulaWith binders.contains (ix binders)

def query (src : String) : Option Query := do
  let "%find" :: name :: "through" :: limit :: ":" :: "not" :: "(" :: "pi" ::
      "(" :: fields := tokens src | failure
  let (grade, binder, rest) ← match fields with
    | x :: ":" :: "nat" :: ")" :: "." :: rest => some ("w",x,rest)
    | q :: x :: ":" :: "nat" :: ")" :: "." :: rest => some (q,x,rest)
    | _ => none
  guard (constantName name && identifier binder)
  let bound ← limit.toNat?
  guard (bound < 2^64)
  let q : Kernel.Grade ← match grade with
    | "0" => some .zero
    | "1" => some .one
    | "w" => some .many
    | _ => none
  let (body,[")",";"]) ← formula (positions [binder]) (rest.length*3+4) rest | failure
  return ⟨name,q,body,bound⟩

def answer (proof : String) : Option Answer := do
  let [name,"=","counter",number,"decide",";"] := tokens proof | failure
  guard (constantName name)
  return ⟨name,← number.toNat?⟩

def validate (src proof : String) :=
  match query src, answer proof with
  | some q, some a => accept q a
  | _,_ => false

end No.FindText
