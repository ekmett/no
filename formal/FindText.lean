import Counterexample

/- Reader for a single %find over an explicit natural product.
   Unsupported declarations, free variables and trailing tokens fail. -/
namespace No.FindText
open No.Index

private def tokens (src : String) : List String := Id.run do
  let lines := (src.splitOn "\n").map fun s => ((s.splitOn "#").headD "")
  let mut t := String.intercalate " " lines
  for punct in ["(",")",":",".","=","&"] do
    t := t.replace punct (" " ++ punct ++ " ")
  return ((t.replace "\t" " " |>.replace "\r" " ").splitOn " ").filter (· != "")

private def identifier (s : String) : Bool :=
  !s.isEmpty && (s.front.isAlpha || s.front = '_') &&
    s.toList.all (fun c => c.isAlphanum || c = '_' || c = '\'') &&
    !["type","pi","fn","Not","decide","counter","cut","case","end","of","return",
      "inl","inr","cases","unpack","snd","fst","LT","NE","add","mul","Void","nat"].contains s

private def ix (binder : String) : Nat → List String → Option (Ix × List String)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, "(" :: op :: rest => do
    guard (op == "add" || op == "mul")
    let (a, more) ← ix binder fuel rest
    let (b, ")" :: after) ← ix binder fuel more | failure
    return (if op == "add" then .add a b else .mul a b, after)
  | _+1, op :: rest => do
    if op == binder then return (.var 0, rest)
    return (.lit (← op.toNat?), rest)

mutual
private def atom (binder : String) : Nat → List String → Option (Ty × List String)
  | 0, _ | _+1, [] => none
  | fuel+1, "(" :: rest => do
    let (a, ")" :: more) ← formula binder fuel rest | failure
    return (a,more)
  | fuel+1, "Not" :: "(" :: rest => do
    let (a, ")" :: tail) ← formula binder fuel rest | failure
    return (.neg a, tail)
  | fuel+1, op :: rest => do
    guard (op == "LT" || op == "NE")
    let (x, tail) ← ix binder fuel rest
    let (y, after) ← ix binder fuel tail
    return (if op == "LT" then .lt x y else .ne x y, after)

private def formula (binder : String) : Nat → List String → Option (Ty × List String)
  | 0, _ => none
  | fuel+1, src => do
    let (first, rest) ← atom binder fuel src
    more binder fuel first rest

private def more (binder : String) : Nat → Ty → List String → Option (Ty × List String)
  | 0, _, _ => none
  | fuel+1, left, "&" :: rest => do
    let (right, tail) ← atom binder fuel rest
    more binder fuel (.both left right) tail
  | _+1, left, rest => some (left,rest)
end

def query (src : String) : Option Query := do
  let "%find" :: name :: "through" :: limit :: ":" :: "Not" :: "(" :: "pi" ::
      "(" :: grade :: binder :: ":" :: "nat" :: ")" :: "." :: rest := tokens src | failure
  guard (identifier name && identifier binder)
  let bound ← limit.toNat?
  guard (bound < 2^64)
  let q : Kernel.Grade ← match grade with
    | "0" => some .zero
    | "1" => some .one
    | "w" => some .many
    | _ => none
  let (body,[")","."]) ← formula binder (rest.length*3+4) rest | failure
  return ⟨name,q,body,bound⟩

def answer (proof : String) : Option Answer := do
  let [name,"=","counter",number,"decide","."] := tokens proof | failure
  guard (identifier name)
  return ⟨name,← number.toNat?⟩

def validate (src proof : String) :=
  match query src, answer proof with
  | some q, some a => accept q a
  | _,_ => false

end No.FindText
