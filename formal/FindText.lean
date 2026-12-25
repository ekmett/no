import Counterexample

/- Reader for a single %find over an explicit natural product.
   Unsupported declarations, free variables and trailing tokens fail. -/
namespace No.FindText
open No.Index

def tokens (src : String) : List String := Id.run do
  let lines := (src.splitOn "\n").map fun s => ((s.splitOn "#").headD "")
  let mut t := String.intercalate " " lines
  for punct in ["->","(",")",":",".","=","&"] do
    t := t.replace punct (" " ++ punct ++ " ")
  let words := ((t.replace "\t" " " |>.replace "\r" " ").splitOn " ").filter (· != "")
  return words

def identifier (s : String) : Bool :=
  !s.isEmpty && (s.front.isAlpha || s.front = '_') &&
    s.toList.all (fun c => c.isAlphanum || c = '_' || c = '\'') &&
    !["type","pi","not","decide","counter","cut","case","end","of","return",
      "inl","inr","cases","unpack","snd","fst","lt","ne","add","mul","sub","int","of_nat","int_add","int_mul","int_ne","int_lt","void","absurd","nat","unit","top","bot","contradict","runBot","toTop"].contains s

def constantName (s : String) : Bool := identifier s && s.front.isLower

private def ix (binders : List String) : Nat → List String → Option (Ix × List String)
  | 0, _ => none
  | _+1, [] => none
  | fuel+1, "(" :: op :: rest => do
    guard (op == "add" || op == "mul")
    let (a, more) ← ix binders fuel rest
    let (b, ")" :: after) ← ix binders fuel more | failure
    return (if op == "add" then .add a b else .mul a b, after)
  | _+1, op :: rest => do
    if op ∈ binders then return (.var (binders.idxOf op), rest)
    return (.lit (← op.toNat?), rest)

mutual
private def atom (binders : List String) : Nat → List String → Option (Ty × List String)
  | 0, _ | _+1, [] => none
  | fuel+1, "(" :: rest => do
    let (a, ")" :: more) ← formula binders fuel rest | failure
    return (a,more)
  | fuel+1, "not" :: "(" :: rest => do
    let (a, ")" :: tail) ← formula binders fuel rest | failure
    return (.neg a, tail)
  | fuel+1, op :: rest => do
    guard (op == "lt" || op == "ne")
    let (x, tail) ← ix binders fuel rest
    let (y, after) ← ix binders fuel tail
    return (if op == "lt" then .lt x y else .ne x y, after)

def formula (binders : List String) : Nat → List String → Option (Ty × List String)
  | 0, _ => none
  | fuel+1, src => do
    let (first, rest) ← atom binders fuel src
    more binders fuel first rest

private def more (binders : List String) : Nat → Ty → List String → Option (Ty × List String)
  | 0, _, _ => none
  | fuel+1, left, "&" :: rest => do
    let (right, tail) ← atom binders fuel rest
    more binders fuel (.both left right) tail
  | _+1, left, rest => some (left,rest)
end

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
  let (body,[")","."]) ← formula [binder] (rest.length*3+4) rest | failure
  return ⟨name,q,body,bound⟩

def answer (proof : String) : Option Answer := do
  let [name,"=","counter",number,"decide","."] := tokens proof | failure
  guard (constantName name)
  return ⟨name,← number.toNat?⟩

def validate (src proof : String) :=
  match query src, answer proof with
  | some q, some a => accept q a
  | _,_ => false

end No.FindText
