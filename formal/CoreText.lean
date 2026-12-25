import Explicit

/- A postorder graph. Only references into the already decoded prefix
   are accepted. Bound the expanded size as well as the file size. -/
namespace No.Explicit

-- The eliminator comparison reuses this reader for ordinary syntax
-- rows. Its declaration rows assign each global a distinct graph atom.
structure Entry where
  raw : Raw
  size : Nat
  depth : Nat

private def grade : String → Option Kernel.Grade
  | "0" => some .zero
  | "1" => some .one
  | "w" => some .many
  | _ => none

private def index (nodes : Array Entry) (s : String) : Option Entry := do
  guard (s.length ≤ 5)
  nodes[← s.toNat?]?

private def one (nodes : Array Entry) (x : String) (f : Raw → Raw) : Option Entry := do
  let arg ← index nodes x
  return ⟨f arg.raw,1+arg.size,1+arg.depth⟩

private def two (nodes : Array Entry) (x y : String) (f : Raw → Raw → Raw) :
    Option Entry := do
  let a ← index nodes x
  let b ← index nodes y
  return ⟨f a.raw b.raw,1+a.size+b.size,1+max a.depth b.depth⟩

def node (nodes : Array Entry) (atoms : List String) (resolve : String → Nat → Option Nat) : List String → Option Entry
  | ["type"] => some ⟨.universe,1,1⟩
  | ["nat"] => some ⟨.nat,1,1⟩
  | ["add"] => some ⟨.add,1,1⟩
  | ["mul"] => some ⟨.mul,1,1⟩
  | ["lt"] => some ⟨.lt,1,1⟩
  | ["ne"] => some ⟨.ne,1,1⟩
  | ["decide"] => some ⟨.decide,1,1⟩
  | ["atom",name] => do
    guard (!name.isEmpty && !(atoms.contains name))
    return ⟨.atom (← resolve name atoms.length),1,1⟩
  | ["var",i] => do
    guard (i.length ≤ 5)
    return ⟨.var (← i.toNat?),1,1⟩
  | ["num",n] => do
    guard (n.length ≤ 4096)
    return ⟨.num (← n.toNat?),1,1⟩
  | ["pi",q,x,y] => do two nodes x y (.pi (← grade q))
  | ["lam",x] => one nodes x .lam
  | ["not",x] => one nodes x .neg
  | ["fst",x] => one nodes x (.proj true)
  | ["snd",x] => one nodes x (.proj false)
  | ["inl",x] => one nodes x (.inj true)
  | ["inr",x] => one nodes x (.inj false)
  | ["app",x,y] => two nodes x y .app
  | ["as",x,y] => two nodes x y .ann
  | ["with",x,y] => two nodes x y .both
  | ["pair",x,y] => two nodes x y .pair
  | ["cut",x,y] => two nodes x y .cut
  | ["counter",x,y] => two nodes x y .counter
  | ["unpack",x,y] => two nodes x y .unpack
  | ["cases",x,y,z] => do
    let a ← index nodes x
    let b ← index nodes y
    let c ← index nodes z
    return ⟨.cases a.raw b.raw c.raw,1+a.size+b.size+c.size,1+max a.depth (max b.depth c.depth)⟩
  | _ => failure

def decodeWith (resolve : String → Nat → Option Nat) (s : String) : Option (Raw × Raw) := do
  guard (s.utf8ByteSize ≤ 262144)
  let "NO-CORE-1"::body := s.trim.splitOn "\n" | failure
  let footer::rest := body.reverse | failure
  let ["check",a,t] := footer.splitOn " " | failure
  let mut nodes := #[]
  let mut atoms := []
  for line in rest.reverse do
    let fields := line.splitOn " "
    let e ← node nodes atoms resolve fields
    guard (nodes.size < 16384 && e.size ≤ 32768 && e.depth ≤ 256)
    nodes := nodes.push e
    if let ["atom",name] := fields then atoms := name::atoms
  return ((← index nodes a).raw,(← index nodes t).raw)

def decode := decodeWith (fun _ i => some i)

def acceptText (s : String) :=
  (decode s).any (fun (a,t) => (verify a t).isSome)
theorem text_sound {s} (h : acceptText s = true) :
    ∃ a t c, decode s = some (a,t) ∧ verify a t = some c ∧
      readTy [] a = some c.ty ∧ corresponds [] t c.term = true ∧
      Core.Has [] (Core.erase c.term) c.ty ∧
      Quantitative.verify [] [] c.ty c.term [] = some [] := by
  cases eq : decode s with
  | none => simp [acceptText,eq] at h
  | some pair =>
    obtain ⟨a,t⟩ := pair
    cases check : verify a t with
    | none => simp [acceptText,eq,check] at h
    | some c => exact ⟨a,t,c,rfl,check,sound check⟩

theorem reject_void {s a t} (read : decode s = some (a,t))
    (goal : readTy [] a = some .void) : acceptText s = false := by
  cases ok : acceptText s with
  | false => rfl
  | true =>
    obtain ⟨a',t',c,other,_,typed,_,proof,_⟩ := text_sound ok
    rw [read] at other
    cases other
    rw [goal] at typed
    have eq := Option.some.inj typed
    rw [← eq] at proof
    exact False.elim (Core.no_closed_void _ proof)

#print axioms text_sound
#print axioms reject_void
end No.Explicit
