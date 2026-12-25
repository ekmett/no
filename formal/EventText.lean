import CheckEvents
import FindText
import PlanText

/- Read NO-LF-1 and NO-EVENTS-1 against a separately supplied opaque
   signature. Source names resolve before visiting the evidence graph.
   Only the original statement can assign a type to an object constant. -/
namespace No.EventText
open Core CheckEvents
open Kernel (Grade)

-- Retain binder form while comparing the source with the graph. The
-- quantitative model then forgets the distinction between named and
-- anonymous products, but retains their grade.
inductive Form where
  | atom (n : Nat)
  | arr (named : Bool) (g : Grade) (a b : Form)
  | both (a b : Form)
  | neg (a : Form)
  deriving DecidableEq

def Form.ty : Form → Ty
  | .atom n => .atom n
  | .arr _ g a b => .arr a.ty b.ty g
  | .both a b => .both a.ty b.ty
  | .neg a => .neg a.ty

-- A grouped binder repeats its domain once per name. Charge expanded
-- occurrences against one signature budget before converting to Core.
private def remaining : Nat → Form → Nat → Option Nat
  | 0, _, _ | _, _, 0 => none
  | _+1, .atom _, k+1 => some k
  | n+1, .neg a, k+1 => remaining n a k
  | n+1, .arr _ _ a b, k+1 | n+1, .both a b, k+1 => do
    remaining n b (← remaining n a k)

structure Signature where
  atoms : List String
  objects : List (String × Form)
  name : String
  target : Form

def Signature.globals (s : Signature) := s.objects.map (fun p => p.2.ty)

private def quantity : String → Option Grade
  | "1" => some .one
  | "w" => some .many
  | _ => none

-- Products bind more tightly than sums. Both associate to the left.
-- Expand sums exactly as the LF parser does before comparing graph types.
private def chain (next : List String → Option (Form × List String))
    (op : String) (join : Form → Form → Form) (input : List String) :
    Option (Form × List String) := do
  let (first,rest) ← next input
  let mut a := first
  let mut more := rest
  for _ in [:256] do
    let symbol :: tail := more | break
    if symbol != op then break
    let (b,after) ← next tail
    a := join a b
    more := after
  return (a,more)

-- A binder shadowing an atom is outside the nondependent fragment.
mutual
private def leaf (atoms : List String) : Nat → List String → Option (Form × List String)
  | 0, _ | _, [] => none
  | n+1, "(" :: rest => do
    let (a,")" :: tail) ← form atoms n rest | failure
    return (a,tail)
  | _+1, s :: rest => do
    guard (s ∈ atoms)
    return (.atom (atoms.idxOf s), rest)

private def products (atoms : List String) :
    Nat → List (Grade × Form) → List String → Option (Form × List String)
  | 0, _, _ => none
  | n+1, bs, "(" :: rest => do
    let xs := rest.takeWhile (· != ":")
    let ":" :: fields := rest.drop xs.length | failure
    let first :: more := xs | failure
    let (q,names) := match quantity first,more with
      | some g,_::_ => (g,more)
      | _,_ => (Grade.many,xs)
    guard (bs.length + names.length ≤ 256)
    guard (names.all fun x => FindText.identifier x && !(atoms.contains x))
    let (a,")" :: tail) ← form atoms n fields | failure
    products atoms n (List.replicate names.length (q,a) ++ bs) tail
  | n+1, bs, "." :: rest => do
    guard (!bs.isEmpty)
    let (b,tail) ← form atoms n rest
    return (bs.foldl (fun b p => .arr true p.1 p.2 b) b,tail)
  | _, _, _ => none

private def form (atoms : List String) : Nat → List String → Option (Form × List String)
  | 0, _ => none
  | n+1, "pi" :: rest => products atoms n [] rest
  | n+1, input => do
    let product := chain (leaf atoms n) "&" .both
    let (a,more) ← chain product "+" (fun x y => .neg (.both (.neg x) (.neg y))) input
    match more with
    | op :: tail =>
      if op == "->" || op == "-o" then
        let (b,after) ← form atoms n tail
        return (.arr false (if op == "-o" then .one else .many) a b, after)
      return (a,more)
    | [] => failure
end

def signature (src : String) : Option Signature := do
  guard (src.utf8ByteSize ≤ 262144)
  let mut input := FindText.tokens ((src.replace "-o" " -o ").replace "+" " + ")
  let mut names := []
  let mut atoms := ["int","nat"]
  let mut objs := []
  let mut budget := 32768
  for _ in [:4096] do
    let s :: rest := input | failure
    let goal := s == "%synth"
    let name :: ":" :: ty := if goal then rest else input | failure
    guard (FindText.constantName name && !(names.contains name))
    names := name :: names
    match ty with
    | "type" :: "." :: tail =>
      guard (!goal)
      atoms := name :: atoms
      input := tail
    | _ =>
      let (a,"." :: tail) ← form atoms.reverse 260 ty | failure
      budget ← remaining 256 a budget
      if goal then
        guard tail.isEmpty
        return ⟨atoms.reverse,objs.reverse,name,a⟩
      objs := (name,a) :: objs
      input := tail
  failure

-- Both formats use first-visit postorder. A second visit can only reuse
-- a completed shareable row. Every other row has one owner. The bound
-- counts one descent, at most four edges and one finish per node.
private structure Visit where
  children : List Nat
  shared : Bool

private def postorder (table : Array Visit) (roots : List Nat) : Bool := Id.run do
  let mut done := 0
  let mut work := roots.map fun i => (i,false)
  for _ in [:6 * table.size + roots.length + 1] do
    let (i,finish) :: todo := work | return done == table.size
    let some row := table[i-1]? | return false
    if i == 0 then return false
    if finish then
      if i != done+1 then return false
      done := i
      work := todo
    else if i ≤ done then
      if !row.shared then return false
      work := todo
    else
      work := row.children.foldr (fun j xs => (j,false) :: xs) ((i,true) :: todo)
  return false

private def number (s : String) : Option Nat := do
  guard (s.length ≤ 8)
  let i ← s.toNat?
  guard (s == toString i)
  return i

private def tableBody (header text : String) (cap : Nat) : Option (List String) := do
  guard (text.utf8ByteSize ≤ cap ∧ text.endsWith "\n")
  let h :: rest := TextRecord.lines text | failure
  guard (h == header)
  return rest

private inductive Decl where
  | universe
  | ty (t : Form)
  | code (node : Node)

private structure Cell where
  decl : Decl
  refs : List Nat := []
  size : Nat := 1
  depth : Nat := 1

private def cell (s : Signature) (cells : Array Cell) (line : String) : Option Cell := do
  let get := fun x => do
    let i ← number x
    let a ← cells[i]?
    pure (i+1,a)
  match line.splitOn " " with
  | ["type"] => return { decl := .universe }
  | ["const",name,x] =>
    let (i,a) ← get x
    match a.decl with
    | .universe =>
      guard (name ∈ s.atoms)
      return ⟨.ty (.atom (s.atoms.idxOf name)),[i],2,2⟩
    | .ty t =>
      let index := (s.objects.map Prod.fst).idxOf name
      guard (s.objects[index]? = some (name,t))
      return ⟨.code (.global index),[i],1,1⟩
    | _ => failure
  | ["cases",x,y,z] =>
    let (i,scrut) ← get x
    let (j,left) ← get y
    let (k,right) ← get z
    let .code _ := scrut.decl | failure
    let .code _ := left.decl | failure
    let .code _ := right.decl | failure
    return ⟨.code (.cases i j k),[i,j,k],scrut.size+left.size+right.size+1,
      max scrut.depth (max left.depth right.depth)+1⟩
  | [kind,q,x,y] =>
    guard (kind == "arrow" || kind == "pi")
    let (i,a) ← get x
    let (j,b) ← get y
    let .ty l := a.decl | failure
    let .ty r := b.decl | failure
    return ⟨.ty (.arr (kind == "pi") (← quantity q) l r),[i,j],
      a.size+b.size+1,max a.depth b.depth+1⟩
  | [kind,x,y] =>
    let (i,a) ← get x
    let (j,b) ← get y
    let decl ← match kind,a.decl,b.decl with
      | "with", .ty l, .ty r => some (Decl.ty (.both l r))
      | "app", .code _, .code _ => some (.code (.app i j))
      | "pair", .code _, .code _ => some (.code (.pair i j))
      | _,_,_ => none
    return ⟨decl,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
  | ["var",x] => return { decl := .code (.var (← number x)) }
  | ["not",x] =>
    let (i,a) ← get x
    let .ty t := a.decl | failure
    return ⟨.ty (.neg t),[i],a.size+1,a.depth+1⟩
  | [kind,x] =>
    let (i,a) ← get x
    let .code _ := a.decl | failure
    let node ← match kind with
      | "lam" => some (Node.lam i)
      | "fst" => some (.proj true i)
      | "snd" => some (.proj false i)
      | "inl" => some (.inj true i)
      | "inr" => some (.inj false i)
      | _ => none
    return ⟨.code node,[i],a.size+1,a.depth+1⟩
  | _ => failure

structure Graph where
  code : Nat → Option Node
  atom : Nat → Option Ty
  root : Nat

def Graph.statement (g : Graph) (s : Signature) : Statement :=
  ⟨s.globals,g.code,g.atom,s.target.ty,g.root⟩

def graph (s : Signature) (text : String) : Option Graph := do
  let footer :: body := (← tableBody "NO-LF-1" text 262144).reverse | failure
  let ["bind",name,goal,term] := footer.splitOn " " | failure
  guard (s.name == name)
  let mut cells : Array Cell := #[]
  let mut seen : Std.HashSet String := ∅
  for line in body.reverse do
    guard (cells.size < 16384 && !(seen.contains line))
    seen := seen.insert line
    let c ← cell s cells line
    guard (c.depth ≤ 256 ∧ c.size ≤ 32768)
    cells := cells.push c
  let a ← number goal
  let t ← number term
  let .ty target := (← cells[a]?).decl | failure
  let .code _ := (← cells[t]?).decl | failure
  guard (target = s.target ∧ postorder (cells.map fun c => ⟨c.refs,true⟩) [a+1,t+1])
  let code := fun i => do
    guard (0 < i)
    let .code n := (← cells[i-1]?).decl | failure
    pure n
  let atom := fun i => do
    guard (0 < i)
    let .ty (.atom n) := (← cells[i-1]?).decl | failure
    pure (Ty.atom n)
  return ⟨code,atom,t+1⟩

private def row (line : String) : Option Row := do
  let [tag,c,e,t,l,r,u] := line.splitOn " " | failure
  let rule ← match tag with
    | "atom" => some Rule.atom
    | "arrow" => some .arrow
    | "with" => some .both
    | "sum" => some .sum
    | "bind" => some .bind
    | "use" => some .use
    | "merge" => some .merge
    | "var" => some .var
    | "const" => some .global
    | "lam" => some .lam
    | "app" => some .app
    | "pair" => some .pair
    | "fst" => some (.proj true)
    | "snd" => some (.proj false)
    | "inl" => some (.inj true)
    | "inr" => some (.inj false)
    | "arms" => some .arms
    | "cases" => some .cases
    | _ => none
  return ⟨rule, ← number c, ← number e, ← number t, ← number l, ← number r, ← number u⟩

-- At this layer references are numbers only. This is the input for
-- independent transition checkers and arithmetic lowering.
def readRows (text : String) : Option (List Row) := do
  let lines ← tableBody "NO-EVENTS-1" text 4194304
  guard (lines.length ≤ 65536)
  lines.mapM row

deriving instance Hashable, BEq for Rule, Row

private def atRow (rows : Array Row) (i : Nat) : Option Row := do
  guard (i > 0)
  rows[i-1]?

-- Each nontrivial sequential union consumes one merge row. Its recursive
-- tail union consumes the preceding merge. Empty inputs require no row.
private def merged (rows : Array Row) (pending x y out : Nat) : Option (List Nat) := do
  if x == 0 || y == 0 then
    guard (pending = 0 ∧ out = max x y)
    return []
  let m ← atRow rows pending
  guard (m.left = x ∧ m.right = y ∧ m.uses = out)
  return [pending]

-- The decoding pass enforces framing and producer order. The independent
-- semantic checker below justifies each read, type and use, even if these
-- syntactic restrictions were relaxed.
private def checkOrder (input : List Row) : Option Unit := do
  let mut rows : Array Row := #[]
  let mut schedule := #[]
  let mut shared : Std.HashSet Row := ∅
  let mut pending := 0
  let mut synthesizes := #[false]
  let mut shapes := #[(0,0)]
  for r in input do
    let mut shape := (0,0)
    let mut infer := false
    let mut reusable := false
    let mut deps := []
    match r.rule with
    | .atom =>
      guard (r.env + r.ty + r.left + r.right + r.uses = 0)
      shape := (1,1)
      reusable := true
    | .arrow | .both | .sum =>
      guard (r.code + r.env + r.uses = 0)
      if r.rule != .arrow then guard (r.ty = 0)
      let (a,x) ← shapes[r.left]?
      let (b,y) ← shapes[r.right]?
      -- The sum abbreviation adds three negations and one product.
      shape := if r.rule == .sum then (a+b+4,max x y+3) else (a+b+1,max x y+1)
      guard (shape.1 ≤ 32768 ∧ shape.2 ≤ 256)
      deps := [r.left,r.right]
      reusable := true
    | .use =>
      guard (r.code + r.env + r.ty + r.uses = 0)
      if r.right != 0 then deps := [r.right]
      reusable := true
    | .merge =>
      guard (r.code + r.env + r.ty = 0)
      let x ← atRow rows r.left
      let y ← atRow rows r.right
      let z ← atRow rows r.uses
      guard (x.left ≠ y.left ∧ z.left = max x.left y.left)
      let (a,b) := if x.left > y.left then (x.right,r.right) else (r.left,y.right)
      deps := (← merged rows pending a b z.right) ++ [r.uses]
      pending := rows.size + 1
    | .bind => guard (r.uses = 0)
    | .var =>
      guard (r.right = 0)
      if r.uses != 0 then deps := [r.uses]
      infer := true
    | .global =>
      guard (r.left + r.right + r.uses = 0)
      deps := [r.ty]
      infer := true
    | .lam =>
      let b ← atRow rows r.left
      guard (b.code = r.code ∧ b.env = r.env ∧ b.ty = r.ty)
      deps := [r.left,r.right]
    | .app | .cases =>
      let l ← atRow rows r.left
      let a ← atRow rows r.right
      guard (← synthesizes[r.left]?)
      if r.rule == .cases then
        guard (a.rule == .arms && a.code == r.code && a.env == r.env && a.ty == r.ty)
      deps := [r.left,r.right] ++ (← merged rows pending l.uses a.uses r.uses)
      pending := 0
      infer := r.rule == .app
    | .arms =>
      -- Each handler's arrow is constructed immediately before checking it.
      let l ← atRow rows r.left
      let a ← atRow rows r.right
      deps := [l.ty,r.left,a.ty,r.right]
    | .inj _ =>
      guard (r.right = 0)
      deps := [r.left]
    | .pair =>
      infer := (← synthesizes[r.left]?) && (← synthesizes[r.right]?)
      deps := [r.left,r.right,r.ty]
    | .proj _ =>
      guard (r.right = 0 ∧ (← synthesizes[r.left]?) = true)
      deps := [r.left]
      infer := true
    guard (deps.all fun i => 0 < i && i ≤ rows.size)
    if reusable then
      guard (!shared.contains r)
      shared := shared.insert r
    rows := rows.push r
    schedule := schedule.push ⟨deps,reusable⟩
    shapes := shapes.push shape
    synthesizes := synthesizes.push infer
  let last ← rows.back?
  guard (pending = 0 ∧ postorder schedule [last.ty,rows.size])

def canonical (rs : List Row) := (checkOrder rs).isSome

def events (text : String) : Option (List Row) := do
  let rs ← readRows text
  guard (canonical rs)
  return rs

theorem events_iff {text rs} :
    events text = some rs ↔ readRows text = some rs ∧ canonical rs = true := by
  simp [events, guard, Option.bind_eq_some_iff]

def validate (rows dag source : String) : Bool := Id.run do
  let some s := signature source | return false
  let some g := graph s dag | return false
  let some rs := events rows | return false
  return accept (g.statement s) rs

theorem sound {rows dag source} (ok : validate rows dag source = true) :
    ∃ s g rs e, signature source = some s ∧ graph s dag = some g ∧ events rows = some rs ∧
      accept (Graph.statement g s) rs = true ∧
      CheckEvents.Reads (g.statement s) 0 g.root (erase e) ∧
      Quantitative.verify s.globals (List.replicate s.globals.length .many) s.target.ty e [] =
        some [] ∧ Has s.globals (erase e) s.target.ty := by
  cases hs : signature source with
  | none => simp [validate, hs] at ok
  | some s =>
    cases hg : graph s dag with
    | none => simp [validate, hs, hg] at ok
    | some g =>
      cases hr : events rows with
      | none => simp [validate, hs, hg, hr] at ok
      | some rs =>
        have yes : accept (g.statement s) rs = true := by simpa [validate, hs, hg, hr] using ok
        obtain ⟨e,read,typed,usage⟩ := CheckEvents.sound yes
        exact ⟨s,g,rs,e,rfl,hg,rfl,yes,read,typed,usage⟩

#print axioms sound
end No.EventText
