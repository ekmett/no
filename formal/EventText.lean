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
  | bound (i : Nat)
  | all (body : Form)
  | implicitNat (body : Form)
  | fiber (family : Nat) (arg : Index.Ix)
  | arr (named : Bool) (g : Grade) (a b : Form)
  | both (a b : Form)
  | neg (a : Form)
  deriving DecidableEq

-- Keep the LF index in the mixed telescope until the occurrence is
-- interpreted. Explicit.readTy only accepts a variable at a type slot.
def Form.raw : Form → Option Explicit.Raw
  | .atom n => some (.atom n)
  | .bound i => some (.var i)
  | .all b => return .pi .zero .universe (← b.raw)
  | .arr _ .zero .. | .implicitNat _ | .fiber .. => none
  | .arr _ g a b => return .pi g (← a.raw) (← b.raw)
  | .both a b => return .both (← a.raw) (← b.raw)
  | .neg a => return .neg (← a.raw)

def Form.indexed : Form → Bool
  | .implicitNat _ | .fiber .. | .arr _ .zero .. => true
  | .all b | .neg b => b.indexed
  | .arr _ _ a b | .both a b => a.indexed || b.indexed
  | _ => false

-- The graph uses negations to spell a sum. Arbitrary negative types
-- have no event type constructor, even as unused erased arguments.
private def Form.supported : Form → Bool
  | .neg (.both (.neg a) (.neg b)) => a.supported && b.supported
  | .neg _ | .implicitNat _ | .fiber .. => false
  | .all a => a.supported
  | .arr _ _ a b | .both a b => a.supported && b.supported
  | .atom _ | .bound _ => true

-- Each preceding name in a grouped object binder shifts the raw domain.
private def Form.lift (byN : Nat) (cut : Nat) : Form → Form
  | .atom n => .atom n
  | .bound i => .bound (if i < cut then i else i+byN)
  | .all b => .all (b.lift byN (cut+1))
  | .implicitNat b => .implicitNat (b.lift byN (cut+1))
  | .fiber p x => .fiber p (Index.replace (fun i => .var (if i < cut then i else i+byN)) x)
  | .arr p g a b => .arr p g (a.lift byN cut) (b.lift byN (cut+1))
  | .both a b => .both (a.lift byN cut) (b.lift byN cut)
  | .neg a => .neg (a.lift byN cut)

structure Checked where
  form : Form
  ty : Ty
  read : form.raw.bind (Explicit.readTy []) = some ty

-- A grouped binder repeats its domain once per name. Charge expanded
-- occurrences against one signature budget before converting to Core.
private def remaining : Nat → Form → Nat → Option Nat
  | 0, _, _ | _, _, 0 => none
  | _+1, .atom _, k+1 | _+1, .bound _, k+1 => some k
  | n+1, .all a, k+1 | n+1, .implicitNat a, k+1 => remaining n a k
  | _+1, .fiber .., k+1 => (if k = 0 then none else some (k-1))
  | n+1, .neg a, k+1 => remaining n a k
  | n+1, .arr _ _ a b, k+1 | n+1, .both a b, k+1 => do
    remaining n b (← remaining n a k)

-- Resolve a common source and graph before assigning a typed
-- interpretation. Merely declaring an unused family changes no judgment.
structure Header where
  atoms : List String
  families : List String
  objects : List (String × Form)
  name : String
  target : Form

def Header.indexed (s : Header) :=
  s.target.indexed || s.objects.any (·.2.indexed)

structure Signature where
  header : Header
  objects : List Checked
  target : Checked

def Signature.globals (s : Signature) := s.objects.map Checked.ty

private def literal (token : String) : Option Nat := do
  guard (token.length ≤ 78)
  let n ← token.toNat?
  guard (token == toString n && n < 2^256)
  return n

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

-- Only an erased binder may range over the sort. Keep ordinary
-- binders in the name stack too, including anonymous arrow positions.
private abbrev Names := List (String × Bool)

mutual
private def leaf (atoms families : List String) (names : Names) :
    Nat → List String → Option (Form × List String)
  | 0, _ | _, [] => none
  | n+1, "(" :: rest => do
    let (a,")" :: tail) ← form atoms families names n rest | failure
    return (a,tail)
  | _+1, s :: rest => do
    let i := (names.map Prod.fst).idxOf s
    if let some (_,isType) := names[i]? then
      guard isType
      return (.bound i,rest)
    if s ∈ families then
      let x :: after := rest | failure
      let slots := names.map Prod.fst
      let arg ← if x ∈ slots then some (Index.Ix.var (slots.idxOf x))
        else Index.Ix.lit <$> literal x
      return (.fiber (families.idxOf s) arg,after)
    guard (s ∈ atoms)
    return (.atom (atoms.idxOf s), rest)

private def products (atoms families : List String) (scope : Names) :
    Nat → List (Grade × Option Form) → List String → Option (Form × List String)
  | 0, _, _ => none
  | n+1, bs, "(" :: rest => do
    let xs := rest.takeWhile (· != ":")
    let ":" :: fields := rest.drop xs.length | failure
    let first :: more := xs | failure
    let (q,names) := match first,more with
      | "0",_::_ => (Grade.zero,more)
      | "1",_::_ => (.one,more)
      | "w",_::_ => (.many,more)
      | _,_ => (.many,xs)
    guard (bs.length + names.length ≤ 256)
    guard (names.all fun x => FindText.identifier x && !(atoms.contains x))
    if q = .zero && fields.head? == some "type" then
      let "type" :: ")" :: tail := fields | failure
      let locals := names.reverse.map (·,true)
      products atoms families (locals ++ scope) n (List.replicate names.length (q,none) ++ bs) tail
    else
      let locals := names.reverse.map (·,false)
      let (a,")" :: tail) ← form atoms families scope n fields | failure
      guard (q ≠ .zero ∨ a = .atom 0)
      let left ← remaining 256 a 32768
      guard (names.length * (32768-left) ≤ 32768)
      let args := (List.range names.length).reverse.map fun k =>
        (q,some (if k = 0 then a else a.lift k 0))
      products atoms families (locals ++ scope) n (args ++ bs) tail
  | n+1, bs, "." :: rest => do
    guard (!bs.isEmpty)
    let (b,tail) ← form atoms families scope n rest
    let result := bs.foldl (fun b p => match p.2 with
      | none => Form.all b
      | some a => Form.arr true p.1 a b) b
    return (result,tail)
  | _, _, _ => none

private def form (atoms families : List String) (scope : Names) :
    Nat → List String → Option (Form × List String)
  | 0, _ => none
  | n+1, "pi" :: rest => products atoms families scope n [] rest
  | n+1, "{" :: "0" :: rest => do
    let names := rest.takeWhile (· != ":")
    let ":" :: "nat" :: "}" :: "->" :: tail := rest.drop names.length | failure
    guard (!names.isEmpty && names.length ≤ 256 &&
      names.all fun x => FindText.identifier x && !(atoms.contains x))
    let (b,after) ← form atoms families (names.reverse.map (·,false) ++ scope) n tail
    return (names.foldl (fun v _ => Form.implicitNat v) b,after)
  | n+1, input => do
    let product := chain (leaf atoms families scope n) "&" .both
    let (a,more) ← chain product "+" (fun x y => .neg (.both (.neg x) (.neg y))) input
    match more with
    | op :: tail =>
      if op == "->" || op == "-o" then
        let (b,after) ← form atoms families (("",false)::scope) n tail
        return (.arr false (if op == "-o" then .one else .many) a b, after)
      return (a,more)
    | [] => failure
end

def header (src : String) : Option Header := do
  guard (src.utf8ByteSize ≤ 262144)
  let text := (src.replace "{" " { ").replace "}" " } "
  let mut input := FindText.tokens ((text.replace "-o" " -o ").replace "+" " + ")
  let mut names := []
  let mut atoms := ["int","nat"]
  let mut objs := []
  let mut families := []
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
    | "nat" :: "->" :: "type" :: "." :: tail =>
      guard (!goal)
      families := name :: families
      input := tail
    | _ =>
      let (a,"." :: tail) ← form atoms.reverse families.reverse [] 260 ty | failure
      budget ← remaining 256 a budget
      if goal then
        guard tail.isEmpty
        return ⟨atoms.reverse,families.reverse,objs.reverse,name,a⟩
      objs := (name,a) :: objs
      input := tail
  failure

private def checked (a : Form) : Option Checked :=
  match h : a.raw.bind (Explicit.readTy []) with
  | none => none
  | some t => some ⟨a,t,h⟩

def core (s : Header) : Option Signature := do
  guard (!s.indexed)
  return ⟨s,← s.objects.mapM fun p => checked p.2,← checked s.target⟩

def signature (src : String) := (header src).bind core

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
  | universe | familyKind
  | family (key : Nat)
  | number (n : Nat)
  | ty (t : Form)
  | code (node : Node)

private structure Cell where
  decl : Decl
  refs : List Nat := []
  size : Nat := 1
  depth : Nat := 1

private def Cell.form : Cell → Option Form
  | ⟨.ty t,_,_,_⟩ => some t
  | ⟨.code (.var i),_,_,_⟩ => some (.bound i)
  | _ => none

private def Cell.index : Cell → Option Index.Ix
  | ⟨.number n,_,_,_⟩ => some (.lit n)
  | ⟨.code (.var i),_,_,_⟩ => some (.var i)
  | _ => none

private def cell (s : Header) (cells : Array Cell) (line : String) : Option Cell := do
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
    | .familyKind =>
      guard (name ∈ s.families)
      return ⟨.family (s.families.idxOf name),[i],1,1⟩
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
    let (i,a) ← get x
    let (j,b) ← get y
    match kind,q,a.decl,b.decl with
    | "arrow", "w", .ty (.atom 0), .universe =>
      return ⟨.familyKind,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
    | "pi","0",.universe,_ =>
      return ⟨.ty (.all (← b.form)),[i,j],b.size+2,b.depth+1⟩
    | "implicit","0",.ty (.atom 0),_ =>
      return ⟨.ty (.implicitNat (← b.form)),[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
    | "pi","0",.ty (.atom 0),_ =>
      return ⟨.ty (.arr true .zero (.atom 0) (← b.form)),[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
    | _,_,_,_ =>
      guard (kind == "arrow" || kind == "pi")
      return ⟨.ty (.arr (kind == "pi") (← quantity q) (← a.form) (← b.form)),[i,j],
        a.size+b.size+1,max a.depth b.depth+1⟩
  | [kind,x,y] =>
    let (i,a) ← get x
    let (j,b) ← get y
    let decl ← match kind,a.decl,b.decl with
      | "with", _, _ => do pure (Decl.ty (.both (← a.form) (← b.form)))
      | "app", .family p, _ => do pure (Decl.ty (.fiber p (← b.index)))
      | "app", .code _, .code _ | "app", .code _, .ty _ | "app", .code _, .number _ =>
        some (.code (.app i j))
      | "pair", .code _, .code _ => some (.code (.pair i j))
      | _,_,_ => none
    return ⟨decl,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
  | ["num",x] => return { decl := .number (← literal x) }
  | ["var",x] => return { decl := .code (.var (← number x)) }
  | ["not",x] =>
    let (i,a) ← get x
    return ⟨.ty (.neg (← a.form)),[i],a.size+1,a.depth+1⟩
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
  typeCode : Nat → Option Explicit.Raw
  family : Nat → Option Nat
  index : Nat → Option Index.Ix
  root : Nat

def Graph.statement (g : Graph) (s : Signature) : Statement :=
  ⟨s.globals,g.code,g.atom,s.target.ty,g.root,g.typeCode⟩

def readGraph (s : Header) (text : String) : Option Graph := do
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
  let typeCode := fun i => do
    guard (0 < i)
    let .ty f := (← cells[i-1]?).decl | failure
    guard f.supported
    f.raw
  let family := fun i => do
    guard (0 < i)
    let .family p := (← cells[i-1]?).decl | failure
    pure p
  let index := fun i => do
    guard (0 < i)
    (← cells[i-1]?).index
  return ⟨code,atom,typeCode,family,index,t+1⟩

def graph (s : Signature) (text : String) := readGraph s.header text

private def row (line : String) : Option Row := do
  let [tag,c,e,t,l,r,u] := line.splitOn " " | failure
  let rule ← match tag with
    | "atom" => some Rule.atom
    | "nvar" => some .nvar
    | "nlit" => some .nlit
    | "fiber" => some .fiber
    | "npi" => some .npi
    | "nbind" => some .nbind
    | "narg" => some .narg
    | "napp" => some .napp
    | "nintro" => some .nintro
    | "tvar" => some .tvar
    | "all" => some .all
    | "tbind" => some .tbind
    | "intro" => some .intro
    | "inst" => some .inst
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

-- A bound type variable needs a minimum ambient type depth. A global
-- atom instead pins the exact depth used to shift its index. Their Core
-- representations may coincide at *different* depths, so validate every
-- type occurrence, including erased arguments, before semantic replay.
private structure Shape where
  size : Nat := 0
  height : Nat := 0
  minimum : Nat := 0
  exactDepth : Option Nat := none

private def Shape.fits (x : Shape) (d : Nat) : Bool :=
  x.size > 0 && x.minimum ≤ d && x.exactDepth.all (· == d)

private def combine (l r : Shape) (sum : Bool) : Option Shape := do
  guard (l.size > 0 ∧ r.size > 0)
  if let some a := l.exactDepth then guard (r.exactDepth.all (· == a))
  return ⟨l.size + r.size + (if sum then 4 else 1),
    max l.height r.height + (if sum then 3 else 1),
    max l.minimum r.minimum,l.exactDepth <|> r.exactDepth⟩

-- The decoding pass enforces framing and producer order. The independent
-- semantic checker below justifies each read, type and use, even if these
-- syntactic restrictions were relaxed.
private def checkOrder (indexed : Bool) (input : List Row) : Option Unit := do
  let mut rows : Array Row := #[]
  let mut schedule := #[]
  let mut shared : Std.HashSet Row := ∅
  let mut pending := 0
  let mut synthesizes := #[false]
  let mut shapes : Array Shape := #[{}]
  let mut depths := #[0]
  for r in input do
    let depth ← depths[r.env]?
    let mut extended := depth
    let mut shape : Shape := {}
    let mut infer := false
    let mut reusable := false
    let mut deps := []
    match r.rule with
    | .atom =>
      guard (r.env + r.ty + r.right + r.uses = 0)
      if indexed then guard (r.left = 0)
      shape := ⟨1,1,0,if indexed then none else some r.left⟩
      reusable := true
    | .nlit =>
      guard (r.env + r.ty + r.left + r.right + r.uses = 0)
      shape := ⟨1,1,0,none⟩
      reusable := true
    | .npi | .fiber =>
      guard (r.env + r.right + r.uses = 0)
      let t ← shapes[r.left]?
      guard (t.size > 0)
      if r.rule == .npi then guard (r.code = 0) else guard (r.ty = 0)
      let low := if r.rule == .npi then t.minimum - 1 else t.minimum
      shape := ⟨t.size+1,t.height+1,low,none⟩
      deps := [r.left]
      reusable := true
    | .tvar | .nvar =>
      guard (r.code + r.env + r.ty + r.right + r.uses = 0)
      shape := ⟨1,1,r.left+1,none⟩
      reusable := true
    | .all =>
      guard (r.code + r.env + r.ty + r.right + r.uses = 0)
      let t ← shapes[r.left]?
      guard (t.size > 0 ∧ t.exactDepth ≠ some 0)
      shape := ⟨t.size+1,t.height+1,t.minimum-1,t.exactDepth.map Nat.pred⟩
      deps := [r.left]
      reusable := true
    | .arrow | .both | .sum =>
      guard (r.code + r.env + r.uses = 0)
      if r.rule != .arrow then guard (r.ty = 0)
      shape ← combine (← shapes[r.left]?) (← shapes[r.right]?) (r.rule == .sum)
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
    | .bind =>
      guard (r.uses = 0 && (← shapes[r.left]?).fits depth)
    | .tbind | .nbind =>
      guard (r.left + r.uses = 0 ∧ depth < 256)
      if r.rule == .tbind then guard (r.right = 0)
      extended := depth+1
    | .narg =>
      guard ((← shapes[r.left]?).fits depth)
      deps := [r.left] ++ (if r.uses == 0 then [] else [r.uses])
    | .var =>
      guard (r.right = 0)
      deps := [r.ty] ++ (if r.uses == 0 then [] else [r.uses])
      infer := true
    | .global =>
      guard (r.left + r.right + r.uses = 0)
      deps := [r.ty]
      infer := true
    | .lam | .intro | .nintro =>
      let b ← atRow rows r.left
      guard (b.rule == (if r.rule == .lam then .bind else if r.rule == .intro then .tbind else .nbind))
      guard (b.code = r.code ∧ b.env = r.env ∧ b.ty = r.ty)
      deps := [r.left,r.right]
    | .inst =>
      guard ((← synthesizes[r.left]?) && (← shapes[r.right]?).fits depth)
      deps := [r.left,r.right,r.ty]
      infer := true
    | .app | .napp | .cases =>
      let l ← atRow rows r.left
      let a ← atRow rows r.right
      guard (← synthesizes[r.left]?)
      if r.rule == .cases then
        guard (a.rule == .arms && a.code == r.code && a.env == r.env && a.ty == r.ty)
      let typed := if r.rule == .napp then [r.ty] else []
      deps := [r.left,r.right] ++ typed ++ (← merged rows pending l.uses a.uses r.uses)
      pending := 0
      infer := r.rule != .cases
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
    guard (shape.size ≤ 32768 ∧ shape.height ≤ 256)
    if shape.size == 0 && r.ty != 0 && r.rule != .narg then guard ((← shapes[r.ty]?).fits depth)
    guard (deps.all fun i => 0 < i && i ≤ rows.size)
    if reusable then
      guard (!shared.contains r)
      shared := shared.insert r
    rows := rows.push r
    schedule := schedule.push ⟨deps,reusable⟩
    shapes := shapes.push shape
    depths := depths.push extended
    synthesizes := synthesizes.push infer
  let last ← rows.back?
  guard (pending = 0 ∧ postorder schedule [last.ty,rows.size])

def canonical (rs : List Row) := (checkOrder false rs).isSome

def indexRows (text : String) : Option (List Row) := do
  let rs ← readRows text
  checkOrder true rs
  return rs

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
      CheckEvents.Reads (g.statement s) [] g.root e ∧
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
