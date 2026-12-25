import CheckEvents
import FindText
import PlanText
import DataOrder

/- Decode public declarations and evidence before checking events. -/
namespace No.EventText
open Core CheckEvents
open Kernel (Grade)

-- Resolve a common source and graph before assigning a typed
-- interpretation. Merely declaring an unused family changes no judgment.
structure Header where
  atoms : List String
  families : Families
  objects : List (String × Form)
  name : String
  target : Form
  data : List DataBlock
  history : History objects data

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

private theorem literal_bound {token n} (ok : literal token = some n) :
    n < 2^256 := by
  simp [literal,guard,Option.bind_eq_some_iff] at ok
  exact ok.2.2.2

private def quantity : String → Option Grade
  | "1" => some .one
  | "w" => some .many
  | _ => none

-- Resolve the nearest local before any global atom or family. A local
-- of the wrong role blocks the global too. Anonymous arrows still count
-- towards the raw index. FindText.identifier reserves the builtins.
private abbrev Names := List (String × Index.Kind)

-- Keep the requested order and first-use order separately. Both lists
-- run from the innermost binder out, as in the final lexical telescope.
private structure Discovery where
  listed : List String
  found : Names := []

private abbrev Parse := StateT (Option Discovery) Option

private def inferred (x : String) : Parse Bool := do
  return (← get).any (fun d => x.front.isUpper || d.listed.contains x)

private def discover (x : String) (k : Index.Kind) : Parse Unit := do
  let some d ← get | failure
  guard (FindText.identifier x)
  if let some found := d.found.lookup x then
    guard (k = found)
  else
    guard (d.found.length < 256)
    set (some { d with found := (x,k)::d.found })

-- Products bind more tightly than sums. Both associate to the left.
-- Expand sums exactly as the LF parser does before comparing graph types.
private def chain (next : List String → Parse (Form × List String))
    (op : String) (join : Form → Form → Form) (input : List String) :
    Parse (Form × List String) := do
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

private inductive Binder where
  | ty
  | motive
  | obj (q : Grade) (a : Form)

-- Only an erased parameter may range over a kind. Check its complete
-- domain here, before accepting a single use of the new variable.
private def erasedDomain (endToken : String) (xs : List String) :
    Option (Index.Kind × Binder × List String) :=
  match xs with
  | "type" :: op :: rest => if op == endToken then some (.typeVar,.ty,rest) else none
  | "nat" :: "->" :: "type" :: op :: rest =>
    if op == endToken then some (.motive,.motive,rest) else none
  | _ => none

private def indexAtom (names : Names) : Nat → List String → Parse (Index.Ix × List String)
  | 0,_ | _,[] => failure
  | n+1, "(" :: op :: rest => do
    if op == "add" || op == "mul" then
      let (a,more) ← indexAtom names n rest
      let (b,")"::tail) ← indexAtom names n more | failure
      return (if op == "add" then .add a b else .mul a b,tail)
    let (a,")"::tail) ← indexAtom names n (op::rest) | failure
    return (a,tail)
  | _+1, x::rest => do
    let slots := names.map Prod.fst
    if x ∈ slots then
      let i := slots.idxOf x
      guard ((names[i]?).map Prod.snd = some .index)
      return (.var i,rest)
    if ← inferred x then
      discover x .index
      return (.var names.length,rest)
    return (.lit (← literal x),rest)

mutual
private def leaf (atoms : List String) (families : Families) (names : Names) :
    Nat → List String → Parse (Form × List String)
  | 0, _ | _, [] => failure
  | n+1, "(" :: rest => do
    let (a,")" :: tail) ← form atoms families names n rest | failure
    return (a,tail)
  | n+1, s :: rest => do
    let i := (names.map Prod.fst).idxOf s
    if let some (_,role) := names[i]? then
      if role == .motive then
        let (x,after) ← indexAtom names n rest
        return (.motive i x,after)
      guard (role = .typeVar)
      return (.bound i,rest)
    if ← inferred s then
      discover s .typeVar
      return (.bound names.length,rest)
    let key := (families.map Prod.fst).idxOf s
    if let some (_,params) := families[key]? then
      let mut app := Form.head key
      let mut tail := rest
      for param in params do
        match param with
        | .nat =>
          let (x,more) ← indexAtom names n tail
          app := .natArg app x
          tail := more
        | .ty =>
          -- An applied family in argument position needs parentheses.
          let hd :: _ := tail | failure
          let localHead := names.lookup hd
          guard (localHead ≠ some .motive)
          if localHead.isNone && (families.map Prod.fst).contains hd then
            guard (← inferred hd)
          let (t,more) ← leaf atoms families names n tail
          app := .tyArg app t
          tail := more
      return (app,tail)
    guard (s ∈ atoms)
    return (.atom (atoms.idxOf s), rest)

private def products (atoms : List String) (families : Families) (scope : Names) :
    Nat → List Binder → List String → Parse (Form × List String)
  | 0, _, _ => failure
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
    guard (names.all FindText.identifier)
    if let some (role,bind,tail) := erasedDomain ")" fields then
      guard (q = .zero)
      let locals := names.reverse.map (·,role)
      products atoms families (locals ++ scope) n (List.replicate names.length bind ++ bs) tail
    else
      let (a,")" :: tail) ← form atoms families scope n fields | failure
      guard (q ≠ .zero ∨ a = .atom 0)
      let role := if a = .atom 0 then Index.Kind.index else .proof
      let locals := names.reverse.map (·,role)
      let left ← remaining 256 a 32768
      guard (names.length * (32768-left) ≤ 32768)
      let args := (List.range names.length).reverse.map fun k =>
        Binder.obj q (if k = 0 then a else a.lift k 0)
      products atoms families (locals ++ scope) n (args ++ bs) tail
  | n+1, bs, "." :: rest => do
    guard (!bs.isEmpty)
    let (b,tail) ← form atoms families scope n rest
    let result := bs.foldl (fun b p => match p with
      | .ty => Form.all false b
      | .motive => Form.allMotive false b
      | .obj q a => Form.arr true q a b) b
    return (result,tail)
  | _, _, _ => failure

private def form (atoms : List String) (families : Families) (scope : Names) :
    Nat → List String → Parse (Form × List String)
  | 0, _ => failure
  | n+1, "pi" :: rest => products atoms families scope n [] rest
  | n+1, "{" :: "0" :: rest => do
    let names := rest.takeWhile (· != ":")
    let ":" :: fields := rest.drop names.length | failure
    let (role,bind,tail) ← match fields with
      | "nat" :: "}" :: "->" :: tail => some (Index.Kind.index, Form.implicitNat,tail)
      | _ => do
        let (role,_, "->" :: tail) ← erasedDomain "}" fields | failure
        pure (role, if role = .typeVar then Form.all true else Form.allMotive true,tail)
    guard (!names.isEmpty && names.length ≤ 256 && names.all FindText.identifier)
    let (b,after) ← form atoms families (names.reverse.map (·,role) ++ scope) n tail
    return (names.foldl (fun v _ => bind v) b,after)
  | n+1, input => do
    let product := chain (leaf atoms families scope n) "&" .both
    let (a,more) ← chain product "+" (fun x y => .neg (.both (.neg x) (.neg y))) input
    match more with
    | op :: tail =>
      if op == "->" || op == "-o" then
        let (b,after) ← form atoms families (("",.proof)::scope) n tail
        return (.arr false (if op == "-o" then .one else .many) a b, after)
      return (a,more)
    | [] => failure
end

-- Only first-order, saturated family applications are object types.
-- A natural parameter has grade w in a kind and a type parameter grade 0.
private def kind (stop : String) : Nat → List String → Option (List Parameter × List String)
  | n+1, dom :: "->" :: rest => do
    let p ← match dom with
      | "nat" => some Parameter.nat
      | "type" => some Parameter.ty
      | _ => none
    let (ps,tail) ← kind stop n rest
    return (p::ps,tail)
  | _+1, "type" :: sep :: tail => if sep == stop then some ([],tail) else none
  | _,_ => none

-- Only a declaration's leading pi {x y}. groups prescribe an order.
-- A listed lowercase name shadows a global, even in argument position.
private def leading (input : List String) : Option (List String × List String) := do
  let mut listed := []
  let mut rest := input
  for _ in [:256] do
    let "pi" :: "{" :: more := rest | break
    let names := more.takeWhile (· != "}")
    let "}" :: "." :: tail := more.drop names.length | failure
    guard (!names.isEmpty && listed.length + names.length ≤ 256)
    for x in names do
      guard (FindText.identifier x && x != "_" && !(listed.contains x))
      listed := x :: listed
    rest := tail
  return (listed,rest)

-- Only independent nat and type parameters are inferred. Require each
-- listed parameter to occur and append unlisted names by first use.
-- Replay with the complete telescope to obtain actual de Bruijn indices.
private def signatureForm (atoms : List String) (families : Families)
    (infer : Bool) (ty : List String) : Option (Form × List String) := do
  let (listed,body) ← if infer then leading ty else some ([],ty)
  let ((a,"." :: tail),found) ← (form atoms families [] 260 body).run
    (if infer then some { listed } else none) | failure
  let some d := found | return (a,tail)
  let ordered ← listed.mapM fun x => do return (x,← d.found.lookup x)
  let params := d.found.filter (fun entry => !listed.contains entry.1) ++ ordered
  if params.isEmpty then return (a,tail)
  let _ ← remaining 256 a 32768
  let ((b,"." :: rest),_) ← (form atoms families params 260 body).run none | failure
  let closed := params.foldl (fun body slot =>
    if slot.2 = .index then Form.implicitNat body else Form.all true body) b
  return (closed,rest)

private def dataBlock (name : String) (head : Form) (params : List Parameter)
    (ctors : List (String × Form)) : Option DataBlock :=
  match h : simpleCase head params (ctors.map Prod.snd) with
  | none => none
  | some t => some {name,head,params,ctors,caseType := t,checked := h}

def header (src : String) : Option Header := do
  guard (src.utf8ByteSize ≤ 262144)
  let text := (src.replace "{" " { ").replace "}" " } "
  let mut input := FindText.tokens ((text.replace "-o" " -o ").replace "+" " + ")
  let mut names : Std.HashSet String := ∅
  let mut atoms := ["int","nat"]
  let mut registry := Registry.empty
  let mut families := []
  let mut budget := 32768
  for _ in [:4096] do
    let s :: rest := input | failure
    let goal := s == "%synth"
    let block := s == "%data"
    let name :: ":" :: ty := if goal || block then rest else input | failure
    guard (names.size < 4096 && FindText.constantName name && !(names.contains name))
    names := names.insert name
    if let some (params,tail) := kind (if block then "where" else ".") 256 ty then
      guard (!goal)
      let head := if params.isEmpty then Form.atom atoms.length else Form.head families.length
      if params.isEmpty then atoms := name :: atoms
      else families := (name,params) :: families
      input := tail
      if block then
        -- All three generated names are reserved, but only the ordinary
        -- case product belongs to this event fragment.
        for suffix in ["_case","_caseDep","_ind"] do
          let generated := name ++ suffix
          guard (names.size < 4096 ∧ generated ∉ names)
          names := names.insert generated
        let mut ctors := []
        for _ in [:256] do
          if input.head? == some "%end" then break
          let ctor :: ":" :: fields := input | failure
          guard (names.size < 4096 && FindText.constantName ctor && !(names.contains ctor))
          names := names.insert ctor
          let (t,after) ← signatureForm atoms.reverse families.reverse true fields
          budget ← remaining 256 t budget
          ctors := (ctor,t) :: ctors
          input := after
        let "%end" :: "." :: after := input | failure
        let d ← dataBlock name head params ctors.reverse
        budget ← remaining 256 d.caseType budget
        registry ← registry.install d
        input := after
    else
      guard (!block)
      let (a,tail) ← signatureForm atoms.reverse families.reverse (!goal) ty
      budget ← remaining 256 a budget
      if goal then
        guard tail.isEmpty
        return ⟨atoms.reverse,families.reverse,registry.objects.reverse,name,a,
          registry.blocks.reverse,registry.history⟩
      registry := registry.declare name a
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

-- Keep each object in its original slot when resolving a signature.
theorem mapped_slot {os : List α} {ts : List β} {f : α → Option β} {i : Nat} {o t}
    (done : os.mapM f = some ts) (a : os[i]? = some o) (b : ts[i]? = some t) :
    f o = some t := by
  induction os generalizing ts i with
  | nil => simp at a
  | cons x os ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at done
    obtain ⟨_,read,_,more,rfl⟩ := done
    cases i with
    | zero => cases a; cases b; exact read
    | succ j => exact ih more a b

theorem core_slot {s sig} {i : Nat} {obj : String × Form} {t} (ok : core s = some sig)
    (atObj : s.objects[i]? = some obj) (atTy : sig.globals[i]? = some t) :
    obj.2.raw.bind (Explicit.readTy []) = some t := by
  simp [core,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,done,_,_,rfl⟩ := ok
  obtain ⟨c,read,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ atTy)
  have hit := mapped_slot done atObj read
  unfold checked at hit
  split at hit <;> cases hit
  assumption

-- Both formats use first-visit postorder. A second visit can only reuse
-- a completed shareable row. Every other row has one owner. The bound
-- counts one descent, at most five edges and one finish per node.
private structure Visit where
  children : List Nat
  shared : Bool

private def postorder (table : Array Visit) (roots : List Nat) : Bool := Id.run do
  let mut done := 0
  let mut work := roots.map fun i => (i,false)
  for _ in [:7 * table.size + roots.length + 1] do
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

-- Keep the two facts needed across views of a cell. The proof fields
-- erase when compiled and impose no additional checks on input.
private inductive Decl where
  | universe
  | kind (params : List Parameter)
  | pending (f : Form) (params : List Parameter)
  | operator (add : Bool)
  | operand (add : Bool) (x : Index.Ix)
  | natural (x : Index.Ix) (bound : ∀ n, x = .lit n → n < 2^256)
  | ty (t : Form)
  | code (node : Node)
  | ambiguous (node : Node) (candidate : Form) (app : ∃ i j, node = .app i j)

private structure Cell where
  decl : Decl
  refs : List Nat := []
  size : Nat := 1
  depth : Nat := 1

private def Cell.form : Cell → Option Form
  | ⟨.ty t,_,_,_⟩ | ⟨.ambiguous _ t _,_,_,_⟩ => some t
  | ⟨.code (.var i),_,_,_⟩ => some (.bound i)
  | _ => none

private def Cell.index : Cell → Option Index.Ix
  | ⟨.natural x _,_,_,_⟩ => some x
  | ⟨.code (.var i),_,_,_⟩ => some (.var i)
  | _ => none

private def Cell.term : Cell → Bool
  | ⟨.code _,_,_,_⟩ | ⟨.ambiguous ..,_,_,_⟩ | ⟨.natural (.lit _) _,_,_,_⟩ => true
  | _ => false

-- An application of a family is a type only after exhausting the
-- declared telescope. No bare kind or unsaturated prefix is an object.
private def apply (a b : Cell) (i j : Nat) : Option Decl := do
  match a.decl with
  | .pending f (arg::rest) =>
    let t ← match arg with
      | .nat => do pure (Form.natArg f (← b.index))
      | .ty => do pure (Form.tyArg f (← b.form))
    return if rest.isEmpty then .ty t else .pending t rest
  | .operator add => return .operand add (← b.index)
  | .operand add x =>
    let y ← b.index
    return .natural (if add then .add x y else .mul x y) (by split <;> simp)
  | .code _ | .ambiguous .. =>
    guard (b.term || b.form.isSome || b.index.isSome)
    -- A variable applied to an index can be an object application in
    -- one scope and an occurrence of a motive in another.
    if let (.code (.var k),some x) := (a.decl,b.index) then
      return .ambiguous (.app i j) (.motive k x) ⟨i,j,rfl⟩
    return .code (.app i j)
  | _ => failure

-- Only the source supplies constructor order, count and generated arity.
-- Compare the exact suffix, including its absence on an ordinary declaration.
private def Header.metadata (s : Header) : Std.HashMap String (List String) := Id.run do
  let mut entries := ∅
  for b in s.data do
    let count := toString b.ctors.length
    for (ctor,i) in b.ctors.zipIdx do
      entries := entries.insert ctor.1 ["constructor",toString i,count]
    entries := entries.insert (b.name ++ "_case") ["eliminator",toString (b.params.length+1)]
  return entries

private def cell (s : Header) (metadata : Std.HashMap String (List String))
    (cells : Array Cell) (line : String) : Option Cell := do
  let get := fun x => do
    let i ← number x
    let a ← cells[i]?
    pure (i+1,a)
  match line.splitOn " " with
  | ["type"] => return { decl := .universe }
  | "const" :: name :: x :: info =>
    guard (metadata.getD name [] = info)
    let (i,a) ← get x
    match a.decl with
    | .universe =>
      guard (name ∈ s.atoms)
      return ⟨.ty (.atom (s.atoms.idxOf name)),[i],2,2⟩
    | .kind params =>
      let index := (s.families.map Prod.fst).idxOf name
      guard (s.families[index]? = some (name,params))
      return ⟨.pending (.head index) params,[i],1,1⟩
    | .ty t =>
      if name == "add" || name == "mul" then
        guard (t = .arr false .one (.atom 0) (.arr false .one (.atom 0) (.atom 0)))
        return ⟨.operator (name == "add"),[i],1,1⟩
      let index := (s.objects.map Prod.fst).idxOf name
      guard (s.objects[index]? = some (name,t))
      return ⟨.code (.global index),[i],1,1⟩
    | _ => failure
  | ["cases",x,y,z] =>
    let (i,scrut) ← get x
    let (j,left) ← get y
    let (k,right) ← get z
    guard (scrut.term && left.term && right.term)
    return ⟨.code (.cases i j k),[i,j,k],scrut.size+left.size+right.size+1,
      max scrut.depth (max left.depth right.depth)+1⟩
  | [kind,q,x,y] =>
    let (i,a) ← get x
    let (j,b) ← get y
    let out ← match kind,q,a.decl,b.decl with
      | "arrow", "w", .ty (.atom 0), .universe => some (Decl.kind [.nat])
      | "arrow", "w", .ty (.atom 0), .kind ps => some (.kind (.nat::ps))
      | "arrow", "0", .universe, .universe => some (.kind [.ty])
      | "arrow", "0", .universe, .kind ps => some (.kind (.ty::ps))
      | "pi","0",.kind [.nat],_ | "implicit","0",.kind [.nat],_ => do
        pure (.ty (.allMotive (kind == "implicit") (← b.form)))
      | "pi","0",.universe,_ | "implicit","0",.universe,_ => do
        pure (.ty (.all (kind == "implicit") (← b.form)))
      | "implicit","0",.ty (.atom 0),_ => do pure (.ty (.implicitNat (← b.form)))
      | "pi","0",.ty (.atom 0),_ => do pure (.ty (.arr true .zero (.atom 0) (← b.form)))
      | _,_,_,_ => do
        guard (kind == "arrow" || kind == "pi")
        pure (.ty (.arr (kind == "pi") (← quantity q) (← a.form) (← b.form)))
    return ⟨out,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
  | [kind,x,y] =>
    let (i,a) ← get x
    let (j,b) ← get y
    let decl ← match kind with
      | "with" => do pure (Decl.ty (.both (← a.form) (← b.form)))
      | "app" => apply a b i j
      | "pair" => do
        guard (a.term && b.term)
        pure (.code (.pair i j))
      | _ => none
    return ⟨decl,[i,j],a.size+b.size+1,max a.depth b.depth+1⟩
  | ["num",x] =>
    match h : literal x with
    | none => failure
    | some n => return { decl := .natural (.lit n) (by
        intro m eq
        cases eq
        exact literal_bound h) }
  | ["var",x] => return { decl := .code (.var (← number x)) }
  | ["not",x] =>
    let (i,a) ← get x
    return ⟨.ty (.neg (← a.form)),[i],a.size+1,a.depth+1⟩
  | [kind,x] =>
    let (i,a) ← get x
    guard (a.term || (kind == "lam" && a.form.isSome))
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
  typeForm : Nat → Option Form
  family : Nat → Option (Nat × List Parameter)
  index : Nat → Option Index.Ix
  root : Nat
  indexed : Bool
  objects : List Nat := []

def Graph.statement (g : Graph) (s : Signature) : Statement :=
  ⟨s.globals,g.code,s.target.ty,g.root,fun i => (g.typeForm i).bind Form.raw⟩

private def readCells (s : Header) (text : String) : Option (Array Cell × Nat × Bool) := do
  let footer :: body := (← tableBody "NO-LF-1" text 262144).reverse | failure
  let ["bind",name,goal,term] := footer.splitOn " " | failure
  guard (s.name == name)
  let metadata := s.metadata
  let mut cells : Array Cell := #[]
  let mut indexed := s.indexed
  let mut seen : Std.HashSet String := ∅
  for line in body.reverse do
    guard (cells.size < 16384 && !(seen.contains line))
    seen := seen.insert line
    let c ← cell s metadata cells line
    guard (c.depth ≤ 256 ∧ c.size ≤ 32768)
    match c.decl with
    | .natural .. | .pending .. => indexed := true
    | .ty f => if f.indexed then indexed := true
    | _ => pure ()
    cells := cells.push c
  let a ← number goal
  let t ← number term
  let .ty target := (← cells[a]?).decl | failure
  guard (← cells[t]?).term
  guard (target = s.target ∧ postorder (cells.map fun c => ⟨c.refs,true⟩) [a+1,t+1])
  return (cells,t,indexed)

-- The graph addresses are one-based. Both projections read the same
-- declaration, even when a row has more than one interpretation.
private def atCell (cells : Array Cell) (i : Nat) : Option Cell := do
  guard (0 < i)
  cells[i-1]?

private def Cell.code (c : Cell) : Option Node :=
  match c.decl with
  | .code n | .ambiguous n .. => some n
  | _ => none

private def Cell.object? (c : Cell) : Option Nat := do
  let .global i ← c.code | failure
  return i

private def project (cells : Array Cell) (t : Nat) (indexed : Bool) : Graph :=
  let code i := (atCell cells i).bind Cell.code
  let atom := fun i => do
    let .ty (.atom n) := (← atCell cells i).decl | failure
    pure (Ty.atom n)
  let typeForm := fun i => do
    let f ← (← atCell cells i).form
    guard f.supported
    pure f
  let family := fun i => do
    let .pending (.head p) ps := (← atCell cells i).decl | failure
    pure (p,ps)
  let index i := (atCell cells i).bind Cell.index
  ⟨code,atom,typeForm,family,index,t+1,indexed,cells.toList.filterMap Cell.object?⟩

def readGraph (s : Header) (text : String) : Option Graph :=
  (readCells s text).map fun (cells,t,indexed) => project cells t indexed

-- Collect exactly the object references in the decoded DAG. Syntax
-- sharing affects multiplicity, never which declarations are referenced.
theorem read_global_iff {h dag g k} (ok : readGraph h dag = some g) :
    k ∈ g.objects ↔ ∃ id, g.code id = some (.global k) := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  change k ∈ cells.toList.filterMap Cell.object? ↔
    ∃ id, (atCell cells id).bind Cell.code = some (.global k)
  have ref (c : Cell) : c.object? = some k ↔ c.code = some (.global k) := by
    cases hit : c.code with
    | none => simp [Cell.object?,hit]
    | some n => cases n <;> simp [Cell.object?,hit]
  simp only [List.mem_filterMap,ref,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c,hc,code⟩
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp hc
    exact ⟨i+1,c,by simpa [atCell,guard] using found,code⟩
  · rintro ⟨i,c,found,code⟩
    cases i with
    | zero => change none = some c at found; contradiction
    | succ i => exact ⟨c,List.mem_iff_getElem?.mpr ⟨i,by simpa [atCell,guard] using found⟩,code⟩

theorem read_global {h dag g id k} (ok : readGraph h dag = some g)
    (hit : g.code id = some (.global k)) : k ∈ g.objects :=
  (read_global_iff ok).mpr ⟨id,hit⟩

theorem index_var {h dag g k i} (ok : readGraph h dag = some g)
    (hit : g.code k = some (.var i)) : g.index k = some (.var i) := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,code⟩ := Option.bind_eq_some_iff.mp hit
  change (atCell cells k).bind Cell.index = _
  rw [found,Option.bind_some]
  cases decl <;> simp [Cell.code] at code
  case code n => subst n; rfl
  case ambiguous n _ app =>
    obtain ⟨_,_,rfl⟩ := app
    contradiction

theorem index_lit {h dag g k n} (ok : readGraph h dag = some g)
    (hit : g.index k = some (.lit n)) : n < 2^256 := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp hit
  cases decl <;> simp [Cell.index] at index
  case natural x bound => exact bound n index
  case code x => cases x <;> cases index

-- Natural syntax can also be object code only at a variable. In
-- particular an object application cannot be read as an index tree.
theorem index_code {h dag g k x n} (ok : readGraph h dag = some g)
    (ix : g.index k = some x) (code : g.code k = some n) :
    ∃ i, n = .var i := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp ix
  change (atCell cells k).bind Cell.code = _ at code
  rw [found,Option.bind_some] at code
  cases decl <;> simp [Cell.index] at index
  case natural => contradiction
  case code t =>
    cases t <;> try contradiction
    exact ⟨_,(Option.some.inj code).symm⟩

theorem literal_code {h dag g k n} (ok : readGraph h dag = some g)
    (hit : g.index k = some (.lit n)) : g.code k = none := by
  obtain ⟨⟨cells,t,indexed⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨⟨decl,refs,size,depth⟩,found,index⟩ := Option.bind_eq_some_iff.mp hit
  change (atCell cells k).bind Cell.code = _
  rw [found,Option.bind_some]
  cases decl <;> simp [Cell.index] at index
  case natural => rfl
  case code x => cases x <;> cases index

def graph (s : Signature) (text : String) := readGraph s.header text

private def row (line : String) : Option Row := do
  let [tag,c,e,t,l,r,u] := line.splitOn " " | failure
  let rule ← match tag with
    | "goal" => some Rule.goal
    | "mref" => some .mref
    | "mall" => some .mall
    | "mbind" => some .mbind
    | "mintro" => some .mintro
    | "minst" => some .minst
    | "num" => some .num
    | "nadd" => some .nadd
    | "nmul" => some .nmul
    | "atom" => some .atom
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
    | "handler" => some .handler
    | "cases" => some .cases
    | _ => none
  return ⟨rule, ← number c, ← number e, ← number t, ← number l, ← number r, ← number u⟩

-- At this layer references are numbers only. IndexEvents resolves
-- them after the framing and traversal checks below.
def readRows (text : String) : Option (List Row) := do
  let lines ← tableBody "NO-EVENTS-2" text 4194304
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

-- Each rank has its own namespace. Opening a quantifier discharges
-- one occurrence of the corresponding sort and preserves the others.
private structure Depth where
  types : Nat := 0
  naturals : Nat := 0
  motives : Nat := 0

private structure Shape where
  size : Nat := 0
  height : Nat := 0
  needed : Depth := {}

private def Shape.fits (x : Shape) (d : Depth) : Bool :=
  x.size > 0 && x.needed.types ≤ d.types && x.needed.naturals ≤ d.naturals &&
    x.needed.motives ≤ d.motives

private def combine (l r : Shape) (sum : Bool) : Shape :=
  ⟨l.size + r.size + (if sum then 4 else 1),
    max l.height r.height + (if sum then 3 else 1),
    ⟨max l.needed.types r.needed.types, max l.needed.naturals r.needed.naturals,
      max l.needed.motives r.needed.motives⟩⟩

-- Check framing, producer order, scope depth and the size of each shape.
-- IndexEvents checks typed references against the public graph.
private def checkOrder (input : List Row) : Option Unit := do
  let mut rows : Array Row := #[]
  let mut schedule := #[]
  let mut shared : Std.HashSet Row := ∅
  let mut pending := 0
  let mut synthesizes := #[false]
  let mut shapes : Array Shape := #[{}]
  let mut depths : Array Depth := #[{}]
  let mut goal := 0
  for r in input do
    let depth ← depths[r.env]?
    let mut extended := depth
    let mut shape : Shape := {}
    let mut infer := false
    let mut reusable := false
    let mut deps := []
    match r.rule with
    | .goal =>
      guard (goal = 0 ∧ r.code+r.env+r.left+r.right+r.uses = 0)
      goal := rows.size+1
      deps := [r.ty]
    | .atom | .nlit =>
      guard (r.env + r.ty + r.left + r.right + r.uses = 0)
      shape := ⟨1,1,{}⟩
      reusable := true
    | .tvar | .nvar =>
      guard (r.code + r.env + r.ty + r.right + r.uses = 0)
      let d : Depth := if r.rule == .tvar then {types := r.left+1} else {naturals := r.left+1}
      shape := ⟨1,1,d⟩
      reusable := true
    | .mref =>
      guard (r.code + r.env + r.ty + r.uses = 0)
      let t ← shapes[r.right]?
      guard (t.size > 0)
      shape := ⟨t.size+1,t.height+1,{ t.needed with motives := r.left+1 }⟩
      deps := [r.right]
      reusable := true
    | .npi | .all | .mall =>
      guard (r.code + r.env + r.right + r.uses = 0)
      let t ← shapes[r.left]?
      guard (t.size > 0)
      if r.rule != .npi then guard (r.ty = 0)
      let d := t.needed
      let need := match r.rule with
        | .npi => { d with naturals := d.naturals-1 }
        | .mall => { d with motives := d.motives-1 }
        | _ => { d with types := d.types-1 }
      shape := ⟨t.size+1,t.height+1,need⟩
      deps := [r.left]
      reusable := true
    | .arrow | .both | .sum | .nadd | .nmul | .fiber =>
      guard (r.env + r.uses = 0)
      if r.rule != .fiber then guard (r.code = 0)
      if r.rule != .arrow then guard (r.ty = 0)
      shape := combine (← shapes[r.left]?) (← shapes[r.right]?) (r.rule == .sum)
      deps := if r.rule == .fiber && r.left == 0 then [r.right] else [r.left,r.right]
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
    | .tbind | .nbind | .mbind =>
      guard (r.left + r.uses = 0 ∧ depth.types + depth.naturals + depth.motives < 256)
      if r.rule != .nbind then guard (r.right = 0)
      extended := match r.rule with
        | .nbind => { depth with naturals := depth.naturals+1 }
        | .mbind => { depth with motives := depth.motives+1 }
        | _ => { depth with types := depth.types+1 }
    | .narg =>
      guard ((← shapes[r.left]?).fits depth)
      deps := [r.left] ++ (if r.uses == 0 then [] else [r.uses])
    | .var =>
      guard (r.right = 0)
      deps := [r.ty] ++ (if r.uses == 0 then [] else [r.uses])
      infer := true
    | .global | .num =>
      guard (r.left + r.right + r.uses = 0)
      deps := [r.ty]
      infer := true
    | .lam | .intro | .nintro | .mintro =>
      let b ← atRow rows r.left
      let required := match r.rule with
        | .intro => Rule.tbind
        | .nintro => .nbind
        | .mintro => .mbind
        | _ => .bind
      guard (b.rule == required)
      guard (b.code = r.code ∧ b.env = r.env ∧ b.ty = r.ty)
      deps := [r.left,r.right]
    | .inst | .minst =>
      let inside := if r.rule == .minst then { depth with naturals := depth.naturals+1 }
        else depth
      guard ((← synthesizes[r.left]?) && (← shapes[r.right]?).fits inside)
      deps := [r.left,r.right,r.ty]
      infer := true
    | .app | .napp | .cases =>
      let l ← atRow rows r.left
      let a ← atRow rows r.right
      guard (← synthesizes[r.left]?)
      if r.rule == .cases then
        guard (a.rule == .arms && a.code == r.code && a.env == r.env && a.ty == r.ty)
      let natural := r.rule == .app && (← atRow rows l.ty).rule == .npi
      let typed := if natural then [r.left,a.ty,r.right,r.ty]
        else if r.rule == .napp then [r.left,r.right,r.ty] else [r.left,r.right]
      deps := typed ++ (← merged rows pending l.uses a.uses r.uses)
      pending := 0
      infer := r.rule != .cases
    | .handler =>
      guard (r.right = 0)
      deps := [r.ty,r.left]
    | .arms =>
      deps := [r.left,r.right]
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
  guard (goal > 0 ∧ pending = 0 ∧ postorder schedule [goal,rows.size])

def canonical (rs : List Row) := (checkOrder rs).isSome

def events (text : String) : Option (List Row) := do
  let rs ← readRows text
  guard (canonical rs)
  return rs

theorem events_iff {text rs} :
    events text = some rs ↔ readRows text = some rs ∧ canonical rs = true := by
  simp [events, guard, Option.bind_eq_some_iff]

#print axioms read_global_iff
#print axioms index_code
#print axioms core_slot
#print axioms index_var
#print axioms index_lit
#print axioms literal_code
#print axioms events_iff
end No.EventText
