import CoreCaller
import LFRelativeVisibility

/- Core and indexed callers use the header's object slots. The syntax
   reader resolves names afresh, without the plan or its chosen record. -/
namespace No.LFProducer
set_option autoImplicit false
open Explicit (Raw)
open EventText (Form Header objectKey)
open LFRelative.Readback (binder)

private def printable : Form → Bool
  | .atom _ | .bound _ | .head _ => true
  | .all _ b | .implicitNat b | .natArg b _ => printable b
  | .both a b | .arr _ _ a b | .tyArg a b => printable a && printable b
  | .allMotive .. | .motive .. | .neg _ => false

def IndexedCaller.supportedHeader (h : Header) : Bool :=
  h.data.isEmpty && printable h.target && h.objects.all (printable ∘ Prod.snd)

private structure Scope where
  indexed : Bool
  globals : Std.HashMap String Nat
  atoms : Std.HashMap String Nat
  reserved : Std.HashSet String

private def scope (indexed : Bool) (h : Header) : Option Scope := do
  guard (LFSyntax.constantName h.name && h.objects.length ≤ 4096)
  let mut reserved := Std.HashSet.ofList (h.name :: h.families.map Prod.fst)
  let mut atoms := ∅
  -- Two builtin type slots precede the bounded source declarations.
  if indexed then
    guard (h.atoms.length ≤ 4098 && h.atoms.take 2 == ["nat","int"])
  for (x,i) in h.atoms.zipIdx do
    if indexed then
      guard (!reserved.contains x && (i < 2 || LFSyntax.constantName x))
      atoms := Std.HashMap.insert atoms x (3*i)
    reserved := reserved.insert x
  let mut globals : Std.HashMap String Nat := {}
  for (x,_) in h.objects do
    guard (LFSyntax.constantName x && !reserved.contains x && !globals.contains x)
    globals := globals.insert x (objectKey globals.size)
  return ⟨indexed,globals,atoms,reserved⟩

-- Read and write each application mark in function-then-argument order.
-- The reader does not insert missing arguments or consult a chosen record.
private structure Input where
  arithmetic : Bool := false
  left : Nat := 32768
  marks : List Bool := []

private abbrev Reader := StateT Input Option
private abbrev Parsed := Raw × Nat × List String

-- Parentheses contribute to syntax nesting. Applications and grouped
-- lambdas also count against the height and occurrence limits of the AST.
private def node (t : Raw) (height : Nat) (tail : List String) (cost := 1) : Reader Parsed := do
  let st ← get
  guard (height ≤ 256 ∧ cost ≤ st.left)
  set {st with left := st.left-cost}
  return (t,height,tail)

private def operand (s : Scope) (locals : List String)
    (nested : Bool → List String → Reader Parsed) : List String → Reader Parsed
  | "(" :: ts => do
    let (t,h,")" :: tail) ← nested false ts | failure
    return (t,h,tail)
  | "<" :: ts => do
    let (l,i,"," :: more) ← nested false ts | failure
    let (r,j,">" :: tail) ← nested false more | failure
    node (.pair l r) (max i j + 1) tail
  | x :: ts => do
    if x == "fst" || x == "snd" then
      let (t,h,tail) ← nested true ts
      node (.proj (x == "fst") t) (h+1) tail
    else if let some i := locals.idxOf? x then
      node (.var i) 1 ts
    else if let some k := s.globals[x]? then
      node (.atom k) 1 ts
    else if let some k := s.atoms[x]? then
      node (.atom k) 1 ts
    else
      guard s.indexed
      if x == "add" || x == "mul" then
        modify fun st => {st with arithmetic := true}
        node (if x == "add" then .add else .mul) 1 ts
      else
        guard (x.utf8ByteSize ≤ 78)
        let some n := x.toNat? | failure
        guard (x == toString n && n < 2^256)
        node (.num n) 1 ts
  | [] => failure

private def expression (s : Scope) : Nat → List String → Bool → List String → Reader Parsed
  | 0,_,_,_ => failure
  | n+1,locals,single,ts => do
    let atom := operand s locals (expression s n locals)
    if single then return ← atom ts
    let some ts := LFSyntax.lambdaBody ts | failure
    if let (xs,"=>" :: rest) := ts.span LFSyntax.identifier then
      guard (!xs.isEmpty && locals.length + xs.length < 256)
      let mut ctx := locals
      for x in xs do
        guard (x.front.isUpper || LFSyntax.constantName x)
        guard (!ctx.contains x && !s.globals.contains x && !s.reserved.contains x)
        ctx := x :: ctx
      let (t,h,tail) ← expression s n ctx false rest
      return ← node (xs.foldr (fun _ v => Raw.lam v) t) (h + xs.length) tail xs.length
    let (term,h,rest) ← atom ts
    let mut current := (term,h,rest)
    for _ in [:256] do
      let (f,d,tail) := current
      match tail with
      | "}" :: _ | ")" :: _ | "," :: _ | ">" :: _ | ";" :: _ => return current
      | "{" :: args =>
        modify fun st => {st with marks := true :: st.marks}
        let (a,e,"}" :: more) ← expression s n locals false args | failure
        current ← node (.app f a) (max d e + 1) more
      | _ =>
        modify fun st => {st with marks := false :: st.marks}
        let (a,e,more) ← atom tail
        current ← node (.app f a) (max d e + 1) more
    failure

private structure Output where
  text : String
  left : Nat := 32768
  marks : List Bool := []

private abbrev Writer := StateT Output Option

private def emit (word : String) : Writer Unit := do
  let out ← get
  guard (out.text.utf8ByteSize + word.utf8ByteSize ≤ 262144)
  set {out with text := out.text ++ word}

private inductive Position where
  | top | fn | arg

-- Read only the outer constructor. No substitution is needed to follow
-- fixed products. A bound type never licenses another application.
private def product (indexed : Bool) (ty : Option Form) :
    Option (Bool × Option Form × Option Form) :=
  if !indexed then some (false,none,none)
  else match ty with
  | some (.arr _ _ a b) => some (false,some a,some b)
  | some (.all hidden b) => some (hidden,none,some b)
  | some (.implicitNat b) => some (true,some (.atom 0),some b)
  | _ => none

private def sides (indexed : Bool) (ty : Option Form) : Option (Option Form × Option Form) :=
  if !indexed then some (none,none)
  else match ty with
  | some (.both a b) => some (some a,some b)
  | _ => none

-- Rust reserves the products still demanded by the expected type
-- before inserting trailing implicit arguments. Only a rigid head
-- guarantees that specializing the supplied prefix cannot reveal
-- additional products in the result.
private def rigid : Form → Bool
  | .atom _ | .head _ => true
  | .natArg f _ | .tyArg f _ => rigid f
  | _ => false

private def shape : Form → Nat × Bool
  | .arr _ _ _ b | .all _ b | .implicitNat b =>
    let (n,fixed) := shape b
    (n+1,fixed)
  | t => (0,rigid t)

private def reserved (actual : Form) (want : Option Form) : Bool :=
  match want with
  | none => false
  | some w =>
    let (n,fixed) := shape actual
    fixed && n == (shape w).1

private def stops (actual want : Option Form) : Bool :=
  match actual,want with
  | some (.all true _), some (.all true _) | some (.implicitNat _), some (.implicitNat _) => true
  | some (t@(.all true _)), _ | some (t@(.implicitNat _)), _ => reserved t want
  | _,_ => true

-- Share both budgets between children and charge a repeated occurrence
-- before descending into it, even if the input has shared subtrees.
private def write (indexed : Bool) (objects : Array (String × Form)) (atoms : Array String) :
    Nat → List (Option Form) → Option Form → Position → Raw → Writer (Option Form)
  | 0,_,_,_,_ => failure
  | n+1,locals,want,pos,t => do
    let depth := locals.length
    let child := write indexed objects atoms n
    let out ← get
    guard (0 < out.left)
    set {out with left := out.left-1}
    let parens := match pos,t with
      | .fn,.proj .. | .arg,.proj .. | .arg,.app .. | .fn,.lam .. | .arg,.lam .. => true
      | _,_ => false
    if parens then emit "("
    let actual ← match t with
      | .var i => do
        let some a := locals[i]? | failure
        emit (binder (depth-1-i))
        pure a
      | .atom k => do
        if indexed && k == 3*(k/3) then
          let some name := atoms[k/3]? | failure
          emit name
          pure none
        else
          guard (k = objectKey (k/3))
          let some (name,a) := objects[k/3]? | failure
          emit name
          pure (some a)
      | .num i => do
        guard (indexed && i < 2^256)
        emit (toString i)
        pure (some (.atom 0))
      | .add | .mul => do
        guard indexed
        emit (if t = .add then "add" else "mul")
        pure (some (.arr false .one (.atom 0) (.arr false .one (.atom 0) (.atom 0))))
      | .lam body => do
        let some (_,a,b) := product indexed want | failure
        emit (binder depth)
        emit (match body with | .lam _ => " " | _ => " => ")
        let _ ← child (a::locals) b .top body
        pure want
      | .app f a => do
        let fn ← child locals none .fn f
        let some (hidden,dom,cod) := product indexed fn | failure
        modify fun st => {st with marks := hidden :: st.marks}
        emit (if hidden then " {" else " ")
        let operand ← child locals dom (if hidden then .top else .arg) a
        -- Only a type parameter takes a variable or declaration
        -- of kind type. It never consumes an ordinary object slot.
        if indexed then guard (operand.isNone == dom.isNone)
        if hidden then emit "}"
        pure cod
      | .pair l r => do
        let some (a,b) := sides indexed want | failure
        emit "<"
        let _ ← child locals a .top l
        emit ", "
        let _ ← child locals b .top r
        emit ">"
        pure want
      | .proj left x => do
        emit (if left then "fst " else "snd ")
        let pair ← child locals none .arg x
        let some (a,b) := sides indexed pair | failure
        pure (if left then a else b)
      | _ => failure
    if parens then emit ")"
    if indexed then
      match pos with
      | .fn => pure ()
      | _ => guard ((actual.isSome || want.isNone) && stops actual want)
    return actual

private def printTerm (indexed : Bool) (h : Header) (t : Raw) : Option Output := do
  guard (h.objects.length ≤ 4096 && (!indexed || h.atoms.length ≤ 4098))
  let program : Writer Unit := do
    emit " = "
    let atoms := if indexed then h.atoms.toArray else #[]
    let _ ← write indexed h.objects.toArray atoms 256 [] (some h.target) .top t
    emit "\n"
  let (_,result) ← program.run {text := h.name}
  return result

-- Only inspect maximal arithmetic expressions, after the caller has
-- passed both tree bounds. Check every closed intermediate, even
-- beneath an open operation or a multiplication by zero.
private def indices : Raw → Bool
  | t@(.app (.app .add _) _) | t@(.app (.app .mul _) _) =>
    ((EventText.parseIndex t).bind IndexEvents.arithmetic).isSome
  | .add | .mul => false
  | .app f a | .pair f a => indices f && indices a
  | .lam b | .proj _ b => indices b
  | _ => true

private def read (indexed : Bool) (h : Header) (out : String) : Option Raw := do
  guard (out.utf8ByteSize ≤ 262144)
  let goal :: "=" :: ts := LFSyntax.tokensWith (LFSyntax.Lexer.marks ++ "<>") out | failure
  guard (goal == h.name)
  guard (if indexed then IndexedCaller.supportedHeader h else CoreCaller.visibleHeader h)
  let s ← scope indexed h
  -- One delimiter layer per printed projection in addition to the node.
  let ((t,_,[";"]),st) ← (expression s 512 [] false ts).run {} | failure
  if indexed then
    if st.arithmetic then guard (indices t)
    let result ← printTerm true h t
    guard (st.marks == result.marks)
  else guard (!st.marks.contains true)
  return t

private def checked (indexed : Bool) (h : Header) (t : Raw) : Option String := do
  let result ← printTerm indexed h t
  guard (read indexed h result.text = some t ∧ result.text.utf8ByteSize ≤ 262144)
  return result.text

private theorem checked_ok {indexed : Bool} {h : Header} {t : Raw} {out : String}
    (hit : checked indexed h t = some out) :
    read indexed h out = some t ∧ out.utf8ByteSize ≤ 262144 := by
  simp [checked,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,ok,rfl⟩ := hit
  exact ok

namespace CoreCaller

def readProof (h : Header) (out : String) : Option Raw := read false h out
def render (h : Header) (t : Raw) : Option String := checked false h t

theorem read_render {h : Header} {t : Raw} {out : String} (hit : render h t = some out) :
    readProof h out = some t ∧ out.utf8ByteSize ≤ 262144 := checked_ok hit

#print axioms read_render

#guard (do
  let h ← EventText.header "a : type\nfirst : a & a\nsecond : a & a\n%synth use : (a & a) -> a & a\n"
  let t := Raw.lam (.pair (.proj true (.var 0)) (.proj false (.atom (objectKey 1))))
  guard (readProof h "use = p => <fst p,snd second>" = some t)
  guard (render h t == some "use = X0 => <fst X0, snd second>\n")
  guard (readProof h "use = g x => (fst g) x" =
    some (.lam (.lam (.app (.proj true (.var 1)) (.var 0)))))
  guard (["first => first","p p => p","<first,>","fst","second {a}","missing",
    "<arms>","<arm>","<endcase>","first\nuse = first"].all
      fun t => (readProof h ("use = " ++ t)).isNone)
  guard ((readProof h "other = first").isNone)
  guard ([Raw.var 0,.atom 0,.atom (objectKey 2),.universe].all
      fun t => (render h t).isNone) : Option Unit).isSome

end CoreCaller

namespace IndexedCaller

def readProof (h : Header) (out : String) : Option Raw := read true h out
def render (h : Header) (t : Raw) : Option String := checked true h t

theorem read_render {h : Header} {t : Raw} {out : String} (hit : render h t = some out) :
    readProof h out = some t ∧ out.utf8ByteSize ≤ 262144 := checked_ok hit

#print axioms read_render

-- The ordinary erased natural stays visible. Moving the same pair of
-- braces one position in either direction changes the application.
#guard (do
  let h ← EventText.header ("v : nat -> type -> type\n" ++
    "f : 0 n : nat, {0 a : type}. v n a -o v n a\n" ++
    "%synth use : 0 a : type, 0 n : nat, 1 x : v n a. v n a")
  let lhs := "use = a n x => f "
  let t ← readProof h (lhs ++ "n {a} x")
  guard (render h t == some "use = X0 X1 X2 => f X1 {X0} X2\n")
  guard ((CoreCaller.render h t).isNone)
  guard (["{n} a x","n a {x}","n a x","n {} x","n {{a}} x","n"].all
    fun args => (readProof h (lhs ++ args)).isNone) : Option Unit).isSome

#guard (do
  let h ← EventText.header ("p : nat -> type\n%synth use : 0 n : nat, " ++
    "1 f : (({0 m : nat}. p m -o p m) & p n), 1 x : p n. p n")
  let t ← readProof h "use = n f x => (fst f) {n} x"
  guard (render h t == some "use = X0 X1 X2 => (fst X1) {X0} X2\n")
  guard ((readProof h "use = n f x => (fst f) n x").isNone) : Option Unit).isSome

#guard (do
  let h ← EventText.header ("p : nat -> type\nf : {0 i : nat}. p i\n" ++
    "%synth use : 0 n : nat. p (add n 1)")
  let parse := fun x => readProof h ("use = n => f {" ++ x ++ "}")
  let large := toString (2^256-1 : Nat)
  guard ((parse ("add n " ++ large)).isSome)
  guard (["add","mul n","add n 01","add n " ++ toString (2^256 : Nat),
    "mul 0 (add " ++ large ++ " 1)","add n (mul 2 " ++ large ++ ")"].all
      fun x => (parse x).isNone)
  guard ((readProof h "use = n => f (add n 1)").isNone) : Option Unit).isSome

-- Object and type namespaces are disjoint. An unrecognized family
-- or out-of-range type slot cannot acquire an operand by printing it.
#guard (do
  let h ← EventText.header ("leaf : type\nbox : nat -> type\nx : leaf\n" ++
    "apply : 0 a : type. a -o a\n%synth use : leaf")
  let call := fun arg => Raw.app (.app (.atom (objectKey 1)) arg) (.atom (objectKey 0))
  guard (readProof h "use = apply leaf x" == some (call (.atom 6)))
  guard (["apply x leaf","apply leaf leaf","apply x x","apply {leaf} x",
    "apply box x","apply spare x","leaf"].all fun t => (readProof h ("use = " ++ t)).isNone)
  guard ([7,8,9].all fun k => (render h (call (.atom k))).isNone)
  guard ((EventText.sourceGraph h (call (.atom 9))).isNone)
  guard ((readProof {h with atoms := h.atoms ++ ["leaf"]} "use = apply leaf x").isNone) :
    Option Unit).isSome

end IndexedCaller
end No.LFProducer
