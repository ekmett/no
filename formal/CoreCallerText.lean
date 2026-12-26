import CoreCaller
import LFRelativeVisibility

/- Visible ordinary callers use the header's object slots. The syntax
   reader resolves names afresh, without the plan or its chosen record. -/
namespace No.LFProducer.CoreCaller
set_option autoImplicit false
open Explicit (Raw)
open EventText (Header objectKey)
open LFRelative.Readback (binder)

private structure Scope where
  globals : Std.HashMap String Nat
  reserved : Std.HashSet String

private def scope (h : Header) : Option Scope := do
  guard (visibleHeader h && LFSyntax.constantName h.name && h.objects.length ≤ 4096)
  let reserved := Std.HashSet.ofList (h.name :: h.atoms ++ h.families.map Prod.fst)
  let mut globals : Std.HashMap String Nat := {}
  for (x,_) in h.objects do
    guard (LFSyntax.constantName x && !reserved.contains x && !globals.contains x)
    globals := globals.insert x (objectKey globals.size)
  return ⟨globals,reserved⟩

private abbrev Reader := StateT Nat Option
private abbrev Parsed := Raw × Nat × List String

-- Parentheses contribute to syntax nesting. Applications and grouped
-- lambdas also count against the height and occurrence limits of the AST.
private def node (t : Raw) (height : Nat) (tail : List String) (cost := 1) : Reader Parsed := do
  let left ← get
  guard (height ≤ 256 ∧ cost ≤ left)
  set (left-cost)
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
    else
      let some k := s.globals[x]? | failure
      node (.atom k) 1 ts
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
      | ")" :: _ | "," :: _ | ">" :: _ | ";" :: _ => return current
      | _ =>
        let (a,e,more) ← atom tail
        current ← node (.app f a) (max d e + 1) more
    failure

def readProof (h : Header) (out : String) : Option Raw := do
  guard (out.utf8ByteSize ≤ 262144)
  let goal :: "=" :: ts := LFSyntax.tokensWith (LFSyntax.Lexer.marks ++ "<>") out | failure
  guard (goal == h.name)
  let s ← scope h
  -- One delimiter layer per printed projection in addition to the node.
  let ((t,_,[";"]),_) ← (expression s 512 [] false ts).run 32768 | failure
  return t

private structure Output where
  text : String
  left : Nat := 32768

private abbrev Writer := StateT Output Option

private def emit (word : String) : Writer Unit := do
  let out ← get
  guard (out.text.utf8ByteSize + word.utf8ByteSize ≤ 262144)
  set {out with text := out.text ++ word}

private inductive Position where
  | top | fn | arg

-- Share both budgets between children and charge a repeated occurrence
-- before descending into it, even if the input has shared subtrees.
private def write (names : Array String) : Nat → Nat → Position → Raw → Writer Unit
  | 0,_,_,_ => failure
  | n+1,depth,pos,t => do
    let out ← get
    guard (0 < out.left)
    set {out with left := out.left-1}
    let parens := match pos,t with
      | .fn,.proj .. | .arg,.proj .. | .arg,.app .. | .fn,.lam .. | .arg,.lam .. => true
      | _,_ => false
    if parens then emit "("
    match t with
    | .var i =>
      guard (i < depth)
      emit (binder (depth-1-i))
    | .atom k =>
      guard (k = objectKey (k/3))
      let some name := names[k/3]? | failure
      emit name
    | .lam body =>
      emit (binder depth)
      emit (match body with | .lam _ => " " | _ => " => ")
      write names n (depth+1) .top body
    | .app f a =>
      write names n depth .fn f
      emit " "
      write names n depth .arg a
    | .pair l r =>
      emit "<"
      write names n depth .top l
      emit ", "
      write names n depth .top r
      emit ">"
    | .proj left x =>
      emit (if left then "fst " else "snd ")
      write names n depth .arg x
    | _ => failure
    if parens then emit ")"

def render (h : Header) (t : Raw) : Option String := do
  guard (h.objects.length ≤ 4096)
  let program : Writer Unit := do
    emit " = "
    write (h.objects.map Prod.fst).toArray 256 0 .top t
    emit "\n"
  let (_,result) ← program.run {text := h.name}
  guard (readProof h result.text = some t ∧ result.text.utf8ByteSize ≤ 262144)
  return result.text

theorem read_render {h : Header} {t : Raw} {out : String} (hit : render h t = some out) :
    readProof h out = some t ∧ out.utf8ByteSize ≤ 262144 := by
  simp [render,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,ok,rfl⟩ := hit
  exact ok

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

end No.LFProducer.CoreCaller
