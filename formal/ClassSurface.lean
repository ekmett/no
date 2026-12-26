import ModuleSource

/- Surface terms for class callers. Keep a supplied carrier on its head,
   distinct from an ordinary argument or an inferred carrier. -/
namespace No.ClassSurface
open EventText
set_option autoImplicit false

inductive Term where
  | name (x : String)
  | call (x carrier : String)
  | app (fn arg : Term)
  | pair (left right : Term)
  | lam (x : String) (body : Term)
  deriving BEq, DecidableEq, Repr

private def reference (s : String) :=
  match s.splitOn "::" with
  | [x] => LFSyntax.identifier x
  | [m,x] => LFSyntax.identifier m && LFSyntax.constantName x
  | _ => false

-- Nesting bounds the reader's stack. Track term height separately:
-- a flat application or binder group can also cross the depth limit.
private abbrev Parsed := Term × Nat × List String

private def atom (nested : List String → Option Parsed) : List String → Option Parsed
  | "(" :: ts => do
    let (t,d,")" :: tail) ← nested ts | failure
    return (t,d,tail)
  | "<" :: ts => do
    let (l,i,"," :: more) ← nested ts | failure
    let (r,j,">" :: tail) ← nested more | failure
    return (.pair l r,max i j + 1,tail)
  | x :: tail => do
    guard (reference x)
    return (.name x,1,tail)
  | [] => failure

private def expression : Nat → List String → Option Parsed
  | 0,_ => failure
  | n+1,ts => do
    let ts ← LFSyntax.lambdaBody ts
    if let (xs,"=>" :: rest) := ts.span LFSyntax.identifier then
      guard (!xs.isEmpty && xs.length ≤ n)
      let (body,d,tail) ← expression n rest
      guard (d + xs.length ≤ n+1)
      return (xs.foldr Term.lam body,d + xs.length,tail)
    let operand := atom (expression n)
    let (head,height,rest) ← operand ts
    let mut t := head
    let mut d := height
    let mut tail := rest
    if let (.name x,"{" :: carrier :: "}" :: more) := (head,rest) then
      guard (reference carrier)
      t := .call x carrier
      tail := more
    for _ in [:n+1] do
      match tail with
      | ")" :: _ | "," :: _ | ">" :: _ | ";" :: _ => return (t,d,tail)
      | _ =>
        let (arg,h,more) ← operand tail
        d := max d h + 1
        guard (d ≤ n+1)
        t := .app t arg
        tail := more
    failure

def read (text : String) : Option (String × Term) := do
  let u ← (ModuleSource.parseProof none text).toOption
  guard (u.imports.isEmpty && u.opens.isEmpty)
  let goal :: "=" :: body := u.tokens | failure
  guard (LFSyntax.constantName goal)
  let (t,_,[";"]) ← expression 256 body | failure
  return (goal,t)

-- Charge each fragment before appending it. A shared subtree is
-- charged on every occurrence, without first expanding the whole term.
private def emit (out s : String) : Option String := do
  guard (out.utf8ByteSize + s.utf8ByteSize ≤ ModuleSource.maxBytes)
  return out ++ s

private inductive Position where
  | top | fn | arg

private def render : Nat → Position → String → Term → Option String
  | 0,_,_,_ => failure
  | n+1,pos,out,t => do
    let parens := match pos,t with
      | .top,_ => false
      | _,.lam .. | .arg,.app .. | .arg,.call .. => true
      | _,_ => false
    let out ← if parens then emit out "(" else some out
    let out ← match t with
      | .name x => emit out x
      | .call x a => do emit (← emit (← emit (← emit out x) " {") a) "}"
      | .app f a => do render n .arg (← emit (← render n .fn out f) " ") a
      | .pair l r => do
        let out ← render n .top (← emit out "<") l
        emit (← render n .top (← emit out ", ") r) ">"
      | .lam x body => do render n .top (← emit (← emit out x) " => ") body
    if parens then emit out ")" else some out

def showTerm (goal : String) (t : Term) : Option String := do
  let text ← render 256 .top (← emit goal " = ") t
  let text ← emit text "\n"
  guard (text.utf8ByteSize ≤ ModuleSource.maxBytes ∧ read text = some (goal,t))
  return text

theorem read_show {goal : String} {t : Term} {text : String}
    (hit : showTerm goal t = some text) :
    read text = some (goal,t) ∧ text.utf8ByteSize ≤ 262144 := by
  simp [showTerm,guard,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,_,_,bound,ok⟩ := hit
  exact ⟨ok,bound⟩

#print axioms read_show

#guard read "use = <start,λ x y => next (turn {m::wheel} x) y>" ==
  some ("use",.pair (.name "start") (.lam "x" (.lam "y"
    (.app (.app (.name "next") (.app (.call "turn" "m::wheel") (.name "x"))) (.name "y")))))
#guard showTerm "use" (.app (.name "run") (.call "m::start" "m::wheel")) ==
  some "use = run (m::start {m::wheel})\n"
#guard ["use = m ::start","use = m:: start","use = f x {t}","use = f {t} {u}",
  "use = <x,>","use = λ x","use = x\nother = y","%import m\nuse = m::x"].all
    fun s => (read s).isNone

-- Angle brackets denote two components. The scanner cannot manufacture
-- a layout marker from the spelling of one enclosed word.
#guard (ModuleSource.parse none "use = <x,y>").toOption.isNone
#guard ["<arms>","<arm>","<endcase>","<dedent>","<a,b,c>","m::let","m::f::x"].all
    fun s => (read ("use = " ++ s)).isNone && (showTerm "use" (.name s)).isNone

end No.ClassSurface
