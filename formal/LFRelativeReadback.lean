import LFRelativeTape
import LFRelativeVisibility
import LFRelativeLex

/- Print a single decoded LF caller. Preserve each explicit operand,
   including the exact lambda structure and the widening operator. -/
namespace No.LFRelative
set_option autoImplicit false
open Explicit (Raw)

namespace Readback

inductive Surface where
  | name (n : String)
  | lam (n : String) (body : Surface)
  | app (hidden : Bool) (fn arg : Surface)
  deriving DecidableEq, Repr

def Surface.atomic : Surface → Bool
  | .name _ => true
  | _ => false

def Surface.lambda : Surface → Bool
  | .lam .. => true
  | _ => false

def Surface.valid : Surface → Prop
  | .name n => LFSyntax.identifier n = true
  | .lam n body => LFSyntax.identifier n = true ∧ body.valid
  | .app _ f x => f.lambda = false ∧ f.valid ∧ x.valid

-- The function part of each application is already a spine. Only
-- arguments need parentheses. One arrow closes each run of lambdas.
def Surface.emit : Surface → List String → List String
  | .name n, tail => n::tail
  | .lam n body, tail =>
    n :: (if body.lambda then emit body tail else "=>" :: emit body tail)
  | .app hidden f x, tail =>
    emit f (if hidden then "{" :: emit x ("}"::tail)
      else if x.atomic then emit x tail else "(" :: emit x (")"::tail))

def Surface.tokens (t : Surface) := t.emit []

structure Global where
  name : String
  head : Raw
  form : Shape

-- nat is the only primitive with its own raw constructor. The other
-- entries are numbered in the order of their atom keys.
def globals (s : Source) : Option (Array Global) := do
  let rows ← s.symbols.mapM fun (name,sym) => do
    let form ← shape sym.ty sym.binders
    return Global.mk name sym.head form
  return rows.toArray

def reference (rows : Array Global) (ctx : List Shape) :
    Raw → Option (String × Shape)
  | .var i => return (binder (ctx.length-1-i),← ctx[i]?)
  | .nat => return ("nat",.rigid)
  | .atom i => do
    let g ← rows[i+1]?
    guard (g.head = .atom i)
    return (g.name,g.form)
  | _ => none

-- With no written operands left, a rigid result bounds the number
-- of remaining products. Inserting an implicit would leave too few.
def compatible : Option Shape → Shape → Bool
  | some (.pi false _ expected),.pi true _ actual =>
    actual.fixed && decide (actual.arity ≤ expected.arity)
  | some .leaf,.pi true .. | some .rigid,.pi true .. => false
  | _,_ => true

structure Part where
  expr : Surface
  form : Shape
  left : Nat

def finish (want : Option Shape) (expr : Surface) (form : Shape) (left : Nat) : Option Part :=
  if compatible want form then some ⟨expr,form,left⟩ else none

-- The same node allowance is threaded through left and right subterms.
def spell (rows : Array Global) : Nat → Nat → List Shape → Option Shape → Raw → Option Part
  | 0,_,_,_,_ | _,0,_,_,_ => none
  | depth+1,n+1,ctx,want,.lam body => do
    let some (.pi hidden dom cod) := want | failure
    let b ← spell rows depth n (dom::ctx) (some cod) body
    return ⟨.lam (binder ctx.length) b.expr,.pi hidden dom cod,b.left⟩
  | depth+1,n+1,ctx,want,.app f x => do
    let a ← spell rows depth n ctx none f
    let .pi hidden dom cod := a.form | failure
    let b ← spell rows depth a.left ctx (some dom) x
    finish want (.app hidden a.expr b.expr) cod b.left
  | _+1,n+1,ctx,want,t => do
    let (name,form) ← reference rows ctx t
    finish want (.name name) form n

def render (s : Source) (term : Raw) : Option String := do
  let rows ← globals s
  let goal ← goalShape s
  let p ← spell rows 256 32768 [] (some goal) term
  let ts := s.name :: "=" :: p.expr.tokens
  guard ((ts.map String.utf8ByteSize).sum + ts.length + 1 ≤ 262144)
  return text ts ++ "\n"

end Readback

variable {source path : String}

def Target.display (t : Target source path) (words : List Nat) : Option String :=
  (t.read words).bind (Readback.render t.s)

def Target.render (t : Target source path) (words : List Nat) : Option String :=
  if Record.check t.tape words then t.display words else none

#print axioms Readback.spell
#print axioms Target.display
#print axioms Target.render
end No.LFRelative
