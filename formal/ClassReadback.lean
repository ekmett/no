import ClassReadNames
import ClassSpecialization
import ClassSurface
import LFRelativeVisibility

/- Read back just one checked class caller. Visible carriers are
   explicit. A hidden carrier must be recovered from the precise
   operand of its parent. Dictionaries have no text representation. -/
namespace No.ClassReadback
set_option autoImplicit false
open ClassSurface (Term)
open ClassReadNames (Names)
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target)
open ModuleClassContext (Request request advance)
open ModuleClassHeads (Origin)
open LFRelative.Readback (binder)
open Index (Proof Ty normal)

structure Context where
  header : EventText.Header
  names : Names header
  program : PlanTree.Program header
  catalog : ClassDispatch.Catalog
  hidden : Nat → Bool
  permitted : Origin → Request → Bool
  proof : Option Term

variable {snap : Snapshot}

-- A class refinement has one erased proof per equality, retaining
-- repeated equations and the written product grouping.
def witnesses : Foundation.Samples Nat → Term
  | .leaf .. => .lam "P" (.lam "Z" (.name "Z"))
  | .both l r => .pair (witnesses l) (witnesses r)

def wrap (proof : Option Term) (body : Term) :=
  match proof with
  | none => body
  | some h => .lam "R" (.lam "K" (.app (.app (.name "K") body) h))

def unwrap : Option Term → Term → Option Term
  | none,body => some body
  | some h,.lam "R" (.lam "K" (.app (.app (.name "K") body) proof)) =>
    if proof = h then some body else none
  | _,_ => none

def context (t : Target snap) : Option Context := do
  match t.front with
  | .classes c =>
    let r := c.certificate.registration
    let labels := r.header.atoms.toArray
    let visible := Std.HashSet.ofList c.assembly.visible
    let hidden := fun k => c.contextual && 2 ≤ k && labels[k]?.any (!visible.contains ·)
    return ⟨r.header,← ClassReadNames.unary c,c.program,← r.catalog,
      hidden,ModuleClassContext.permitted c.certificate,none⟩
  | .grouped g =>
    return ⟨g.assembly.bundle.header,← ClassReadNames.grouped g,g.program,
      g.certificate.catalog,fun _ => false,fun _ _ => true,none⟩
  | .mixed m =>
    let a := m.request.assembly
    return ⟨a.bundle.header,← ClassReadNames.ordered a,m.program,
      m.certificate.catalog,fun _ => false,fun _ _ => true,some (witnesses m.request.keys)⟩
  | _ => failure

structure Typed where
  ty : Ty
  term : Proof
  origin : Origin

abbrev Locals := List (String × Ty)

private def action (d : Context) (decls : Array Ty) (n slot k : Nat) (hidden : Bool) :
    Option Typed := do
  let fn ← d.catalog.functions slot
  let x ← ClassSpecialization.specialize d.catalog n slot k (← decls[slot]?)
  let origin := if hidden then Origin.privateCall slot 0 k
    else Origin.visible slot (1 + fn.demands.length)
  return ⟨x.ty,x.term,origin⟩

-- A missing type may only come from the expected result of this
-- particular operand. It cannot be inferred from the provider list.
private def reference (d : Context) (decls : Array Ty) (ctx : Locals) (hint : Option Ty)
    (name : String) : Option Typed := do
  if let some j := ctx.findIdx? (fun entry => entry.1 == name) then
    return ⟨(← ctx[j]?).2,.localVar j,.plain⟩
  let slot ← d.names.objectSlot name
  if slot < d.catalog.first then
    return ⟨← decls[slot]?,.localVar (ctx.length+slot),.plain⟩
  let some (.base (.atom k)) := hint | failure
  guard (d.hidden k)
  action d decls ctx.length slot k true

private def finish (d : Context) (v : Typed) (ty : Ty) (r : Request) : Option Proof := do
  guard (v.ty = ty ∧ d.permitted v.origin r)
  return v.term

-- Only a completed operand can consume its permission. It follows
-- the function spine, never an introduction or a nested argument.
private def infer (d : Context) (decls : Array Ty) (ctx : Locals)
    (want hint : Option Ty) : Term → Option Typed
  | .name label => reference d decls ctx hint label
  | .call label carrier => do
    action d decls ctx.length (← d.names.objectSlot label) (← d.names.atomSlot carrier) false
  | .app f x => do
    let fn ← infer d decls ctx none hint f
    let .arr q a b := fn.ty | failure
    let arg ← infer d decls ctx (some a) (some a) x
    let body ← finish d arg a (request fn.origin)
    return ⟨b,.app q a fn.term body,advance fn.origin⟩
  | .lam name body => do
    let some (.arr q a b) := want | failure
    guard (name = binder ctx.length)
    let inner ← infer d decls ((name,a)::ctx) (some b) none body
    return ⟨.arr q a b,.lam q (← finish d inner b none),.plain⟩
  | .pair l r => do
    let some (.both a b) := want | failure
    let left ← infer d decls ctx (some a) none l
    let right ← infer d decls ctx (some b) none r
    return ⟨.both a b,.pair (← finish d left a none) (← finish d right b none),.plain⟩

def elaborate (d : Context) (term : Term) : Option Proof := do
  let decls := (d.program.declarations.map normal).toArray
  let goal := normal d.program.target
  finish d (← infer d decls [] (some goal) none term) goal none

-- An ordinary unrestricted operand may itself be a variable.
-- Recognize exactly the hidden prefix, never all such operands.
private def dispatch (d : Context) (n : Nat) (e : Proof) : Option Term := do
  let (m,[k],ds) ← ClassDispatch.trace e | failure
  guard (n ≤ m)
  let slot := m-n
  let contract ← d.catalog.functions slot
  guard (contract.arity = 1 ∧ ClassDispatch.expected d.catalog n [k] contract.demands = some ds)
  let head ← d.names.objectName slot
  if d.hidden k then return .name head
  return .call head (← d.names.atomName k)

-- Charge each printed name before joining text, since the same long
-- source name can occur repeatedly within one compact choice tape.
private def leaf (fuel : Nat) (e : Term) : Option (Term × Nat) := do
  let bytes := match e with
    | .name n => n.utf8ByteSize
    | .call n k => n.utf8ByteSize + k.utf8ByteSize
    | _ => 0
  guard (bytes ≤ fuel)
  return (e,fuel-bytes)

private def spell (d : Context) : Nat → Nat → Nat → Proof → Option (Term × Nat)
  | 0,_,_,_ | _,_,0,_ => none
  | depth+1,n,fuel+1,.lam _ body => do
    let (x,rest) ← spell d depth (n+1) fuel body
    return (.lam (binder n) x,rest)
  | depth+1,n,fuel+1,.pair x y => do
    let (l,more) ← spell d depth n fuel x
    let (r,rest) ← spell d depth n more y
    return (.pair l r,rest)
  | depth+1,n,fuel+1,.app q a f x => do
    if let some head := dispatch d n (.app q a f x) then return ← leaf fuel head
    let (fn,more) ← spell d depth n fuel f
    let (arg,rest) ← spell d depth n more x
    return (.app fn arg,rest)
  | _+1,n,fuel+1,.localVar j => do
    if j < n then return ← leaf fuel (.name (binder (n-1-j)))
    guard (j-n < d.catalog.first)
    leaf fuel (.name (← d.names.objectName (j-n)))
  | _,_,_,_ => none

-- Interpretation reads the public source and printed term alone.
-- It receives neither the record nor a graph.
def recover (d : Context) (text : String) : Option (Proof × List Nat) := do
  let (goal,term) ← ClassSurface.read text
  guard (goal = d.names.goal)
  let e ← elaborate d (← unwrap d.proof term)
  return (e,← d.program.tree.inputs e)

def interpret (t : Target snap) (text : String) : Option Proof := do
  return (← recover (← context t) text).1

def render (t : Target snap) (words : List Nat) : Option String := do
  let values ← Record.checkedValues t.program.tape words
  let d ← context t
  let e := d.program.evidence fun i => values[i]?.getD 0
  let (term,_) ← spell d 256 0 262144 e
  let text ← ClassSurface.showTerm d.names.goal (wrap d.proof term)
  guard (recover d text = some (e,words))
  return text

theorem checked {t : Target snap} {words : List Nat} {out : String}
    (hit : render t words = some out) : Record.check t.tape words = true := by
  obtain ⟨_,ready,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,pass,_⟩ := Record.checkedValues_iff.mp ready
  exact t.checked.mpr pass

#print axioms interpret
#print axioms render
#print axioms checked
end No.ClassReadback
