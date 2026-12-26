import ClassNormSyntax
import ClassUnary

/- A closed class equality names its carrier and expected constructor.
   Retain the complete left expression for comparison with the graph.
   Class assembly sees all original members in source order and the
   carrier as the expected type of the caller. -/
namespace No.ClassEqualitySource
set_option autoImplicit false
open EventText
open ModuleAssembly (Scope bind resolve qualifier)
open ModuleClassAssembly (Assembly)
open RefineSource (Expr expression)
open Explicit (Raw)

structure Claim where
  layout : ClassNorm.Layout
  name : String
  carrier : String
  lhs : Expr
  rhs : String
  body : List String
  parsed : expression 257 body =
    some (.app (.app (.app (.name "eq") (.name carrier)) lhs) (.name rhs),[";"])

def Claim.members (p : Claim) := p.layout.members

def Claim.tokens (p : Claim) :=
  ["%use","foundation",";"] ++ p.layout.tokens (["%synth",p.name,":"] ++ p.body)

def Claim.lower (p : Claim) (src : ModuleSource.Source) : ModuleSource.Source :=
  {src with entry := {src.entry with tokens := p.members ++ ["%synth",p.name,":",p.carrier,";"]}}

private def parse (tokens : List String) : Option Claim := do
  let "%use" :: "foundation" :: ";" :: rest := tokens | failure
  let (members,"%synth" :: name :: ":" :: body) := rest.span (· != "%synth") | failure
  let (goal,";" :: after) := body.span (· != ";") | failure
  let body := goal ++ [";"]
  let ⟨(term,[";"]),ok⟩ ← (expression 257 body).attach | failure
  match term with
  | .app (.app (.app (.name "eq") (.name carrier)) lhs) (.name rhs) =>
    return ⟨← ClassNorm.layout members after,name,carrier,lhs,rhs,body,ok⟩
  | _ => failure

def Claim.names (p : Claim) := p.layout.laws.flatMap fun l => [l.motive,l.name]

def Claim.Fresh (p : Claim) (s : Scope) (a : Assembly) : Prop :=
  p.names = [] ∨
    (p.names.length + a.probe.header.objects.length + a.probe.methods.length +
      a.probe.helpers.length + a.probe.instances.length + 3 ≤ 4096 ∧
    p.names.Nodup ∧ ∀ x ∈ p.names, x ∉ p.name :: (Foundation.reserved ++ a.visible ++ s.2.map Prod.snd))

private instance (p : Claim) (s : Scope) (a : Assembly) : Decidable (p.Fresh s a) := by
  let reserved := Std.HashSet.ofList (p.name :: (Foundation.reserved ++ a.visible ++ s.2.map Prod.snd))
  apply decidable_of_iff (p.names = [] ∨
    (p.names.length + a.probe.header.objects.length + a.probe.methods.length +
      a.probe.helpers.length + a.probe.instances.length + 3 ≤ 4096 ∧
      p.names.Nodup ∧ ∀ x ∈ p.names, x ∉ reserved))
  simp [reserved,Claim.Fresh,Std.HashSet.mem_ofList]

structure Request (src : ModuleSource.Source) where
  claim : Claim
  written : src.entry.tokens = claim.tokens
  state : ClassUnary.State
  loaded : ClassUnary.State.Loaded src.files state
  scope : Scope
  bound : bind state.exports src.entry = some scope
  assembly : Assembly
  assembled : ClassUnary.finish state (claim.lower src).entry = some assembly
  authority : RefineSource.Library src claim.members claim.name scope assembly
  fresh : claim.Fresh scope assembly
  atom : Nat
  data : DataBlock
  declared : data ∈ assembly.probe.header.data
  head : data.head = .atom atom
  named : assembly.probe.header.atoms[atom]? = some data.name
  goalName : assembly.probe.header.name = claim.name
  target : assembly.probe.header.target = .atom atom
  resolved : resolve scope (qualifier src.entry) claim.carrier = some data.name
  visible : data.name ∈ assembly.visible
  ctorName : String
  index : Nat
  output : resolve scope (qualifier src.entry) claim.rhs = some ctorName
  exported : ctorName ∈ assembly.visible
  ctor : data.ctors[index]? = some (ctorName,.atom atom)

variable {src : ModuleSource.Source}

def Request.carrier (q : Request src) : Raw := (Form.atom q.atom).dataRaw
def Request.rhs (q : Request src) : Raw := .atom (objectKey (q.data.first + q.index))

def read (src : ModuleSource.Source) : Option (Request src) := do
  let p ← parse src.entry.tokens
  if written : src.entry.tokens = p.tokens then
    let ⟨st,loaded,a,assembled⟩ ← ClassUnary.assemble (p.lower src)
    let ⟨s,bound⟩ ← (bind st.exports src.entry).attach
    if auth : RefineSource.Library src p.members p.name s a ∧ p.Fresh s a then
      let h := a.probe.header
      let lookup := resolve s (qualifier src.entry)
      let name ← lookup p.carrier
      let i ← h.atoms.idxOf? name
      let ⟨d,member⟩ ← (h.data.find? (·.name == name)).attach
      let ⟨y,out⟩ ← (lookup p.rhs).attach
      let j := d.ctors.findIdx (·.1 == y)
      if valid : d.head = .atom i ∧ h.atoms[i]? = some d.name ∧
          h.name = p.name ∧ h.target = .atom i then
        if names : lookup p.carrier = some d.name ∧ d.name ∈ a.visible ∧
            y ∈ a.visible ∧ d.ctors[j]? = some (y,.atom i) then
          return ⟨p,written,st,loaded,s,bound,a,assembled,auth.1,auth.2,i,d,List.mem_of_find?_eq_some member,
            valid.1,valid.2.1,valid.2.2.1,valid.2.2.2,names.1,names.2.1,y,j,out,
            names.2.2.1,names.2.2.2⟩
  failure

-- The original spelling and the two resolved names belong to the
-- same scope. The right operand is the declared object at this slot.
theorem Request.origin (q : Request src) :
    ModuleAssembly.Allowed q.state.exports src.entry q.claim.carrier q.data.name ∧
    ModuleAssembly.Allowed q.state.exports src.entry q.claim.rhs q.ctorName ∧
    q.assembly.probe.header.objects[q.data.first+q.index]? = some (q.ctorName,.atom q.atom) ∧
    q.assembly.probe.header.target.dataRaw = q.carrier :=
  ⟨ModuleAssembly.resolved q.bound q.resolved,ModuleAssembly.resolved q.bound q.output,
    (q.assembly.probe.header.history.slots _ q.declared).ctorAt q.ctor,by rw [q.target]; rfl⟩

#print axioms Request.origin
#print axioms read
end No.ClassEqualitySource
