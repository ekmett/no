import ModuleClassBundle

/- Keep the original single-class registration for closed equality
   goals. When data and instances are interleaved, parse declarations
   in their actual scopes before projecting the unary class rows. -/
namespace No.EventText.ClassUnary
set_option autoImplicit false
open ModuleClassAssembly (Assembly Provider)
open Classes (ClassDecl Helper Probe Instance)
open Classes.Grouped (Decl checkedDictionary)

abbrev Row := Option String × Decl

def helper (owner : Option String) (d : ClassDecl) : Row → Option Helper
  | (unit,.helperRow g) => do
    guard (unit = owner ∧ g.owners = [d.name])
    return g.helper
  | _ => none

-- Use the generated constructor slot of the final registration for
-- both computations. Only the ordinary data prefix is allowed to vary.
def provide (h : Header) (d : ClassDecl) : Row → Option Provider
  | (unit,.instanceRow p) => do
    guard (p.owner = d.name)
    let _ ← checkedDictionary (.head h.families.length) h.objects.length h d p
    return ⟨unit,p.inst⟩
  | _ => none

private def isHelper : Row → Bool
  | (_,.helperRow _) => true
  | _ => false

-- Consume the entire non-data stream. The unary registration has
-- one class, its own helpers, then the providers in source order.
def project (h : Header) (rows : List Row) : Option (Probe × List Provider) := do
  let (owner,.operation d) :: rest := rows | failure
  guard d.helpers.isEmpty
  let helpers ← (rest.takeWhile isHelper).mapM (helper owner d)
  let providers ← (rest.dropWhile isHelper).mapM (provide h d)
  let instances := providers.map Provider.inst
  guard (!instances.isEmpty ∧ (instances.map Instance.carrier).Nodup)
  return (⟨h,d.name,d.param,d.methods,helpers,instances⟩,providers)

open ModuleClassAssembly.Grouped (tagged)

def ordered (st : ModuleClassAssembly.Grouped.State) (u : ModuleSource.Unit) :
    Option Assembly := do
  guard u.owner.isNone
  let scope ← ModuleAssembly.bind st.exports u
  let file ← ModuleClassAssembly.Grouped.read st u scope
  let some (name,goal) := file.target | failure
  let rows := st.reversed.reverse ++ tagged u.owner file
  let (p,providers) ← project (file.prior.header name goal) rows
  let visible := ["nat","int","add","mul"] ++
    (file.names.erase name).toList ++ scope.1.map ModuleAssembly.qualify
  return ⟨p,visible,providers,u.imports⟩

inductive State where
  | original (state : ModuleClassAssembly.State)
  | ordered (state : ModuleClassAssembly.Grouped.State)

def State.exports : State → ModuleAssembly.Exports
  | .original s => s.exports
  | .ordered s => s.exports

def State.Loaded (files : List ModuleSource.Unit) : State → Prop
  | .original st => files.foldlM ModuleClassAssembly.install {} = some st
  | .ordered st => files.foldlM ModuleClassAssembly.Grouped.install {} = some st

def finish : State → ModuleSource.Unit → Option Assembly
  | .original st => ModuleClassAssembly.finish st
  | .ordered st => ordered st

structure Registration (src : ModuleSource.Source) where
  state : State
  loaded : State.Loaded src.files state
  assembly : Assembly
  assembled : finish state src.entry = some assembly

-- Select on source assembly alone. Later checks, including earlier
-- normalization groups, cannot retry with another import state.
def assemble (src : ModuleSource.Source) : Option (Registration src) := do
  if let some ⟨st,loaded⟩ := (src.files.foldlM ModuleClassAssembly.install
      ({} : ModuleClassAssembly.State)).attach then
    if let some ⟨a,done⟩ := (ModuleClassAssembly.finish st src.entry).attach then
      return ⟨.original st,loaded,a,done⟩
  let ⟨st,loaded⟩ ← (src.files.foldlM ModuleClassAssembly.Grouped.install
    ({} : ModuleClassAssembly.Grouped.State)).attach
  let ⟨a,done⟩ ← (ordered st src.entry).attach
  return ⟨.ordered st,loaded,a,done⟩

theorem original {src a} (prior : ModuleClassAssembly.assemble src = some a) :
    ∃ r, assemble src = some r ∧ r.assembly = a := by
  obtain ⟨st,loaded,done⟩ := Option.bind_eq_some_iff.mp prior
  have attached {α : Type} {m : Option α} {x} (hit : m = some x) :
      m.attach = some ⟨x,hit⟩ := Option.attach_eq_some_iff.mpr hit
  simp only [assemble,attached loaded,attached done]
  exact ⟨_,rfl,rfl⟩

#print axioms project
#print axioms assemble
#print axioms original
end No.EventText.ClassUnary
