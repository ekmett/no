import ClosedDispatch
import ClassBundleSound
import ClosedDerivation
import ModuleClosedSound
import ModuleClassClosedSound
import RefinementTyping
import ClassEqualityTyping

namespace No.EventText.ClosedDispatch
set_option autoImplicit false
open IndexEvents (Statement Program ClosedJudgment)

theorem grouped_origin {input : Input} {req : Classes.Grouped.Request}
    (route : select input = .grouped req) : input = .inl req.code := by
  cases input with
  | inr src => simp [select,foundation] at route; split at route <;> split at route <;> contradiction
  | inl code =>
    simp only [select] at route
    split at route
    · split at route
      · unfold foundation at route
        split at route <;> contradiction
      · contradiction
    split at route
    · split at route
      · next hit =>
          cases route
          simp only [Classes.Grouped.request,Option.bind_eq_bind,Option.bind_eq_some_iff,
            Option.pure_def,Option.some.injEq] at hit
          obtain ⟨_,_,rfl⟩ := hit
          rfl
      · contradiction
    · contradiction

-- Keep the graph and the loader result fixed while exposing the same
-- annotated program in each certificate. For refinement the indexed
-- program is the action. For equality it is the actual left operand.
-- TypedGraph checks the corresponding enclosing goal and proof.
inductive Accepted (input : Input) (dag : String) :
    Header → (s : Statement) → Program s → Prop where
  | grouped {req : Classes.Grouped.Request} (route : select input = .grouped req)
      (origin : input = .inl req.code) (c : Classes.Grouped.Certificate req dag) :
      Accepted input dag c.bundle.header c.view.state c.view.checked.caller
  | definitions {code : String} (route : select input = .file code)
      (c : DefinitionChain.Certificate code dag) :
      Accepted input dag c.header c.state c.caller
  | classes {code : String} (route : select input = .file code)
      (prior : DefinitionChain.check code dag = none) (c : Classes.Certificate code dag) :
      Accepted input dag c.registration.header c.verified.state c.verified.checked.caller
  | moduleDefinitions {src : ModuleSource.Source} {a : ModuleAssembly.Assembly}
      {body : Explicit.Raw} (route : select input = .definitions src)
      (built : ModuleAssembly.assemble src = some a) (c : DefinitionChain.HeaderCertificate dag)
      (header : c.header = a.header) (defs : c.defs = a.defs)
      (expanded : c.state.graph.expand 256 c.state.graph.root = some body)
      (scope : ModuleClosed.Scoped a c.state.graph body) :
      Accepted input dag c.header c.state c.caller
  | moduleClasses {src : ModuleSource.Source} {a : ModuleClassAssembly.Assembly}
      {body : Explicit.Raw} (route : select input = .classes src)
      (built : ModuleClassAssembly.assemble src = some a) (c : Classes.ProbeCertificate dag)
      (probe : c.input = a.probe) (expanded : c.graph.expand 256 c.graph.root = some body)
      (scope : ModuleClassClosed.Scoped a c.registration c.graph c.sites body) :
      Accepted input dag c.registration.header c.verified.state c.verified.checked.caller
  | moduleGrouped {src : ModuleSource.Source} {a : ModuleClassAssembly.Grouped.Assembly}
      {g : Graph} {sites : List BodySite} {body : Explicit.Raw} (route : select input = .classes src)
      (prior : ModuleClassAssembly.assemble src = none)
      (built : ModuleClassAssembly.Grouped.assemble src = some a)
      (graph : Classes.Grouped.Generated a.bundle dag g sites)
      (expanded : g.expand 256 g.root = some body)
      (scope : ModuleClassClosed.Grouped.Scoped a g sites body)
      (v : Classes.Grouped.View a.bundle g sites) :
      Accepted input dag a.bundle.header v.state v.checked.caller
  | refinement {src : ModuleSource.Source} (route : select input = .refinement src)
      (q : RefineSource.Request src) (c : ModuleClassDeclarations.Certificate q.assembly.probe)
      (r : RefineClosed.Reading q c) (parsed : RefineSource.read src = some q)
      (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c)
      (valid : r.Valid dag) (action : RefineClosed.Witness q c r.view.checked.caller.term)
      (package : RefineClosed.TypedGraph q c dag r.graph r.sites r.body)
      (observations : Foundation.Samples.Realizes q.keys (Classes.foundationKeys c.registration)
        (ClassEvaluation.environment c.registration) q.data.family.id r.body) :
      Accepted input dag c.registration.header r.view.state r.view.checked.caller
  | equality {src : ModuleSource.Source} (route : select input = .equality src)
      (q : ClassEqualitySource.Request src) (c : ModuleClassDeclarations.Certificate q.assembly.probe)
      (r : ClassEqualityClosed.Reading q c dag) (parsed : ClassEqualitySource.read src = some q)
      (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c)
      (read : ClassEqualityClosed.read q c dag = some r)
      (typed : ClassEqualityClosed.TypedGraph r) :
      Accepted input dag c.registration.header r.view.state r.view.checked.caller

-- This starts at the pure boundary reached by --verify-closed, after
-- code extraction or module assembly and the bounded graph read.
theorem sound {input : Input} {dag : String} (ok : check input dag = true) :
    ∃ h s p, Accepted input dag h s p ∧ ClosedJudgment h s p := by
  unfold check at ok
  cases route : select input <;> rw [route] at ok
  case reject => contradiction
  case grouped req =>
    obtain ⟨c⟩ := Classes.Grouped.certificate ok
    exact ⟨_,_,_,.grouped route (grouped_origin route) c,c.view.judgment⟩
  case file code =>
    cases prior : DefinitionChain.check code dag with
    | some t =>
      obtain ⟨c,_⟩ := DefinitionChain.certificate prior
      exact ⟨_,_,_,.definitions route c,c.toHeaderCertificate.judgment⟩
    | none =>
      have hit : (Classes.check code dag).isSome := by simpa [Closed.check,prior] using ok
      obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp hit
      obtain ⟨c,_⟩ := Classes.certificate pass
      exact ⟨_,_,_,.classes route prior c,c.verified.judgment⟩
  case definitions =>
    obtain ⟨_,c,_,built,header,defs,expanded,scope,_⟩ := ModuleClosed.checked ok
    exact ⟨_,_,_,.moduleDefinitions route built c header defs expanded scope,c.judgment⟩
  case classes src =>
    change checkClasses src dag = true at ok
    cases built : ModuleClassAssembly.assemble src with
    | some a =>
      simp only [checkClasses,built] at ok
      obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨c,_,probe,_,expanded,scope,_⟩ := ModuleClassClosed.verified pass
      exact ⟨_,_,_,.moduleClasses route built c probe expanded scope,c.verified.judgment⟩
    | none =>
      cases loaded : ModuleClassAssembly.Grouped.assemble src with
      | some a =>
        simp only [checkClasses,built,loaded] at ok
        obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp ok
        obtain ⟨_,_,_,graph,expanded,scope,⟨v⟩⟩ := ModuleClassClosed.Grouped.verified pass
        exact ⟨_,_,_,.moduleGrouped route built loaded (Classes.Grouped.generated graph)
          expanded scope v,v.judgment⟩
      | none => simp [checkClasses,built,loaded] at ok
  case refinement =>
    obtain ⟨q,c,r,parsed,prepared,valid,_,action,_,_,_,obs⟩ := RefineClosed.checked ok
    exact ⟨_,_,_,.refinement route q c r parsed prepared valid action
      (RefineClosed.Reading.typing valid action) obs,r.view.judgment⟩
  case equality =>
    obtain ⟨q,c,r,parsed,prepared,read⟩ := ClassEqualityClosed.check_iff.mp ok
    exact ⟨_,_,_,.equality route q c r parsed prepared read r.typing,r.view.judgment⟩

#print axioms grouped_origin
#print axioms sound
end No.EventText.ClosedDispatch
