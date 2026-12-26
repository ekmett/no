import OpenLawSound
import ClosedDispatch
import ClassBundleSound
import ClosedDerivation
import ModuleClosedSound
import ModuleClassClosedSound
import RefinementTyping
import MixedTyping
import ClassLawTyping

namespace No.EventText.ClosedDispatch
set_option autoImplicit false
open IndexEvents (Statement Program ClosedJudgment)
open ModuleClassAssembly.Grouped (isolated)

private theorem hasClass {tokens : List String} {p} (ok : Classes.readTokens tokens = some p) :
    "%class" ∈ tokens := by
  apply Classical.byContradiction
  intro miss
  have rest : ∀ xs ys : List String, "%class" ∉ xs →
      List.span.loop (· != "%class") xs ys = ((ys.reverse ++ xs),[]) := by
    intro xs
    induction xs with
    | nil => intro; simp [List.span.loop]
    | cons x xs ih =>
      intro ys no
      simp [ne_comm] at no
      rw [List.span.loop,bne_iff_ne.mpr no.1]
      simp [ih _ no.2]
  have none := rest tokens [] miss
  simp [Classes.readTokens,List.span,none,guard,List.span.loop,Option.bind_eq_some_iff] at ok

theorem unary_prior {code p}
    (ordinary : (LFSyntax.tokens code).head? ≠ some "%use")
    (ok : Classes.read code = some p) (dag : String) :
    check (.inl code) dag = (Classes.checkProbe p dag).isSome := by
  simp [Classes.read,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨bound,clean,read⟩ := ok
  simp [check,select,ordinary,hasClass read,ModuleSource.maxBytes,bound,clean,read]

#print axioms unary_prior

theorem unary_origin {input : Input} {code p}
    (route : select input = .unary code p) :
    input = .inl code ∧ Classes.read code = some p := by
  cases input <;> simp only [select,foundation] at route <;>
    split at route <;> repeat' first | contradiction | split at route
  cases route
  refine ⟨rfl,?_⟩
  simp_all [Classes.read,guard,ModuleSource.maxBytes]

theorem class_origin {input : Input} {src : ModuleSource.Source}
    (route : select input = .classes src) :
    input = .inr src ∨ ∃ code, input = .inl code ∧ Classes.read code = none ∧
      src = isolated (LFSyntax.tokens code) := by
  cases input <;> simp only [select,foundation] at route <;>
    split at route <;> repeat' first | contradiction | split at route
  · cases route
    refine .inr ⟨_,rfl,?_,rfl⟩
    simp_all [Classes.read,guard,ModuleSource.maxBytes]
  · cases route; exact .inl rfl

-- Keep the graph and the loader result fixed while exposing the same
-- annotated program in each certificate. For refinement the indexed
-- program is the action. For equality it is the actual left operand.
-- TypedGraph checks the corresponding enclosing goal and proof.
inductive Accepted (input : Input) (dag : String) :
    Header → (s : Statement) → Program s → Prop where
  | unary {code p} (route : select input = .unary code p)
      (origin : input = .inl code) (c : Classes.Certificate code dag) :
      Accepted input dag c.registration.header c.verified.state c.verified.checked.caller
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
  | mixed {src : ModuleSource.Source} (route : select input = .refinement src)
      (q : MixedSource.Request src) (c : ModuleClassDeclarations.Grouped.Certificate q.assembly)
      (r : MixedClosed.Reading q c dag)
      (selected : MixedSource.select src = some (.inr q))
      (prepared : ModuleClassDeclarations.Grouped.prepare q.assembly = some c)
      (read : MixedClosed.read q c dag = some r) (package : MixedClosed.TypedGraph r) :
      Accepted input dag q.assembly.bundle.header r.view.state r.view.checked.caller
  | postchecks {src : ModuleSource.Source} (route : select input = .postchecks src)
      (q : OpenLaw.Request) (r : OpenLaw.Reading q dag)
      (parsed : OpenLaw.parse src = some q) (read : OpenLaw.read q dag = some r) :
      Accepted input dag {q.layout.header with target := r.expanded} r.state r.program
  | equality {src : ModuleSource.Source} (route : select input = .equality src)
      (q : ClassEqualitySource.Request src) (c : ModuleClassDeclarations.Certificate q.assembly.probe)
      (r : ClassEqualityClosed.Reading q c dag) (parsed : ClassEqualitySource.read src = some q)
      (prepared : ModuleClassDeclarations.prepare q.assembly.probe = some c)
      (read : ClassEqualityClosed.read q c dag = some r)
      (laws : ClassLaw.Typed q c) (typed : ClassEqualityClosed.TypedGraph r) :
      Accepted input dag c.registration.header r.view.state r.view.checked.caller

-- This starts at the pure boundary reached by --verify-closed, after
-- code extraction or module assembly and the bounded graph read.
theorem sound {input : Input} {dag : String} (ok : check input dag = true) :
    ∃ h s p, Accepted input dag h s p ∧ ClosedJudgment h s p := by
  unfold check at ok
  cases route : select input <;> rw [route] at ok
  case reject => contradiction
  case unary code p =>
    obtain ⟨origin,read⟩ := unary_origin route
    obtain ⟨t,pass⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨c,input,_⟩ := Classes.probeCertificate pass
    exact ⟨_,_,_,.unary route origin ⟨c,read.trans (congrArg some input.symm)⟩,c.verified.judgment⟩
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
    rcases MixedClosed.accepted ok with prior | ⟨q,c,r,selected,prepared,read,typed⟩
    · obtain ⟨q,c,r,parsed,prepared,valid,_,action,_,_,_,obs⟩ := RefineClosed.checked prior
      exact ⟨_,_,_,.refinement route q c r parsed prepared valid action
        (RefineClosed.Reading.typing valid action) obs,r.view.judgment⟩
    · exact ⟨_,_,_,.mixed route q c r selected prepared read typed,r.view.judgment⟩
  case postchecks =>
    obtain ⟨q,parsed,r,read⟩ := OpenLaw.accepted ok
    exact ⟨_,_,_,.postchecks route q r parsed read,r.judgment⟩
  case equality =>
    obtain ⟨q,c,r,parsed,prepared,read⟩ := ClassEqualityClosed.check_iff.mp ok
    exact ⟨_,_,_,.equality route q c r parsed prepared read (ClassLaw.typed r) r.typing,r.view.judgment⟩

#print axioms unary_origin
#print axioms class_origin
#print axioms sound
end No.EventText.ClosedDispatch
