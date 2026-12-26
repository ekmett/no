import OpenLawClosed
import ModuleClassScope
import MixedClosed
import ClassEqualityClosed
import ClassBundleCheck

namespace No.ModuleApplications

-- Only module tokens select the class route. Comments and literate
-- prose have already passed through the shared source reader.
def usesClasses (src : EventText.ModuleSource.Source) : Bool :=
  let marked := fun (u : EventText.ModuleSource.Unit) =>
    u.tokens.any fun token => token == "%class" || token == "%instance"
  marked src.entry || src.files.any marked

-- The refinement reader cannot fall back to a weaker goal if the
-- request is malformed. Only original source tokens select the route.
def usesRefinement (src : EventText.ModuleSource.Source) : Bool :=
  src.entry.tokens.head? == some "%use"

end No.ModuleApplications

namespace No.EventText.ClosedDispatch
set_option autoImplicit false
open ModuleApplications (usesClasses usesRefinement)
open ModuleClassAssembly.Grouped (isolated)

-- The loader has either extracted single-file code or assembled the
-- imported units. No file system operation is part of this choice.
abbrev Input := String ⊕ ModuleSource.Source

inductive Route where
  | file (code : String)
  | unary (code : String) (p : Classes.Probe)
  | definitions (src : ModuleSource.Source)
  | classes (src : ModuleSource.Source)
  | refinement (src : ModuleSource.Source)
  | equality (src : ModuleSource.Source)
  | postchecks (src : ModuleSource.Source)
  | reject

-- Select the foundation reader from the public goal alone. A failed
-- graph check never causes a retry with a different claim.
def foundation (src : ModuleSource.Source) : Route :=
  if RefineSource.hasClaim src then .refinement src
  else if usesClasses src || !src.entry.imports.isEmpty then .equality src
  else .postchecks src

theorem foundation_refinement {src dag} (ok : RefineClosed.check src dag = true) :
    foundation src = .refinement src := by
  obtain ⟨_,_,_,parsed,_⟩ := RefineClosed.witness ok
  rw [foundation,if_pos (RefineSource.hasClaim_of_read parsed)]

def select : Input → Route
  | .inl code =>
    let tokens := LFSyntax.tokens code
    if tokens.head? == some "%use" then
      match ModuleSource.parse none code with
      | .ok entry => foundation ⟨[],entry⟩
      | .error _ => .reject
    else if tokens.contains "%class" then
      if code.utf8ByteSize ≤ ModuleSource.maxBytes ∧ !tokens.contains "<invalid>" then
        match Classes.readTokens tokens with
        | some p => .unary code p
        | none => .classes (isolated tokens)
      else .reject
    else .file code
  | .inr src =>
    if usesRefinement src then foundation src
    else if usesClasses src then .classes src
    else .definitions src

-- Preserve a previously assembled probe, including all of its graph
-- refusals. Only a source assembly miss can select the ordered stream.
def checkClasses (src : ModuleSource.Source) : String → Bool :=
  match ModuleClassAssembly.assemble src with
  | some a => fun dag => (ModuleClassClosed.verify a dag).isSome
  | none =>
    match ModuleClassAssembly.Grouped.assemble src with
    | some a => fun dag => (ModuleClassClosed.Grouped.verify a dag).isSome
    | none => fun _ => false

theorem checkClasses_prior {src a} (prior : ModuleClassAssembly.assemble src = some a) :
    checkClasses src = ModuleClassClosed.check src := by
  funext dag
  simp [checkClasses,ModuleClassClosed.check,prior]

def check (input : Input) : String → Bool :=
  match select input with
  | .unary _ p => fun dag => (Classes.checkProbe p dag).isSome
  | .file code => fun dag => (Closed.check code dag).isSome
  | .definitions src => ModuleClosed.check src
  | .classes src => checkClasses src
  | .refinement src => MixedClosed.check src
  | .equality src => ClassEqualityClosed.check src
  | .postchecks src => OpenLaw.check src
  | .reject => fun _ => false

theorem refinement_prior {src : ModuleSource.Source} {input : Input} {q}
    (route : select input = .refinement src) (parsed : RefineSource.read src = some q) :
    check input = RefineClosed.check src := by
  rw [check,route]
  exact MixedClosed.prior parsed

#print axioms refinement_prior
#print axioms foundation_refinement
#print axioms checkClasses_prior
#print axioms check
end No.EventText.ClosedDispatch
