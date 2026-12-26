import CoreGraphCode
import CoreGraphAnnotation
import CoreGraphWalk
import RoutingCoverage
import LFRelativeDiagnosticSound

/- Preserve the complete event annotation when reopening the actual
   in-memory graph. This stage runs the ordinary graph inverse. -/
namespace No.LFProducer.CoreCaller
set_option autoImplicit false
open Applications (Target Program)
open EventText (Graph Signature)
open CoreGraph
variable {source path : String} {old : Target source path} {sig : Signature}
    {parsed : EventText.core old.header = some sig} {c : Applications.Compiler source sig}
    {e : Core.Evidence}

theorem opened {g : Graph}
    (choice : old.program = .core sig parsed c) (route : c.route.isSome)
    (ok : Routing.Proposal.propose (c.route.get route).val LFRelative.allowance = some e)
    (annotation : ∃ p, EventProof.program (g.statement sig) = some p ∧ p.term = e) :
    ∃ o, old.program.openGraph g = some o ∧ c.evidence (Record.values o.xs) = e := by
  obtain ⟨words,cells,encoded,ready,good,exactTerm⟩ := Routing.Proposal.target choice route ok
  obtain ⟨p,hit,rfl⟩ := annotation
  rw [choice] at ready good ⊢
  change Record.prepare c.tape words = some cells at ready
  change Record.check c.tape words = true at good
  rw [Record.check,ready] at good
  rw [Program.openGraph]
  simp only [Option.bind_eq_bind,hit,Option.bind_some,Program.project,encoded]
  split
  · rename_i fail; rw [ready] at fail; contradiction
  · rename_i xs result
    cases Option.some.inj (ready.symm.trans result)
    split
    · exact ⟨_,rfl,exactTerm⟩
    rename_i bad
    exact (bad (Bool.and_eq_true_iff.mpr ⟨good,decide_eq_true exactTerm⟩)).elim

private theorem origin (ok : propose old = some e) :
    ∃ sig parsed, ∃ (c : Applications.Compiler source sig) (route : c.route.isSome),
      old.program = .core sig parsed c ∧
      Routing.Proposal.propose (c.route.get route).val LFRelative.allowance = some e := by
  unfold propose at ok
  split at ok <;> try contradiction
  rename_i sig parsed c choice
  obtain ⟨r,found,hit⟩ := Option.bind_eq_some_iff.mp ok
  have route : c.route.isSome := Option.isSome_iff_exists.mpr ⟨r,found⟩
  exact ⟨sig,parsed,c,route,choice,by rwa [Option.get_of_eq_some route found]⟩

-- The proposal, graph annotation and decoded assignment agree before
-- any request to render this term as text.
theorem projectable (visible : supported old = true) (ok : propose old = some e) :
    ∃ words t, project old e = some words ∧ recover old words = some t ∧ Exact old words t e := by
  obtain ⟨sig,parsed,c,route,choice,proposal⟩ := origin ok
  obtain ⟨raw,read,plain,normal,typed,size,depth⟩ := selected choice route proposal
  obtain ⟨g,graph,code⟩ := indexed plain size depth
  have check := annotated (s:=sig) (g:=g) (Recovery.walk_sound read) normal typed code depth
  obtain ⟨o,opening,same⟩ := opened choice route proposal check
  have dec : decoder old.program = some c.evidence := by
    rw [supported,choice,decoder] at visible
    rw [choice,decoder]
    split <;> simp_all
  have proj : project old e = some o.words := by
    simp [project,dec,reopen,read,graph,opening,guard,same]
  obtain ⟨t,back,exactTerm⟩ := project_exact proj
  exact ⟨_,_,proj,back,exactTerm⟩

theorem solve_iff (visible : supported old = true) :
    (solve old).isSome = true ↔ (propose old).isSome = true := by
  rw [Option.isSome_iff_exists,Option.isSome_iff_exists]
  constructor
  · rintro ⟨ws,ok⟩
    obtain ⟨e,found,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨_,found⟩
  rintro ⟨e,found⟩
  obtain ⟨ws,_,ok,_⟩ := projectable visible found
  exact ⟨_,Option.bind_eq_some_iff.mpr ⟨e,found,ok⟩⟩

-- The ordinary producer is selected only after relative preflight
-- declines. Other source routes keep their own evidence and failures.
theorem ordinary (compiled : Applications.target source path = some old)
    (prior : LFRelative.preflight source path = none) (visible : supported old = true)
    (ok : propose old = some e) :
    ∃ s t, LFRelativeSearch.solve path source = .ok s ∧
      project old e = some s.words ∧ recover old s.words = some t ∧ Exact old s.words t e := by
  obtain ⟨words,t,proj,back,exactTerm⟩ := projectable visible ok
  let target := LFRelativeSearch.Target.ordinary old prior visible
  have chosen : LFRelativeRoute.select path source = some target.selection :=
    LFRelativeRoute.legacy_iff.mpr compiled
  have hit : target.solve = .ok words := by
    simp [target,LFRelativeSearch.Target.solve,solve,ok,proj]
  rw [LFRelativeSearch.solve_at chosen]
  refine ⟨⟨target,chosen,words,hit⟩,t,?_,proj,back,exactTerm⟩
  unfold LFRelativeSearch.answer
  split
  · rename_i bad; rw [hit] at bad; contradiction
  · rename_i yes; cases Except.ok.inj (hit.symm.trans yes); rfl

-- A checked record witnesses feasibility, with no assumption that its
-- caller was previously printed or even recovered. The first retained
-- recipe may give different words from the supplied record.
theorem covered_values {ws cells : List Nat} {rows : Routing.Proposal.Table} {left : Nat}
    (compiled : Applications.target source path = some old)
    (prior : LFRelative.preflight source path = none) (visible : supported old = true)
    (choice : old.program = .core sig parsed c) (route : c.route.isSome)
    (ready : Record.prepare c.tape ws = some cells) (valid : Record.check c.tape ws = true)
    (shape : Routing.Proposal.Fragment (c.evidence (Record.values cells)))
    (gathered : (Routing.Proposal.gather #[] (c.route.get route).val).run LFRelative.allowance =
      some (rows,left)) :
    ∃ p, rows[0]? = some (#[],p) ∧ (Routing.Proposal.cost 0 p ≤ left →
      ∃ s : LFRelativeSearch.Solution path source, ∃ e t,
        LFRelativeDiagnostic.values path source = .ok s.text ∧
        propose old = some e ∧ project old e = some s.words ∧
        recover old s.words = some t ∧ Exact old s.words t e) := by
  obtain ⟨p,first,finish⟩ := Routing.Proposal.compiler_covered c route ready valid shape gathered
  refine ⟨p,first,fun room => ?_⟩
  obtain ⟨e,found,_⟩ := finish room
  have yes : propose old = some e := by
    rw [propose,choice]
    exact Option.bind_eq_some_iff.mpr ⟨_,(Option.some_get route).symm,found⟩
  obtain ⟨s,t,_,ok⟩ := ordinary compiled prior visible yes
  exact ⟨s,e,t,(LFRelativeDiagnostic.answers s).1,yes,ok⟩

#print axioms opened
#print axioms projectable
#print axioms solve_iff
#print axioms ordinary
#print axioms covered_values
end No.LFProducer.CoreCaller
