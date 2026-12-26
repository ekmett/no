import RoutingRecovered
import RoutingResult

/- A recovered Core record witnesses a member of the public family.
   A successful demand search with room to finish might select a
   different caller and a different assignment on that very tape. -/
namespace No.LFProducer.CoreCaller
set_option autoImplicit false
open Routing.Proposal

theorem proposal_record {source path : String} {old : Applications.Target source path}
    {sig : EventText.Signature} {parsed} {c : Applications.Compiler source sig}
    {ws : List Nat} {t : Explicit.Raw} {rows : Routing.Proposal.Table} {fuel left : Nat}
    (chosen : old.program = .core sig parsed c) (routing : c.route.isSome)
    (found : recover old ws = some t)
    (hit : (gather #[] (c.route.get routing).val).run fuel = some (rows,left)) :
    ∃ p, rows[0]? = some (#[],p) ∧ (cost 0 p ≤ left →
      ∃ e words cells, propose (c.route.get routing).val fuel = some e ∧
        Quantitative.verify sig.globals (List.replicate sig.globals.length .many)
          sig.target.ty e [] = some [] ∧ c.inputs e = some words ∧
        Record.prepare old.program.tape words = some cells ∧
        Record.check old.program.tape words = true ∧ c.evidence (Record.values cells) = e) := by
  obtain ⟨p,kept,finish⟩ := recovered_covered chosen routing found hit
  refine ⟨p,kept,fun room => ?_⟩
  obtain ⟨e,proposed,checked⟩ := finish room
  obtain ⟨words,cells,opened⟩ := Routing.Proposal.target chosen routing proposed
  exact ⟨e,words,cells,proposed,checked,opened⟩

#print axioms proposal_record
end No.LFProducer.CoreCaller
