import RoutingCoverage
import CoreCallerSound

/- An actual recovered record supplies the fragment condition. The
   argument uses its own declared grammar and projection. -/
namespace No.LFProducer.CoreCaller
set_option autoImplicit false
open Routing.Proposal
open Explicit (Raw)

theorem fragment {d : Nat} {e : Core.Evidence} {t : Raw}
    (shape : Recovery.Shape Recovery.additive d e t) : Fragment e := by
  induction shape with
  | @primitive d e _ h =>
    cases e <;> simp [Recovery.additive,Recovery.core] at h
  | @bound d e i h _ | @global d e i h _ =>
    cases e <;> simp [Recovery.additive,Recovery.core] at h <;> trivial
  | @lam d e body b head _ ih =>
    cases e <;> simp [Recovery.additive,Recovery.core] at head
    cases head; exact ih
  | @app d e x y a b head _ _ l r | @pair d e x y a b head _ _ l r =>
    cases e <;> simp [Recovery.additive,Recovery.core] at head
    obtain ⟨rfl,rfl⟩ := head
    exact ⟨l,r⟩
  | @proj d e side p a head _ ih =>
    cases e <;> simp [Recovery.additive,Recovery.core] at head
    all_goals obtain ⟨rfl,rfl⟩ := head; exact ih

theorem recovered_covered {source path : String} {old : Applications.Target source path}
    {sig : EventText.Signature} {parsed} {c : Applications.Compiler source sig}
    {ws : List Nat} {t : Raw} {rows : Routing.Proposal.Table} {fuel left : Nat}
    (chosen : old.program = .core sig parsed c)
    (routing : c.route.isSome) (found : recover old ws = some t)
    (hit : (gather #[] (c.route.get routing).val).run fuel = some (rows,left)) :
    ∃ p, rows[0]? = some (#[],p) ∧ (cost 0 p ≤ left →
      ∃ e, propose (c.route.get routing).val fuel = some e ∧
        Quantitative.verify sig.globals (List.replicate sig.globals.length .many)
          sig.target.ty e [] = some []) := by
  obtain ⟨_,⟨cells,ok,_,_,_,core,rfl⟩,_⟩ := recovered found
  cases chosen.symm.trans core
  have ready := ok.ready
  have valid := ok.checked
  rw [chosen] at ready valid
  exact compiler_covered c routing ready valid (fragment ok.shape) hit

#print axioms recovered_covered
end No.LFProducer.CoreCaller
