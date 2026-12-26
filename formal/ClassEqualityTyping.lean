import ClassEqualityClosed
import FoundationTyping

/- The graph's final bind addresses are the equality type and its
   inhabitant. The caller is checked at the carrier independently. -/
namespace No.ClassEqualityClosed
set_option autoImplicit false
open EventText
open ClassEqualitySource (Request)
open ModuleClassDeclarations (Certificate)
open Subject.Replay (Has)
open Foundation (signature equal)
open Classes (foundationKeys)

variable {src : ModuleSource.Source} {q : Request src} {c : Certificate q.assembly.probe}
  {dag : String}

def TypedGraph (r : Reading q c dag) : Prop :=
  let σ := signature c.registration
  let k := foundationKeys c.registration
  let goal := equal k q.carrier r.lhs q.rhs
  let proof := r.intro.proof k q.carrier q.rhs
  ∃ p, Classes.equalityGraph c.registration dag = some (p,r.graph,r.sites) ∧
    Subject.split dag = some (p.rows.source.toList,
      ["bind",q.claim.name,toString p.goal,toString p.term]) ∧
    Classes.CheckedRows c.registration p.rows r.graph r.sites ∧
    p.equalityAt k q.carrier r.lhs q.rhs r.graph r.intro ∧
    p.rows.inspect p.goal = some (goal,[]) ∧ p.rows.inspect p.term = some (proof,[]) ∧
    Has σ r.lhs q.carrier r.flow ∧ Usage.run r.flow [] = some [] ∧
    Eliminators.Forward σ.env r.lhs q.rhs ∧
    (∃ v, Has σ goal .universe v ∧ Usage.run v [] = some []) ∧
    Has σ proof goal r.intro.proofFlow ∧ ∀ rest, Usage.run r.intro.proofFlow rest = some rest

theorem Reading.typing (r : Reading q c dag) : TypedGraph r := by
  obtain ⟨lhs,expanded,p,decoded,footer,checked,valid⟩ := Classes.equality_read r.decoded
  cases Option.some.inj (expanded.symm.trans r.expanded)
  obtain ⟨_,_,_,installed⟩ := c.ordered
  rw [installed.goal.1,q.goalName] at footer
  obtain ⟨_,_,goal,term,_⟩ := valid.selected
  exact ⟨p,decoded,footer,checked,valid,goal,term,r.intro.class_equality c
    q.declared q.head q.named q.ctor r.typed r.used r.computed⟩

#print axioms Reading.typing
end No.ClassEqualityClosed
