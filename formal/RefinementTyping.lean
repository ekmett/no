import FoundationTyping
import RefinementPayload

/- Recover the actual mixed LF judgment of a checked package. The source
   fixes all declaration keys. The graph fixes the two introductions and
   the exact function, including whether it was written as a lambda. -/
namespace No.RefineClosed
set_option autoImplicit false
open EventText
open EventText.Subject.Replay (Has)
open EventText.Classes (foundationKeys FoundationRows)
open ModuleClassDeclarations (Certificate)
open RefineSource (Request)
open Explicit (Raw)
open Foundation (signature goal Intro Inspected)

variable {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {dag : String}

-- Formation and inhabitation refer to the same raw type in the
-- signature of this source, with no new declarations from the graph.
structure Typing (q : Request src) (c : Certificate q.assembly.probe)
    (a t : Raw) : Prop where
  target : a = (goal (foundationKeys c.registration) q.color q.x q.y).1
  formed : ∃ u, Has (signature c.registration) a .universe u ∧ Usage.run u [] = some []
  inhabitant : ∃ u, Has (signature c.registration) t a u ∧ Usage.run u [] = some []

theorem package_typing {i : Intro} {f : Raw}
    (correct : Foundation.CorrectIntro i (foundationKeys c.registration)
      (ClassEvaluation.environment c.registration) q.data.family.id
      (objectKey (q.data.first+q.input)) (objectKey (q.data.first+q.output)) f)
    (payload : ∀ locals : Eliminators.Telescope, ∃ v,
      {signature c.registration with locals}.check (Foundation.action q.color) f = some v ∧
      Usage.run v [] = some []) :
    Typing q c (goal (foundationKeys c.registration) q.color q.x q.y).1
      (i.term (foundationKeys c.registration) q.color q.x q.y f).1 :=
  ⟨rfl,Foundation.goal_formed q c,Foundation.introduced q c correct payload⟩

-- Inspect the two nodes named by the final bind row. The caller slot
-- is the payload of this very introduction, even under Church binders.
def TypedGraph (q : Request src) (c : Certificate q.assembly.probe)
    (dag : String) (g : Graph) (sites : List BodySite) (f : Raw) : Prop :=
  ∃ (p : FoundationRows) (a t : Inspected),
    Classes.foundationGraph c.registration dag = some (p,g,sites) ∧
    Subject.split dag = some (p.rows.source.toList,
      ["bind",q.claim.name,toString p.goal,toString p.term]) ∧
    Classes.CheckedRows c.registration p.rows g sites ∧
    p.rows.inspect p.goal = some a ∧ p.rows.inspect p.term = some t ∧
    p.rows.inspect p.caller = some (f,[]) ∧
    p.rows.inspect p.witness = some (p.intro.proof (foundationKeys c.registration) q.color q.y,[]) ∧
    a = goal (foundationKeys c.registration) q.color q.x q.y ∧
    t = p.intro.term (foundationKeys c.registration) q.color q.x q.y f ∧
    Typing q c a.1 t.1

theorem Reading.typing {r : Reading q c} (valid : r.Valid dag)
    (ok : Witness q c r.view.checked.caller.term) :
    TypedGraph q c dag r.graph r.sites r.body := by
  obtain ⟨⟨rows,graph,footer,checked,packed⟩,p,same,_,correct,_⟩ := Reading.introduction valid ok
  cases Option.some.inj (graph.symm.trans same)
  obtain ⟨_,_,_,installed⟩ := c.ordered
  rw [installed.goal.1,q.goalName] at footer
  obtain ⟨_,_,_,_,_,_,_,_,target,term,caller,_,proof,_⟩ := packed
  exact ⟨_,_,_,graph,footer,checked,target,term,caller,proof,rfl,rfl,
    package_typing (q := q) (c := c) correct (ok.raw_checked valid)⟩

theorem typed (pass : check src dag = true) :
    ∃ (q : Request src) (c : Certificate q.assembly.probe) (r : Reading q c),
      RefineSource.read src = some q ∧ ModuleClassDeclarations.prepare q.assembly.probe = some c ∧
      r.Valid dag ∧ Witness q c r.view.checked.caller.term ∧
      TypedGraph q c dag r.graph r.sites r.body := by
  obtain ⟨q,c,r,parsed,prepared,valid,ok⟩ := witness pass
  exact ⟨q,c,r,parsed,prepared,valid,ok,Reading.typing valid ok⟩

#print axioms package_typing
#print axioms Reading.typing
#print axioms typed
end No.RefineClosed
