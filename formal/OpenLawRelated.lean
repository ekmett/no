import OpenLawLabels
import OpenLawRoute

/- Compile equations to equality of labels on the original component
   rows. A successful compilation does not entail a satisfying vector.
   The checked meaning below is conditional on agreement of the choices. -/
namespace No.OpenLaw.Related
set_option autoImplicit false
open Explicit (Raw)
open EventText (closeLams)
open EventText.Subject.Replay (Has)
open EventText.ModuleSource (Source)
open OpenLawRoute (supply)
open ChoiceRelation (Valid WellFormed)

variable {src : Source}

structure Problem (src : Source) where
  request : Request
  parsed : parse src = some request
  frame : Service request
  prepared : service request = some frame
  batch : Batch frame
  checked : request.claims.foldlM (accept frame) {} = some batch
  menu : Menu
  fuel : Nat
  planned : schedule (supply frame) 256 batch.guide.val frame.result
    Eliminators.Signature.revealLimit = some (menu,fuel)
  bounded : menu.bound.1 + frame.binders.length ≤ 32768 ∧ menu.bound.2 + frame.binders.length ≤ 256
  conditions : Conditions menu batch

def compileBatch {q : Request} {s : Service q} (parsed : parse src = some q)
    (prepared : service q = some s) (b : Batch s)
    (checked : q.claims.foldlM (accept s) {} = some b) : Option (Problem src) := do
  let ⟨(m,left),formed⟩ ← (schedule (supply s) 256 b.guide.val s.result
    Eliminators.Signature.revealLimit).attach
  let limit := m.bound
  if ok : limit.1 + s.binders.length ≤ 32768 ∧ limit.2 + s.binders.length ≤ 256 then
    return ⟨q,parsed,s,prepared,b,checked,m,left,formed,ok,← conditions m b left⟩
  failure

def compileAt {q : Request} {s : Service q} (parsed : parse src = some q)
    (prepared : service q = some s) : Option (Problem src) := do
  let ⟨b,checked⟩ ← (q.claims.foldlM (accept s) {}).attach
  compileBatch parsed prepared b checked

def compile (src : Source) : Option (Problem src) := do
  let ⟨q,parsed⟩ ← (parse src).attach
  let ⟨_,prepared⟩ ← (service q).attach
  compileAt parsed prepared

theorem compile_at {q : Request} {s : Service q} (parsed : parse src = some q)
    (prepared : service q = some s) : compile src = compileAt parsed prepared := by
  simp only [compile,Option.attach_eq_some _ ⟨_,parsed⟩,
    Option.attach_eq_some _ ⟨_,prepared⟩,Option.bind_eq_bind,Option.bind_some]

theorem compile_batch {q : Request} {s : Service q} (parsed : parse src = some q)
    (prepared : service q = some s) (b : Batch s)
    (checked : q.claims.foldlM (accept s) {} = some b) :
    compile src = compileBatch parsed prepared b checked := by
  rw [compile_at parsed prepared]
  simp only [compileAt,Option.attach_eq_some _ ⟨_,checked⟩,Option.bind_eq_bind,Option.bind_some]

#print axioms compile_at

variable (p : Problem src)

def Problem.tests := p.conditions.tests

theorem Problem.wellFormed : WellFormed p.menu.widths p.tests := p.conditions.fits

theorem Problem.written :
    p.batch.reversed.map Sigma.fst = p.request.claims.reverse := by
  simpa using accepted p.checked

variable {p} {body : Raw} {js : List Nat}

theorem Problem.valid_iff (picked : p.menu.choices body = some js) :
    Valid p.menu.widths p.tests js ↔ ∀ e ∈ p.batch.reversed, e.2.Agrees body :=
  p.conditions.exact picked

-- The original caller has the checked wrapper type in addition to
-- meeting every erased equation. Record both types and all usages.
structure Certified (p : Problem src) (body : Raw) : Prop where
  allowed : p.menu.Allows body
  openBranch : p.frame.Branch p.frame.result body
  term : ∃ u,
    Has p.frame.signature (closeLams p.frame.binders.length body)
      p.request.layout.header.target.dataRaw u ∧
    Has p.frame.signature (closeLams p.frame.binders.length body)
      p.frame.expanded.dataRaw u ∧ ∀ rest, Usage.run u rest = some rest
  claims : ∀ a ∈ p.request.claims, Proved (p.frame.after body) a

theorem Problem.certified (picked : p.menu.choices body = some js)
    (valid : Valid p.menu.widths p.tests js) : Certified p body := by
  have member := (Menu.chosen picked).1
  have openBranch := (p.batch.guide.property.assemble ((schedule_ok p.planned).2 _ member)).2
  obtain ⟨u,typed,paid⟩ := openBranch.close
  rw [← p.frame.shape] at typed
  refine ⟨member,openBranch,⟨u,.convert typed ⟨_,.refl,p.frame.exposed⟩,typed,paid⟩,?_⟩
  intro law mem
  have found := List.mem_reverse.mpr mem
  rw [← p.written] at found
  obtain ⟨⟨c,t⟩,present,eq⟩ := List.mem_map.mp found
  change c = law at eq
  subst c
  exact Test.proved ((Problem.valid_iff picked).mp valid _ present)

theorem Problem.realized (valid : Valid p.menu.widths p.tests js) :
    ∃ body, p.menu.construct js = some body ∧ p.menu.choices body = some js ∧ Certified p body := by
  obtain ⟨body,picked⟩ := Menu.realized valid.1
  exact ⟨body,(Menu.construct_iff valid.1).mpr picked,picked,Problem.certified picked valid⟩

theorem Problem.exact (picked : p.menu.choices body = some js) :
    (∀ e ∈ p.batch.reversed, e.2.Agrees body) ↔
      Valid p.menu.widths p.tests js ∧ p.menu.construct js = some body :=
  ⟨fun all => ⟨(Problem.valid_iff picked).mpr all,(Menu.construct_iff (Menu.chosen picked).2).mpr picked⟩,
    fun hit => (Problem.valid_iff picked).mp hit.1⟩

#print axioms compile
#print axioms Problem.written
#print axioms Problem.wellFormed
#print axioms Problem.realized
#print axioms Problem.exact
end No.OpenLaw.Related
