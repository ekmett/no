import RefinedCorrect
import RefinedTable
import SubjectModel
import ModuleClassValidity

/- The proposition-valued model forgets which constructor was returned.
   For a checked finite refinement retain the exact constructor trees,
   and interpret the witness by one total action on these trees. -/
namespace No.RefinedModel
set_option autoImplicit false
open EventText
open EventText.ModuleSnapshot (Snapshot)
open RefineSource (Request)
open ModuleApplications (Target RefinedProgram target)
open ModuleClassPath (Paths run run_eq run_path run_forward)
open ModuleClassTransitions (state)
open RefinedCorrect (Solution)
open Explicit (Raw)
open IndexPositive (Subject World Address)
open Eliminators (Forward)
open ClassEvaluation (environment)
open Classes (foundationKeys)

variable {snap : Snapshot} {src : ModuleSource.Source} {q : Request src}
    {r : RefinedProgram snap src} {e : Index.Proof} {f : Raw}

abbrev Carrier (q : Request src) := Fin q.data.ctors.length

def tree (q : Request src) (i : Carrier q) : Subject :=
  .node q.data.family.id (q.data.first+i.val) []

theorem tree_injective {i j : Carrier q} (same : tree q i = tree q j) : i = j :=
  Fin.ext (Nat.add_left_cancel (Subject.node.inj same).2.1)

private theorem atom (q : Request src) :
    IndexEvents.readTy [] (.atom q.atom) = some (.base (.atom q.atom)) ∧
    3*q.atom = q.data.family.id := by
  have key := q.color_eq
  unfold Request.color at key
  cases h : q.atom with
  | zero => rw [h] at key; contradiction
  | succ i => rw [h] at key; exact ⟨rfl,Raw.atom.inj key⟩

-- This describes the entire subject fiber, including the fields and
-- the slot in the ordered source signature. No extra nodes inhabit it.
theorem members (q : Request src) (W : World) (a : Address) (x : Subject) :
    Subject.member q.data W a x ↔ a = [] ∧ ∃ i : Carrier q, x = tree q i := by
  rw [Subject.member_iff]
  constructor
  · rintro ⟨j,name,ty,b,ρ,δ,μ,fs,slot,read,rfl,fields⟩
    have eq : ty = .atom q.atom := q.nullary _ (List.mem_of_getElem? slot)
    subst ty
    cases Option.some.inj (read.symm.trans (atom q).1)
    cases fields with
    | result head _ addr =>
      cases head
      exact ⟨addr.symm,⟨j,(List.getElem?_eq_some_iff.mp slot).choose⟩,rfl⟩
  · rintro ⟨rfl,i,rfl⟩
    obtain ⟨⟨name,ty⟩,slot⟩ : ∃ x, q.data.ctors[i.val]? = some x :=
      ⟨_,List.getElem?_eq_getElem i.isLt⟩
    have eq : ty = .atom q.atom := q.nullary _ (List.mem_of_getElem? slot)
    subst ty
    exact ⟨i.val,name,_,_,fun _ => 0,fun _ => False,Index.noMotives,[],slot,
      (atom q).1,rfl,.result (.atom (atom q).2) trivial rfl⟩

-- Interpret the very registration used by the checker. Validity and
-- the carrier's inhabited fiber require no assumptions on other atoms.
theorem model (r : RefinedProgram snap src) (v R ρ δ μ) :
    let h := r.certificate.registration.header
    let W := IndexPositive.interpretation h v R
    Index.Valid (IndexPositive.atoms W) (IndexPositive.families W) ρ
      (r.certificate.declarations.map Index.normal) δ μ ∧
    r.request.data ∈ h.data ∧
    (∀ a, W r.request.data.family.id a ↔ a = []) ∧
    ∀ x, Subject.member r.request.data W [] x ↔ ∃ i, x = tree r.request i := by
  intro h W
  have registered : r.request.data ∈ h.data := by
    rw [Classes.registered_data r.certificate.registered]
    exact List.mem_append_left _ r.request.declared
  have real : IndexPositive.Realizes W h.data := IndexPositive.realizes h.history _
  refine ⟨r.certificate.valid v R ρ δ μ,registered,?_,fun x => by simp [members]⟩
  intro a
  rw [real.subjects registered]
  constructor
  · rintro ⟨x,hit⟩
    exact ((members _ _ _ _).mp hit).1
  · intro eq
    have states := r.inventory.states
    rw [r.endpoints.2.1] at states
    exact ⟨_,(members _ _ _ _).mpr ⟨eq,⟨0,states⟩,rfl⟩⟩

abbrev raw (q : Request src) (i : Carrier q) := state q.data i.val

theorem constructor (r : RefinedProgram snap src) (i : Carrier r.request) :
    ∃ name ∈ r.request.assembly.visible,
      r.request.data.ctors[i.val]? = some (name,.atom r.request.atom) ∧
      r.certificate.registration.header.objects[r.request.data.first+i.val]? =
        some (name,.atom r.request.atom) := by
  have atSlot := r.inventory.constructorAt (i := i.val)
  rw [r.endpoints.1,r.endpoints.2.1] at atSlot
  exact atSlot i.isLt

theorem raw_typed (r : RefinedProgram snap src) (i : Carrier r.request) :
    EventText.Subject.Replay.Has (Foundation.signature r.certificate.registration)
      (raw r.request i) r.request.color .skip := by
  obtain ⟨name,_,_,slot⟩ := constructor r i
  apply EventText.Subject.Replay.Has.spine
  simp [raw,state,Eliminators.Signature.check,Eliminators.Signature.infer,
    Foundation.object_global slot,Eliminators.Signature.fit,Eliminators.Signature.agrees,
    Eliminators.Spine.ty,RefineSource.Request.color]
  rw [← Eliminators.serial_parallel []]; rfl

theorem application (solution : Solution r e f) (i : Carrier r.request) :
    ∃ u, EventText.Subject.Replay.Has (Foundation.signature r.certificate.registration)
      (.app f (raw r.request i)) r.request.color u ∧ Usage.run u [] = some [] := by
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp
    (RefineClosed.evaluates r.inventoried solution.evidence.path)
  have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    solution.evidence.caller.verified).1).2
  rw [solution.evidence.goal] at check
  obtain ⟨u,typed,usage⟩ := w.down.checkedErase check []
  have fn : EventText.Subject.Replay.Has (Foundation.signature r.certificate.registration)
      f (Foundation.action r.request.color) u := by
    rw [solution.evidence.path.erased]
    exact .spine typed
  have call := EventText.Subject.Replay.Has.app fn (raw_typed r i)
  rw [r.request.color_eq] at call ⊢
  exact ⟨_,call,by simp [Usage.run,usage,Quantitative.arg]⟩

-- Opening any of the allowed packages exposes the same live payload.
-- The erased equations still concern only the listed observations.
private theorem projected (solution : Solution r e f) {i j : Carrier r.request}
    (step : Forward (environment r.certificate.registration)
      (.app f (raw r.request i)) (raw r.request j)) (intro : r.request.points.Intro) :
    let k := foundationKeys r.certificate.registration
    Forward (Foundation.extend k (environment r.certificate.registration))
      (intro.observe k r.request.color f (raw r.request i)) (raw r.request j) := by
  intro k
  let p := Foundation.extend k (environment r.certificate.registration)
  have opened := intro.opened (Foundation.installed r.certificate.registration)
    r.request.color f (Foundation.action r.request.color) (.lam (.lam (.var 1)))
  have take : Forward p (Eliminators.apps (.lam (.lam (.var 1)))
      [f,intro.proof k r.request.color]) f := by
    simpa [Eliminators.instantiate,Eliminators.read] using
      Foundation.betaTwo p f (intro.proof k r.request.color) (.var 1)
  exact .trans (.app (.trans opened take) .refl)
    (Foundation.observable (a := r.request.data.family.id) solution.evidence.path.closed step).extended

abbrev Action (q : Request src) := Carrier q → Carrier q

-- The decoded word fixes the table for this particular witness. It
-- need not be determined by the public equations alone.
structure Denotes (r : RefinedProgram snap src) (e : Index.Proof) (f : Raw)
    (g : Action r.request) : Prop where
  solution : Solution r e f
  decoded : ∃ js short, ModuleClassPath.decode r.inventory e = some (js,short) ∧
    ∀ i, PathTape.Path r.inventory.edges i.val js (g i).val
  equations : ∀ p, ∀ h : p ∈ r.request.samples.pairs,
    g ⟨p.1,(r.request.bounds p h).1⟩ = ⟨p.2,(r.request.bounds p h).2⟩
  computed : ∀ i, Forward (environment r.certificate.registration)
    (.app f (raw r.request i)) (raw r.request (g i))
  opened : ∀ intro : r.request.points.Intro, ∀ i,
    let k := foundationKeys r.certificate.registration
    Forward (Foundation.extend k (environment r.certificate.registration))
      (intro.observe k r.request.color f (raw r.request i)) (raw r.request (g i))

theorem total (solution : Solution r e f) : ∃ g, Denotes r e f g := by
  obtain ⟨js,short,paths,active,size,one,typed,body,_⟩ := solution.path
  have via : Paths r.inventory js := by
    rw [Paths,r.endpoints.2.2]
    exact paths
  have lt (i : Carrier r.request) : i.val < r.inventory.d.ctors.length := by
    rw [r.endpoints.2.1]
    exact i.isLt
  let g : Action r.request := fun i => ⟨run r.inventory js i.val,by
    simpa only [r.endpoints.2.1] using (run_path via (lt i)).1⟩
  have applyAt (i : Carrier r.request) : Forward (environment r.certificate.registration)
      (.app f (raw r.request i)) (raw r.request (g i)) := by
    have step := run_forward via short (lt i)
    rw [r.endpoints.2.1,← body] at step
    exact step
  have decoded := (ModuleClassPath.realize via active size short one).2.2.2
  rw [← typed] at decoded
  exact ⟨g,solution,⟨js,short,decoded,fun i => (run_path via (lt i)).2⟩,
    fun p h => Fin.ext (run_eq (inv := r.inventory) (paths p h)),applyAt,
    fun intro i => projected solution (applyAt i) intro⟩

-- Uniqueness is for the table extracted from this caller. It uses
-- determinism of the inventory and makes no confluence assumption.
theorem Denotes.unique {g h : Action r.request} {other : Raw}
    (left : Denotes r e f g) (right : Denotes r e other h) : g = h := by
  obtain ⟨js,_,decode,via⟩ := left.decoded
  obtain ⟨_,_,same,also⟩ := right.decoded
  cases (Prod.mk.inj (Option.some.inj (decode.symm.trans same))).1
  funext i
  exact Fin.ext ((run_eq (inv := r.inventory) (via i)).symm.trans
    (run_eq (inv := r.inventory) (also i)))

theorem Denotes.subjects {g : Action r.request} (given : Denotes r e f g)
    {W a x} (member : Subject.member r.request.data W a x) :
    ∃ i, x = tree r.request i ∧ Subject.member r.request.data W a (tree r.request (g i)) ∧
      Forward (environment r.certificate.registration)
        (.app f (raw r.request i)) (raw r.request (g i)) := by
  obtain ⟨addr,i,same⟩ := (members _ _ _ _).mp member
  exact ⟨i,same,(members _ _ _ _).mpr ⟨addr,g i,rfl⟩,given.computed i⟩

variable {t : Target snap} {r : RefinedProgram snap t.src}

-- Recover the exact caller from one checked assignment. No proof graph
-- or witness to reachability is required as a second input.
theorem assignment (front : t.front = .refined r) {words}
    (ok : Record.check t.tape words = true) :
    ∃ xs g, Record.prepare t.program.tape words = some xs ∧
      Denotes r (r.program.evidence (Record.values xs)) (r.typed.rawF (Record.values xs)) g := by
  obtain ⟨xs,ready,_⟩ := t.sound ok
  obtain ⟨g,action⟩ := total (RefinedCorrect.assignment front ok ready)
  exact ⟨xs,g,ready,action⟩

theorem established_iff
    (built : target snap = some t) (front : t.front = .refined r) :
    GoldModules.Established snap ↔ ∃ e f g, Denotes r e f g := by
  rw [RefinedCorrect.established_iff built front,RefinedCorrect.reachable_iff built front]
  exact ⟨fun ⟨e,f,w⟩ => ⟨e,f,total w⟩,fun ⟨e,f,_,d⟩ => ⟨e,f,d.solution⟩⟩

#print axioms tree_injective
#print axioms members
#print axioms model
#print axioms constructor
#print axioms raw_typed
#print axioms application
#print axioms total
#print axioms Denotes.unique
#print axioms Denotes.subjects
#print axioms assignment
#print axioms established_iff
end No.RefinedModel
