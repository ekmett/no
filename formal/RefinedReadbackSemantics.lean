import ModuleClassNames
import ActiveNames
import LFReference
import RefinedReadback
import RefinedAssignment

/- Elaboration of the named caller and erased Church introduction.
   Name lookup starts from the printed calls, independently of the
   assignment. Compare the result with the plan's exact inverse. -/
namespace No.RefinedReadback
set_option autoImplicit false
open EventText
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (RefinedProgram Target)
open ModuleClassPath (raw)
open RefinedAssignment (Exact)
open Explicit (Raw)
open Foundation (Samples)
open EventText.Classes (foundationKeys)

variable {snap : Snapshot} {src : ModuleSource.Source}

def resolveHead (r : RefinedProgram snap src) (name : String) : Option Nat := do
  let object ← ModuleAssembly.resolve r.request.scope (ModuleAssembly.qualifier src.entry) name
  let objects := r.certificate.registration.header.objects.map Prod.fst
  r.inventory.labels.find? fun j => objects[j]? == some object

namespace Script

def labels (s : Script) (r : RefinedProgram snap src) :=
  s.calls.mapM (resolveHead r)

def assignment (s : Script) (r : RefinedProgram snap src) : Option (List Nat) := do
  RefinedAssignment.inputs r (← s.labels r) s.bare

-- The outermost head appears first in the printed application chain.
def function (s : Script) (r : RefinedProgram snap src) : Option Raw := do
  let js ← s.labels r
  let head := ModuleClassTransitions.command r.request.atom r.inventory.dict
  return match s.bare,js with
    | true,[j] => head j
    | _,_ => .lam (js.reverse.foldr (fun j arg => .app (head j) arg) (.var 0))

def evidence {α : Type} : Samples α → Raw
  | .leaf .. => .lam (.lam (.var 0))
  | .both l r => .pair (evidence l) (evidence r)

def church (f proof : Raw) : Raw :=
  .lam (.lam (.app (.app (.var 0) f) proof))

def binding (s : Script) (r : RefinedProgram snap src) : Option (String × Raw) := do
  return (s.goal,church (← s.function r) (evidence s.samples))

end Script

private def identities : (s : Samples Raw) → s.Choices
  | .leaf .. => true
  | .both l r => (identities l,identities r)

def canonical (s : Samples Raw) : s.Intro := ⟨true,identities s⟩

theorem evidence_eq (s : Samples Raw) (k : Foundation.Keys) (a : Raw) :
    (canonical s).proof k a = Script.evidence s := by
  induction s with
  | leaf => rfl
  | both l r ih jh =>
    have eq := congr (congrArg Raw.pair ih) jh
    exact eq

private theorem evidence_map {α β : Type} (f : α → β) (s : Samples α) :
    Script.evidence (s.map f) = Script.evidence s := by
  induction s with
  | leaf => rfl
  | both l r ih jh =>
    have eq := congr (congrArg Raw.pair ih) jh
    exact eq

private theorem fixed {α : Type} (s : Samples α) :
    Eliminators.lift 2 0 (Script.evidence s) = Script.evidence s := by
  induction s with
  | leaf => rfl
  | both l r ih jh =>
    have eq := congr (congrArg Raw.pair ih) jh
    exact eq

variable {t : Target snap} {r : RefinedProgram snap t.src}
    {js words : List Nat} {short : Bool} {s : Script}

theorem canonical_term_at (s : Samples Nat) (k : Foundation.Keys) (a b : Raw)
    {f : Raw} (closed : Eliminators.Scoped 0 f) :
    (canonical (s.map Raw.atom)).termAt k a b f = (Script.church f (Script.evidence s),[]) := by
  rw [Samples.Intro.termAt,evidence_eq,Eliminators.lift_fixed closed.no_bound,fixed,evidence_map]
  rfl

#print axioms canonical_term_at

theorem canonical_term (q : RefineSource.Request src) (k : Foundation.Keys)
    {f : Raw} (closed : Eliminators.Scoped 0 f) :
    (canonical q.points).term k q.color f = (Script.church f (Script.evidence q.samples),[]) := by
  rw [Samples.Intro.term,evidence_eq,Eliminators.lift_fixed closed.no_bound,fixed]
  simp only [RefineSource.Request.points,RefineSource.Request.keys,evidence_map]
  rfl

private theorem inventory (front : t.front = .refined r) {j : Nat} (mem : j ∈ r.inventory.labels) :
    GoldModules.Authorized r.request r.certificate r.inventory.dict j := by
  have source : GoldModules.RefinedAdmissible snap t.src r.request r.certificate r.inventory := by
    have witness := GoldModules.admissible t
    rwa [GoldModules.Admitted,front] at witness
  obtain ⟨e,hit,_,rfl⟩ := r.inventory.total r.inventory.states mem
  exact source.action hit

private theorem used (ok : Exact t r js short words) : js ⊆ r.inventory.labels := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ r.inventory.nonempty
  exact ModuleClassPath.labels_used (inv := r.inventory) (ok.calls.1 p hp)

structure Head {src : ModuleSource.Source} (r : RefinedProgram snap src) (name : String)
    (j : Nat) : Prop where
  valid : LFReference.Valid name
  resolved : ModuleAssembly.resolve r.request.scope (ModuleAssembly.qualifier src.entry) name =
    some name
  registered : ∃ ty, r.certificate.registration.header.objects[j]? = some (name,ty)
  visible : ModuleClassAssembly.Visible r.request.caller name
  authorized : GoldModules.Authorized r.request r.certificate r.inventory.dict j
  selected : resolveHead r name = some j

variable {objects names : List String}

theorem Names.position (listed : Names objects js names) :
    ∀ (i j : Nat), js[i]? = some j → ∃ name, names[i]? = some name ∧ objects[j]? = some name := by
  induction listed with
  | nil => simp
  | cons slot _ ih =>
    rintro (_|i) j hit
    · cases Option.some.inj hit
      exact ⟨_,rfl,slot⟩
    · exact ih i j hit

theorem Names.length (listed : Names objects js names) : names.length = js.length := by
  induction listed <;> simp_all

private theorem restore (listed : Names objects js names) (resolve : String → Option Nat)
    (ok : ∀ j ∈ js, ∀ name, objects[j]? = some name → resolve name = some j) :
    names.mapM resolve = some js := by
  induction listed with
  | nil => rfl
  | cons slot _ ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.mapM_cons,first _ slot,ih rest]
    rfl

structure Semantics (t : Target snap) (r : RefinedProgram snap t.src)
    (js : List Nat) (short : Bool) (words : List Nat) (s : Script) : Prop where
  original : Exact t r js short words
  matched : Matches r js short s
  ordered : ∀ (i j : Nat), js[i]? = some j → ∃ name, s.calls[i]? = some name ∧ Head r name j
  slots : s.labels r = some js
  caller : s.function r = some (raw r.inventory js short)
  record : s.assignment r = some words
  binding : s.binding r = some (r.request.claim.name,
    Script.church (raw r.inventory js short) (Script.evidence s.samples))
  canonicalForm :
    let q := r.request
    let k := foundationKeys r.certificate.registration
    (canonical q.points).term k q.color (raw r.inventory js short) =
      (Script.church (raw r.inventory js short) (Script.evidence s.samples),[])
  typing :
    let q := r.request
    let k := foundationKeys r.certificate.registration
    RefineClosed.Typing q r.certificate (q.points.goal k q.color).1
      (Script.church (raw r.inventory js short) (Script.evidence s.samples))

private theorem assemble (ok : Exact t r js short words) (m : Matches r js short s)
    (heads : ∀ j ∈ js, ∀ name, (r.certificate.registration.header.objects.map Prod.fst)[j]? =
      some name → Head r name j) :
    Semantics t r js short words s := by
  have slots : s.labels r = some js :=
    restore m.calls (resolveHead r) fun j mem name slot => (heads j mem name slot).selected
  have calls : s.function r = some (raw r.inventory js short) := by
    simp only [Script.function,slots,m.bare,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [ModuleClassPath.raw_fold]
    simp only [ModuleClassTransitions.Inventory.raw,r.endpoints.1]
    rfl
  have terms := canonical_term r.request (foundationKeys r.certificate.registration)
    ok.solution.evidence.path.closed
  rw [← m.samples] at terms
  refine ⟨ok,m,?_,slots,calls,?_,?_,terms,?_⟩
  · intro i j hit
    obtain ⟨name,known,slot⟩ := m.calls.position i j hit
    exact ⟨name,known,heads j (List.mem_of_getElem? hit) name slot⟩
  · simp [Script.assignment,slots,m.bare,ok.input]
  · simp [Script.binding,calls,m.goal]
  · have typed := ok.solution.typing (canonical r.request.points)
    rw [terms] at typed
    exact typed

theorem Head.provider {r : RefinedProgram snap src} {name : String} {j : Nat} (h : Head r name j) :
    ∃ p, r.request.assembly.providers[r.inventory.dict -
        ModuleClassClosed.first r.certificate.registration]? = some p ∧
      p.inst.carrier = r.request.data.name ∧
      ModuleClassAssembly.Provided r.request.caller p ∧ ModuleClassClosed.Direct src.entry.imports p := by
  obtain ⟨_,_,_,_,p⟩ := h.authorized.2
  exact ⟨_,p⟩

-- The printed spelling can be read back against the public scope and
-- active inventory without consulting the original sequence of slots.
private theorem resolve_eq (ok : Exact t r js short words)
    {j : Nat} {name : String} (mem : j ∈ js)
    (slot : (r.certificate.registration.header.objects.map Prod.fst)[j]? = some name)
    (resolved : ModuleAssembly.resolve r.request.scope (ModuleAssembly.qualifier t.src.entry)
      name = some name) : resolveHead r name = some j := by
  simp only [resolveHead,resolved,Option.bind_eq_bind,Option.bind_some]
  cases result : r.inventory.labels.find? (fun i =>
      (r.certificate.registration.header.objects.map Prod.fst)[i]? == some name) with
  | none =>
    exact False.elim (List.find?_eq_none.mp result _ (used ok mem) (beq_iff_eq.mpr slot))
  | some k =>
    have other := inventory ok.front (List.mem_of_find?_eq_some result)
    have hit := List.find?_some result
    exact congrArg some (GoldModules.active_unique (r:=r) other (ok.authorized j mem)
      (beq_iff_eq.mp hit) slot)

theorem Head.origin {r : RefinedProgram snap src} {j : Nat} {name : String} (h : Head r name j) :
    (r.request.assembly.probe.methods.map Prod.fst ++
      r.request.assembly.probe.helpers.map Classes.Helper.name)[j-(r.certificate.registration.unpack+1)]? =
      some name := by
  apply h.authorized.origin
  obtain ⟨ty,entry⟩ := h.registered
  rw [List.getElem?_map,entry]
  rfl

theorem Semantics.unique {ys : List Nat} {form : Bool} {other : List Nat}
    (p : Semantics t r js short words s) (q : Semantics t r ys form other s) :
    js = ys ∧ short = form ∧ words = other :=
  ⟨Option.some.inj (p.slots.symm.trans q.slots),p.matched.bare.symm.trans q.matched.bare,
    Option.some.inj (p.record.symm.trans q.record)⟩

theorem Semantics.form (p : Semantics t r js short words s) :
    s.calls ≠ [] ∧ (s.bare = true → s.calls.length = 1) := by
  obtain ⟨_,ne,_,one,_⟩ := p.original.calls
  have pos := List.length_pos_iff.mpr ne
  rw [p.matched.bare,p.matched.calls.length]
  exact ⟨List.length_pos_iff.mp (p.matched.calls.length.symm ▸ pos),one⟩

theorem Semantics.inhabitant {name : String} {body : Raw}
    (p : Semantics t r js short words s) (printed : s.binding r = some (name,body)) :
    name = r.request.claim.name ∧
      ∃ flow, Subject.Replay.Has (Foundation.signature r.certificate.registration)
        body (r.request.points.goal (foundationKeys r.certificate.registration)
          r.request.color).1 flow ∧ Usage.run flow [] = some [] := by
  cases Option.some.inj (printed.symm.trans p.binding)
  exact ⟨rfl,p.typing.inhabitant⟩

-- Every occurrence, including a repeated observation, occupies the
-- original branch of the written predicate.
theorem Semantics.observations (p : Semantics t r js short words s) :
    RefineSource.Observed r.request.toGoal r.request.claim.predicate s.samples := by
  rw [p.matched.samples]
  exact r.request.observations

theorem Semantics.valid (p : Semantics t r js short words s) :
    ∀ name ∈ s.calls, LFReference.Valid name := by
  intro name mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have hi := (List.getElem?_eq_some_iff.mp hit).choose
  rw [p.matched.calls.length] at hi
  obtain ⟨x,eq,h⟩ := p.ordered i _ (List.getElem?_eq_getElem hi)
  cases Option.some.inj (eq.symm.trans hit)
  exact h.valid

-- The only inputs are exact recovery of the assignment and the
-- renderer's correspondence between slots and printed names.
theorem semantics (ok : Exact t r js short words) (m : Matches r js short s) :
    Semantics t r js short words s := by
  apply assemble ok m
  intro j mem name slot
  obtain ⟨valid,resolved,_⟩ := lexical (r:=r) (ok.authorized j mem) slot
  have auth := ok.authorized j mem
  refine ⟨valid,resolved,?_,?_,auth,resolve_eq ok mem slot resolved⟩
  · rw [List.getElem?_map] at slot
    obtain ⟨⟨nm,ty⟩,atIndex,rfl⟩ := Option.map_eq_some_iff.mp slot
    exact ⟨ty,atIndex⟩
  · obtain ⟨_,_,atHead,visible,_⟩ := auth.2
    rwa [← Option.some.inj (atHead.symm.trans slot)]

#print axioms canonical_term
#print axioms Head.provider
#print axioms Head.origin
#print axioms Semantics.form
#print axioms Semantics.unique
#print axioms Semantics.inhabitant
#print axioms Semantics.observations
#print axioms Semantics.valid
#print axioms semantics
end No.RefinedReadback
