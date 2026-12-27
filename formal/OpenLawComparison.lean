import OpenLawTemplateTarget
import OpenLawRelated
import OpenLawCaller
import ChoiceFrame
import ChoicePropagation

/- Classify the actual syntax of the checked service before spending
   any catalog budget. Existing pins still use the same emitter. -/
namespace No.OpenLaw.Related
set_option autoImplicit false
open Explicit (Raw)
open EventText (strip closeLams)
open EventText.ModuleSource (Source)
open EventText.ModuleSnapshot (Snapshot resolve)
open ChoiceRelation (Valid)

variable {snap : Snapshot} {src : Source} {p : Problem src}

abbrev trailer (snap : Snapshot) :=
  LFRelative.Tagged.frameData 9 (ModuleFrame.frame snap) snap.entry.path

structure Target (snap : Snapshot) {src : Source} (p : Problem src) where
  resolved : resolve snap = some src
  size : (ModuleFrame.frame snap).utf8ByteSize ≤ 262144
  active : ¬∀ n ∈ p.menu.widths, n = 1
  block : ChoiceRelation.Tape
  built : ChoiceRelation.build p.menu.widths p.tests = some block
  tape : Record.Plan
  layout : tape = ChoiceRelation.framed block (trailer snap)
  text : String
  rendered : text = Compare.render tape
  decoded : TextRecord.decodePlan text = some tape

def zeroes (p : Problem src) := List.replicate p.menu.widths.length 0

inductive Publication (snap : Snapshot) {src : Source} (p : Problem src) where
  | direct (body : Raw) (fixed : ∀ n ∈ p.menu.widths, n = 1)
      (valid : Valid p.menu.widths p.tests (zeroes p))
      (made : p.menu.construct (zeroes p) = some body)
  | incompatible (fixed : ∀ n ∈ p.menu.widths, n = 1)
      (conflict : ¬ Valid p.menu.widths p.tests (zeroes p))
  | choices (t : Target snap p)

private def singleton (p : Problem src) :
    Decidable (Valid p.menu.widths p.tests (zeroes p)) :=
  let js := zeroes p
  if ok : ChoiceRelation.inRange p.menu.widths js &&
      p.tests.all (ChoiceRelation.agrees js.toArray) then
    isTrue (by simpa [Valid,List.all_eq_true,ChoiceRelation.range_iff,ChoiceRelation.agrees_iff] using ok)
  else
    isFalse (by simpa [Valid,List.all_eq_true,ChoiceRelation.range_iff,ChoiceRelation.agrees_iff] using ok)

def publish (resolved : resolve snap = some src) (p : Problem src) :
    Option (Publication snap p) := do
  if fixed : ∀ n ∈ p.menu.widths, n = 1 then
    let _inst := singleton p
    if ok : Valid p.menu.widths p.tests (zeroes p) then
      let ⟨body,h⟩ ← (p.menu.construct (zeroes p)).attach
      return .direct body fixed ok h
    else return .incompatible fixed ok
  else
    let frame := ModuleFrame.frame snap
    if small : frame.utf8ByteSize ≤ 262144 then
      let ⟨b,h⟩ ← (ChoiceRelation.build p.menu.widths p.tests).attach
      let out ← RecordIO.publish b.plan 9 frame snap.entry.path
      return .choices ⟨resolved,small,fixed,b,h,out.tape,out.layout,out.text,out.rendered,out.decoded⟩
    failure

def Target.encode (t : Target snap p) (caller : Raw) : Option (List Nat) := do
  let body ← strip p.frame.binders.length caller
  t.block.encode (← p.menu.choices body)

def Target.decode (t : Target snap p) :=
  RecordIO.decode t.tape p.frame.binders.length fun cells => p.menu.construct (t.block.decode cells)

def Target.project (t : Target snap p) := RecordIO.project p.request t.encode

def inconsistent := "no caller in this plan satisfies all the equations"

inductive Failure where
  | inconsistent
  | unsupported
  | exhausted
  | failed
  | encoding

def Failure.message : Failure → String
  | .inconsistent => Related.inconsistent
  | .unsupported => "unsupported source search for these comparisons. Supply a checked caller."
  | .exhausted => "comparison search budget exhausted. Supply a checked caller."
  | .failed => "could not validate the proposed caller"
  | .encoding => "could not encode the proposed caller"

def Target.propose (t : Target snap p) : Except Failure (List Nat) :=
  match ChoiceRelation.solve p.menu.widths p.tests with
  | .found js _ =>
    match t.block.encode js with
    | some ws => .ok ws
    | none => .error .encoding
  | .impossible _ => .error .inconsistent
  | .unsupported => .error .unsupported
  | .exhausted => .error .exhausted
  | .failed => .error .failed

def Target.solve (t : Target snap p) : Except String (List Nat) :=
  t.propose.mapError Failure.message

structure Selected (snap : Snapshot) where
  modules : ModuleApplications.target snap = none
  single : snap.files = []
  src : Source
  resolved : resolve snap = some src
  different : ∃ q, parse src = some q ∧ ∃ s, service q = some s ∧ ¬s.pins
  problem : Problem src
  built : compile src = some problem
  policy : ¬ Template.large (ModuleApplications.size snap + 2) problem.batch
  result : Publication snap problem
  issued : publish resolved problem = some result

def Selected.target (v : Selected snap) : Option (Target snap v.problem) :=
  match v.result with
  | .choices t => some t
  | _ => none

def Selected.publicCaller (v : Selected snap) : Option Raw :=
  match v.result with
  | .direct body .. => some (closeLams v.problem.frame.binders.length body)
  | _ => none

def Selected.diagnostic (v : Selected snap) : String :=
  match v.result with
  | .incompatible .. => inconsistent
  | .direct .. => OpenLawRoute.determined
  | .choices _ => "a private choice is required"

#print axioms publish
#print axioms Target.solve
end No.OpenLaw.Related

namespace No.OpenLawRoute
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot resolve)
open OpenLaw

inductive Decision (snap : Snapshot) where
  | previous (front : Front snap)
  | comparison (v : Related.Selected snap)
  | permutation (v : Template.Selected snap)

-- A batch carries all original source laws, checked once. There is
-- exactly one choice of representation before any branch discovery.
private theorem same_policy {src q} {s : Service q}
    (parsed : parse src = some q) (ready : service q = some s) {b : Related.Batch s}
    (seen : q.claims.foldlM (Related.accept s) {} = some b)
    {q' : Request} {s' : Service q'}
    (parsed' : parse src = some q') (ready' : service q' = some s') {b' : Related.Batch s'}
    (seen' : q'.claims.foldlM (Related.accept s') {} = some b')
    (n : Nat) : Template.large n b = Template.large n b' := by
  cases Option.some.inj (parsed.symm.trans parsed')
  cases Option.some.inj (ready.symm.trans ready')
  cases Option.some.inj (seen.symm.trans seen')
  rfl

def decide (snap : Snapshot) : Option (Decision snap) := do
  match prior : ModuleApplications.target snap with
  | some t => return .previous (.ordinary t)
  | none =>
    if one : snap.files = [] then
      let ⟨src,resolved⟩ ← (resolve snap).attach
      let ⟨q,parsed⟩ ← (parse src).attach
      let ⟨s,prepared⟩ ← (service q).attach
      if pins : s.pins then
        let ⟨c,checked⟩ ← (constrain s parsed prepared).attach
        let v ← finish prior one resolved c ((constraints_at s parsed prepared).trans checked)
        return .previous (.laws v)
      else
        let ⟨b,seen⟩ ← (q.claims.foldlM (Related.accept s) {}).attach
        if large : Template.large (ModuleApplications.size snap + 2) b then
          let ⟨p,built⟩ ← (Template.compileAt parsed prepared b seen).attach
          let ⟨out,issued⟩ ← (Template.publish resolved p).attach
          return .permutation ⟨prior,one,src,resolved,⟨q,parsed,s,prepared,pins⟩,
            p,(Template.compile_at parsed prepared b seen).trans built,
            (same_policy parsed prepared seen p.parsed p.prepared p.checked (ModuleApplications.size snap + 2)) ▸ large,out,issued⟩
        else
          let ⟨p,built⟩ ← (Related.compileBatch parsed prepared b seen).attach
          let ⟨out,issued⟩ ← (Related.publish resolved p).attach
          return .comparison ⟨prior,one,src,resolved,⟨q,parsed,s,prepared,pins⟩,
            p,(Related.compile_batch parsed prepared b seen).trans built,
            (same_policy parsed prepared seen p.parsed p.prepared p.checked (ModuleApplications.size snap + 2)) ▸ large,out,issued⟩
    failure

variable {snap : Snapshot}

private theorem pinned {src} (c : Constraints src) : c.frame.pins := by
  rw [Service.pins,List.all_eq_true]
  intro a mem
  obtain ⟨o⟩ := c.observed a mem
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨o.origin ▸ o.called,o.stated⟩,o.plain⟩

private theorem decide_laws (v : Selected snap) : decide snap = some (.previous (.laws v)) := by
  have pins := pinned v.laws
  have ready := (constraints_at v.laws.frame v.laws.parsed v.laws.prepared).symm.trans v.checked
  unfold decide
  split
  · rename_i _ ok; rw [v.prior] at ok; contradiction
  simp only [dif_pos v.single,Option.attach_eq_some _ ⟨_,v.resolved⟩,Option.bind_eq_bind,
    Option.bind_some,Option.attach_eq_some _ ⟨_,v.laws.parsed⟩,
    Option.attach_eq_some _ ⟨_,v.laws.prepared⟩,dif_pos pins,
    Option.attach_eq_some _ ⟨_,ready⟩,finish,Option.attach_eq_some _ ⟨_,v.built⟩,
    Option.attach_eq_some _ ⟨_,v.issued⟩]
  rfl

theorem decide_previous_iff {f : Front snap} :
    decide snap = some (.previous f) ↔ dispatch snap = some f := by
  cases f with
  | laws v => exact iff_of_true (decide_laws v) (dispatch_laws_iff.mpr v.chosen)
  | ordinary t =>
    rw [dispatch_ordinary_iff]
    unfold decide
    split
    · simp [*]
    rename_i eq
    conv => rhs; rw [eq]
    constructor
    · intro h
      split at h
      · obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
        · obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only at h
          split at h <;> obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h <;>
            obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h <;> cases h
      · cases h
    · intro h; cases h

#print axioms decide_previous_iff
end No.OpenLawRoute

namespace No.OpenLaw.Related
variable {snap : EventText.ModuleSnapshot.Snapshot} (v : Selected snap)

theorem Selected.chosen : OpenLawRoute.decide snap = some (.comparison v) := by
  obtain ⟨q,parsed,s,ready,pins⟩ := v.different
  have notPinned : ¬ v.problem.frame.pins := by
    cases Option.some.inj (parsed.symm.trans v.problem.parsed)
    cases Option.some.inj (ready.symm.trans v.problem.prepared)
    exact pins
  have built := (compile_batch v.problem.parsed v.problem.prepared v.problem.batch
    v.problem.checked).symm.trans v.built
  unfold OpenLawRoute.decide
  split
  · rename_i _ ok; rw [v.modules] at ok; contradiction
  simp only [dif_pos v.single,Option.attach_eq_some _ ⟨_,v.resolved⟩,Option.bind_eq_bind,
    Option.bind_some,Option.attach_eq_some _ ⟨_,v.problem.parsed⟩,
    Option.attach_eq_some _ ⟨_,v.problem.prepared⟩,dif_neg notPinned,
    Option.attach_eq_some _ ⟨_,v.problem.checked⟩,dif_neg v.policy,
    Option.attach_eq_some _ ⟨_,built⟩,Option.attach_eq_some _ ⟨_,v.issued⟩]
  rfl

include v in
theorem Selected.prior : OpenLawRoute.dispatch snap = none := by
  cases h : OpenLawRoute.dispatch snap with
  | none => rfl
  | some f =>
    have same := v.chosen.symm.trans (OpenLawRoute.decide_previous_iff.mpr h)
    cases same

theorem Selected.unique (w : Selected snap) : v = w := by
  have same := v.chosen.symm.trans w.chosen
  cases same
  rfl

#print axioms Selected.prior
#print axioms Selected.unique
end No.OpenLaw.Related

namespace No.OpenLaw.Template
variable {snap : EventText.ModuleSnapshot.Snapshot} (v : Selected snap)

theorem Selected.chosen : OpenLawRoute.decide snap = some (.permutation v) := by
  obtain ⟨q,parsed,s,ready,pins⟩ := v.different
  have notPinned : ¬ v.problem.frame.pins := by
    cases Option.some.inj (parsed.symm.trans v.problem.parsed)
    cases Option.some.inj (ready.symm.trans v.problem.prepared)
    exact pins
  have built := (compile_at v.problem.parsed v.problem.prepared v.problem.batch
    v.problem.checked).symm.trans v.built
  unfold OpenLawRoute.decide
  split
  · rename_i _ ok; rw [v.modules] at ok; contradiction
  simp only [dif_pos v.single,Option.attach_eq_some _ ⟨_,v.resolved⟩,Option.bind_eq_bind,
    Option.bind_some,Option.attach_eq_some _ ⟨_,v.problem.parsed⟩,
    Option.attach_eq_some _ ⟨_,v.problem.prepared⟩,dif_neg notPinned,
    Option.attach_eq_some _ ⟨_,v.problem.checked⟩,dif_pos v.policy,
    Option.attach_eq_some _ ⟨_,built⟩,Option.attach_eq_some _ ⟨_,v.issued⟩]
  rfl

include v in
theorem Selected.prior : OpenLawRoute.dispatch snap = none := by
  cases h : OpenLawRoute.dispatch snap with
  | none => rfl
  | some f =>
    have same := v.chosen.symm.trans (OpenLawRoute.decide_previous_iff.mpr h)
    cases same

theorem Selected.unique (w : Selected snap) : v = w := by
  have same := v.chosen.symm.trans w.chosen
  cases same
  rfl

#print axioms Selected.prior
#print axioms Selected.unique
end No.OpenLaw.Template
