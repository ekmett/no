import RefinementTyping
import GoldModulesProducer

/- The public claim implies a raw LF inhabitant without supplying a graph.
   On the producer side the very same judgment holds for the inspected
   introduction and payload in the original graph. -/
namespace No.GoldModules
set_option autoImplicit false
open EventText
open EventText.Classes (foundationKeys)
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram target valuesText)
open ModuleClassDeclarations (Certificate)
open ModuleClassTransitions (Inventory)
open RefineSource (Request)
open RefineClosed (Typing TypedGraph Reading)
open Foundation (Intro)
open Explicit (Raw)

variable {snap : Snapshot} {src : ModuleSource.Source} {q : Request src}
    {c : Certificate q.assembly.probe} {inv : Inventory q.assembly c}
    {e : Index.Proof} {f : Raw}

-- The accepted assignment determines a path, including its choice of
-- bare head or lambda. Its indexed check recovers the linear domain.
theorem RefinedEvidence.typing (evidence : RefinedEvidence q c inv e f)
    (source : RefinedAdmissible snap src q c inv) (i : Intro) :
    Typing q c (Foundation.goal (foundationKeys c.registration) q.color q.x q.y).1
      (i.term (foundationKeys c.registration) q.color q.x q.y f).1 := by
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp
    (RefineClosed.evaluates source.inventoried evidence.path)
  have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp evidence.caller.verified).1).2
  rw [evidence.goal] at check
  apply RefineClosed.package_typing (q := q) (c := c) (evidence.intro i).1
  rw [evidence.path.erased]
  exact w.down.checkedErase check

-- All four presentations use the same payload and the same source goal.
theorem Holds.refinement (ok : Holds snap .refined) :
    ∃ (src : ModuleSource.Source) (q : Request src) (c : Certificate q.assembly.probe)
      (inv : Inventory q.assembly c) (e : Index.Proof) (f : Raw),
      RefinedAdmissible snap src q c inv ∧ RefinedEvidence q c inv e f ∧
      ∀ i : Intro, Typing q c (Foundation.goal (foundationKeys c.registration) q.color q.x q.y).1
        (i.term (foundationKeys c.registration) q.color q.x q.y f).1 := by
  obtain ⟨src,q,c,inv,e,f,source,evidence⟩ := ok
  exact ⟨src,q,c,inv,e,f,source,evidence,evidence.typing source⟩

variable {t : Target snap} {dag full : String} {words : List Nat}

def TypedOpening (t : Target snap) (r : RefinedProgram snap t.src) (dag : String)
    (words : List Nat) : Prop :=
  ∃ (read : Reading r.request r.certificate) (xs : List Nat),
    t.readGraph dag = some read.graph ∧ read.Valid dag ∧
    Record.prepare t.program.tape words = some xs ∧
    r.program.evidence (Record.values xs) = read.view.checked.caller.term ∧
    r.typed.rawF (Record.values xs) = read.body ∧
    TypedGraph r.request r.certificate dag read.graph read.sites read.body

theorem Projection.typing (p : Projection dag full t words) {r : RefinedProgram snap t.src}
    (front : t.front = .refined r) : TypedOpening t r dag words := by
  obtain ⟨g,sites,v,xs,f,source,opened,package,view,expanded,scope,ready,_,_,_,_,term,arg,evidence⟩ :=
    p.refined front
  let read : Reading r.request r.certificate := ⟨g,sites,v,f⟩
  have valid : read.Valid dag :=
    ⟨Classes.readFoundation_iff.mpr ⟨f,expanded,package⟩,view,expanded,scope,evidence.path.erased⟩
  obtain ⟨w,_⟩ := Option.isSome_iff_exists.mp
    (RefineClosed.evaluates source.inventoried evidence.path)
  exact ⟨read,xs,opened,valid,ready,term,arg,Reading.typing valid w.down⟩

theorem projected_typing (ok : valuesText dag snap = some full)
    (built : target snap = some t) (label : classify t = .refined) :
    ∃ r words, t.front = .refined r ∧ Projection dag full t words ∧ TypedOpening t r dag words := by
  obtain ⟨_,words,p⟩ := projected ok
  cases Option.some.inj (p.built.symm.trans built)
  obtain ⟨r,front⟩ := (classify_refined t).mp label
  exact ⟨r,words,front,p,p.typing front⟩

#print axioms RefinedEvidence.typing
#print axioms Holds.refinement
#print axioms Projection.typing
#print axioms projected_typing
end No.GoldModules

namespace No.GoldModulesWriter
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target target valuesText)
open GoldModules (Projection TypedOpening)
open Encoding (Bytes)
set_option autoImplicit false

-- Issuance binds both LF judgments to the submitted graph bytes, and
-- to the assignment actually given to the writer on this same tape.
theorem issue_typing {snap : Snapshot} {t : Target snap} {graph : ByteArray}
    {hash : NativeFri.Suite} {mode : GoldProtocol.Mode} {tape proof : Bytes}
    (built : target snap = some t) (label : GoldModules.classify t = .refined)
    (ok : issue hash mode snap graph tape = some proof) :
    ∃ dag full r words, GoldSpine.Original graph dag ∧ t.front = .refined r ∧
      valuesText dag snap = some full ∧ RefineClosed.check t.src dag = true ∧
      Projection dag full t words ∧ TypedOpening t r dag words ∧
      GoldProducer.issue hash mode t.text.toUTF8 full.toUTF8 tape = some proof := by
  obtain ⟨dag,full,original,values,checked,issued⟩ := issue_direct built label ok
  obtain ⟨r,words,front,p,typed⟩ := GoldModules.projected_typing values built label
  exact ⟨dag,full,r,words,original,front,values,checked,p,typed,issued⟩

#print axioms issue_typing
end No.GoldModulesWriter
