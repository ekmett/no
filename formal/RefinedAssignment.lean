import RefinedSolve
import RefinedModel

/- A successful word supplies the exact assignment to the tagged public
   plan. Replay it without shortening the word or changing caller form. -/
namespace No.RefinedAssignment
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target RefinedProgram)
open ModuleClassPath (Paths typed raw decode)
set_option autoImplicit false

structure Exact {snap : Snapshot} (t : Target snap) (r : RefinedProgram snap t.src)
    (js : List Nat) (short : Bool) (words : List Nat) : Prop where
  front : t.front = .refined r
  input : inputs r js short = some words
  checked : Record.check t.tape words = true
  parsed : GoldWriterInput.parse t.text.toUTF8 (GoldValues.encode words) = .ok (t.text,words)
  decoded : decode r.inventory (typed r.inventory js short) = some (js,short)
  cells : ∃ body,
    let xs := body ++ Compare.publicData (ModuleFrame.frame snap)
    Record.Binds r.program.tree.slots words body ∧ (∀ x ∈ body, x ≤ 1) ∧
    Record.prepare t.program.tape words = some xs ∧
    Record.prepare t.tape words = some (xs ++ [ModuleApplications.size snap,1]) ∧
    r.program.evidence (Record.values xs) = typed r.inventory js short ∧
    r.typed.rawF (Record.values xs) = raw r.inventory js short

variable {snap : Snapshot} {t : Target snap} {r : RefinedProgram snap t.src}
    {js words : List Nat} {short : Bool}

theorem complete (front : t.front = .refined r) (path : Paths r.inventory js)
    (ne : js ≠ []) (size : js.length ≤ r.inventory.horizon)
    (short : Bool) (one : short = true → js.length = 1) :
    ∃ words, Exact t r js short words := by
  obtain ⟨words,body,input,binding,bits,read⟩ :=
    ModuleClassPath.complete r.built path ne size short one
  obtain ⟨b,built,slots,gates,_⟩ := ModuleClassPath.compile_ok r.built
  let data := Compare.publicData (ModuleFrame.frame snap)
  obtain ⟨accepted,term,expr⟩ := read _ (PermutationTape.stored [] body data)
  have fit (x) (mem : x ∈ [] ++ data) : x < 2^256 :=
    Nat.lt_trans (ModuleFrame.public_bound (ModuleFrame.frame snap) x mem) (by decide)
  have shape : t.program.tape = PathTape.framed 256 [] b.toBlock data := by
    rw [Target.program,front]
    change r.typed.q.plan (ModuleFrame.frame snap) = _
    rw [PlanTree.Program.plan,slots,gates]
    rfl
  obtain ⟨ready,ok⟩ := PathTape.frame_ok (b:=b.toBlock) (pre:=[]) (by decide) fit
    (by simpa using SyncPath.addressesForm built) (slots ▸ binding) bits (gates ▸ accepted)
  rw [← shape] at ready ok
  have checked := t.checked.mpr ok
  have bound := (GoldWire.canonical t.decoded).1
  refine ⟨words,front,input,checked,GoldValues.accepted bound.1 bound.2 t.decoded checked,
    (ModuleClassPath.realize path ne size short one).2.2.2,body,binding,bits,ready,?_,term,expr⟩
  rw [t.tagged]
  exact ModuleTag.prepared t.valid ready

#print axioms complete

namespace Exact
variable (ok : Exact t r js short words)
include ok

theorem assigned : GoldWire.Assignment t.text.toUTF8 t.text t.tape (GoldValues.encode words) :=
  ⟨words,ok.parsed,ok.checked⟩

theorem solution : RefinedCorrect.Solution r (typed r.inventory js short)
    (raw r.inventory js short) := by
  obtain ⟨_,_,_,ready,_,proof,body⟩ := ok.cells
  have valid := RefinedCorrect.assignment ok.front ok.checked ready
  rwa [proof,body] at valid

-- Recover authority for this decoded sequence, even when a shorter
-- caller would have met the same predicate.
theorem calls : Paths r.inventory js ∧ js ≠ [] ∧ js.length ≤ r.inventory.horizon ∧
    (short = true → js.length = 1) ∧
    ∀ j ∈ js, GoldModules.Authorized r.request r.certificate r.inventory.dict j := by
  obtain ⟨ys,tag,path,ne,len,form,typedEq,_,auth⟩ := ok.solution.path
  rw [← r.endpoints.2.2] at path
  have recovered := (ModuleClassPath.realize path ne len tag form).2.2.2
  rw [← typedEq,ok.decoded] at recovered
  cases Option.some.inj recovered
  exact ⟨path,ne,len,form,auth⟩

theorem authorized : ∀ j ∈ js, GoldModules.Authorized r.request r.certificate r.inventory.dict j :=
  ok.calls.2.2.2.2

#print axioms calls
#print axioms authorized

-- The decoded word determines the result on every constructor, even
-- when only some inputs are constrained by the written predicate.
theorem denotes : ∃ g,
    RefinedModel.Denotes r (typed r.inventory js short) (raw r.inventory js short) g ∧
    ∀ i, (g i).val = ModuleClassPath.run r.inventory js i.val := by
  obtain ⟨g,action⟩ := RefinedModel.total ok.solution
  obtain ⟨_,_,decoded,via⟩ := action.decoded
  cases (Prod.mk.inj (Option.some.inj (ok.decoded.symm.trans decoded))).1
  exact ⟨g,action,fun i => (ModuleClassPath.run_eq (inv:=r.inventory) (via i)).symm⟩

theorem unique {ys : List Nat} {other : Bool} (same : Exact t r ys other words) :
    js = ys ∧ short = other := by
  obtain ⟨_,_,_,first,_,left,_⟩ := ok.cells
  obtain ⟨_,_,_,second,_,right,_⟩ := same.cells
  have decoded := ok.decoded
  rw [← left,Option.some.inj (first.symm.trans second),right] at decoded
  exact Prod.mk.inj (Option.some.inj (decoded.symm.trans same.decoded))

#print axioms assigned
#print axioms solution
#print axioms denotes
#print axioms unique
end Exact

open ModuleClassSearch (search)

variable (front : t.front = .refined r)
include front

theorem found (hit : (search r.inventory).word = some js) :
    ∃ words, solve r = some words ∧ Exact t r js (js.length == 1) words := by
  obtain ⟨paths,nonempty,bound⟩ := ModuleClassSearch.sound hit
  obtain ⟨words,ok⟩ := complete front paths nonempty bound (js.length == 1) (by simp)
  exact ⟨words,by simp [solve,hit,ok.input],ok⟩

theorem solved (hit : solve r = some words) :
    ∃ js, (search r.inventory).word = some js ∧ Exact t r js (js.length == 1) words := by
  obtain ⟨js,searching,_⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨w,eq,ok⟩ := found front searching
  cases Option.some.inj (eq.symm.trans hit)
  exact ⟨js,searching,ok⟩

-- The converse also preserves the selected form. Reconstructing any
-- passing assignment through the same inverse gives its original words.
theorem replay (checked : Record.check t.tape words = true) :
    ∃ js short, Exact t r js short words := by
  obtain ⟨xs,ready,_⟩ := t.sound checked
  obtain ⟨js,form,via,ne,size,one,term,_⟩ :=
    (RefinedCorrect.assignment front checked ready).evidence.path.path
  obtain ⟨other,ok⟩ := complete front via ne size form one
  have before := t.checked.mp checked
  unfold Target.program at ready before
  rw [front] at ready before
  have same := (PlanTree.replay (source := ModuleFrame.frame snap) r.program ready before).2
  rw [term] at same
  cases Option.some.inj (ok.input.symm.trans same)
  exact ⟨js,form,ok⟩

theorem none_iff : solve r = none ↔ ¬ RefinedCorrect.Reachable r := by
  have no : solve r = none ↔ (search r.inventory).word = none := by
    cases hit : (search r.inventory).word with
    | none => simp [solve,hit]
    | some ys =>
      obtain ⟨_,yes,_⟩ := found front hit
      simp [yes]
  rw [no,ModuleClassSearch.none_iff]
  simp only [Paths,r.endpoints.2.2,RefinedCorrect.Reachable]

-- Compare the cost in calls with every passing assignment on the
-- same public plan. A single helper counts as one specialized call.
theorem minimal (hit : solve r = some words) :
    ∃ js, Exact t r js (js.length == 1) words ∧
      ∀ other, Record.check t.tape other = true →
        ∃ xs ys form, Record.prepare t.program.tape other = some xs ∧
          decode r.inventory (r.program.evidence (Record.values xs)) = some (ys,form) ∧
          js.length ≤ ys.length := by
  obtain ⟨js,found,exact⟩ := solved front hit
  refine ⟨js,exact,?_⟩
  intro other checked
  obtain ⟨xs,ready,_⟩ := t.sound checked
  have path := (RefinedCorrect.assignment front checked ready).evidence.path
  obtain ⟨ys,form,decoded,via,ne,_⟩ := path.recovered
  exact ⟨xs,ys,form,ready,decoded,ModuleClassSearch.optimal found via ne⟩

#print axioms found
#print axioms solved
#print axioms replay
#print axioms none_iff
#print axioms minimal
end No.RefinedAssignment
