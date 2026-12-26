import ClassAssignment
import PlanTreeFrame
import GoldModulesSound

namespace No.ClassAssignment
set_option autoImplicit false
open EventText.ModuleSnapshot (Snapshot)
open ModuleApplications (Target ClassProgram GroupedProgram)
open PlanTree (Scope)
open TypedPlan (Route full)
open ChoiceTape (zeros first)
open Index (Ty Proof)

variable {s : Scope} {a : Ty} {G : Proof → Prop} {r : Route s a (full s) G}
    {b : TypedPlan.Block s a 0 G}

-- Every emitted family has a member. Its zero ordinal vector
-- determines both the caller and the inverse's exact input words.
theorem member (hit : TypedPlan.emit r 0 = some b) :
    let e := r.fill (zeros r.bases)
    r.Represents e ∧ b.inputs e = some (first b.slots) ∧
    ∃ xs, Record.Binds b.slots (first b.slots) xs ∧ (∀ x ∈ xs, x < 2^256) ∧
      ∀ v, Compare.Stores v 0 xs → Accept b.gates v ∧ b.term v = e := by
  intro e
  have encoded : ChoiceTape.Within r.bases (zeros r.bases) ∧
      b.inputs e = some (first b.slots) := by
    simp only [TypedPlan.emit,Option.pbind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨block,built,rfl⟩ := hit
    obtain ⟨inside,back⟩ := ChoiceTape.first_ok built
    refine ⟨inside,?_⟩
    change (r.positions (r.fill (zeros r.bases))).bind block.inputs = some (first block.slots)
    rw [(r.filled inside).2.1,Option.bind_some,back]
  have valid : r.Represents e := ⟨_,encoded.1,rfl⟩
  obtain ⟨ws,xs,back,bind,fit,put⟩ := TypedPlan.complete hit valid
  cases Option.some.inj (encoded.2.symm.trans back)
  exact ⟨valid,encoded.2,xs,bind,fit,put⟩

variable {h : EventText.Header} {snap : Snapshot} {t : Target snap} {ws : List Nat}

def Selected (b : PlanTree.Block s a 0) (e : Proof) :=
  ∃ (G : Proof → Prop) (r : Route s a (full s) G) (out : TypedPlan.Block s a 0 G),
    TypedPlan.emit r 0 = some out ∧ out.toBlock = b ∧
    e = r.fill (zeros r.bases) ∧ r.Represents e

theorem framed (p : PlanTree.Program h) (frame : String)
    (built : ModuleClassPlan.Emitted p.tree) :
    let ws := first p.tree.slots
    Record.check (p.plan frame) ws = true ∧
    ∃ xs, Record.prepare (p.plan frame) ws = some xs ∧
      Selected p.tree (p.evidence (Record.values xs)) ∧
      p.tree.inputs (p.evidence (Record.values xs)) = some ws := by
  obtain ⟨G,r,out,hit,eq⟩ := built
  obtain ⟨valid,_,body,bound,fit,put⟩ := member hit
  have localAddr := (TypedPlan.cost hit).2.2.2
  obtain ⟨ready,checked⟩ := PlanTree.frame_ok p (words:=first p.tree.slots)
    (by rw [← eq]; exact bound) fit
    (by rw [← eq]; exact fun g hg j hj => by simpa only [Nat.zero_add] using (localAddr g hg j hj).2)
    (by rw [← eq]; exact fun v hv => (put v hv).1) frame
  have term : p.evidence (Record.values (body ++ Compare.publicData frame)) = r.fill (zeros r.bases) := by
    rw [PlanTree.Program.evidence,← eq]
    refine (put _ ?_).2
    rw [Compare.stores_values]
    intro j hj
    simp [Record.values,List.getElem?_append_left hj,hj]
  exact ⟨checked,_,ready,⟨G,r,out,hit,eq,term,term.symm ▸ valid⟩,
    (PlanTree.replay p ready checked).2⟩

theorem checked (hit : words t = some ws) : Record.check t.tape ws = true := by
  apply t.checked.mpr
  unfold words at hit
  unfold Target.program
  cases front : t.front <;> rw [front] at hit <;> try contradiction
  · rename_i c
    cases Option.some.inj hit
    exact (framed c.program (ModuleFrame.frame snap) (ModuleClassPlan.emitted c.built)).1
  · rename_i g
    cases Option.some.inj hit
    exact (framed g.program (ModuleFrame.frame snap) (ModuleGroupedPlan.emitted g.built)).1

-- The tagged plan recovers the selected caller, with its exact
-- inverse, in the same context used to check submitted graphs.
def Exact (t : Target snap) (p : PlanTree.Program h) (E : Proof → Prop) (ws : List Nat) :=
  ∃ xs, Record.prepare t.program.tape ws = some xs ∧
    Record.prepare t.tape ws = some (xs ++ [ModuleApplications.size snap,1]) ∧
    let e := p.evidence (Record.values xs)
    Selected p.tree e ∧ p.tree.inputs e = some ws ∧ E e

private theorem exact_of_frame (p : PlanTree.Program h) {E : Proof → Prop}
    (same : t.program.tape = p.plan (ModuleFrame.frame snap))
    (built : ModuleClassPlan.Emitted p.tree)
    (typed : ∀ {xs}, Record.prepare (p.plan (ModuleFrame.frame snap)) (first p.tree.slots) = some xs →
      Record.check (p.plan (ModuleFrame.frame snap)) (first p.tree.slots) = true →
        E (p.evidence (Record.values xs))) :
    Exact t p E (first p.tree.slots) := by
  obtain ⟨pass,xs,ready,chosen,back⟩ := framed p (ModuleFrame.frame snap) built
  have raw := same.symm ▸ ready
  refine ⟨xs,raw,?_,chosen,back,typed ready pass⟩
  rw [t.tagged]
  exact ModuleTag.prepared t.valid raw

theorem unary {c : ClassProgram snap t.src} (front : t.front = .classes c) :
    ∃ ws, words t = some ws ∧
      Exact t c.program (fun e => GoldModules.ClassEvidence c.assembly c.certificate e c.contextual) ws := by
  refine ⟨_,?_,exact_of_frame c.program ?_ (ModuleClassPlan.emitted c.built)
    (fun ready pass => GoldModules.class_evidence c.typed ready pass)⟩
  · rw [words,front]
  · rw [Target.program,front]; rfl

theorem grouped {g : GroupedProgram snap t.src} (front : t.front = .grouped g) :
    ∃ ws, words t = some ws ∧
      Exact t g.program (ModuleGroupedEvidence.Evidence g.assembly g.certificate) ws := by
  refine ⟨_,?_,exact_of_frame g.program ?_ (ModuleGroupedPlan.emitted g.built)
    (fun ready pass => ModuleGroupedEvidence.evidence g.typed ready pass)⟩
  · rw [words,front]
  · rw [Target.program,front]; rfl

#print axioms member
#print axioms framed
#print axioms checked
#print axioms unary
#print axioms grouped
end No.ClassAssignment
