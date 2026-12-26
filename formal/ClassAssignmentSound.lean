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

private theorem extend (p : PlanTree.Program h) (text : String)
    {G : Proof → Prop} {r : Route _ _ (full _) G} {out} (hit : TypedPlan.emit r 0 = some out)
    (eq : out.toBlock = p.tree) {body e}
    (bound : Record.Binds out.slots ws body) (fit : ∀ x ∈ body, x < 2^256)
    (put : ∀ v, Compare.Stores v 0 body → Accept out.gates v ∧ out.term v = e) :
    Record.prepare (p.plan text) ws = some (body ++ Compare.publicData text) ∧
    Record.check (p.plan text) ws = true ∧
    p.evidence (Record.values (body ++ Compare.publicData text)) = e := by
  have localAddr := (TypedPlan.cost hit).2.2.2
  obtain ⟨ready,checked⟩ := PlanTree.frame_ok p (words:=ws)
    (by rw [← eq]; exact bound) fit
    (by rw [← eq]; exact fun g hg j hj => by simpa only [Nat.zero_add] using (localAddr g hg j hj).2)
    (by rw [← eq]; exact fun v hv => (put v hv).1) text
  refine ⟨ready,checked,?_⟩
  rw [PlanTree.Program.evidence,← eq]
  refine (put _ ?_).2
  rw [Compare.stores_values]
  intro j hj
  simp [Record.values,List.getElem?_append_left hj,hj]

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
  obtain ⟨ready,checked,term⟩ := extend p frame hit eq bound fit put
  rw [show out.slots = p.tree.slots from congrArg PlanTree.Block.slots eq] at ready checked
  exact ⟨checked,_,ready,⟨G,r,out,hit,eq,term,term.symm ▸ valid⟩,
    (PlanTree.replay p ready checked).2⟩

-- The selected typed term is minimal against every accepted valuation,
-- including terms for which no source graph was supplied.
def Minimum (b : PlanTree.Block s a 0) (e : Proof) :=
  ∀ v, PlanTree.Pinned v 0 b.slots → Accept b.gates v →
    TypedPlan.nodes e ≤ TypedPlan.nodes (b.term v)

theorem preferred (p : PlanTree.Program h) (frame : String) {pick}
    (built : ModuleClassPlan.Chooses p.tree pick) (chosen : pick () = some ws) :
    Record.check (p.plan frame) ws = true ∧ ∃ xs,
      Record.prepare (p.plan frame) ws = some xs ∧
      Minimum p.tree (p.evidence (Record.values xs)) ∧
      p.tree.inputs (p.evidence (Record.values xs)) = some ws := by
  obtain ⟨_,r,out,hit,eq,rfl⟩ := built
  obtain ⟨valid,_,back,least⟩ := TypedPlan.selected hit
  obtain ⟨_,body,found,bound,fit,put⟩ := TypedPlan.complete hit valid
  cases Option.some.inj ((back.trans chosen).symm.trans found)
  obtain ⟨ready,checked,term⟩ := extend p frame hit eq bound fit put
  refine ⟨checked,_,ready,?_,(PlanTree.replay p ready checked).2⟩
  rw [term,← eq]
  exact least

theorem checked (hit : words t = some ws) : Record.check t.tape ws = true := by
  apply t.checked.mpr
  unfold words at hit
  unfold Target.program
  cases front : t.front <;> rw [front] at hit <;> try contradiction
  · rename_i c
    exact (preferred c.program (ModuleFrame.frame snap) (ModuleClassPlan.chooses c.built) hit).1
  · rename_i g
    exact (preferred g.program (ModuleFrame.frame snap) (ModuleGroupedPlan.chooses g.built) hit).1

-- The tagged plan recovers the selected caller, with its exact
-- inverse, in the same context used to check submitted graphs.
def Exact (t : Target snap) (p : PlanTree.Program h) (E : Proof → Prop) (ws : List Nat) :=
  ∃ xs, Record.prepare t.program.tape ws = some xs ∧
    Record.prepare t.tape ws = some (xs ++ [ModuleApplications.size snap,1]) ∧
    let e := p.evidence (Record.values xs)
    Minimum p.tree e ∧ p.tree.inputs e = some ws ∧ E e

private theorem exact_of_frame (p : PlanTree.Program h) {E : Proof → Prop}
    (same : t.program.tape = p.plan (ModuleFrame.frame snap))
    {pick} (built : ModuleClassPlan.Chooses p.tree pick) (hit : pick () = some ws)
    (typed : ∀ {xs}, Record.prepare (p.plan (ModuleFrame.frame snap)) ws = some xs →
      Record.check (p.plan (ModuleFrame.frame snap)) ws = true →
        E (p.evidence (Record.values xs))) :
    Exact t p E ws := by
  obtain ⟨pass,xs,ready,chosen,back⟩ := preferred p (ModuleFrame.frame snap) built hit
  have raw := same.symm ▸ ready
  refine ⟨xs,raw,?_,chosen,back,typed ready pass⟩
  rw [t.tagged]
  exact ModuleTag.prepared t.valid raw

-- Compare the decoded winner with any other record accepted under
-- this same public tag. A supplied graph retains its own assignment.
theorem Exact.least {p : PlanTree.Program h} {E : Proof → Prop}
    (ok : Exact t p E ws) (same : t.program.tape = p.plan (ModuleFrame.frame snap))
    {other xs ys : List Nat}
    (chosen : Record.prepare t.program.tape ws = some xs)
    (ready : Record.prepare t.program.tape other = some ys)
    (pass : Record.check t.tape other = true) :
    TypedPlan.nodes (p.evidence (Record.values xs)) ≤
      TypedPlan.nodes (p.evidence (Record.values ys)) := by
  obtain ⟨_,found,_,winner,_⟩ := ok
  cases Option.some.inj (chosen.symm.trans found)
  have valid := t.checked.mp pass
  rw [same] at ready valid
  exact ModuleClassPlan.replay p
    (G:=fun e => TypedPlan.nodes (p.evidence (Record.values xs)) ≤ TypedPlan.nodes e)
    (fun pins gates => winner _ pins gates) ready valid

#print axioms Exact.least
#print axioms preferred

theorem unary {c : ClassProgram snap t.src} (front : t.front = .classes c) :
    ∃ ws, words t = some ws ∧
      Exact t c.program (fun e => GoldModules.ClassEvidence c.assembly c.certificate e c.contextual) ws := by
  have choice := ModuleClassPlan.chooses c.built
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp choice.total
  refine ⟨ws,?_,exact_of_frame c.program ?_ choice hit
    (fun ready pass => GoldModules.class_evidence c.typed ready pass)⟩
  · rw [words,front]; exact hit
  · rw [Target.program,front]; rfl

theorem grouped {g : GroupedProgram snap t.src} (front : t.front = .grouped g) :
    ∃ ws, words t = some ws ∧
      Exact t g.program (ModuleGroupedEvidence.Evidence g.assembly g.certificate) ws := by
  have choice := ModuleGroupedPlan.chooses g.built
  obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp choice.total
  refine ⟨ws,?_,exact_of_frame g.program ?_ choice hit
    (fun ready pass => ModuleGroupedEvidence.evidence g.typed ready pass)⟩
  · rw [words,front]; exact hit
  · rw [Target.program,front]; rfl

#print axioms member
#print axioms framed
#print axioms checked
#print axioms unary
#print axioms grouped
end No.ClassAssignment
