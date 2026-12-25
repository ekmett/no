import SubjectFlow
import SubjectDispatch
import BoundaryWriter
import EventProof

/- Compare the exact LF input and its immediate method. Type checking
   uses the input declarations on both sides. A single ordinary record
   accounts for the two descriptions of the same use of the caller. -/
namespace No.EventText.Subject.Replay
open Eliminators Usage
open Explicit (Raw)

-- Close the common linear slots once, outside the additive choice.
private def joint : Nat → Flow → Flow → Flow
  | 0,l,r => .alt l r
  | n+1,.bind l,.bind r => .bind (joint n l r)
  | _,_,_ => .blocked

private theorem joint_wrap (bs : Telescope) (l r : Flow) :
    joint (slots bs) (wrap bs l) (wrap bs r) = wrap bs (.alt l r) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨q,a⟩ := b
    cases q <;> simp [slots,wrap,Quantitative.scope,joint] at ih ⊢ <;> exact ih

private theorem joint_uses {n l r x} (ok : Footprint.Uses (joint n l r) x) :
    Footprint.Uses l x ∧ Footprint.Uses r x := by
  induction n generalizing l r x with
  | zero => cases ok with | alt a b => exact ⟨a,b⟩
  | succ n ih =>
    cases l <;> cases r <;> cases ok
    rename_i once children
    obtain ⟨left,right⟩ := ih children
    exact ⟨.bind left once,.bind right once⟩

structure Program (src dag after : String) (mode : Rule) where
  s : Source
  g : Graph
  r : Graph
  left : Flow
  right : Flow
  parsed : source src mode = some s
  initial : read s.h s.extra dag = some g
  next : read s.h s.extra after = some r
  aligned : aligns s g
  result : Output s r
  active : s.dispatch = some r.term
  op : g.globals s.op = some (generated s.d.family s.mode)
  actual : ∀ e ∈ s.extra, g.globals e.key = some e.ty
  incoming : checkUnder s g g.term = some left
  outgoing : checkUnder s g r.term = some right

def program (src dag after : String) (mode : Rule) : Option (Program src dag after mode) := do
  let ⟨s,parsed⟩ ← (source src mode).attach
  let ⟨g,initial⟩ ← (read s.h s.extra dag).attach
  if aligned : aligns s g then
    let ⟨r,next⟩ ← (read s.h s.extra after).attach
    if ok : r.name = s.h.name ∧ r.goal = s.goal ∧ r.binders = s.binders ∧
        r.termBinders = [] ∧ s.dispatch = some r.term then
      if env : g.globals s.op = some (generated s.d.family s.mode) ∧
          s.extra.all (fun e => decide (g.globals e.key = some e.ty)) then
        let ⟨l,incoming⟩ ← (checkUnder s g g.term).attach
        let ⟨u,outgoing⟩ ← (checkUnder s g r.term).attach
        guard (EventProof.cells (joint (slots s.scope) l u) ≤ 4096)
        return ⟨s,g,r,l,u,parsed,initial,next,aligned,
          ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩,ok.2.2.2.2,env.1,
          by simpa using env.2,incoming,outgoing⟩
  failure

variable {src dag after : String} {mode : Rule}
namespace Program
variable (p : Program src dag after mode)

def flow := joint (slots p.s.scope) p.left p.right

def plan : Record.Plan := EventProof.compile (frame dag (frame after src)) p.flow ∅

theorem method {j name f} (slot : p.s.d.ctors[j]? = some (name,f)) :
    p.g.globals (methodKey p.s.h j) =
      some (methodType p.s.h p.s.d p.s.mode (objectKey (p.s.d.first+j),f.dataRaw)) := by
  obtain ⟨e,found,key,ty⟩ := p.s.method_at slot
  rw [←key,←ty]
  exact p.actual e (List.mem_of_getElem? found)

theorem origin : p.s.mode = mode ∧ Certificate p.s p.g ∧ Delivered p.s p.g p.r.term := by
  have ok : accept src dag mode := by simp [accept,p.parsed,p.initial,p.aligned]
  obtain ⟨s,g,same,graph,eq,_,_,cert⟩ := certified ok
  obtain rfl := Option.some.inj (same.symm.trans p.parsed)
  obtain rfl := Option.some.inj (graph.symm.trans p.initial)
  refine ⟨eq,cert,?_⟩
  rcases cert.progress with ⟨_,stuck⟩ | ⟨rhs,step,d⟩
  · rw [p.active] at stuck; contradiction
  · exact (Option.some.inj (step.symm.trans p.active)) ▸ d

include p in
theorem observed : observe src dag mode (some after) := by
  obtain ⟨eq,cert,d⟩ := p.origin
  exact observe_iff.mpr ⟨_,_,p.parsed,p.initial,eq,Subject.checked p.initial,read_roots p.initial,
    cert,_,p.next,Subject.checked p.next,read_roots p.next,p.result,d⟩

-- Specialize the grading-independent slot law to a method from the
-- actual graph. Even a freshly encoded use record cannot validate a
-- result whose terminal subject belongs to a different constructor.
theorem wrong_method {j k name f row xs ys body u}
    (atRow : MethodAt p.s p.g j f row)
    (slot : p.s.d.ctors[j]? = some (name,f))
    (arity : List.length xs = (telescope f.dataRaw).1.length)
    (subject : p.s.subject = apps (.atom (objectKey (p.s.d.first+k))) ys)
    (different : j ≠ k)
    (typed : let c := (objectKey (p.s.d.first+j),f.dataRaw)
             let args := arguments p.s.mode p.s.d.family.id p.s.op c p.s.motive p.s.algebra xs
             infer {signature p.s p.g with locals := p.s.scope.reverse} body =
               some (instantiate args.reverse 0 (telescope row.symbol.ty).2,u)) :
    checkUnder p.s p.g (closeLams p.s.scope.length body) = none := by
  cases read : checkUnder p.s p.g (closeLams p.s.scope.length body)
  · rfl
  exfalso
  have goal := p.origin.2.1.aligned.2.1
  unfold checkUnder at read
  rw [goal] at read
  obtain ⟨⟨_,_⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨_,_,_,_,checkBody⟩ := entered ok
  rw [subject] at checkBody
  dsimp only at typed
  rw [atRow.terminal slot arity] at typed
  have equal := constructor_slot rfl typed (by simpa [signature] using checkBody)
  exact different (by unfold objectKey at equal; omega)

end Program

-- The flow is additive because the two terms are alternatives at one
-- goal. Sequencing them would spend the caller's linear variables twice.
structure Valid (p : Program src dag after mode) : Prop where
  event : observe src dag mode (some after)
  certificate : Certificate p.s p.g
  dispatch : Delivered p.s p.g p.r.term
  input : AtScope p.s p.g p.s.call p.left
  output : ∃ body, p.r.term = closeLams p.s.scope.length body ∧ AtScope p.s p.g body p.right
  same : run p.left = run p.right

theorem Program.valid (p : Program src dag after mode) {inputs}
    (ok : Record.check p.plan inputs = true) : Valid p := by
  obtain ⟨_,cert,d⟩ := p.origin
  obtain ⟨_,paid⟩ := EventProof.accepted ok
  obtain ⟨l,r⟩ := joint_uses paid
  have head : p.g.term = closeLams p.s.scope.length p.s.call := cert.aligned.2.2.2.1
  have goal := cert.aligned.2.1
  refine ⟨p.observed,cert,d,scoped_check goal (head ▸ p.incoming)
    (congrFun (l.run_eq .skip)),?_,l.run_eq r⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,result,_⟩ := d
  refine ⟨_,result,scoped_check goal ?_ (congrFun (r.run_eq .skip))⟩
  exact result ▸ p.outgoing

theorem Valid.shared {p : Program src dag after mode} (ok : Valid p) :
    ∃ l r, p.flow = wrap p.s.scope (.alt l r) ∧
      ∀ tail, run (.alt l r) (List.replicate (slots p.s.scope) true ++ tail) =
        some (List.replicate (slots p.s.scope) false ++ tail) := by
  obtain ⟨l,first,_,useL,_⟩ := ok.input.under
  obtain ⟨_,_,out⟩ := ok.output
  obtain ⟨r,last,_,useR,_⟩ := out.under
  refine ⟨l,r,by rw [Program.flow,first,last,joint_wrap],?_⟩
  intro tail
  simp [run,useL,useR]

-- The arithmetic record only provides resource evidence. Both typings,
-- the method slot and the exact raw step are obtained from the LF inputs.
def opens (src dag after : String) (mode : Rule) (tape record : String) : Bool :=
  (program src dag after mode).any fun p =>
    decide (tape = Compare.render p.plan) &&
    decide (TextRecord.decodePlan tape = some p.plan) &&
    (Boundary.record p.plan record).any (Record.check p.plan)

theorem opened {tape record}
    (ok : opens src dag after mode tape record) :
    ∃ p inputs, program src dag after mode = some p ∧
      tape = Compare.render p.plan ∧ TextRecord.decodePlan tape = some p.plan ∧
      Boundary.record p.plan record = some inputs ∧ Record.check p.plan inputs = true ∧ Valid p := by
  simp only [opens,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨p,built,⟨render,decode⟩,inputs,bound,valid⟩ := ok
  exact ⟨p,inputs,built,render,decode,bound,valid,p.valid valid⟩

-- Packing an accepted opening recovers exactly the same private
-- assignment under these public bytes, with the same two scoped runs.
theorem repacked {tape record}
    (ok : opens src dag after mode tape record) :
    ∃ p inputs xs, program src dag after mode = some p ∧
      Boundary.record p.plan record = some inputs ∧ Record.prepare p.plan inputs = some xs ∧
      let text := Boundary.render (Boundary.pack p.plan xs)
      Boundary.record p.plan text = some inputs ∧ opens src dag after mode tape text := by
  obtain ⟨p,inputs,built,shown,read,original,valid,_⟩ := opened ok
  obtain ⟨xs,bound,range,_⟩ := Record.check_iff.mp valid
  have ready := Record.prepare_iff.mpr ⟨bound,range⟩
  have equal := (Boundary.emitted read ready valid).2.1
  exact ⟨p,inputs,xs,built,original,ready,equal,
    by simp only [opens,built,Option.any_some,shown.symm,read,equal,valid]; simp⟩

#print axioms Valid.shared
#print axioms repacked
#print axioms Program.method
#print axioms Program.wrong_method
#print axioms Program.observed
#print axioms Program.valid
#print axioms opened
end No.EventText.Subject.Replay
