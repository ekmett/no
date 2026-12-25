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

-- Both kinds of motive check the same public result and the same
-- two resource runs. They differ in how the source establishes the
-- call and in which conversions can open an expected operand type.
structure Site where
  h : SubjectHeader
  d : DataBlock
  mode : Rule
  extra : List Global
  premises : List Global
  scope : Telescope
  goal : Raw
  call : Raw
  rules : Rules

def Site.ledger (s : Site) : List Global :=
  match s.extra with
  | family :: methods => family :: (s.premises ++ methods)
  | [] => []

def Site.op (s : Site) := operatorKey s.h s.ledger s.d s.mode
def Site.signature (s : Site) (g : Graph) : Eliminators.Signature :=
  ⟨installed s.h.data,g.globals,[],0⟩

def Site.check (s : Site) (g : Graph) (t : Raw) :=
  under s.rules (s.signature g) g.goal t

def Site.dispatch (s : Site) :=
  underLams (stepBy (List.map indexKey) s.d.family s.mode s.op) s.call

structure Receipt (src dag after : String) (s : Site) (g : Graph) where
  r : Graph
  left : Flow
  right : Flow
  next : read s.h s.ledger after = some r
  result : r.name = s.h.name ∧ r.goal = s.goal ∧
    r.binders = List.replicate s.scope.length "pi" ∧ r.termBinders = []
  active : s.dispatch = some r.term
  op : g.globals s.op = some (generated s.d.family s.mode)
  actual : ∀ e ∈ s.extra, g.globals e.key = some e.ty
  incoming : s.check g g.term = some left
  outgoing : s.check g r.term = some right

def receipt (src dag after : String) (s : Site) (g : Graph) :
    Option (Receipt src dag after s g) := do
  let ⟨r,next⟩ ← (read s.h s.ledger after).attach
  if ok : r.name = s.h.name ∧ r.goal = s.goal ∧
      r.binders = List.replicate s.scope.length "pi" ∧ r.termBinders = [] ∧
      s.dispatch = some r.term then
    if env : g.globals s.op = some (generated s.d.family s.mode) ∧
        s.extra.all (fun e => decide (g.globals e.key = some e.ty)) then
      let ⟨l,incoming⟩ ← (s.check g g.term).attach
      let ⟨u,outgoing⟩ ← (s.check g r.term).attach
      guard (EventProof.cells (joint (slots s.scope) l u) ≤ 4096)
      return ⟨r,l,u,next,⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩,ok.2.2.2.2,env.1,
        by simpa using env.2,incoming,outgoing⟩
  failure

variable {src dag after : String} {mode : Rule}
namespace Receipt
variable {s : Site} {g : Graph} (p : Receipt src dag after s g)

def flow := joint (slots s.scope) p.left p.right
def plan : Record.Plan := EventProof.compile (frame dag (frame after src)) p.flow ∅

-- An opening only certifies resource use. Typing, the registered
-- method and the exact dispatch come from the two checked graphs.
def opens (tape record : String) : Bool :=
  decide (tape = Compare.render p.plan) &&
    decide (TextRecord.decodePlan tape = some p.plan) &&
    (Boundary.record p.plan record).any (Record.check p.plan)

theorem opened {tape record} (ok : p.opens tape record) :
    tape = Compare.render p.plan ∧ TextRecord.decodePlan tape = some p.plan ∧
      ∃ inputs, Boundary.record p.plan record = some inputs ∧
        Record.check p.plan inputs = true := by
  simpa [opens,Option.any_eq_true,and_assoc] using ok

theorem repacked {tape record} (ok : p.opens tape record) :
    ∃ inputs xs, Boundary.record p.plan record = some inputs ∧
      Record.prepare p.plan inputs = some xs ∧
      let text := Boundary.render (Boundary.pack p.plan xs)
      Boundary.record p.plan text = some inputs ∧ p.opens tape text := by
  obtain ⟨shown,read,inputs,original,valid⟩ := p.opened ok
  obtain ⟨xs,bound,range,_⟩ := Record.check_iff.mp valid
  have ready := Record.prepare_iff.mpr ⟨bound,range⟩
  have equal := (Boundary.emitted read ready valid).2.1
  exact ⟨inputs,xs,original,ready,equal,by simp [opens,←shown,read,equal,valid]⟩

theorem charges {inputs} (ok : Record.check p.plan inputs = true) :
    Footprint.Uses p.left Footprint.zero ∧ Footprint.Uses p.right Footprint.zero :=
  joint_uses (EventProof.accepted ok).2

theorem scopedRuns {inputs a b x y}
    (sound : s.rules.Sound (installed s.h.data))
    (goal : g.goal = products s.scope (.app a b))
    (before : g.term = closeLams s.scope.length x)
    (after : p.r.term = closeLams s.scope.length y)
    (ok : Record.check p.plan inputs = true) :
    InScope (s.signature g) s.scope (.app a b) x p.left ∧
    InScope (s.signature g) s.scope (.app a b) y p.right ∧
    run p.left = run p.right := by
  obtain ⟨l,r⟩ := p.charges ok
  have first := p.incoming
  have second := p.outgoing
  unfold Site.check at first second
  rw [goal,before] at first
  rw [goal,after] at second
  exact ⟨scoped_with (σ:=s.signature g) sound first (congrFun (l.run_eq .skip)),
    scoped_with (σ:=s.signature g) sound second (congrFun (r.run_eq .skip)),l.run_eq r⟩

theorem shared {a x y} (i : InScope (s.signature g) s.scope a x p.left)
    (o : InScope (s.signature g) s.scope a y p.right) :
    ∃ l r, p.flow = wrap s.scope (.alt l r) ∧
      ∀ tail, run (.alt l r) (List.replicate (slots s.scope) true ++ tail) =
        some (List.replicate (slots s.scope) false ++ tail) := by
  obtain ⟨l,first,_,useL,_⟩ := i.under
  obtain ⟨r,last,_,useR,_⟩ := o.under
  refine ⟨l,r,by rw [flow,first,last,joint_wrap],?_⟩
  intro tail
  simp [run,useL,useR]

#print axioms scopedRuns
#print axioms shared
#print axioms repacked
end Receipt

def site (s : Source) : Site :=
  ⟨s.h,s.d,s.mode,s.extra,s.premises,s.scope,s.goal,s.term,{}⟩

structure Program (src dag after : String) (mode : Rule) (count : Nat := 0) where
  s : Source
  g : Graph
  parsed : sourceWith count src mode = some s
  initial : read s.h s.ledger dag = some g
  aligned : aligns s g
  step : Receipt src dag after (site s) g

def programWith (count : Nat) (src dag after : String) (mode : Rule) :
    Option (Program src dag after mode count) := do
  let ⟨s,parsed⟩ ← (sourceWith count src mode).attach
  let ⟨g,initial⟩ ← (read s.h s.ledger dag).attach
  if aligned : aligns s g then
    return ⟨s,g,parsed,initial,aligned,← receipt src dag after (site s) g⟩
  failure

def program := programWith 0

namespace Program
variable {count : Nat} (p : Program src dag after mode count)
abbrev r := p.step.r
abbrev left := p.step.left
abbrev right := p.step.right
abbrev flow := p.step.flow
abbrev plan := p.step.plan

theorem method {j name f} (slot : p.s.d.ctors[j]? = some (name,f)) :
    p.g.globals (methodKey p.s.h (p.s.premises.length+j)) =
      some (methodType p.s.h p.s.d p.s.mode (objectKey (p.s.d.first+j),f.dataRaw)) := by
  obtain ⟨e,found,key,ty⟩ := p.s.method_at slot
  rw [←key,←ty]
  exact p.step.actual e (List.mem_of_getElem? found)

theorem origin : p.s.mode = mode ∧ Certificate p.s p.g ∧ Delivered p.s p.g p.r.term := by
  have aligned : Aligned p.s p.g := (matchesOutput_iff ..).mp p.aligned
  have cert := aligned.certificate p.initial
  refine ⟨(source_prefix p.parsed).1,cert,?_⟩
  have active : p.s.dispatch = some p.r.term := p.step.active
  rcases cert.progress with ⟨_,stuck⟩ | ⟨rhs,step,d⟩
  · rw [active] at stuck; contradiction
  · exact (Option.some.inj (step.symm.trans active)) ▸ d

theorem observed (p : Program src dag after mode) : observe src dag mode (some after) := by
  obtain ⟨eq,cert,d⟩ := p.origin
  exact observe_iff.mpr ⟨_,_,p.parsed,p.initial,eq,Subject.checked p.initial,read_roots p.initial,
    cert,_,p.step.next,Subject.checked p.step.next,read_roots p.step.next,p.step.result,d⟩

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
  unfold checkUnder under at read
  rw [goal] at read
  obtain ⟨⟨_,_⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨_,_,_,_,checkBody⟩ := enteredWith (plain _) ok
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
  have head : p.g.term = closeLams p.s.scope.length p.s.call := cert.aligned.2.2.2.1
  have saved := d
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,result,_⟩ := d
  obtain ⟨i,o,same⟩ := p.step.scopedRuns (plain _) cert.aligned.2.1 head result ok
  exact ⟨p.observed,cert,saved,i,⟨_,result,o⟩,same⟩

theorem Valid.shared {p : Program src dag after mode} (ok : Valid p) :
    ∃ l r, p.flow = wrap p.s.scope (.alt l r) ∧
      ∀ tail, run (.alt l r) (List.replicate (slots p.s.scope) true ++ tail) =
        some (List.replicate (slots p.s.scope) false ++ tail) := by
  obtain ⟨_,_,out⟩ := ok.output
  exact p.step.shared ok.input out

def opens (src dag after : String) (mode : Rule) (tape record : String) : Bool :=
  (program src dag after mode).any fun p => p.step.opens tape record

theorem opened {tape record}
    (ok : opens src dag after mode tape record) :
    ∃ p inputs, program src dag after mode = some p ∧
      tape = Compare.render p.plan ∧ TextRecord.decodePlan tape = some p.plan ∧
      Boundary.record p.plan record = some inputs ∧ Record.check p.plan inputs = true ∧ Valid p := by
  simp only [opens,Option.any_eq_true] at ok
  obtain ⟨p,built,opened⟩ := ok
  obtain ⟨render,decode,inputs,bound,valid⟩ := p.step.opened opened
  exact ⟨p,inputs,built,render,decode,bound,valid,p.valid valid⟩

-- Packing an accepted opening recovers exactly the same private
-- assignment under these public bytes, with the same two scoped runs.
theorem repacked {tape record}
    (ok : opens src dag after mode tape record) :
    ∃ p inputs xs, program src dag after mode = some p ∧
      Boundary.record p.plan record = some inputs ∧ Record.prepare p.plan inputs = some xs ∧
      let text := Boundary.render (Boundary.pack p.plan xs)
      Boundary.record p.plan text = some inputs ∧ opens src dag after mode tape text := by
  simp only [opens,Option.any_eq_true] at ok
  obtain ⟨p,built,opened⟩ := ok
  obtain ⟨inputs,xs,original,ready,equal,packed⟩ := p.step.repacked opened
  exact ⟨p,inputs,xs,built,original,ready,equal,by simp [opens,built,packed]⟩

#print axioms Valid.shared
#print axioms repacked
#print axioms Program.method
#print axioms Program.wrong_method
#print axioms Program.observed
#print axioms Program.valid
#print axioms opened
end No.EventText.Subject.Replay
