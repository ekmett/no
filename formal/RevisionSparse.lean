import RevisionSkip

/- Execute compact definitions against the sparse proposal and prior.
   Skips append nothing. A changed result appends one slot. Spelling
   changes survive separately until the final publication decision. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

structure Overlay where
  updates : Edits
  index : Index Word

def overlay (p : Plan) (h : Snapshot) (xs : Edits) : Overlay :=
  ⟨pending (packed p h).read xs,proposal p h xs⟩

private def Overlay.add (s : Overlay) (width : Nat) (prior : Bank) (i : Nat) (ds : Words) :=
  let w : Word := ⟨"",ds⟩
  if changed prior (i,w) then
    Overlay.mk ((i,w)::s.updates) (s.index.put width i w)
  else s

inductive Event where
  | reuse | generated | same | checked | failed | overflow
  deriving DecidableEq, Repr

-- Every port matters, including an already supplied destination.
def Overlay.untouched (h : Index Word) (s : Overlay) (g : Gate) :=
  !h.slots.isEmpty && g.reads.all (fun i => s.index.slot i == 65535)

def Overlay.exact (p : Plan) (n : Nat) (h : Index Word) (s : Overlay) (g : Gate) :=
  checkGate (load p n (physical n h s.index)) g

def Overlay.checkOne (p : Plan) (n : Nat) (h : Index Word) (s : Overlay) (g : Gate) :=
  s.untouched h g || s.exact p n h g

-- Only a first-use definition can write to the sparse table.
private def generate (p : Plan) (n : Nat) (h : Index Word) (s : Overlay) (d : Def) : Option Overlay := do
  let input := word p n (physical n h s.index)
  let out ← arithmetic (d.op != .add) (← input d.x) (← input d.y)
  return s.add p.slots.length h.read d.z out

def visit (p : Plan) (n : Nat) (h : Index Word) (s : Overlay) (g : Gate) (choice : Option Def) :
    Event × Option Overlay :=
  if s.untouched h g then (.reuse,some s)
  else match choice with
    | none => if s.exact p n h g then (.checked,some s) else (.failed,none)
    | some d =>
      match generate p n h s d with
      | none => (.overflow,none)
      | some t => (if t.index.slot d.z == 65535 then .same else .generated,some t)

theorem visit_plain (p n h s g) :
    (visit p n h s g none).2 = if s.checkOne p n h g then some s else none := by
  cases a : s.untouched h g <;> cases b : s.exact p n h g <;> simp [visit,a,b,Overlay.checkOne]

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits} {d : Def} {ds : List Def}

theorem Session.reuse_eq (prior : Session p n h) (ok : Valid p.slots.length xs) (g : Gate) :
    (overlay p h xs).untouched (packed p h) g = skips p (history p h) (pending (packed p h).read xs) g := by
  apply Bool.eq_iff_iff.mpr
  simp only [Overlay.untouched,overlay,skips,prior.has_slots,← proposal.eq_def,
    List.all_eq_true,Bool.and_eq_true,beq_iff_eq,ok.proposal_slot (p := p)]

theorem Session.check_eq (prior : Session p n h) (ok : Prepared p n h xs) :
    p.gates.all ((overlay p h xs).checkOne p n (packed p h)) =
      recheck p n (history p h) (pending (packed p h).read xs) := by
  rw [recheck]
  apply congrArg (fun f => p.gates.all f)
  funext g
  rw [Overlay.checkOne,prior.reuse_eq ok.valid]
  simp only [Overlay.exact,overlay,ok.proposed]

private theorem extend (p h xs i out) :
    (overlay p h xs).add p.slots.length (packed p h).read i out =
      overlay p h ((i,⟨"",out⟩)::xs) := by
  cases eq : changed (packed p h).read (i,⟨"",out⟩) <;>
    simp only [Overlay.add,overlay,numeric,edits,pending,List.filter_cons,eq] <;> rfl

theorem Building.generate_eq (batch : Building p n (d::ds) xs) (prior : Session p n h)
    (layout : Layout p n) (gate : d.gate ∈ p.gates) (order : Ordered (d::ds))
    (slot : p.slots[d.z]? = some none) :
    (visit p n (packed p h) (overlay p h xs) d.gate (some d)).2 =
      (compute p.slots.toArray n (Index.build p.slots.length xs) d).map
        (fun out => overlay p h ((d.z,⟨"",out⟩)::xs)) := by
  rw [visit,prior.reuse_eq batch.valid]
  split
  · next skip =>
    obtain ⟨w,held,_,fresh,_⟩ := batch.reused prior layout gate order slot skip
    rw [fresh,Option.map_some,← extend]
    have same : changed (packed p h).read (d.z,⟨"",w.digits⟩) = false := by
      simp [changed,contents,held]
    simp [Overlay.add,same]
  · have ports : d.x ∈ d.gate.reads ∧ d.y ∈ d.gate.reads := by
      cases op : d.op <;> simp [Def.gate,op,Gate.reads]
    obtain ⟨x,denseX,sparseX,_⟩ := batch.available prior layout
      (layout.scope _ gate _ ports.1) order.2.1
    obtain ⟨y,denseY,sparseY,_⟩ := batch.available prior layout
      (layout.scope _ gate _ ports.2) order.2.2.1
    simp only [generate,compute,denseX,denseY,show (overlay p h xs).index = proposal p h xs from rfl,
      sparseX,sparseY,Option.bind_eq_bind,Option.bind_some,extend]
    cases arithmetic (d.op != .add) x y <;> rfl


theorem visit_failure (p n h s g choice) :
    (visit p n h s g choice).2 = none ↔
    (visit p n h s g choice).1 = (if choice.isSome then .overflow else .failed) := by
  simp only [visit]
  cases choice with
  | none =>
    cases s.untouched h g <;> cases s.exact p n h g <;> simp
  | some d =>
    cases s.untouched h g <;> cases got : generate p n h s d <;>
      simp [got]
    split <;> simp

-- The selected instruction has both operands. A failed reconstruction
-- reports overflow precisely when the natural result exceeds the width.
theorem Building.overflow_iff (batch : Building p n (d::ds) xs) (prior : Session p n h)
    (layout : Layout p n) (gate : d.gate ∈ p.gates) (order : Ordered (d::ds))
    (slot : p.slots[d.z]? = some none) :
    (visit p n (packed p h) (overlay p h xs) d.gate (some d)).1 = .overflow ↔
      2^p.width ≤ d.result (view p n (physical n (packed p h) (proposal p h xs))) := by
  rw [← Nat.not_lt,← batch.fits_iff prior layout gate order]
  have failure := visit_failure p n (packed p h) (overlay p h xs) d.gate (some d)
  rw [batch.generate_eq prior layout gate order slot] at failure
  cases atStep : compute p.slots.toArray n (Index.build p.slots.length xs) d <;>
    simpa [atStep] using failure.symm

#print axioms Building.generate_eq
#print axioms Session.check_eq
#print axioms Building.overflow_iff
end No.TapeRevision
