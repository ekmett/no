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

-- Neither operand reads the dense reference index. A retained result
-- needs no transient slot, even if a new operand triggered arithmetic.
def generate (p : Plan) (n : Nat) (h : Snapshot) (s : Overlay) (d : Def) : Option Overlay := do
  let prior := packed p h
  if !prior.slots.isEmpty ∧ s.index.slot d.x = 65535 ∧ s.index.slot d.y = 65535 then
    return s
  let input := word p n (physical n prior s.index)
  let out ← arithmetic (d.op != .add) (← input d.x) (← input d.y)
  return s.add p.slots.length prior.read d.z out

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits} {d : Def} {ds : List Def}

private theorem extend (p h xs i out) :
    (overlay p h xs).add p.slots.length (packed p h).read i out =
      overlay p h ((i,⟨"",out⟩)::xs) := by
  cases eq : changed (packed p h).read (i,⟨"",out⟩) <;>
    simp only [Overlay.add,overlay,numeric,edits,pending,List.filter_cons,eq] <;> rfl

theorem Building.generate_eq (batch : Building p n (d::ds) xs) (prior : Session p n h)
    (layout : Layout p n) (gate : d.gate ∈ p.gates) (order : Ordered (d::ds))
    (slot : p.slots[d.z]? = some none) :
    generate p n h (overlay p h xs) d =
      (compute p.slots.toArray n (Index.build p.slots.length xs) d).map
        (fun out => overlay p h ((d.z,⟨"",out⟩)::xs)) := by
  rw [generate]
  split
  · next skip =>
    rw [prior.has_slots] at skip
    obtain ⟨w,held,_,fresh,_⟩ := batch.reused prior layout gate order slot
      ((batch.skip_iff slot).mpr ⟨by simpa [history] using (Bool.and_eq_true_iff.mp skip.1).1,
        skip.2⟩)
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
    simp only [compute,denseX,denseY,show (overlay p h xs).index = proposal p h xs from rfl,
      sparseX,sparseY,Option.bind_eq_bind,Option.bind_some,extend]
    cases arithmetic (d.op != .add) x y <;> rfl

theorem Building.fold_eq (batch : Building p n ds xs) (prior : Session p n h)
    (layout : Layout p n) (order : Ordered ds)
    (vars : ∀ i ∈ ds.map Def.z, p.slots[i]? = some none)
    (gates : ∀ g ∈ ds.map Def.gate, g ∈ p.gates) :
    ds.foldlM (generate p n h) (overlay p h xs) =
      (emit p.slots.toArray n ds xs (Index.build p.slots.length xs)).map (overlay p h) := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨slot,more⟩ := List.forall_mem_cons.mp vars
    obtain ⟨gate,rest⟩ := List.forall_mem_cons.mp gates
    rw [List.foldlM_cons,batch.generate_eq prior layout gate order slot,emit]
    cases fresh : compute p.slots.toArray n (Index.build p.slots.length xs) d with
    | none => rfl
    | some digits =>
      rw [batch.compute_eq prior layout gate order] at fresh
      have advanced := batch.push slot order (digits_iff.mp fresh).1
      simp only [List.size_toArray]
      exact ih advanced order.2.2.2 more rest

-- The production token protocol, including canonical compact spelling.
def sparse (p : Plan) (h : Snapshot) (compact : Bool) (tokens : List String) : Option Overlay := do
  let n := p.width / 16
  guard (!compact || tokens.all RecordLimbs.shortest)
  let defs := if compact then Boundary.definitions .opening p else []
  let xs ← cachedBatch p n h defs tokens
  defs.foldlM (generate p n h) (overlay p h xs)

theorem Session.sparse_eq {source} (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (compact tokens) :
    sparse p h compact tokens = (assemble p compact tokens).map (overlay p h) := by
  obtain ⟨_,_,_,_,width,_⟩ := TextRecord.decoded_layout plan
  unfold sparse assemble
  dsimp only
  generalize defs : (if compact then Boundary.definitions .opening p else []) = ds
  simp only [prior.cached_eq]
  cases start : beginBatch p (p.width/16) ds tokens with
  | none => simp [guard]
  | some xs =>
    have batch := initial (by omega : p.slots.length < 65535) start
    have eq := batch.fold_eq prior (layout_of_plan plan)
      (by subst ds; split; exact Boundary.ordered .opening p; trivial)
      (by subst ds; split; exact Boundary.private_slot .opening p; simp)
      (by subst ds; split; exact Boundary.included .opening p; simp)
    simp only [guard,Option.bind_eq_bind]
    split
    · simp [eq]
    · rfl

-- A full-record destination is a read too. Test each address against
-- the staging marker before consulting the decoded digits.
def Overlay.check (p : Plan) (n : Nat) (h : Snapshot) (s : Overlay) : Bool :=
  let prior := packed p h
  let data := physical n prior s.index
  p.gates.all fun g =>
    (!prior.slots.isEmpty && g.reads.all (fun i => s.index.slot i == 65535)) ||
      checkGate (load p n data) g

theorem Session.check_eq (prior : Session p n h) (ok : Prepared p n h xs) :
    (overlay p h xs).check p n h =
      recheck p n (history p h) (pending (packed p h).read xs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Overlay.check,overlay,recheck,skips,prior.has_slots,ok.proposed,← proposal.eq_def,
    List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    ok.valid.proposal_slot (p := p)]

-- Inspect the staged slots directly. In particular there is no
-- reconstruction of the compact outputs between staging and commit.
def submit (p : Plan) (h : Snapshot) (input : Option Overlay) (verify : Verify) : Snapshot :=
  match input with
  | none => h
  | some s =>
    let n := p.width/16
    let data := physical n (packed p h) s.index
    if s.check p n h && verify (body p n data) (view p n data)
    then some (match h with
      | none => s.updates
      | some old => refreshed p.slots.length old s.updates)
    else h

variable {source : String}

theorem Session.sparse_line (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (text : String) :
    fromLine (sparse p h) text = (editsFor p text).map (overlay p h) := by
  unfold editsFor fromLine
  split
  · simp only [prior.sparse_eq plan,guard,Option.bind_eq_bind]
    split <;> rfl
  · rfl

theorem Session.submit_eq (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (text : String) (verify : Verify) :
    submit p h (fromLine (sparse p h) text) verify =
      TapeRevision.step p (p.width/16) h (editsFor p text) verify := by
  rw [prior.sparse_line plan]
  cases hit : editsFor p text with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,submit,prior.check_eq (prior.conditions plan hit).1]
    cases h with
    | some => rfl
    | none =>
      have keep : pending (packed p none).read xs = xs := by
        apply List.filter_eq_self.mpr
        intro e _
        simp [changed,contents,packed,Index.build,Index.read]
      simp only [overlay,TapeRevision.step,advance,written,keep]

-- A prior for the next trial is obtained from the previous success
-- or rollback. The verifier can be different at each trial.
theorem Session.repeated (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (trials : List (String × Verify)) :
    trials.foldl (fun old t => submit p old (fromLine (sparse p old) t.1) t.2) h =
      run p (p.width/16) (editsFor p) h trials := by
  induction trials generalizing h with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,prior.submit_eq plan]
    exact ih (prior.step (layout_of_plan plan) (fun _ hit => edits_complete plan hit) t.2)

#print axioms Building.generate_eq
#print axioms Building.fold_eq
#print axioms Session.sparse_eq
#print axioms Session.check_eq
#print axioms Session.submit_eq
#print axioms Session.repeated
end No.TapeRevision
