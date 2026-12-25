import RevisionSparse

/- One chronological pass over the original gate occurrences.
   A reconstructed output is available immediately. Any failed check
   or failed write ends the trace before subsequent gates run. -/
namespace No.TapeRevision
open Record RecordLimbs AffineTape

structure Trace where
  events : Array Event
  output : Option Overlay

def walk (p : Plan) (n : Nat) (base : Reader) (slots : Array (Option Nat)) (compact : Bool) :
    List Gate → Std.HashSet Nat → Overlay → Array Event → Trace
  | [], _, s, events => ⟨events,some s⟩
  | g::gs, seen, s, events =>
    let choice := if compact then Boundary.select .opening slots seen g else none
    let result := visit p n base s g choice
    let trace := events.push result.1
    match result.2 with
    | none => ⟨trace,none⟩
    | some t => walk p n base slots compact gs (seen.insertMany g.reads) t trace

-- Even a stopped traversal takes its omission mask from the full plan.
def runGates (p : Plan) (base : Reader) (gates : List Gate) (compact : Bool)
    (tokens : List String) : Option Trace := do
  let n := p.width/16
  guard (!compact || tokens.all RecordLimbs.shortest)
  let defs := if compact then Boundary.definitions .opening p else []
  let xs ← cachedBatch p n base.read defs tokens
  return walk p n base p.slots.toArray compact gates ∅ (base.initial p xs) #[]

def runTokens (p : Plan) (base : Reader) := runGates p base p.gates

def Reader.attempt (base : Reader) (p : Plan) (text : String) : Trace :=
  (fromLine (runTokens p base) text).getD ⟨#[],none⟩

def attempt (p : Plan) (h : Snapshot) := (reader p h).attempt p

-- Consume the successful overlay directly. The verifier sees precisely
-- the slots used by the gate traversal, including unused declarations.
def finish (p : Plan) (h : Snapshot) (output : Option Overlay) (verify : Verify) : Snapshot :=
  match output with
  | none => h
  | some s =>
    let n := p.width/16
    let data := physical n (packed p h) s.index
    if verify (body p n data) (view p n data)
    then some (match h with
      | none => s.updates
      | some old => refreshed p.slots.length old s.updates)
    else h

variable {p : Plan} {h : Snapshot} {n : Nat} {seen : Std.HashSet Nat}
  {xs ys : Edits} {gs : List Gate} {g : Gate} {d : Def} {ds : List Def}

private theorem same_gate {f j : Nat → Words} (same : ∀ i ∈ g.reads, f i = j i) :
    checkGate f g = checkGate j g := by
  cases g <;> simp [Gate.reads] at same <;> simp_all [checkGate]

-- Non-defining gates have the same reads and reuse decision when
-- checked here as after all omitted outputs have been reconstructed.
private theorem early (prior : Session p n h) (layout : Layout p n) (gate : g ∈ p.gates)
    (batch : Building p n (Boundary.scan .opening p.slots.toArray gs
      (seen.insertMany g.reads)) xs)
    (built : emit p.slots.toArray n (Boundary.scan .opening p.slots.toArray gs
      (seen.insertMany g.reads)) xs (Index.build p.slots.length xs) = some ys)
    (complete : Complete p n ys) :
    (overlay p h xs).checkOne p n (reader p h) g = (overlay p h ys).checkOne p n (reader p h) g := by
  obtain ⟨skip,reads⟩ := gate_reads prior layout gate batch built complete
  rw [Overlay.checkOne,Overlay.checkOne,prior.reuse_eq batch.valid,prior.reuse_eq complete.valid,skip]
  simp only [Overlay.exact,reader_read,overlay,(batch.prepared prior).read_overlay,
    (prior.prepared complete).read_overlay]
  congr 1
  apply same_gate
  intro i mem
  obtain ⟨_,_,a,b⟩ := reads i mem
  simp only [load,a,b]

-- Writing the checked digits has the same effect as one natural-number
-- instruction, even if they are retained from an earlier successful trial.
private theorem write_eq {out : Words} (batch : Building p n (d::ds) xs)
    (prior : Session p n h) (layout : Layout p n) (gate : d.gate ∈ p.gates)
    (order : Ordered (d::ds)) (slot : p.slots[d.z]? = some none)
    (ok : compute p.slots.toArray n (Index.build p.slots.length xs) d = some out) :
    view p n (physical n (packed p h) (proposal p h ((d.z,⟨"",out⟩)::xs))) =
      write d (view p n (physical n (packed p h) (proposal p h xs))) := by
  rw [batch.compute_eq prior layout gate order] at ok
  obtain ⟨fit,done⟩ := digits_iff.mp ok
  have advanced := batch.push slot order fit
  rw [(advanced.prepared prior).data]
  funext i
  rw [write]
  by_cases same : i = d.z
  · subst i
    rw [if_pos rfl,← done,view,word,slot]
    have entry : contents (requested (packed p h).read ((d.z,⟨"",out⟩)::xs)) d.z = some out := by
      simp only [contents,requested,List.lookup_cons,beq_self_eq_true]
      split
      · next held => exact held.1
      · rfl
    simp [entry]
  · rw [if_neg same,(batch.prepared prior).data]
    simp [view,word,contents,requested,List.lookup_cons,beq_eq_false_iff_ne.mpr same]

-- A defining gate is not checked twice. Its result succeeds in place
-- and every later write is outside all of its ports.
private theorem generated {out : Words} (batch : Building p n (d::ds) xs)
    (prior : Session p n h) (layout : Layout p n) (gate : d.gate ∈ p.gates)
    (order : Ordered (d::ds)) (slot : p.slots[d.z]? = some none)
    (ok : compute p.slots.toArray n (Index.build p.slots.length xs) d = some out)
    (tail : ds = Boundary.scan .opening p.slots.toArray gs (seen.insertMany d.gate.reads))
    (built : emit p.slots.toArray n ds ((d.z,⟨"",out⟩)::xs)
      (Index.build p.slots.length ((d.z,⟨"",out⟩)::xs)) = some ys)
    (complete : Complete p n ys) :
    (overlay p h ys).checkOne p n (reader p h) d.gate = true := by
  subst ds
  have update := write_eq batch prior layout gate order slot ok
  rw [batch.compute_eq prior layout gate order] at ok
  have advanced := batch.push slot order (digits_iff.mp ok).1
  obtain ⟨_,reads⟩ := gate_reads prior layout gate advanced built complete
  have agree (i : Nat) (mem : i ∈ d.gate.reads) :
      view p n (physical n (packed p h) (proposal p h ys)) i =
      write d (view p n (physical n (packed p h) (proposal p h xs))) i := by
    obtain ⟨_,_,a,b⟩ := reads i mem
    rw [← update]
    simp [view,a,b]
  have ports : d.x ∈ d.gate.reads ∧ d.y ∈ d.gate.reads ∧ d.z ∈ d.gate.reads := by
    cases op : d.op <;> simp [Def.gate,op,Gate.reads]
  rw [Overlay.checkOne,Bool.or_eq_true]
  right
  simp only [Overlay.exact,reader_read,overlay,(prior.prepared complete).read_overlay]
  change checkGate (load p n (physical n (packed p h) (proposal p h ys))) d.gate = true
  rw [(prior.ready layout complete).gate,test_iff,Def.holds]
  have left : d.x ≠ d.z := fun eq => order.2.1 (List.mem_cons.mpr (.inl eq))
  have right : d.y ≠ d.z := fun eq => order.2.2.1 (List.mem_cons.mpr (.inl eq))
  cases op : d.op <;>
    simp [Def.result,op,agree _ ports.1,agree _ ports.2.1,agree _ ports.2.2,write,left,right]

theorem walk_full (p n base slots gs seen s events) :
    (walk p n base slots false gs seen s events).output =
      (some s).filter (fun t => gs.all (t.checkOne p n base)) := by
  induction gs generalizing seen events with
  | nil => rfl
  | cons g gs ih =>
    rw [walk]
    simp only [Bool.false_eq_true,↓reduceIte,visit_plain,List.all_cons]
    cases pass : s.checkOne p n base g <;> simp [Option.filter,pass,ih]

private theorem walk_compact (prior : Session p n h) (layout : Layout p n)
    (inside : gs ⊆ p.gates) (steps : ds = Boundary.scan .opening p.slots.toArray gs seen)
    (order : Ordered ds) (vars : ∀ i ∈ ds.map Def.z, p.slots[i]? = some none)
    (gates : ∀ g ∈ ds.map Def.gate, g ∈ p.gates)
    (batch : Building p n ds xs) (events : Array Event) :
    (walk p n (reader p h) p.slots.toArray true gs seen (overlay p h xs) events).output =
      ((emit p.slots.toArray n ds xs (Index.build p.slots.length xs)).map
        (overlay p h)).filter (fun s => gs.all (s.checkOne p n (reader p h))) := by
  induction gs generalizing seen ds xs events with
  | nil => subst ds; rfl
  | cons g gs ih =>
    let rem := Boundary.scan .opening p.slots.toArray gs (seen.insertMany g.reads)
    have step : ds = (match Boundary.select .opening p.slots.toArray seen g with
        | none => rem | some d => d :: rem) := by
      rw [steps,Boundary.scan,Boundary.collectGates]
      cases Boundary.select .opening p.slots.toArray seen g <;> rfl
    clear steps
    have gate : g ∈ p.gates := inside List.mem_cons_self
    have rest : gs ⊆ p.gates := fun _ hit => inside (List.mem_cons_of_mem _ hit)
    rw [walk]
    simp only [↓reduceIte,List.all_cons]
    cases pick : Boundary.select .opening p.slots.toArray seen g with
    | none =>
      rw [pick] at step
      change ds = rem at step
      subst ds
      rw [visit_plain]
      have next := ih rest (show rem = _ from rfl) order vars gates batch
      cases done : emit p.slots.toArray n rem xs (Index.build p.slots.length xs) with
      | none =>
        rw [done] at next
        cases decision : (overlay p h xs).checkOne p n (reader p h) g <;> simp [next]
      | some ys =>
        have complete := emitted layout order vars gates batch done
        have same := early (gs := gs) (seen := seen) prior layout gate batch done complete
        rw [done] at next
        rw [same]
        cases decision : (overlay p h ys).checkOne p n (reader p h) g <;>
          simp [next,Option.filter,decision]
    | some d =>
      rw [pick] at step
      change ds = d :: rem at step
      subst ds
      have agree := (Boundary.selected pick).1
      subst g
      obtain ⟨slot,more⟩ := List.forall_mem_cons.mp vars
      obtain ⟨_,suffix⟩ := List.forall_mem_cons.mp gates
      rw [batch.generate_eq prior layout gate order slot,emit]
      cases got : compute p.slots.toArray n (Index.build p.slots.length xs) d with
      | none => rfl
      | some out =>
        have fit := got
        rw [batch.compute_eq prior layout gate order] at fit
        have advanced := batch.push slot order (digits_iff.mp fit).1
        have next := ih rest (show rem = _ from rfl) order.2.2.2 more suffix advanced
        let fresh := (d.z,Word.mk "" out)::xs
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,List.size_toArray,next]
        change ((emit p.slots.toArray n rem fresh (Index.build p.slots.length fresh)).map
            (overlay p h)).filter _ =
          ((emit p.slots.toArray n rem fresh (Index.build p.slots.length fresh)).map
            (overlay p h)).filter _
        cases built : emit p.slots.toArray n rem fresh (Index.build p.slots.length fresh) with
        | none => rfl
        | some ys =>
          have complete := emitted layout order.2.2.2 more suffix advanced built
          have pass := generated (gs := gs) (seen := seen) batch prior layout gate
            order slot got rfl built complete
          simp [Option.filter,pass]

variable {source : String}

private theorem run_tokens (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (compact tokens) :
    (runTokens p (reader p h) compact tokens).bind Trace.output =
      ((assemble p compact tokens).map (overlay p h)).filter
        (fun s => p.gates.all (s.checkOne p (p.width/16) (reader p h))) := by
  obtain ⟨_,_,_,_,width,_⟩ := TextRecord.decoded_layout plan
  unfold runTokens runGates assemble
  dsimp only
  generalize defs : (if compact then Boundary.definitions .opening p else []) = ds
  simp only [reader_read,prior.cached_eq,initial_eq]
  cases start : beginBatch p (p.width/16) ds tokens with
  | none => simp [guard]
  | some xs =>
    have batch := initial (by omega : p.slots.length < 65535) start
    simp only [guard,Option.bind_eq_bind]
    split
    · subst ds
      cases compact
      · exact walk_full p (p.width/16) (reader p h) p.slots.toArray p.gates ∅ (overlay p h xs) #[]
      · exact walk_compact prior (layout_of_plan plan) (List.Subset.refl _) rfl
          (Boundary.ordered .opening p) (Boundary.private_slot .opening p)
          (Boundary.included .opening p) batch #[]
    · rfl

theorem Session.attempt_eq (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (text : String) :
    (attempt p h text).output =
      ((editsFor p text).map (overlay p h)).filter
        (fun s => p.gates.all (s.checkOne p (p.width/16) (reader p h))) := by
  have project (res : Option Trace) :
      (res.getD ⟨#[],none⟩).output = res.bind Trace.output := by cases res <;> rfl
  unfold attempt Reader.attempt editsFor fromLine
  rw [project]
  cases record : RecordText.tokens (RecordText.compact text) text with
  | none => rfl
  | some fields => exact run_tokens prior plan _ _

theorem Session.submit_eq (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (text : String) (verify : Verify) :
    finish p h (attempt p h text).output verify =
      TapeRevision.step p (p.width/16) h (editsFor p text) verify := by
  rw [prior.attempt_eq plan]
  cases hit : editsFor p text with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,Option.filter,prior.check_eq (prior.conditions plan hit).1,
      TapeRevision.step,advance]
    split
    · next ok =>
      simp only [finish,ok,Bool.true_and]
      cases h with
      | some => rfl
      | none =>
        have keep : pending (packed p none).read xs = xs := by
          apply List.filter_eq_self.mpr
          intro e _
          simp [changed,contents,packed,Index.build,Index.read]
        simp only [overlay,written,keep]
    · next miss => simp [finish,miss]

theorem Session.repeated (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (trials : List (String × Verify)) :
    trials.foldl (fun old t => finish p old (attempt p old t.1).output t.2) h =
      run p (p.width/16) (editsFor p) h trials := by
  induction trials generalizing h with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,prior.submit_eq plan]
    exact ih (prior.step (layout_of_plan plan) (fun _ hit => edits_complete plan hit) t.2)

-- A rejection discards the proposal at the first failing gate. Running
-- only through that gate gives exactly the same trace as the full plan.
theorem walk_failure {base : Reader} {slots : Array (Option Nat)}
    {compact : Bool} {s : Overlay} {events : Array Event}
    (failed : (walk p n base slots compact gs seen s events).output = none) :
    ∃ before g after e, gs = before ++ g::after ∧
      (e = Event.failed ∨ e = Event.overflow) ∧
      (walk p n base slots compact before seen s events).output.isSome ∧
      (walk p n base slots compact before seen s events).events.size = events.size + before.length ∧
      (walk p n base slots compact (before ++ [g]) seen s events) =
        (walk p n base slots compact gs seen s events) ∧
      (walk p n base slots compact gs seen s events).events =
        (walk p n base slots compact before seen s events).events.push e := by
  induction gs generalizing seen s events with
  | nil => contradiction
  | cons g gs ih =>
    let choice := if compact then Boundary.select .opening slots seen g else none
    let hit := visit p n base s g choice
    have step (tail : List Gate) : walk p n base slots compact (g::tail) seen s events =
        match hit.2 with
        | none => Trace.mk (events.push hit.1) none
        | some u => walk p n base slots compact tail (seen.insertMany g.reads) u (events.push hit.1) := by
      rw [walk]
    cases got : hit.2 with
    | none =>
      have err : hit.1 = (if choice.isSome then .overflow else .failed) :=
        (visit_failure ..).mp got
      refine ⟨[],g,gs,hit.1,rfl,?_,rfl,rfl,?_,?_⟩
      · rw [err]
        split <;> simp
      · rw [List.nil_append,step,step,got]
      · rw [step,got]; rfl
    | some t =>
      have advance (tail) : walk p n base slots compact (g::tail) seen s events =
          walk p n base slots compact tail (seen.insertMany g.reads) t (events.push hit.1) := by
        rw [step,got]
      rw [advance] at failed
      obtain ⟨before,bad,after,e,eq,error,live,size,stop,trace⟩ := ih failed
      refine ⟨g::before,bad,after,e,by simp [eq],error,?_,?_,?_,?_⟩
      · rw [advance]; exact live
      · rw [advance,size,Array.size_push,List.length_cons]; omega
      · rw [List.cons_append,advance,advance]; exact stop
      · rw [advance,advance]; exact trace

#print axioms walk_failure
#print axioms Session.attempt_eq
#print axioms Session.submit_eq
#print axioms Session.repeated
end No.TapeRevision
