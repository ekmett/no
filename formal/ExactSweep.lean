import SlotSweep

/- Exact integer scratch has a different lifetime from field adjoints.
   A definition can have a late comparison reader or wait behind a later
   definition in declaration order. Check physical owners at each read,
   including the observer's reads. No hash or field operations are needed. -/
namespace No.ExactSweep
open AffineTape Record Boundary
open SlotSweep (Colors Owners)

inductive Event where
  | define (d : Def)
  | test (g : Gate)
  | emit (i : Nat)

def Event.definition : Event → Option Def
  | .define d => some d
  | _ => none

def Event.residual : Event → Option Gate
  | .test g => some g
  | _ => none

def Event.output : Event → Option Nat
  | .emit i => some i
  | _ => none

private abbrev Blocked := Std.HashSet Nat
private def blocked (p : Plan) := Std.HashSet.ofList ((definitions .opening p).map Def.z)

-- The first unavailable definition blocks all later outputs. A gate
-- can release several previously completed words at once.
-- Accumulate in forward order to keep the traversal tail-recursive.
private def schedule : List (Gate × Option Def) → Blocked → List Nat → Array Event → List Event
  | [], _, pending, acc => acc.toList ++ pending.map Event.emit
  | (g,d)::rest, waiting, pending, acc =>
    let ready := match d with
      | none => waiting
      | some op => waiting.erase op.z
    let free := fun i => !(ready.contains i)
    let act := match d with
      | none => Event.test g
      | some op => Event.define op
    let out := (pending.takeWhile free).map Event.emit
    schedule rest ready (pending.dropWhile free) (acc.push act ++ out.toArray)

def events (p : Plan) : List Event :=
  let rows := collectGates .opening p.slots.toArray (fun g d => some (g,d)) p.gates ∅
  schedule rows (blocked p) (List.range p.slots.length) #[]

private theorem project (rows waiting pending acc) :
    (schedule rows waiting pending acc).filterMap Event.definition =
      acc.toList.filterMap Event.definition ++ rows.filterMap Prod.snd ∧
    (schedule rows waiting pending acc).filterMap Event.residual =
      acc.toList.filterMap Event.residual ++
        rows.filterMap (fun r => if r.2.isNone then some r.1 else none) ∧
    (schedule rows waiting pending acc).filterMap Event.output =
      acc.toList.filterMap Event.output ++ pending := by
  have noDefs (xs : List Nat) : (xs.map Event.emit).filterMap Event.definition = [] := by
    induction xs <;> simp_all [Event.definition]
  have noTests (xs : List Nat) : (xs.map Event.emit).filterMap Event.residual = [] := by
    induction xs <;> simp_all [Event.residual]
  have emits (xs : List Nat) : (xs.map Event.emit).filterMap Event.output = xs := by
    induction xs <;> simp_all [Event.output]
  induction rows generalizing waiting pending acc with
  | nil => simp [schedule,noDefs,noTests,emits]
  | cons row rest ih =>
    obtain ⟨g,d⟩ := row
    cases d <;> simp only [schedule,ih,Array.toList_append,Array.toList_push,
        List.filterMap_append,noDefs,noTests,emits,List.append_assoc,List.takeWhile_append_dropWhile]
      <;> simp [Event.definition,Event.residual,Event.output]

theorem traversal (p : Plan) :
    (events p).filterMap Event.definition = definitions .opening p ∧
    (events p).filterMap Event.residual = remaining .opening p ∧
    (events p).filterMap Event.output = List.range p.slots.length := by
  unfold events
  dsimp only
  have h := project (collectGates .opening p.slots.toArray (fun g d => some (g,d)) p.gates ∅)
    (blocked p) (List.range p.slots.length) #[]
  simp only [List.filterMap_nil,List.nil_append] at h
  rw [project_collect, project_collect] at h
  exact h

-- Retained inputs and literals have durable storage. Only reconstructed
-- cells use the peak-sized array. Its contents need no initialization
-- assumption because every load checks the last writer's address.
private def ready (c : Colors) (o : Owners) (i : Nat) :=
  c.slot i == c.peak || o[c.slot i]? == some (some i)

private def store (c : Colors) (m : Array α) (i : Nat) (v : α) :=
  m.setIfInBounds (c.slot i) v

private def claim (s : Colors) (o : Owners) : Event → Option Owners
  | .test g => if g.reads.all (ready s o) then some o else none
  | .emit i => if ready s o i then some o else none
  | .define d => do
    guard (s.slot d.z < o.size)
    guard ([d.x,d.y].all fun i =>
      ready s o i && (s.slot i == s.peak || s.slot i != s.slot d.z))
    return store s o d.z (some d.z)

def validate (p : Plan) (c : Colors) :=
  let hidden := blocked p
  c.peak ≤ p.slots.length && c.slots.size == p.slots.length &&
    ((List.range p.slots.length).all fun i =>
      if hidden.contains i then c.slot i < c.peak else c.slot i == c.peak) &&
    (p.gates.all fun g => g.reads.all fun i => decide (i < p.slots.length)) &&
    ((events p).foldlM (claim c) (Array.replicate c.peak none)).isSome

private def word (s : Colors) (base : Values) (m : Array Nat) : Values := fun i =>
  if s.slot i = s.peak then base i else m[s.slot i]?.getD 0

private def bounded (limit : Nat) (d : Def) (w : Values) :=
  if d.result w < limit then some (d.result w) else none

-- A failed gate invalidates the entire observation. Rust may have
-- already emitted a prefix, which the caller must then discard.
private def run (compute : Def → Values → Option Nat) (test : Values → Gate → Bool)
    (s : Colors) (base : Values) (limit : Nat) :
    List Event → Array Nat → Option (List Nat)
  | [], _ => some []
  | .test g :: es, m =>
    if test (word s base m) g then run compute test s base limit es m else none
  | .emit i :: es, m =>
    let v := word s base m i
    if v < limit then (run compute test s base limit es m).map (v :: ·) else none
  | .define d :: es, m =>
    (compute d (word s base m)).bind fun v =>
      run compute test s base limit es (store s m d.z v)

private def Represents (s : Colors) (o : Owners) (m : Array Nat) (base w : Values) :=
  m.size = o.size ∧ ∀ i, ready s o i → word s base m i = w i

private theorem replace {s : Colors} {base m o w} (h : Represents s o m base w)
    {z : Nat} (fit : s.slot z < o.size) :
    Represents s (store s o z (some z)) (store s m z (w z)) base w := by
  refine ⟨by simp [store,h.1],?_⟩
  intro i
  by_cases stored : s.slot z = s.slot i
  · by_cases hidden : s.slot i ≠ s.peak
    · simp only [ready,store,Array.getElem?_setIfInBounds,if_pos stored,
        if_pos fit]
      simp [hidden]
      intro eq
      subst i
      simp [word,hidden,fit,h.1]
    · have eq := Classical.byContradiction hidden
      have ok := h.2 i (by simp [ready,eq])
      simpa [word,eq] using fun _ => ok
  · simpa only [word,ready,store,Array.getElem?_setIfInBounds,if_neg stored]
      using h.2 i

private theorem claim_define {s : Colors} {o d next}
    (yes : claim s o (.define d) = some next) :
    s.slot d.z < o.size ∧ ready s o d.x ∧ ready s o d.y ∧
    next = store s o d.z (some d.z) := by
  simp [claim,guard,Option.bind_eq_some_iff] at yes
  grind

private theorem simulate {limit s m o final es base w out}
    (safe : es.foldlM (claim s) o = some final)
    (current : Represents s o m base w)
    (defs : ∀ d ∈ es.filterMap Event.definition, w d.z = d.result w) :
    run (bounded limit) Record.test s base limit es m = some out ↔
      (∀ d ∈ es.filterMap Event.definition, w d.z < limit) ∧
      Accept (es.filterMap Event.residual) w ∧
      (∀ i ∈ es.filterMap Event.output, w i < limit) ∧
      out = (es.filterMap Event.output).map w := by
  induction es generalizing o m out with
  | nil => simp [run,Accept,eq_comm]
  | cons event es ih =>
    rw [List.foldlM_cons] at safe
    obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp safe
    cases event with
    | test g =>
      simp [claim,List.all_eq_true] at step
      obtain ⟨ready,rfl⟩ := step
      have gate := congr_gate (v := word s base m) (w := w) g (fun i hi => current.2 i (ready i hi))
      simp only [List.filterMap_cons,Event.definition,Event.residual,Event.output] at defs ⊢
      rw [run]
      have ok := ih (out := out) tail current defs
      by_cases good : g.holds w <;> simp [test_iff,gate,good,ok,Accept]
    | emit i =>
      simp [claim] at step
      obtain ⟨ready,rfl⟩ := step
      simp only [List.filterMap_cons,Event.definition,Event.residual,Event.output] at defs ⊢
      rw [run,current.2 _ ready]
      simp [Option.map_eq_some_iff,ih tail current defs]
      grind
    | define d =>
      obtain ⟨fit,x,y,rfl⟩ := claim_define step
      simp only [List.filterMap_cons,Event.definition,Event.residual,Event.output,
        List.forall_mem_cons] at defs ⊢
      have value : d.result (word s base m) = w d.z := by
        rw [defs.1]
        simp [Def.result,current.2 _ x,current.2 _ y]
      rw [run,bounded,value]
      by_cases fitValue : w d.z < limit
      · simp [fitValue, ih tail (replace current fit) defs.2]
      · simp [fitValue]

private theorem bind_exists {slots : Slots} {xs : List Nat}
    (size : xs.length = slots.length)
    (literals : ∀ i x : Nat, slots[i]? = some (some x) → xs[i]? = some x) :
    ∃ full, Binds slots full xs := by
  induction slots generalizing xs with
  | nil => simp at size; subst xs; exact ⟨[],.nil⟩
  | cons s ss ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      obtain ⟨full,bind⟩ := ih (xs := xs) (by simpa using size) fun i => literals (i+1)
      cases s with
      | none => exact ⟨x::full,.variableSlot bind⟩
      | some n =>
        have h : x = n := Option.some.inj (literals 0 n rfl)
        subst x
        exact ⟨full,.constant bind⟩

private theorem index {p : Plan} {i} (hidden : i ∈ (definitions .opening p).map Def.z) :
    i < p.slots.length := (List.getElem?_eq_some_iff.mp (private_slot .opening p i hidden)).choose

theorem readback {p : Plan} {payload seed w}
    (init : Binds (mask p.slots (definitions .opening p)) payload seed)
    (agree : AffineTape.Boundary (definitions .opening p) (values seed) w) :
    let xs := (List.range p.slots.length).map w
    values xs = w ∧ (∃ full, Binds p.slots full xs) ∧ payload = pack p xs := by
  let xs := (List.range p.slots.length).map w
  have len : seed.length = p.slots.length := by simpa [mask] using init.width
  have vals : values xs = w := by
    funext i
    by_cases hi : i < p.slots.length
    · simp [values,xs,List.getElem?_range hi]
    · have miss : i ∉ (definitions .opening p).map Def.z := fun h => hi (index h)
      have hs : seed.length ≤ i := by omega
      have hx : xs.length ≤ i := by simp [xs]; omega
      simp [values,agree _ miss,List.getElem?_eq_none hx,List.getElem?_eq_none hs]
  obtain ⟨full,bind⟩ := bind_exists (slots := p.slots) (xs := xs) (by simp [xs]) (by
    intro i x literal
    have hi := (List.getElem?_eq_some_iff.mp literal).choose
    have miss : i ∉ (definitions .opening p).map Def.z := by
      intro h
      rw [private_slot .opening p i h] at literal
      simp at literal
    have fixed : (mask p.slots (definitions .opening p))[i]? = some (some x) := by
      simp [mask,literal]
      exact fun d hd e => (miss (List.mem_map.mpr ⟨d,hd,e⟩)).elim
    simp [xs,List.getElem?_range hi,agree _ miss,Scalar.constant init fixed])
  refine ⟨vals,⟨full,bind⟩,?_⟩
  obtain ⟨prior,b,kept⟩ := seed_exists .opening bind
  apply inputs_eq init b
  intro i hi
  have miss : i ∉ (definitions .opening p).map Def.z := by
    intro h
    simp [mask,private_slot .opening p i h] at hi
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    exact hi d hd rfl
  rw [← kept i miss,vals,agree i miss]

-- The boundary vector fills only permanent input positions. The zero
-- placeholders in the seed are inaccessible to physical reads.
def replayExact (p : Plan) (c : Colors) (data : List Nat) : Option (List Nat) := do
  let seed ← fill (mask p.slots (definitions .opening p)) data
  run (bounded (2^p.width)) Record.test c (values seed) (2^p.width)
    (events p) (Array.replicate c.peak 0)

private theorem hidden_slot {p c i} (safe : validate p c = true)
    (hidden : i ∈ (definitions .opening p).map Def.z) : c.slot i < c.peak := by
  have shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp safe).1).1).2
  have bound := List.all_eq_true.mp shape i (List.mem_range.mpr (index hidden))
  have here : (blocked p).contains i := by simpa [blocked] using hidden
  simpa [here] using bound

private theorem initial_state {p c} (safe : validate p c = true) (seed : List Nat) :
    let w := replay (definitions .opening p) (values seed)
    Represents c (Array.replicate c.peak none) (Array.replicate c.peak 0) (values seed) w ∧
    ∀ d ∈ (events p).filterMap Event.definition, w d.z = d.result w := by
  let w := replay (definitions .opening p) (values seed)
  obtain ⟨same,defs⟩ := (replay_iff (ordered .opening p) (values seed) w).mpr rfl
  have decl := (traversal p).1
  have current : Represents c (Array.replicate c.peak none)
      (Array.replicate c.peak 0) (values seed) w := by
    refine ⟨by simp,?_⟩
    intro i present
    have base : c.slot i = c.peak := by
      simpa [ready,Array.getElem?_replicate] using present
    have kept : i ∉ (definitions .opening p).map Def.z := by
      intro h
      exact Nat.ne_of_lt (hidden_slot safe h) base
    simp [word,base,same _ kept]
  have allDefs : ∀ d ∈ (events p).filterMap Event.definition, w d.z = d.result w := by
    rw [decl]
    exact fun d hd => (d.holds w).mp (defs _ (List.mem_map_of_mem hd))
  exact ⟨current,allDefs⟩

private theorem observed {p : Plan} {c data xs}
    (safe : validate p c = true) :
    replayExact p c data = some xs ↔
      ∃ seed, Binds (mask p.slots (definitions .opening p)) data seed ∧
        let w := replay (definitions .opening p) (values seed)
        Accept (remaining .opening p) w ∧ (∀ i < p.slots.length, w i < 2^p.width) ∧
          xs = (List.range p.slots.length).map w := by
  obtain ⟨final,scheduleOk⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp safe).2
  simp [replayExact,Option.bind_eq_some_iff,fill_iff]
  apply exists_congr
  intro seed
  apply and_congr_right
  intro init
  obtain ⟨current,allDefs⟩ := initial_state safe seed
  obtain ⟨decl,checks,outputs⟩ := traversal p
  rw [simulate scheduleOk current allDefs,decl,checks,outputs]
  simp only [List.mem_range]
  exact and_iff_right_of_imp (fun h d hd => h.2.1 _ (index (p := p) (List.mem_map_of_mem hd)))

-- Every successful replay gives the exact declaration-order vector, and
-- every accepted bounded compact record has the same physical replay.
theorem replay_iff {p : Plan} {c data xs} (safe : validate p c = true) :
    replayExact p c data = some xs ↔ ∃ full, reconstruct p data = some full ∧
      prepare p full = some xs ∧ check p full = true := by
  rw [observed safe]
  constructor
  · rintro ⟨seed,init,rest,fit,rfl⟩
    let w := replay (definitions .opening p) (values seed)
    let out := (List.range p.slots.length).map w
    obtain ⟨agree,valid⟩ := (AffineTape.replay_iff (ordered .opening p) (values seed) w).mpr rfl
    obtain ⟨vals,⟨full,bind⟩,eq⟩ := readback init agree
    have rangeOK : InRange p out := by
      constructor
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact fit i (List.mem_range.mp hi)
      · have bound := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).2
        rw [bind.width]
        simpa [List.all_eq_true] using bound
    have prepared := prepare_iff.mpr ⟨bind,rangeOK⟩
    have checked : check p full = true := by
      apply (Residual.check_iff .opening prepared).mpr
      rw [vals]
      exact ⟨valid,rest⟩
    exact ⟨full,(unique_payload prepared checked data).mpr eq,prepared,checked⟩
  · rintro ⟨full,decoded,prepared,checked⟩
    obtain ⟨seed,ys,init,b,ran⟩ := reconstructed decoded
    obtain ⟨bind,range⟩ := prepare_iff.mp prepared
    rw [b.unique bind] at ran
    refine ⟨seed,init,?_⟩
    rw [← ran,← bind.width]
    refine ⟨(Residual.compact_iff .opening decoded prepared).mp checked,?_,?_⟩
    · intro i hi
      simpa [values,hi] using range.1 _ (List.getElem_mem hi)
    · apply List.ext_getElem
      · simp
      · intro i hi _
        simp [values,hi]

-- The parser and scratch always supply bounded operands. Use one
-- physical traversal for the reference and for fixed-width arithmetic.
def replayUsing (compute : Def → Values → Option Nat) (test : Values → Gate → Bool)
    (p : Plan) (c : Colors) (data : List Nat) : Option (List Nat) := do
  let seed ← fill (mask p.slots (definitions .opening p)) data
  guard (seed.all fun x => decide (x < 2^p.width))
  run compute test c (values seed) (2^p.width)
    (events p) (Array.replicate c.peak 0)

private theorem run_eq {s base limit}
    (positive : 0 < limit) (initial : ∀ i : Nat, base i < limit)
    {compute : Def → Values → Option Nat} {test : Values → Gate → Bool}
    (exact : ∀ d w, (∀ i, w i < limit) →
      compute d w = if d.result w < limit then some (d.result w) else none)
    (same : ∀ w g, (∀ i, w i < limit) → test w g = Record.test w g)
    (es : List Event) (m : Array Nat) (fit : ∀ i : Nat, m[i]?.getD 0 < limit) :
    run compute test s base limit es m =
      run (bounded limit) Record.test s base limit es m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    have reads (i) : word s base m i < limit := by
      unfold word
      split
      · exact initial i
      · exact fit _
    cases e with
    | emit i => rw [run,run,ih m fit]
    | test g => rw [run,run,same _ _ reads,ih m fit]
    | define d =>
      rw [run,run,bounded,exact _ _ reads]
      split
      · rename_i small
        apply ih
        intro i
        simp only [store,Array.getElem?_setIfInBounds]
        split
        · split
          · exact small
          · exact positive
        · exact fit _
      · rfl

theorem replayUsing_eq {p c} (data) (safe : validate p c = true)
    {compute : Def → Values → Option Nat} {test : Values → Gate → Bool}
    (exact : ∀ d w, (∀ i, w i < 2^p.width) →
      compute d w = if d.result w < 2^p.width then some (d.result w) else none)
    (same : ∀ w g, (∀ i, w i < 2^p.width) → test w g = Record.test w g) :
    replayUsing compute test p c data = replayExact p c data := by
  have pos : 0 < 2^p.width := Nat.pow_pos (by decide)
  unfold replayUsing
  cases h : fill (mask p.slots (definitions .opening p)) data with
  | none => simp [replayExact,h]
  | some seed =>
    by_cases good : ∀ x ∈ seed, x < 2^p.width
    · have bounded (i : Nat) : values seed i < 2^p.width := by
        by_cases hi : i < seed.length
        · simpa [values,hi] using good _ (List.getElem_mem hi)
        · simpa [values,List.getElem?_eq_none (Nat.le_of_not_gt hi)] using pos
      have ok : (seed.all fun x => decide (x < 2^p.width)) = true := by
        simpa [List.all_eq_true] using good
      simp only [replayExact,h,Option.bind_eq_bind,Option.bind_some,ok,guard,↓reduceIte]
      apply run_eq pos bounded exact same
      intro i
      simp [Array.getElem?_replicate]
      split <;> exact pos
    · have bad : (seed.all fun x => decide (x < 2^p.width)) = false := by
        simpa [← Bool.not_eq_true,List.all_eq_true] using good
      simp only [bad,guard,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte]
      cases report : replayExact p c data with
      | none => rfl
      | some xs =>
        exfalso
        obtain ⟨init,b,_,range,_⟩ := (observed safe).mp report
        obtain rfl := b.unique (fill_iff.mp h)
        have len := b.width
        simp only [mask,List.length_mapIdx] at len
        apply good
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
        have bounded : values init i < 2^p.width := by
          by_cases hidden : i ∈ (definitions .opening p).map Def.z
          · have fixed : (mask p.slots (definitions .opening p))[i]? = some (some 0) := by
              have hs : i < p.slots.length := by omega
              simp [mask,hs]
              obtain ⟨d,inScope,rfl⟩ := List.mem_map.mp hidden
              exact fun miss => False.elim (miss _ inScope rfl)
            rw [Scalar.constant b fixed]
            exact pos
          · have eq := (AffineTape.replay_iff (ordered .opening p) (values init) _).mpr rfl
            rw [← eq.1 _ hidden]
            exact range i (by omega)
        simpa [values,hi] using bounded

#print axioms replayUsing_eq

-- Gate callbacks are ordered exactly as in the public plan, including
-- definitions and comparison rows. Newly computed outputs are readable
-- before their scratch slots can be recycled.
def Event.gate : Event → Option Gate
  | .define d => some d.gate
  | .test g => some g
  | .emit _ => none

private theorem schedule_order (slots gs seen waiting pending acc) :
    let rows := collectGates .opening slots (fun g d => some (g,d)) gs seen
    (schedule rows waiting pending acc).filterMap Event.gate =
      acc.toList.filterMap Event.gate ++ gs := by
  have empty (xs : List Nat) : (xs.map Event.emit).filterMap Event.gate = [] := by
    induction xs <;> simp_all [Event.gate]
  induction gs generalizing seen waiting pending acc with
  | nil => simp [collectGates,schedule,empty]
  | cons g gs ih =>
    dsimp only
    rw [collectGates]
    cases h : select .opening slots seen g with
    | none => simp [schedule,ih,empty,Event.gate]
    | some d => simp [schedule,ih,empty,Event.gate,(selected h).1]

theorem gate_order (p : Plan) : (events p).filterMap Event.gate = p.gates :=
  schedule_order _ _ _ _ _ #[]

structure Observer (H S : Type) where
  absorb : H → Nat → H
  gate : S → Gate → Values → S
  localGate : ∀ s g u v, (∀ i ∈ g.reads, u i = v i) → gate s g u = gate s g v

variable {H S : Type}

-- Both accumulators remain internal until the whole traversal succeeds.
-- The callback sees scratch *after* each checked gate. No list of
-- emitted words or snapshots is kept in this pass.
private def walk (obs : Observer H S) (c : Colors) (base : Values) (limit : Nat) :
    List Event → Array Nat → H → S → Option (H × S)
  | [], _, h, a => some (h,a)
  | .emit i :: es, m, h, a =>
    let v := word c base m i
    if v < limit then walk obs c base limit es m (obs.absorb h v) a else none
  | .test g :: es, m, h, a =>
    let w := word c base m
    if Record.test w g then walk obs c base limit es m h (obs.gate a g w) else none
  | .define d :: es, m, h, a =>
    let v := d.result (word c base m)
    let next := store c m d.z v
    if v < limit then walk obs c base limit es next h (obs.gate a d.gate (word c base next))
    else none

private theorem ready_after {s : Colors} {o d next} (yes : claim s o (.define d) = some next) :
    ∀ i ∈ d.gate.reads, ready s next i := by
  simp [claim,guard,Option.bind_eq_some_iff] at yes
  obtain ⟨fit,⟨x,ux,y,uy⟩,rfl⟩ := yes
  have hy : s.slot d.y = s.peak ∨ ¬s.slot d.y = s.slot d.z := by grind
  have keep (i) (ok : ready s o i) (same : s.slot i = s.peak ∨ ¬s.slot i = s.slot d.z) :
      ready s (store s o d.z (some d.z)) i := by
    rcases same with same | diff
    · simp [ready,same]
    · simpa [ready,store,Array.getElem?_setIfInBounds,Ne.symm diff] using ok
  have z : ready s (store s o d.z (some d.z)) d.z := by
    simp [ready,store,fit]
  cases op : d.op <;> simp [Def.gate,op,Gate.reads,keep d.x x ux,keep d.y y hy,z]

-- A scratch lifetime starts at the defining event. Reads include
-- comparisons and the (possibly much later) declaration-order visit.
def Event.writes (e : Event) := (e.definition.map Def.z).toList

def Event.reads : Event → List Nat
  | .define d => d.gate.reads
  | .test g => g.reads
  | .emit i => [i]

private theorem writes_eq (es : List Event) :
    es.flatMap Event.writes = (es.filterMap Event.definition).map Def.z := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    unfold Event.writes
    cases e.definition <;> rfl

private theorem present {s : Colors} {o e next} (step : claim s o e = some next) :
    ∀ i ∈ e.reads, ready s next i := by
  cases e with
  | define d => exact ready_after step
  | test g =>
    simp [claim,List.all_eq_true] at step
    obtain ⟨inputs,rfl⟩ := step
    exact inputs
  | emit i =>
    simp [claim] at step
    obtain ⟨input,rfl⟩ := step
    simpa [Event.reads] using input

-- Trace an outstanding use back to its definition. A checked write
-- to another wire cannot make i the owner of its address.
private theorem pending {s : Colors} {es : List Event} {o final i}
    (ok : es.foldlM (claim s) o = some final)
    (notWritten : i ∉ es.flatMap Event.writes) (used : i ∈ es.flatMap Event.reads) :
    ready s o i := by
  induction es generalizing o with
  | nil => contradiction
  | cons e es ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.flatMap_cons,List.mem_append,not_or] at notWritten
    rw [List.flatMap_cons,List.mem_append] at used
    have after : ready s next i :=
      used.elim (present step i) (ih rest notWritten.2)
    cases e with
    | test g => simp [claim] at step; exact step.2.symm ▸ after
    | emit j => simp [claim] at step; exact step.2.symm ▸ after
    | define d =>
      obtain ⟨fit,_,_,rfl⟩ := claim_define step
      have different : i ≠ d.z := by simpa [Event.writes,Event.definition] using notWritten.1
      simp [ready,store,Array.getElem?_setIfInBounds,fit] at after ⊢
      split at after <;> grind

-- A generated address observed by a checked prefix must already
-- have been defined. Initial scratch has no owners.
theorem produced {p c i} (safe : validate p c = true) (k : Nat)
    (hidden : i ∈ (definitions .opening p).map Def.z)
    (used : i ∈ ((events p).take k).flatMap Event.reads) :
    i ∈ ((events p).take k).flatMap Event.writes := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp safe).2
  rw [← List.take_append_drop k (events p),List.foldlM_append] at ok
  obtain ⟨_,checked,_⟩ := Option.bind_eq_some_iff.mp ok
  apply Classical.byContradiction
  intro missing
  have bad := pending checked missing used
  simp [ready,Array.getElem?_replicate,Nat.ne_of_lt (hidden_slot safe hidden)] at bad

private theorem across {s : Colors} {es : List Event} {o final} (prior : List Nat)
    (ok : es.foldlM (claim s) o = some final)
    (once : (prior ++ es.flatMap Event.writes).Nodup) (k : Nat) :
    ∃ after : Owners, ∀ i ∈ prior ++ (es.take (k+1)).flatMap Event.writes,
      i ∈ (es.drop k).flatMap Event.reads → ready s after i := by
  induction es generalizing prior o k with
  | nil => exact ⟨o,by simp⟩
  | cons e es ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.flatMap_cons,← List.append_assoc] at once
    cases k with
    | zero =>
      simp only [List.take_succ_cons,List.take_zero,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.drop_zero]
      refine ⟨next,?_⟩
      intro i earlier later
      rcases List.mem_append.mp later with here|future
      · exact present step _ here
      apply pending rest _ future
      exact fun mem => (List.nodup_append.mp once).2.2 i earlier i mem rfl
    | succ k =>
      rw [List.take_succ_cons,List.flatMap_cons,← List.append_assoc,List.drop_succ_cons]
      exact ih _ rest once k

-- All generated words spanning this event occupy their own slots in
-- one simultaneous, post-event ownership state. Durable words are absent.
theorem resident {p c} (safe : validate p c = true) (k : Nat) :
    ∃ o : Owners, ∀ i ∈ ((events p).take (k+1)).flatMap Event.writes,
      i ∈ ((events p).drop k).flatMap Event.reads →
        c.slot i < c.peak ∧ o[c.slot i]? = some (some i) := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp safe).2
  have writes : (events p).flatMap Event.writes = (definitions .opening p).map Def.z := by
    rw [writes_eq,(traversal p).1]
  obtain ⟨o,live⟩ := across [] ok (by rw [List.nil_append,writes]; exact
    (ordered .opening p).nodup) k
  refine ⟨o,?_⟩
  intro i earlier later
  have assigned := live i earlier later
  have fit : c.slot i < c.peak := by
    apply hidden_slot safe
    rw [← writes]
    obtain ⟨e,use,atEvent⟩ := List.mem_flatMap.mp earlier
    exact List.mem_flatMap.mpr ⟨e,(List.take_sublist _ _).subset use,atEvent⟩
  exact ⟨fit,by simpa [ready,Nat.ne_of_lt fit] using assigned⟩

private theorem walk_eq {limit c m o last es base w}
    (obs : Observer H S) (h : H) (a : S)
    (safe : es.foldlM (claim c) o = some last)
    (current : Represents c o m base w)
    (defs : ∀ d ∈ es.filterMap Event.definition, w d.z = d.result w) :
    walk obs c base limit es m h a =
      (run (bounded limit) Record.test c base limit es m).map fun xs =>
        (xs.foldl obs.absorb h, (es.filterMap Event.gate).foldl (fun s g => obs.gate s g w) a) := by
  induction es generalizing h a o m with
  | nil => rfl
  | cons event es ih =>
    rw [List.foldlM_cons] at safe
    obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp safe
    cases event with
    | test g =>
      simp [claim,List.all_eq_true] at step
      obtain ⟨ready,rfl⟩ := step
      have eq := obs.localGate a g _ _ (fun i hi => current.2 i (ready i hi))
      simp only [List.filterMap_cons,Event.definition] at defs
      rw [walk,run]
      split
      · simpa only [eq,List.filterMap_cons,Event.gate,List.foldl_cons] using
          ih h (obs.gate a g w) tail current defs
      · rfl
    | emit i =>
      simp [claim] at step
      obtain ⟨_,rfl⟩ := step
      simp only [List.filterMap_cons,Event.definition] at defs
      rw [walk,run]
      split
      · simpa [Event.gate] using ih (obs.absorb h (word c base m i)) a tail current defs
      · rfl
    | define d =>
      have after := ready_after step
      obtain ⟨fit,x,y,rfl⟩ := claim_define step
      simp only [List.filterMap_cons,Event.definition,List.forall_mem_cons] at defs
      have value : d.result (word c base m) = w d.z := by
        rw [defs.1]
        simp [Def.result,current.2 _ x,current.2 _ y]
      have next := replace current fit
      have eq := obs.localGate a d.gate _ _ (fun i hi => next.2 i (after i hi))
      rw [walk,run,bounded,value]
      split
      · simpa only [eq,List.filterMap_cons,Event.gate,List.foldl_cons] using
          ih h (obs.gate a d.gate w) tail next defs.2
      · rfl

def monitor (obs : Observer H S) (p : Plan) (c : Colors) (data : List Nat)
    (h : H) (a : S) : Option (H × S) := do
  let seed ← fill (mask p.slots (definitions .opening p)) data
  walk obs c (values seed) (2^p.width) (events p) (Array.replicate c.peak 0) h a

-- Stepping and observing scratch in a single pass agrees with first
-- validating the full record, then folding on the final assignment.
-- This equality also covers rejection at any point in the traversal.
theorem monitor_eq {p c} (safe : validate p c = true)
    (obs : Observer H S) (data) (h : H) (a : S) :
    monitor obs p c data h a = (replayExact p c data).map fun xs =>
      (xs.foldl obs.absorb h, p.gates.foldl (fun s g => obs.gate s g (values xs)) a) := by
  obtain ⟨_,valid⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp safe).2
  cases start : fill (mask p.slots (definitions .opening p)) data with
  | none => simp [monitor,replayExact,start]
  | some seed =>
    obtain ⟨current,defs⟩ := initial_state safe seed
    have eq := walk_eq (limit := 2^p.width) obs h a valid current defs
    rw [gate_order] at eq
    have main : monitor obs p c data h a = (replayExact p c data).map fun xs =>
        (xs.foldl obs.absorb h, p.gates.foldl
          (fun s g => obs.gate s g (replay (definitions .opening p) (values seed))) a) := by
      simpa [monitor,replayExact,start] using eq
    rw [main]
    cases ok : replayExact p c data with
    | none => rfl
    | some xs =>
      obtain ⟨_,decoded,init,_⟩ := (replay_iff safe).mp ok
      obtain ⟨base,ys,b,bs,ran⟩ := reconstructed decoded
      rw [b.unique (fill_iff.mp start),bs.unique (prepare_iff.mp init).1] at ran
      simp only [Option.map_some,ran]

-- The smaller exact payload suffices for the original affine reverse
-- sweep with its own, independently checked field slot assignment.
theorem affine_opening {q n p data xs exactSlots fieldSlots} {F : Type} [Lean.Grind.Field F]
    (e : Air.Encoding F q) (j : Extraction.Slot)
    (safe : validate p exactSlots = true) (field : SlotSweep.check p fieldSlots = true)
    (ok : replayExact p exactSlots data = some xs)
    {active pad : List F} {z : F} {f : F → F}
    (count : active.length = (Residual.active (residuals p)).length)
    (positive : 0 < n) (roots : Extraction.Roots n (active ++ pad)) (away : z^n ≠ 1)
    (small : Polynomial.Degree (n-1) f)
    (rows : (active ++ pad).map f = (Residual.table p (e.cast ∘ values xs) n).map
      (fun r => Extraction.column (fun _ => r) j 0)) :
    ∃ seed, tapeSeed p (tapeInputs p data xs) = some seed ∧
      SlotSweep.stream fieldSlots p (e.cast ∘ values seed) j n z active pad = some (f z) := by
  obtain ⟨_,decoded,ready,checked⟩ := (replay_iff safe).mp ok
  obtain ⟨seed,filled,same⟩ := restored .affine decoded ready
  obtain ⟨bind,ranges⟩ := prepare_iff.mp ready
  have scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
    rw [← bind.width]
    exact ranges.2
  refine ⟨seed,?_,?_⟩
  · rwa [(unique_payload ready checked data).mp decoded,tape_fill bind.width]
  rw [SlotSweep.residual field]
  apply ResidualSweep.streamed_opening e p (values seed) j scope count positive
    roots.invertible roots.distinct roots.length roots.roots away small
  rwa [← same]

-- Visit the first n declarations of a checked record. Skip residual
-- tests and stop immediately after the last requested emission. The
-- writes and emissions still follow the original physical schedule.
private def through : List Event → Nat → List Event
  | [], _ | _ :: _, 0 => []
  | .test _ :: es, n+1 => through es (n+1)
  | .define d :: es, n+1 => .define d :: through es (n+1)
  | .emit i :: es, n+1 => .emit i :: through es n

private theorem through_safe {c es o last} (safe : es.foldlM (claim c) o = some last) (n) :
    ∃ final, (through es n).foldlM (claim c) o = some final := by
  induction es generalizing o n with
  | nil => exact ⟨o,rfl⟩
  | cons event es ih =>
    cases n with
    | zero => simp [through]
    | succ n =>
      rw [List.foldlM_cons] at safe
      obtain ⟨mid,head,rest⟩ := Option.bind_eq_some_iff.mp safe
      cases event with
      | test g =>
        simp [claim] at head
        obtain ⟨_,rfl⟩ := head
        exact ih rest (n+1)
      | define d | emit i =>
        rw [through,List.foldlM_cons,head]
        apply ih rest

private theorem through_run {c base limit es m xs}
    (ok : run (bounded limit) Record.test c base limit es m = some xs) (n) :
    run (bounded limit) Record.test c base limit (through es n) m = some (xs.take n) := by
  induction es generalizing m xs n with
  | nil => simp [run] at ok; simp [through,run,ok]
  | cons event es ih =>
    cases n with
    | zero => simp [through,run]
    | succ n =>
      cases event with
      | test g =>
        simp [run] at ok
        exact ih ok.2 (n+1)
      | define d =>
        simp only [run] at ok
        cases action : bounded limit d (word c base m) with
        | none => simp [action] at ok
        | some v =>
          rw [action] at ok
          rw [through,run,action]
          exact ih ok (n+1)
      | emit i =>
        simp [run,Option.map_eq_some_iff] at ok
        obtain ⟨fit,tail,more,rfl⟩ := ok
        simp [through,run,fit,ih more n]

def visit (p : Plan) (c : Colors) (data : List Nat) (n : Nat) : Option (List Nat) := do
  let seed ← fill (mask p.slots (definitions .opening p)) data
  run (bounded (2^p.width)) Record.test c (values seed) (2^p.width)
    (through (events p) n) (Array.replicate c.peak 0)

theorem visit_prefix {p c data xs} (safe : validate p c = true)
    (ok : replayExact p c data = some xs) (n) :
    ((through (events p) n).foldlM (claim c) (Array.replicate c.peak none)).isSome ∧
    visit p c data n = some (xs.take n) := by
  obtain ⟨_,active⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp safe).2
  refine ⟨Option.isSome_iff_exists.mpr (through_safe active n),?_⟩
  obtain ⟨seed,init,ran⟩ := Option.bind_eq_some_iff.mp ok
  simp [visit,init,through_run ran n]

theorem visit_all {p c data xs} (safe : validate p c = true)
    (ok : replayExact p c data = some xs) :
    visit p c data p.slots.length = some xs := by
  obtain ⟨_,_,init,_⟩ := (replay_iff safe).mp ok
  rw [(visit_prefix safe ok _).2,← (prepare_iff.mp init).1.width,List.take_length]

-- The file reader requires a nonempty gate list. The algebraic law
-- also covers a plan with only durable words and no gate transitions.
#guard
  let p : Plan := ⟨16,[none,some 2],[]⟩
  let c : Colors := ⟨0,#[0,0]⟩
  validate p c && replayExact p c [1] == some [1,2] &&
    visit p c [1] 0 == some [] && visit p c [1] 2 == some [1,2]

-- PreparedProjection keeps only words read by committed rows. Reserve
-- addresses zero and one, then number selected wires in declaration order.
def used (gs : List Gate) (i : Nat) :=
  gs.any fun g => (Wiring.layout g).isSome && g.reads.contains i

def slot (gs : List Gate) (i : Nat) := ((List.range i).filter (used gs)).length + 2

variable {F : Type} [Lean.Grind.Field F]

def cells (gs : List Gate) (cast : Nat → F) (xs : List Nat) : List F :=
  0 :: 1 :: ((List.range xs.length).filter (used gs)).map (cast ∘ values xs)

theorem position (cast : Nat → F) {gs xs i} (inside : i < List.length xs) (yes : used gs i) :
    (cells gs cast xs)[slot gs i]? = some (cast (values xs i)) := by
  have split : List.range xs.length =
      List.range (i+1) ++ (List.range (xs.length-(i+1))).map (i+1 + ·) := by
    rw [← List.range_add, Nat.add_sub_of_le inside]
  rw [cells,slot,split,List.range_succ]
  simp [List.filter_append,yes]

theorem prepared {p : Plan} {c data xs} (safe : validate p c = true)
    (ok : replayExact p c data = some xs)
    (gs : List Gate) (subset : ∀ g ∈ gs, g ∈ p.gates) (cast : Nat → F) :
    let stored := fun (i : Nat) => (cells gs cast xs)[i]?.getD 0
    ((gs.filterMap Wiring.layout).map (Wiring.mapCells (Wiring.address (slot gs)))).map
      (Wiring.mapCells stored) = gs.filterMap (Air.lower (cast ∘ values xs)) := by
  obtain ⟨_,_,init,_⟩ := (replay_iff safe).mp ok
  have scope := (prepare_iff.mp init).2.2
  refine Wiring.prepared _ _ _ _ rfl rfl ?_
  intro r hr i hit
  obtain ⟨g,hg,layout⟩ := List.mem_filterMap.mp hr
  have read : i ∈ g.reads := by
    cases g <;> simp [Wiring.layout] at layout
    all_goals subst r; simp [Gate.reads] at hit ⊢ <;> grind
  have yes : used gs i := List.any_eq_true.mpr ⟨g,hg,by simp [layout,read]⟩
  exact congrArg (fun o => o.getD 0) (position cast (scope _ (subset g hg) i read) yes)

#print axioms gate_order
#print axioms resident
#print axioms monitor_eq
#print axioms traversal
#print axioms replay_iff
#print axioms affine_opening
#print axioms visit_prefix
#print axioms visit_all
#print axioms position
#print axioms prepared
end No.ExactSweep
