import ExactSweep

/- The compact verifier can accumulate the projected rows while it
   checks the integer opening. The field, point and layout are fixed
   before this traversal. Scratch and tags are fresh on every call. -/
namespace No.ForwardSweep
open Wiring SlotSweep ResidualSweep

-- The list of cache misses records work in the model. The Rust
-- implementation keeps only its length.
structure Cache (F : Type) where
  cells : Array (Option (Nat × F))
  misses : List Nat

variable {F : Type}

def fetch (c : Colors) (w : Nat → F) (a : Cache F) (i : Nat) : F × Cache F :=
  match a.cells[c.slot i]?.join with
  | some (owner,v) =>
    if owner = i then (v,a) else load
  | none => load
where
  load := let v := w i
          (v, ⟨a.cells.setIfInBounds (c.slot i) (some (i,v)), i :: a.misses⟩)

private def Present (c : Colors) (o : Owners) (i : Nat) :=
  o[c.slot i]? = some (some i)

-- An entry may outlive its wire. A tag certifies which address it
-- belongs to. Keep only promises about values needed by later rows.
private structure Valid (c : Colors) (w : Nat → F) (needed : Nat → Prop) (a : Cache F) : Prop where
  size : a.cells.size = c.peak
  distinct : a.misses.Nodup
  issued : ∀ i v, a.cells[c.slot i]?.join = some (i,v) → i ∈ a.misses
  live : ∀ i ∈ a.misses, needed i → a.cells[c.slot i]?.join = some (i,w i)

-- A cache miss prepends the wire. The final log therefore records
-- distinct first observations in reverse encounter order.
def remember (prior : List Nat) (i : Nat) := if i ∈ prior then prior else i::prior

theorem remember_mem (ids prior : List Nat) (i) :
    i ∈ ids.foldl remember prior ↔ i ∈ ids ∨ i ∈ prior := by
  induction ids generalizing prior with
  | nil => simp
  | cons j ids ih =>
    rw [List.foldl_cons,ih,remember]
    split <;> simp only [List.mem_cons] <;> grind

private theorem fetch_ok {c w needed} {a : Cache F} {i}
    (valid : Valid c w needed a) (here : needed i)
    (bound : c.slot i < c.peak)
    (unique : ∀ j, needed j → c.slot i = c.slot j → i = j) :
    (fetch c w a i).1 = w i ∧ Valid c w needed (fetch c w a i).2 ∧
      (fetch c w a i).2.misses = remember a.misses i := by
  by_cases prior : i ∈ a.misses
  · simp [fetch,valid.live i prior here,remember,prior,valid]
  have miss : fetch c w a i = fetch.load c w a i := by
    unfold fetch
    cases h : a.cells[c.slot i]?.join with
    | none => rfl
    | some p =>
      obtain ⟨j,v⟩ := p
      have ne : j ≠ i := by rintro rfl; exact prior (valid.issued _ _ h)
      simp [ne]
  rw [miss]
  have fit : c.slot i < a.cells.size := by rwa [valid.size]
  refine ⟨rfl,⟨by simp [fetch.load,valid.size],List.nodup_cons.mpr ⟨prior,valid.distinct⟩,?_,?_⟩,
    by simp [fetch.load,remember,prior]⟩
  · intro j v tag
    by_cases hit : c.slot i = c.slot j
    · simp [fetch.load,← hit,fit] at tag
      exact List.mem_cons.mpr (.inl tag.1.symm)
    · apply List.mem_cons.mpr
      exact .inr (valid.issued j v (by simpa [fetch.load,Array.getElem?_setIfInBounds,hit] using tag))
  · intro j mem hj
    by_cases hit : c.slot i = c.slot j
    · obtain rfl := unique _ hj hit
      simp [fetch.load,fit]
    · have old : j ∈ a.misses := (List.mem_cons.mp mem).resolve_left (by grind)
      simp [fetch.load,hit,valid.live _ old hj]

private def gatherWords (c : Colors) (w : Nat → F) :
    List Nat → Cache F → List F × Cache F
  | [], a => ([],a)
  | i :: is, a =>
    let (v,b) := fetch c w a i
    let (vs,rest) := gatherWords c w is b
    (v::vs,rest)

private theorem gather_ok {c w needed} {a : Cache F} {ids : List Nat}
    (valid : Valid c w needed a)
    (here : ∀ i ∈ ids, needed i)
    (safe : ∀ i ∈ ids, c.slot i < c.peak ∧
      ∀ j, needed j → c.slot i = c.slot j → i = j) :
    (gatherWords c w ids a).1 = ids.map w ∧ Valid c w needed (gatherWords c w ids a).2 ∧
      (gatherWords c w ids a).2.misses = ids.foldl remember a.misses := by
  induction ids generalizing a with
  | nil => simp [gatherWords,valid]
  | cons i is ih =>
    obtain ⟨hi,rest⟩ := List.forall_mem_cons.mp here
    obtain ⟨⟨bound,uniq⟩,next⟩ := List.forall_mem_cons.mp safe
    obtain ⟨val,ok,m⟩ := fetch_ok valid hi bound uniq
    obtain ⟨vs,good,all⟩ := ih ok rest next
    simp only [gatherWords,val,vs,good,true_and,List.map_cons,all,m,List.foldl_cons]

private theorem gather_congr {c} {w v : Nat → F} {ids : List Nat}
    (agree : ∀ i ∈ ids, w i = v i) (a : Cache F) :
    gatherWords c w ids a = gatherWords c v ids a := by
  induction ids generalizing a with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp agree
    have same : fetch c w a i = fetch c v a i := by simp [fetch,fetch.load,hit]
    rw [gatherWords,gatherWords,same]
    simp only [ih tail]

def selected (mode : Mode) (slots : Array (Option Nat)) (seen : Std.HashSet Nat)
    (g : Gate) : Bool :=
  (layout g).isSome && (mode == .expanded || (Boundary.select .affine slots seen g).isNone)

-- Seen advances through every occurrence, including comparisons that
-- prevent a later destination from being a first-use definition.
private def rows (mode : Mode) (slots : Array (Option Nat)) (gs : List Gate)
    (seen : Std.HashSet Nat) :=
  let all := match mode with
    | .expanded => gs
    | .residual => Boundary.keep .affine slots gs seen
  all.filter fun g => (layout g).isSome

private theorem rows_cons (mode slots g gs seen) :
    rows mode slots (g :: gs) seen =
      let rest := rows mode slots gs (seen.insertMany g.reads)
      if selected mode slots seen g then g :: rest else rest := by
  cases mode with
  | expanded => simp [rows,selected,List.filter_cons]
  | residual =>
    simp only [rows,selected,Boundary.keep,Boundary.collectGates]
    cases Boundary.select .affine slots seen g <;> simp [List.filter_cons]

structure State (F A : Type) where
  seen : Std.HashSet Nat
  cache : Cache F
  acc : A

variable [Lean.Grind.Field F] {A : Type}

private def assemble : Gate → List F → Air.Row F
  | .eq .., [x,z] => ⟨x,0,z,1,0⟩
  | .add .., [x,y,z] => ⟨x,y,z,1,0⟩
  | .mul .., [x,y,z] => ⟨x,y,z,0,1⟩
  | _,_ => Air.idle 0 0 0

private def advance (mode : Mode) (slots : Array (Option Nat)) (c : Colors)
    (emit : A → Air.Row F → A) (s : State F A) (g : Gate) (w : Nat → F) : State F A :=
  let seen := s.seen.insertMany g.reads
  if selected mode slots s.seen g then
    let (vs,a) := gatherWords c w g.reads s.cache
    ⟨seen,a,emit s.acc (assemble g vs)⟩
  else ⟨seen,s.cache,s.acc⟩

private theorem advance_congr {mode slots c emit} {s : State F A} {g u v}
    (agree : ∀ i ∈ g.reads, u i = v i) :
    advance mode slots c emit s g u = advance mode slots c emit s g v := by
  simp only [advance,gather_congr (c := c) agree]

omit [Lean.Grind.Field F] in
private theorem Valid.transport {c w p q} {a : Cache F} (valid : Valid c w p a)
    (inc : ∀ i ∈ a.misses, q i → p i) : Valid c w q a :=
  ⟨valid.size,valid.distinct,valid.issued,fun i hi h => valid.live i hi (inc i hi h)⟩

private def Past (a : Cache F) (live : List Nat) (seen : Std.HashSet Nat) :=
  ∀ i ∈ a.misses, i ∈ live ∧ i ∈ seen

private def direct (w : Nat → F) (emit : A → Air.Row F → A) (a : A) (g : Gate) :=
  emit a (assemble g (g.reads.map w))

private theorem row_step {mode slots c emit g r live before after w} {s : State F A}
    (size : after.size = c.peak)
    (reserveOk : reserve c (access
      (event .x g r (Boundary.select .affine slots s.seen g)
        (Boundary.select .opening slots s.seen g) live)) after = some before)
    (valid : Valid c w (Present c before) s.cache) (past : Past s.cache live s.seen) :
    let next := advance mode slots c emit s g w
    Valid c w (Present c after) next.cache ∧ Past next.cache (g.reads ++ live) next.seen ∧
    (next.cache.misses = if selected mode slots s.seen g then
      g.reads.foldl remember s.cache.misses else s.cache.misses) ∧
    next.acc = if selected mode slots s.seen g then direct w emit s.acc g else s.acc := by
  obtain ⟨_,scope,retained⟩ := SlotSweep.forward reserveOk
  let keep := fun i => i ∈ g.reads ∨ Present c after i
  have active : Valid c w keep s.cache := by
    apply valid.transport
    intro i hi need
    obtain ⟨seen,read⟩ := past i hi
    refine retained i ?_ need
    cases d : Boundary.select .affine slots s.seen g with
    | none => simp [access,event,seen]
    | some t =>
      have ne : t.z ≠ i := fun h => (Boundary.selected d).2 (h.symm ▸ read)
      simp [access,event,seen,ne]
  have fit : ∀ i ∈ g.reads, c.slot i < c.peak ∧
      ∀ j, keep j → c.slot i = c.slot j → i = j := by
    rw [← size]
    exact scope
  have old (i) (hi : i ∈ s.cache.misses) :
      i ∈ g.reads ++ live ∧ i ∈ s.seen.insertMany g.reads :=
    ⟨List.mem_append_right _ (past i hi).1,Std.HashSet.mem_insertMany_of_mem (past i hi).2⟩
  cases h : selected mode slots s.seen g with
  | false =>
    simp [advance,h]
    exact ⟨active.transport (fun _ _ h => Or.inr h),old⟩
  | true =>
    obtain ⟨gathered,good,log⟩ := gather_ok active (fun i hi => Or.inl hi) fit
    simp only [advance,h,if_true,gathered]
    refine ⟨good.transport (fun _ _ h => Or.inr h),?_,log,rfl⟩
    intro i hi
    rw [log,remember_mem] at hi
    rcases hi with new | prior
    · exact ⟨List.mem_append_left _ new,by simp [new]⟩
    · exact old _ prior

private theorem fold {mode slots c emit live before w} {s : State F A} (gs : List Gate)
    (safe : validate c ((timeline slots .x gs s.seen live).map access) = some before)
    (valid : Valid c w (Present c before) s.cache) (past : Past s.cache live s.seen) :
    let out := gs.foldl (fun a g => advance mode slots c emit a g w) s
    let active := rows mode slots gs s.seen
    out.cache.misses.Nodup ∧
    out.cache.misses = (active.flatMap Gate.reads).foldl remember s.cache.misses ∧
    out.acc = active.foldl (direct w emit) s.acc := by
  induction gs generalizing live before s with
  | nil =>
    have none : rows mode slots [] s.seen = [] := by cases mode <;> rfl
    simp [none,valid.distinct]
  | cons g gs ih =>
    let next := advance mode slots c emit s g w
    have seen : next.seen = s.seen.insertMany g.reads := by
      unfold next advance
      split <;> rfl
    rw [timeline] at safe
    cases row : layout g with
    | none =>
      rw [row] at safe
      have skip : selected mode slots s.seen g = false := by simp [selected,row]
      have same : next = ⟨s.seen.insertMany g.reads,s.cache,s.acc⟩ := by simp [next,advance,skip]
      have step := ih (s := ⟨s.seen.insertMany g.reads,s.cache,s.acc⟩) safe valid (fun i hi =>
        ⟨(past i hi).1,Std.HashSet.mem_insertMany_of_mem (past i hi).2⟩)
      simp only [rows_cons,skip,Bool.false_eq_true,if_false,List.foldl_cons]
      rw [show advance mode slots c emit s g w = _ from same]
      exact step
    | some r =>
      rw [row] at safe
      simp only [List.map_cons,validate,List.foldrM_cons] at safe
      obtain ⟨after,tail,act⟩ := Option.bind_eq_some_iff.mp safe
      have nextSafe : validate c ((timeline slots .x gs next.seen (g.reads ++ live)).map access)
          = some after := by rw [seen]; exact tail
      obtain ⟨ok,prior,mem,acc⟩ := row_step (mode := mode) (emit := emit)
        (s := s) (owner_size nextSafe) act valid past
      obtain ⟨unique,found,answer⟩ := ih nextSafe ok prior
      simp only [List.foldl_cons,rows_cons]
      refine ⟨unique,?_,?_⟩
      · rw [found,mem,seen]
        split <;> simp [List.foldl_append]
      · rw [answer,acc,seen]
        split <;> rfl

def chosen (m : Mode) (p : Record.Plan) :=
  match m with
  | .expanded => p.gates
  | .residual => Boundary.residuals p

def active (m : Mode) (p : Record.Plan) := (chosen m p).filterMap layout

private theorem gathered (gs : List Gate) (w : Nat → F) :
    (gs.filter fun g => (layout g).isSome).map (fun g => assemble g (g.reads.map w)) =
      (gs.filterMap layout).map (Wiring.gather w) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp [layout,assemble,Gate.reads,Wiring.gather,Wiring.read] at ih ⊢ <;> exact ih

private def start (c : Colors) (a : A) : State F A :=
  ⟨∅,⟨Array.replicate c.peak none,[]⟩,a⟩

def missOrder (mode : Mode) (p : Record.Plan) : List Nat :=
  (((chosen mode p).filter fun g => (layout g).isSome).flatMap Gate.reads).foldl remember []

private theorem projected_order {p field} (safe : SlotSweep.check p field = true) (mode : Mode)
    (w : Nat → F) (emit : A → Air.Row F → A) (init : A) :
    let step := fun a g => advance mode p.slots.toArray field emit a g w
    let s := p.gates.foldl step (start field init)
    s.cache.misses.Nodup ∧
    s.cache.misses = missOrder mode p ∧
    s.acc = ((active mode p).map (Wiring.gather w)).foldl emit init := by
  obtain ⟨o,ok,_⟩ := (Option.any_eq_true ..).mp (Bool.and_eq_true_iff.mp safe).2
  have empty : Valid field w (Present field o) (start field init).cache := by
    constructor <;> simp [start,Array.getElem?_replicate] <;> grind
  have h := fold (mode := mode) (emit := emit) (s := start field init)
    p.gates ok empty (by simp [Past,start])
  have eq : rows mode p.slots.toArray p.gates ∅ =
      ((chosen mode p).filter fun g => (layout g).isSome) := by cases mode <;> rfl
  dsimp only [start] at h ⊢
  rw [eq] at h
  refine ⟨h.1,h.2.1,?_⟩
  rw [active,← gathered,List.foldl_map]
  exact h.2.2

theorem projected {p field} (safe : SlotSweep.check p field = true) (mode : Mode)
    (w : Nat → F) (emit : A → Air.Row F → A) (init : A) :
    let step := fun a g => advance mode p.slots.toArray field emit a g w
    let s := p.gates.foldl step (start field init)
    s.cache.misses.Nodup ∧
    (∀ i, i ∈ s.cache.misses ↔ ExactSweep.used (chosen mode p) i) ∧
    s.acc = ((active mode p).map (Wiring.gather w)).foldl emit init := by
  obtain ⟨nd,ordered,acc⟩ := projected_order safe mode w emit init
  refine ⟨nd,?_,acc⟩
  intro i
  rw [ordered,missOrder,remember_mem]
  simp [ExactSweep.used,and_assoc,List.any_eq_true]

-- The pin comparison is deliberately opaque. In particular this model
-- assumes neither collision resistance nor any property of the digest.
structure Digest (H : Type) where
  initial : H
  absorb : H → Nat → H
  matchesPin : H → Bool

variable {H : Type}

private def observer (m : Mode) (p : Record.Plan) (field : Colors)
    (cast : Nat → F) (emit : A → Air.Row F → A) (d : Digest H) :
    ExactSweep.Observer H (State F A) :=
  ⟨d.absorb,fun s g v => advance m p.slots.toArray field emit s g (cast ∘ v),
    fun _ _ _ _ same => advance_congr (fun i hi => congrArg cast (same i hi))⟩

-- Only the final output and the miss log are observed. A rejected
-- integer check or commitment invalidates all provisional calculations.
def checkedFold (m : Mode) (p : Record.Plan) (exactSlots field : Colors) (data : List Nat)
    (cast : Nat → F) (emit : A → Air.Row F → A) (init : A) (d : Digest H) :
    Option (List Nat × A) := do
  let (h,s) ← ExactSweep.monitor (observer m p field cast emit d) p exactSlots data
    d.initial (start field init)
  guard (d.matchesPin h)
  return (s.cache.misses,s.acc)

-- The original pin gates the whole observation. This version exposes
-- the ordered log as well as the accumulated rows.
theorem checkedFold_eq {m p exactSlots field data} (cast : Nat → F) (emit : A → Air.Row F → A)
    (init : A) (d : Digest H) (exactOk : ExactSweep.validate p exactSlots = true)
    (fieldOk : SlotSweep.check p field = true) :
    checkedFold m p exactSlots field data cast emit init d = (do
      let xs ← ExactSweep.replayExact p exactSlots data
      guard (d.matchesPin (xs.foldl d.absorb d.initial))
      let rows := (active m p).map (Wiring.gather (cast ∘ Record.values xs))
      return (missOrder m p,rows.foldl emit init)) := by
  rw [checkedFold,ExactSweep.monitor_eq exactOk]
  cases ExactSweep.replayExact p exactSlots data with
  | none => rfl
  | some xs =>
    have h := projected_order fieldOk m (cast ∘ Record.values xs) emit init
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,observer]
    rw [h.2.1,h.2.2]

theorem release {m p exactSlots field data} {cast : Nat → F} {emit : A → Air.Row F → A}
    {init d} (exactOk : ExactSweep.validate p exactSlots = true)
    (fieldOk : SlotSweep.check p field = true) {log output}
    (ok : checkedFold m p exactSlots field data cast emit init (d : Digest H) = some (log,output)) :
    ∃ full xs, Boundary.reconstruct p data = some full ∧ Record.prepare p full = some xs ∧
      Record.check p full = true ∧ d.matchesPin (xs.foldl d.absorb d.initial) ∧
      log.Nodup ∧ (∀ i, i ∈ log ↔ ExactSweep.used (chosen m p) i) ∧
      output = ((active m p).map (Wiring.gather (cast ∘ Record.values xs))).foldl emit init := by
  unfold checkedFold at ok
  rw [ExactSweep.monitor_eq exactOk] at ok
  cases h : ExactSweep.replayExact p exactSlots data with
  | none => simp [h] at ok
  | some xs =>
    obtain ⟨full,decoded,ready,valid⟩ := (ExactSweep.replay_iff exactOk).mp h
    simp [h,guard,Option.bind_eq_some_iff] at ok
    obtain ⟨pin,rfl,rfl⟩ := ok
    exact ⟨full,xs,decoded,ready,valid,pin,projected fieldOk m (cast ∘ Record.values xs) emit init⟩

theorem barrier {m p exactSlots field data} {cast : Nat → F} {emit : A → Air.Row F → A}
    {init} {d : Digest H} (safe : ExactSweep.validate p exactSlots = true) :
    (checkedFold m p exactSlots field data cast emit init d).isSome =
      (ExactSweep.replayExact p exactSlots data).any (fun xs =>
        d.matchesPin (xs.foldl d.absorb d.initial)) := by
  unfold checkedFold
  rw [ExactSweep.monitor_eq safe]
  cases ExactSweep.replayExact p exactSlots data with
  | none => rfl
  | some xs => cases h : d.matchesPin (xs.foldl d.absorb d.initial) <;> simp [observer,guard,h]

-- Each retained row consumes one weight, even when its coordinates
-- vanish. Missing and leftover roots invalidate the opening.
structure Sums (F : Type) where
  pending : List F
  sums : Air.Row F

private def atSlot (r : Air.Row F) (j : Extraction.Slot) :=
  Extraction.column (fun _ => r) j 0

private def addScaled (a r : Air.Row F) (w : F) : Air.Row F :=
  ⟨a.x + w*r.x,a.y + w*r.y,a.z + w*r.z,a.add + w*r.add,a.mul + w*r.mul⟩

def push (n : Nat) (z : F) : Option (Sums F) → Air.Row F → Option (Sums F)
  | some ⟨x::xs,a⟩, r => some ⟨xs,addScaled a r (weight n z x)⟩
  | _, _ => none

private theorem accumulate (n : Nat) (z : F) (table : F → Air.Row F)
    (xs : List F) (a : Air.Row F) :
    ∃ answer, (xs.map table).foldl (push n z) (some ⟨xs,a⟩) = some ⟨[],answer⟩ ∧
      ∀ j, atSlot answer j = atSlot a j + Opening.barycentric n (Extraction.column table j) xs z := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a,rfl,?_⟩
    intro j
    rw [Opening.barycentric]
    grind
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,push]
    obtain ⟨result,eq,answer⟩ := ih (addScaled a (table x) (weight n z x))
    refine ⟨result,eq,?_⟩
    intro j
    rw [answer,Opening.barycentric]
    cases j <;> simp only [addScaled,atSlot,weight,Extraction.column] <;> grind

def openings (m : Mode) (p : Record.Plan) (exactSlots field : Colors) (data : List Nat)
    (cast : Nat → F) (d : Digest H) (n : Nat) (z : F) (xs : List F) :
    Option (List Nat × (Extraction.Slot → F)) := do
  let (log,some ⟨[],values⟩) ← checkedFold m p exactSlots field data cast (push n z)
      (some ⟨xs,Air.idle 0 0 0⟩) d | failure
  return (log,atSlot values)

private theorem consumed (n : Nat) (z : F) {xs : List F} {rs : List (Air.Row F)}
    (len : xs.length = rs.length) (a : Air.Row F) :
    ∃ out, rs.foldl (push n z) (some ⟨xs,a⟩) = some ⟨[],out⟩ := by
  induction rs generalizing xs a with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp len
    exact ⟨a,by simp [this]⟩
  | cons r rs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      rw [List.foldl_cons,push]
      exact ih (by simpa using len) _

-- With the prescribed number of weights the streamed computation
-- releases a result precisely when both original checks succeed.
theorem opens_iff {m p exactSlots field data n z xs} (cast : Nat → F) (d : Digest H)
    (exactOk : ExactSweep.validate p exactSlots = true)
    (fieldOk : SlotSweep.check p field = true)
    (count : xs.length = (active m p).length) :
    (openings m p exactSlots field data cast d n z xs).isSome =
      (ExactSweep.replayExact p exactSlots data).any (fun words =>
        d.matchesPin (words.foldl d.absorb d.initial)) := by
  rw [← barrier (m := m) (field := field) (cast := cast)
    (emit := push n z) (init := some ⟨xs, Air.idle 0 0 0⟩) exactOk]
  unfold openings
  cases h : checkedFold m p exactSlots field data cast (push n z) (some ⟨xs, Air.idle 0 0 0⟩) d with
  | none => rfl
  | some result =>
    obtain ⟨log,output⟩ := result
    obtain ⟨_,words,_,_,_,_,_,_,eq⟩ := release exactOk fieldOk h
    obtain ⟨out,done⟩ := consumed n z
      (rs := (active m p).map (Wiring.gather (cast ∘ Record.values words)))
      (xs := xs) (by simp [count]) (Air.idle 0 0 0)
    rw [eq,done]
    rfl

-- A list of distinct domain points admits a function with the exact
-- ordered table as its values. Repeated wire references are permitted.
theorem prescribe {rs : List F} {rows : List (Air.Row F)}
    (unique : rs.Nodup) (len : rs.length = rows.length) :
    ∃ table : F → Air.Row F, rs.map table = rows := by
  classical
  induction rs generalizing rows with
  | nil =>
    have same : rows = [] := List.length_eq_zero_iff.mp len.symm
    exact ⟨fun _ => Air.idle 0 0 0,by simp [same]⟩
  | cons x rs ih =>
    cases rows with
    | nil => simp at len
    | cons row rows =>
      obtain ⟨fresh,sep⟩ := List.nodup_cons.mp unique
      obtain ⟨table,eq⟩ := ih sep (by simpa using len)
      let extend := fun y => if y = x then row else table y
      have agree : rs.map extend = rs.map table := by
        apply List.map_congr_left
        intro y hy
        exact if_neg (fun (he : y = x) => fresh (he ▸ hy))
      refine ⟨extend,?_⟩
      rw [List.map_cons,agree,eq]
      simp [extend]

-- The query-dependent fold is shared by streamed and resident rows.
def evaluate (rows : List (Air.Row F)) (n : Nat) (z : F) (xs : List F) :
    Option (Extraction.Slot → F) := do
  let ⟨[],values⟩ ← rows.foldl (push n z) (some ⟨xs,Air.idle 0 0 0⟩) | failure
  return atSlot values

theorem evaluate_eq {rows : List (Air.Row F)} {n z} {xs pad : List F}
    (count : xs.length = rows.length)
    (roots : Extraction.Roots n (xs ++ pad)) (away : z^n ≠ 1)
    (table : F → Air.Row F)
    (order : (xs ++ pad).map table = rows ++ List.replicate pad.length (Air.idle 0 0 0)) :
    evaluate rows n z xs = some (Extraction.expected n (xs ++ pad) table z) ∧
    ∀ j, Extraction.expected n (xs ++ pad) table z j =
      Opening.interpolate n (Extraction.column table j) (xs ++ pad) z := by
  rw [List.map_append] at order
  obtain ⟨body,zeros⟩ := List.append_inj order (by simp [count])
  obtain ⟨output,folded,sums⟩ := accumulate n z table xs (Air.idle 0 0 0)
  have same : atSlot output = Extraction.expected n (xs ++ pad) table z := by
    funext j
    have padding : pad.map (Extraction.column table j) = List.replicate pad.length 0 := by
      have aux := congrArg (List.map fun r => Extraction.column (fun _ => r) j 0) zeros
      cases j <;> simpa [Extraction.column,List.map_map] using aux
    have blank : atSlot (Air.idle (0 : F) 0 0) j = 0 := by cases j <;> rfl
    rw [sums,blank,Extraction.expected,ResidualSweep.pad_zero _ _ _ _ _ padding]
    grind
  refine ⟨?_,fun j => Opening.eval _ _ roots.roots away⟩
  simp [evaluate,← body,folded,same]

-- The pin, field and evaluation point are external parameters. The
-- table is identified only on its prescribed root domain, with zero
-- padding after the active prefix. No assumption about an independently
-- successful old traversal or a correct hash implementation is needed.
theorem streamed_opening {m p exactSlots field data q n z xs pad}
    (e : Air.Encoding F q) (d : Digest H)
    (exactOk : ExactSweep.validate p exactSlots = true)
    (fieldOk : SlotSweep.check p field = true)
    (count : xs.length = (active m p).length)
    (roots : Extraction.Roots n (xs ++ pad)) (away : z^n ≠ 1)
    {log values}
    (ok : openings m p exactSlots field data e.cast d n z xs = some (log,values)) :
    ∃ full words, Boundary.reconstruct p data = some full ∧ Record.prepare p full = some words ∧
      Record.check p full = true ∧ d.matchesPin (words.foldl d.absorb d.initial) ∧
      log.Nodup ∧ (∀ i, i ∈ log ↔ ExactSweep.used (chosen m p) i) ∧
      ∀ table : F → Air.Row F, (xs ++ pad).map table =
        ((active m p).map (Wiring.gather (e.cast ∘ Record.values words)) ++
          List.replicate pad.length (Air.idle 0 0 0)) →
        values = Extraction.expected n (xs ++ pad) table z ∧
        ∀ j, values j = Opening.interpolate n (Extraction.column table j) (xs ++ pad) z := by
  unfold openings at ok
  obtain ⟨⟨log',state⟩,checked,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases state with
  | none => contradiction
  | some state =>
    obtain ⟨remaining,output⟩ := state
    cases remaining with
    | cons => contradiction
    | nil =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      obtain ⟨full,words,reconstructed,prepared,pass,pin,unique,used,total⟩ :=
        release exactOk fieldOk checked
      refine ⟨full,words,reconstructed,prepared,pass,pin,unique,used,?_⟩
      intro table rows
      obtain ⟨hit,interp⟩ := evaluate_eq (by simp [count]) roots away table rows
      simp [evaluate,← total] at hit
      exact ⟨hit,fun j => by rw [hit]; exact interp j⟩

#print axioms projected
#print axioms checkedFold_eq
#print axioms release
#print axioms barrier
#print axioms opens_iff
#print axioms prescribe
#print axioms evaluate_eq
#print axioms streamed_opening
end No.ForwardSweep
