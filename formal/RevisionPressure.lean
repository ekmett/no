import RevisionChronology
import ForwardSweep
import FieldAllocation

/- Lifetimes of the revision and tape vectors up to publication.
   The field proof owns its output table and extension separately.
   Count initialized entries here, never allocator spare capacity. -/
namespace No.TapeRevision.Pressure
open Record AffineTape ResidualSweep

variable {p : Plan} {m : Memory} {h : Snapshot} {s : Overlay} {source : String}

-- Padding has no row in this list. An affine definition can occupy
-- a slot in both passes while consuming no residual opening weight.
def used (p : Plan) (layout : Mode) := (ForwardSweep.active layout p).length

private theorem aligned {F : Type} [Lean.Grind.Field F] (es : List ResidualSweep.Event)
    (ws : List F) :
    (attach es ws).isSome ↔ ws.length = (es.filterMap ResidualSweep.Event.seed).length := by
  induction es generalizing ws with
  | nil => cases ws <;> simp [attach]
  | cons e es ih =>
    cases choose : e.seed <;> cases ws <;> simp [attach,choose,ih]

theorem weight_count {F : Type} [Lean.Grind.Field F] (p : Plan) (c : SlotSweep.Colors)
    (mode : Mode) (j : Extraction.Slot) (ws : List F) (input : Nat → F) :
    (TapeRevision.reverse p c mode j ws input).isSome ↔ ws.length = used p mode := by
  simp only [TapeRevision.reverse,Option.isSome_map]
  cases mode with
  | expanded =>
    have len := congrArg List.length (full_columns p.slots.toArray j p.gates ∅ [])
    simp only [List.length_map] at len
    rw [FusedSweep.pair,len]
    change _ ↔ ws.length = (p.gates.filterMap Wiring.layout).length
    split <;> simp <;> omega
  | residual =>
    rw [FusedSweep.pair,aligned,seeds,List.length_map]
    rfl

private theorem emitted {F : Type} [Lean.Grind.Field F] (p : Plan) (c : SlotSweep.Colors)
    (mode : Mode) (j : Extraction.Slot) (input : Nat → F) :
    (TapeRevision.forward p c mode j input).length = used p mode := by
  let es := timeline p.slots.toArray j p.gates ∅ []
  let ids := CurrentSweep.indices p.gates
  have len : ids.length = es.length := (CurrentSweep.positions ..).1
  have measured : (es.filterMap (CurrentSweep.projection mode)).length = used p mode := by
    cases mode with
    | expanded =>
      have rows := congrArg List.length (full_columns p.slots.toArray j p.gates ∅ [])
      change (es.filterMap (fun t => some t.full)).length = _
      simpa [es,used,ForwardSweep.active,ForwardSweep.chosen] using rows
    | residual =>
      exact (congrArg List.length (seeds p.slots.toArray j p.gates ∅ [])).trans (List.length_map _)
  rw [← measured,TapeRevision.forward]
  clear measured
  change (CurrentSweep.run c input (CurrentSweep.emit mode) []
    (Array.replicate c.peak 0) (ids.zip es)).length = _
  generalize Array.replicate c.peak (0:F) = buf
  clear_value ids es
  induction es generalizing ids buf with
  | nil => simp [CurrentSweep.run]
  | cons t es ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      have more := ih ids (by simpa using len)
      cases choose : CurrentSweep.projection mode t <;>
        simp only [List.zip_cons_cons,CurrentSweep.run,CurrentSweep.emit,choose,
          List.length_cons,List.filterMap_cons] <;> simp [more]

-- One reverse lane per data column. Weights have exactly the length
-- emitted by the borrowed forward run, and every slot is released.
theorem sweeps {F : Type} [Lean.Grind.Field F] (plan : TextRecord.decodePlan source = some p)
    (mode : Mode) (j : Extraction.Slot) (ws : List F) (input : Nat → F) :
    let c := FieldAllocation.allocate p
    let rows := TapeRevision.forward p c mode j input
    rows.length = used p mode ∧
    ((∃ r, TapeRevision.reverse p c mode j ws input = some r ∧
      r.data = Array.replicate c.peak 0) ↔ ws.length = rows.length) := by
  intro c rows
  have len := emitted p c mode j input
  refine ⟨len,?_⟩
  rw [show rows.length = _ from len, ← weight_count p c mode j ws input]
  constructor
  · rintro ⟨r,result,_⟩; simp [result]
  · intro ok
    obtain ⟨state,returned⟩ := Option.isSome_iff_exists.mp ok
    refine ⟨state,returned,?_⟩
    rw [TapeRevision.reverse] at returned
    obtain ⟨ts,pair,rfl⟩ := Option.map_eq_some_iff.mp returned
    exact (SlotSweep.refine_order _ (FieldAllocation.checked plan) (FusedSweep.paired pair)).1

-- Exit after checking integers, after projection, or after opening.
-- An integer failure never enters the field computation.
inductive Through where
  | staging | forward | reverse

def reached (t : Trace) (stop : Through) := if t.output.isSome then stop else .staging

-- The first sample is the proposal alone. Forward storage belongs
-- to the row iterator, which is dropped before extension. A reverse
-- sweep keeps the prefix iterator live for the three adjoint lanes.
def samples (slots rows : Nat) : Through → List Nat
  | .staging => [0]
  | .forward => [0, slots, 0]
  | .reverse => [0, slots, 0, rows, rows + 3*slots, rows, 0]

def peak (slots rows : Nat) : Through → Nat
  | .staging => 0
  | .forward => slots
  | .reverse => rows + 3*slots

theorem tight (slots rows : Nat) (stop : Through) :
    peak slots rows stop ∈ samples slots rows stop ∧
    ∀ v ∈ samples slots rows stop, v ≤ peak slots rows stop := by
  cases stop <;> simp [samples,peak] <;> omega

-- The minimum is over checked colorings of this fixed gate order.
theorem minimum (plan : TextRecord.decodePlan source = some p) (mode : Mode)
    (stop : Through) (c : SlotSweep.Colors) (checked : SlotSweep.check p c = true) :
    peak (FieldAllocation.allocate p).peak (used p mode) stop ≤ peak c.peak (used p mode) stop := by
  have le := (FieldAllocation.minimum plan).2 c checked
  cases stop <;> simp [peak] <;> omega

-- Warm staging may freeze a whole-word prefix and keep appending to
-- the suffix. The original slot selects one contiguous slice even
-- when the two vectors have unrelated base addresses.
def staged (frozen active : Array UInt16) (n k : Nat) : List UInt16 :=
  let offset := k*n
  if offset < frozen.size then
    (frozen.extract offset (offset+n)).toList
  else
    let start := offset - frozen.size
    (active.extract start (start+n)).toList

theorem staged_eq {frozen active : Array UInt16} {n cut : Nat}
    (aligned : frozen.size = cut*n) (k : Nat) :
    staged frozen active n k = ((frozen ++ active).extract (k*n) (k*n+n)).toList := by
  rw [staged,Array.extract_append]
  dsimp only
  split
  · next early =>
    have lt : k < cut := Nat.lt_of_mul_lt_mul_right (by rwa [← aligned] : k*n < cut*n)
    have whole : k*n+n ≤ frozen.size := by
      rw [aligned,←Nat.succ_mul]
      exact Nat.mul_le_mul_right n lt
    rw [Array.extract_eq_empty_of_le (as:=active) (by omega),Array.append_empty]
  · next late =>
    rw [Array.extract_eq_empty_of_le (as:=frozen) (by omega),Array.empty_append,
      show k*n+n-frozen.size = k*n-frozen.size+n by omega]

-- The warm publication copy and both sweeps can use the old logical
-- addresses. Their initialized limb bytes still sum to the same term
-- of the proposal bound, including on a rejected prefix.
theorem staged_slot {frozen active : Array UInt16} {n cut : Nat} {bank : Memory}
    (safe : Restores bank) (aligned : frozen.size = cut*n)
    (contents : bank.2.limbs.map UInt64.toUInt16 = frozen ++ active) (k : Nat) :
    (staged frozen active n k).map UInt16.toUInt64 = (bank.2.atSlot n k).digits ∧
      digitBytes*frozen.size + digitBytes*active.size = digitBytes*bank.2.limbs.size := by
  constructor
  · rw [staged_eq aligned,← Array.toList_map,Array.map_extract,← contents,safe]
    rfl
  · rw [← Nat.mul_add,← Array.size_append,← contents,Array.size_map]

-- The original declaration selects a staged slot when present,
-- falling back to the contiguous prior. No conversion of literals.
def privateRead (n : Nat) (bank : Memory) (frozen active : Array UInt16) : Data := fun i =>
  if bank.slot i = 65535 then none
  else some ((staged frozen active n (bank.slot i)).map UInt16.toUInt64)

theorem read_banks {frozen active : Array UInt16} {cut : Nat} (ok : BoundedPrefix p m s)
    (aligned : frozen.size = cut*(p.width/16))
    (layout : (image s.index).2.limbs.map UInt64.toUInt16 = frozen ++ active) :
    let n := p.width/16
    let fresh := privateRead n (image s.index) frozen active
    let old := privateRead n m #[] (m.2.limbs.map UInt64.toUInt16)
    (fun i => (fresh i).orElse (fun _ => old i)) = m.staged (image s.index) n := by
  intro n fresh old
  funext i
  have before := staged_slot (n:=n) (cut:=0) (frozen:=#[]) (active:=m.2.limbs.map UInt64.toUInt16)
    ok.retainedDigits (by simp) (by simp) (m.slot i)
  have after := staged_slot (n:=n) ok.stagedDigits aligned layout ((image s.index).slot i)
  simp only [fresh,old,privateRead,Memory.staged,contents,Memory.read,after.1,before.1]
  split <;> split <;> rfl

-- Requests count word slots. A vector may have more capacity than
-- requested. Even then any subsequent growth fills the final range.
def requested (limit used : Nat) := used + min (max used 4) (limit-used)

theorem last_growth {limit used later : Nat}
    (split : limit ≤ 2 * requested limit used)
    (full : requested limit used ≤ later) (room : later < limit) :
    requested limit later = limit := by
  unfold requested at *
  omega

-- Take either edit kind as the growing side. The other count can
-- increase between requests, including on an abandoned proposal.
theorem capped_request {limit used other final rest : Nat}
    (append : used < final) (seen : other ≤ rest) (bounded : final + rest ≤ limit) :
    let target := requested (limit-other) used
    used < target ∧ target + other ≤ limit ∧ target ≤ requested limit used ∧
    (target < final → target = used + max used 4) := by
  unfold requested
  omega

-- Order the last two targets by time. The earlier target was
-- requested at length i. Its side has n entries by the time the
-- other vector grows at length j. This bounds both requests together,
-- excluding any excess capacity chosen by the allocator.
theorem combined_requests {limit earlier i n j : Nat} (fits : earlier ≤ limit)
    (appended : i < n) (room : j + n < limit) :
    requested earlier i + requested (limit - n) j ≤
      limit + max 3 ((limit - 2) / 2) := by
  unfold requested
  omega

-- Even if the other side takes more slots during the split, a
-- subsequent request at the smaller limit fills the remaining room.
theorem shrinking_last_growth {limit next used later : Nat}
    (split : limit ≤ 2 * requested limit used)
    (full : requested limit used ≤ later) (room : later < next)
    (shrinks : next ≤ limit) : requested next later = next := by
  unfold requested at *
  omega

-- The used vector length at each growth is at least the preceding
-- request. With at most 4096 private wires, neither sequence needs
-- more than eleven such requests, even with allocator overcapacity.
theorem request_count {limit final count : Nat} (used other : Nat → Nat)
    (small : limit ≤ 4096)
    (room : ∀ i, i < count → used i < final ∧ final + other i ≤ limit)
    (full : ∀ i, i+1 < count → requested (limit - other i) (used i) ≤ used (i+1)) :
    count ≤ 11 := by
  have grow (i : Nat) (more : i+1 < count) : used i + max (used i) 4 ≤ used (i+1) := by
    have x := room i (by omega)
    have y := room (i+1) more
    have z := full i more
    have h := capped_request x.1 (Nat.le_refl (other i)) x.2
    rwa [h.2.2.2 (Nat.lt_of_le_of_lt z y.1)] at z
  have lower (i : Nat) (more : i+1 < count) : 4 * 2^i ≤ used (i+1) := by
    induction i with
    | zero =>
      have first := grow 0 more
      rw [Nat.pow_zero, Nat.mul_one]
      omega
    | succ i ih =>
      have prev := ih (by omega)
      have next := grow (i+1) more
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega
  by_cases ok : count ≤ 11
  · exact ok
  have hi := room 11 (by omega)
  have lo := lower 10 (by omega)
  change 4096 ≤ used 11 at lo
  omega

-- Sizes of host records vary across targets. The old bank owns the
-- token bytes. Both kinds of staged changes borrow the input text.
structure Widths where
  owned : Nat
  borrowed : Nat
  delayed : Nat
  element : Nat

def arrays (token : Nat) (m : Memory) :=
  2 * m.1.size + token * m.2.tokens.size + digitBytes * m.2.limbs.size

def spellings (s : Storage) := (s.tokens.toList.map String.utf8ByteSize).sum

def prior (w : Widths) (m : Memory) :=
  arrays w.owned m + spellings m.2

def proposal (w : Widths) (s : Overlay) :=
  arrays w.borrowed (image s.index) + w.delayed * s.deferred.length

def limit (w : Widths) (p : Plan) :=
  2 * p.slots.length + max (w.borrowed + digitBytes*(p.width/16)) w.delayed * privateCount p

theorem bounded (ok : BoundedPrefix p m s) (w : Widths) :
    proposal w s ≤ limit w p := by
  let high := max (w.borrowed + digitBytes*(p.width/16)) w.delayed
  have size : (image s.index).2.tokens.size = s.index.entries.size := by
    simp [image,store]
  have nums := Nat.mul_le_mul_right s.index.entries.size
    (Nat.le_max_left (w.borrowed + digitBytes*(p.width/16)) w.delayed)
  have rest := Nat.mul_le_mul_right s.deferred.length
    (Nat.le_max_right (w.borrowed + digitBytes*(p.width/16)) w.delayed)
  have together := Nat.mul_le_mul_left high ok.changes
  have slots := Nat.mul_le_mul_left 2 ok.proposal.slots
  rw [Nat.mul_add] at together
  simp only [proposal,arrays,ok.proposal.limbs,size,limit]
  rw [Nat.mul_comm s.index.entries.size (p.width/16), ← Nat.mul_assoc]
  rw [Nat.add_mul] at nums
  unfold high at together
  omega

-- A comparison makes no ring row. Omitting a definition may remove
-- a weight, but never adds one.
private theorem row_bound (p : Plan) (mode : Mode) : used p mode ≤ p.gates.length := by
  have kept {gs ds rs} (d : Boundary.Split gs ds rs) : rs.length ≤ gs.length := by
    induction d with
    | nil => exact Nat.le_refl _
    | emit _ _ ih => exact Nat.succ_le_succ ih
    | «omit» _ _ ih => exact Nat.le_succ_of_le ih
  apply Nat.le_trans (List.length_filterMap_le Wiring.layout (ForwardSweep.chosen mode p))
  cases mode with
  | expanded => exact Nat.le_refl _
  | residual => exact kept (Boundary.partition .affine p)

-- The temporary vector payload fits within 1224 KiB on hosts with
-- at most these record widths, even if every declaration is edited.
-- Old owned text, capacity slack and field-proof tables are separate.
theorem temporary (plan : TextRecord.decodePlan source = some p) (mode : Mode) (stop : Through)
    (w : Widths) (token : w.borrowed ≤ 16) (delay : w.delayed ≤ 24) (field : w.element ≤ 32) :
    limit w p + w.element * peak (FieldAllocation.allocate p).peak (used p mode) stop ≤ 1224*1024 := by
  obtain ⟨_,_,_,_,count,gates⟩ := TextRecord.decoded_layout plan
  have limbs := (layout_of_plan plan).bound
  have stride : max (w.borrowed + digitBytes*(p.width/16)) w.delayed ≤ 80 := by unfold digitBytes; omega
  have room : privateCount p ≤ 4096 := Nat.le_trans (Nat.sub_le ..) count
  have fits : (FieldAllocation.allocate p).peak ≤ p.slots.length :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (FieldAllocation.checked plan)).1).1
  have rows := row_bound p mode
  have cells : peak (FieldAllocation.allocate p).peak (used p mode) stop ≤ 16384 + 3*4096 := by
    cases stop <;> simp [peak] <;> omega
  have bytes := Nat.add_le_add (Nat.mul_le_mul_left 2 count) (Nat.mul_le_mul stride room)
  exact Nat.le_trans (Nat.add_le_add bytes (Nat.mul_le_mul field cells)) (by decide)

-- The sparse proposal remains borrowed until a proof returns. Only
-- afterwards may publication replace a retained slot. The prior here
-- counts initialized entries, independent of the compiled plan.
def live (w : Widths) (m : Memory) (s : Overlay) (cells : Nat) :=
  prior w m + (proposal w s + w.element * cells)

theorem maximum (saved : Retained p h m) (plan : TextRecord.decodePlan source = some p)
    (text : String) (mode : Mode) (stop : Through) (w : Widths) :
    let trial := m.attempt p text
    let last := lastProposal m p text (m.intake p text).state trial
    let slots := (FieldAllocation.allocate p).peak
    let rows := used p mode
    let path := reached trial stop
    let seen := (samples slots rows path).map (live w m last)
    let top := peak slots rows path
    live w m last top ∈ seen ∧ (∀ b ∈ seen, b ≤ live w m last top) ∧
      live w m last top ≤ prior w m + (limit w p + w.element * top) := by
  intro trial last slots rows path seen top
  obtain ⟨hit,most⟩ := tight slots rows path
  refine ⟨List.mem_map_of_mem hit,?_,?_⟩
  · intro b member
    obtain ⟨v,found,rfl⟩ := List.mem_map.mp member
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ (most v found)) _) _
  · have safe : BoundedPrefix p m last := (saved.chronology plan text).1
    exact Nat.add_le_add_left (Nat.add_le_add_right (bounded safe w) _) _

-- Publication only. Count spelling payload bytes, independently of
-- the host's slice representation and the allocator's overhead.
structure Ownership where
  acquired : Nat := 0
  released : Nat := 0
  reused : Nat := 0

def Ownership.add (left right : Ownership) : Ownership :=
  ⟨left.acquired + right.acquired, left.released + right.released, left.reused + right.reused⟩

-- An equal byte length allows a whole-slice overwrite, including
-- the empty marker on an omitted destination.
def overwrite (old new : String) : Ownership :=
  if old.utf8ByteSize = new.utf8ByteSize then { reused := new.utf8ByteSize }
  else { acquired := new.utf8ByteSize, released := old.utf8ByteSize }

private def edit (s : Storage) (e : Update) : Ownership :=
  match s.tokens[e.slot]? with
  | some old => overwrite old e.token
  | none => {}

private theorem edit_balance (s : Storage) (e : Update) (n : Nat) :
    spellings s + (edit s e).acquired =
      spellings (install n s e) + (edit s e).released := by
  simp only [spellings,install,edit,Array.toList_setIfInBounds,← Array.getElem?_toList]
  generalize s.tokens.toList = tokens
  generalize e.slot = i
  induction tokens generalizing i with
  | nil => simp
  | cons t ts ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,List.set_cons_zero,List.map_cons,List.sum_cons]
      unfold overwrite
      split <;> dsimp only <;> omega
    | succ i =>
      simp only [List.getElem?_cons_succ,List.set_cons_succ,List.map_cons,List.sum_cons]
      have := ih i
      omega

-- Numeric replacements and deferred spellings visit the same slots
-- in the same order as scatter. Neither takes ownership before success.
def changesCost (n : Nat) : Storage → List Update → Ownership
  | _,[] => {}
  | s,e::es => (edit s e).add (changesCost n (install n s e) es)

theorem changes_balance (n : Nat) (s : Storage) (es : List Update) :
    spellings s + (changesCost n s es).acquired =
      spellings (scatter n s es) + (changesCost n s es).released := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have := ih (install n s e)
    have := edit_balance s e n
    rw [changesCost]
    change _ = spellings (scatter n (install n s e) es) + _
    simp only [Ownership.add]
    omega

-- Against always replacing the spelling at each valid update, the
-- exact reduction in new payload is the volume overwritten in place.
theorem changes_payload (n : Nat) (s : Storage) (es : List Update)
    (valid : ∀ e ∈ es, e.slot < s.tokens.size) :
    (changesCost n s es).acquired + (changesCost n s es).reused =
      (es.map fun e => e.token.utf8ByteSize).sum := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨here,tail⟩ := List.forall_mem_cons.mp valid
    have rest := ih (install n s e) (by simpa [install] using tail)
    simp only [changesCost,Ownership.add,edit,Array.getElem?_eq_getElem here,
      List.map_cons,List.sum_cons]
    unfold overwrite
    split <;> dsimp only <;> omega

def publication (p : Plan) (m : Memory) (output : Option Overlay) (verify : Verify) : Ownership :=
  match output with
  | none => {}
  | some s =>
    let n := p.width/16
    let data := m.staged (image s.index) n
    if verify (body p n data) (view p n data) then
      if m.1.isEmpty then
        { acquired := spellings (image s.index).2, released := spellings m.2 }
      else changesCost n m.2 (updates p n m s)
    else {}

theorem publication_balance (p : Plan) (m : Memory) (output : Option Overlay) (verify : Verify) :
    let cost := publication p m output verify
    spellings m.2 + cost.acquired = spellings (finishStorage p m output verify).2 + cost.released := by
  cases output with
  | none => rfl
  | some s =>
    simp only [publication,finishStorage,installOverlay]
    split
    · split
      · exact Nat.add_comm ..
      · exact changes_balance ..
    · rfl

def streamCost (p : Plan) : Memory → List (String × Verify) → Ownership
  | _,[] => {}
  | m,(text,v)::ts =>
    let output := (m.attempt p text).output
    (publication p m output v).add (streamCost p (finishStorage p m output v) ts)

theorem stream_balance (p : Plan) (m : Memory) (ts : List (String × Verify)) :
    spellings m.2 + (streamCost p m ts).acquired =
      spellings (revisions p m ts).2 + (streamCost p m ts).released := by
  induction ts generalizing m with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨text,v⟩ := t
    have := ih (finishStorage p m (m.attempt p text).output v)
    have := publication_balance p m (m.attempt p text).output v
    rw [streamCost]
    change _ = spellings (revisions p (finishStorage p m (m.attempt p text).output v) ts).2 + _
    dsimp only [Ownership.add] at *
    omega

#print axioms changes_payload
#print axioms publication_balance
#print axioms stream_balance
#print axioms sweeps
#print axioms temporary
#print axioms staged_slot
#print axioms read_banks
#print axioms last_growth
#print axioms capped_request
#print axioms combined_requests
#print axioms shrinking_last_growth
#print axioms request_count
#print axioms maximum
#print axioms weight_count
#print axioms minimum
#print axioms bounded
end No.TapeRevision.Pressure
