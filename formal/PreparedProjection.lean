import WireStream
import FieldAllocation
import RecordBytes

/- A resident projection retains the ordered row addresses and the
   distinct field values they reference. Preparation fixes the plan,
   layout, integer message and projection, before any evaluation point. -/
namespace No.PreparedProjection
open WireOpening Record Encoding
open ResidualSweep (Mode)
open ForwardSweep (chosen active)
open ExactSweep (used slot)

inductive Input where
  | full (xs : List Nat)
  | compact (data : List Nat)

private def exact (m : Mode) (p : Plan) (xs : List Nat) :=
  let v := values xs
  let side := p.gates.all fun g => (Wiring.layout g).isSome || test v g
  match m with
  | .expanded => side
  | .residual => side && (Boundary.definitions .affine p).all (fun d => test v d.gate)

private theorem exact_iff (m : Mode) (p : Plan) (xs : List Nat) :
    exact m p xs = true ↔
      (∀ g ∈ p.gates, Air.side (values xs) g) ∧
      (m = .residual → Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values xs)) := by
  have cmp (g) : ((Wiring.layout g).isSome || test (values xs) g) = true ↔ Air.side (values xs) g := by
    cases g <;> simp [Wiring.layout,Air.side,test_iff,Gate.holds]
  cases m <;> simp [exact,List.all_eq_true,cmp,Accept,List.mem_map,test_iff]

-- A full assignment may still have an unsatisfied active row. Every
-- compact input must pass the final exact gate before any result escapes.
def Input.Valid {p} (m : Mode) (r : Bounded p) : Input → Prop
  | .full ys => ys = r.inputs ∧ (∀ g ∈ p.gates, Air.side (values r.words) g) ∧
      (m = .residual → Accept ((Boundary.definitions .affine p).map AffineTape.Def.gate) (values r.words))
  | .compact data => Boundary.reconstruct p data = some r.inputs ∧ check p r.inputs = true

private def validate (m : Mode) (p : Plan) : Input → Option (List Nat)
  | .full ys => do
    let xs ← Record.prepare p ys
    guard (exact m p xs)
    return xs
  | .compact data => do
    let ys ← Boundary.reconstruct p data
    let xs ← Record.prepare p ys
    guard (p.gates.all (test (values xs)))
    return xs

def ids (m : Mode) (p : Plan) := (List.range p.slots.length).filter (used (chosen m p))

def word (p : Plan) (bytes : Bytes) (i : Nat) :=
  decode ((bytes.drop (WireStream.offset p i)).take (p.width / 8))

-- Keep the original blocks in declaration order. Neither the message
-- header nor the two projected constants occupy space in this buffer.
def activeBytes (m : Mode) (p : Plan) (bytes : Bytes) : Bytes :=
  (ids m p).flatMap fun i => (bytes.drop (WireStream.offset p i)).take (p.width / 8)

structure Stored (F : Type) where
  rows : List (Air.Row Nat)
  projected : List F

variable {F : Type} [Lean.Grind.Field F]

def pack (m : Mode) (p : Plan) (cast : Nat → F) (bytes : Bytes) : Stored F :=
  ⟨(active m p).map (Wiring.mapCells (Wiring.address (slot (chosen m p)))),
    0 :: 1 :: (ids m p).map (cast ∘ word p bytes)⟩

def Stored.read (s : Stored F) :=
  s.rows.map (Wiring.mapCells fun i => s.projected[i]?.getD 0)

-- Pin the complete expanded assignment before any field is selected.
def preimage (m : Mode) (p : Plan) (digest nonce : Bytes) (pin : Bytes → Bool)
    (input : Input) : Option Bytes :=
  if (active .expanded p).isEmpty then none else do
    let xs ← validate m p input
    let bytes := message (p.width / 16) digest nonce xs
    guard (pin bytes)
    return bytes

def prepare (m : Mode) (p : Plan) (digest nonce : Bytes) (pin : Bytes → Bool)
    (cast : Nat → F) (input : Input) : Option (Stored F) :=
  (preimage m p digest nonce pin input).map (pack m p cast)

theorem preimage_iff {source p m digest nonce pin input bytes}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32) :
    preimage m p digest nonce pin input = some bytes ↔
      (active .expanded p).isEmpty = false ∧
      ∃ r : Bounded p, r.planHash = digest ∧ r.nonce = nonce ∧ input.Valid m r ∧
        pin r.bytes = true ∧ bytes = r.bytes := by
  obtain ⟨k,width,_⟩ := TextRecord.decoded_layout parsed
  have size : p.width / 16 = k := by omega
  cases present : (active .expanded p).isEmpty
  case true => simp [preimage,present]
  simp only [preimage,present,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff,
    size,true_and]
  constructor
  · rintro ⟨words,valid,_,pinned,result⟩
    simp [guard] at pinned
    cases result
    cases input with
    | full ys =>
      simp [validate,guard,Option.bind_eq_some_iff] at valid
      exact ⟨⟨ys,words,k,digest,nonce,hashSize,nonceSize,width,valid.1⟩,rfl,rfl,
        ⟨rfl,(exact_iff ..).mp valid.2⟩,pinned,rfl⟩
    | compact data =>
      simp [validate,guard,Option.bind_eq_some_iff] at valid
      obtain ⟨ys,decoded,ready,all⟩ := valid
      exact ⟨⟨ys,words,k,digest,nonce,hashSize,nonceSize,width,ready⟩,rfl,rfl,
        ⟨decoded,by simpa [check,ready] using all⟩,pinned,rfl⟩
  · rintro ⟨r,rfl,rfl,valid,pinned,rfl⟩
    have eq : k = r.limbs := by have := r.width; omega
    rw [eq]
    refine ⟨r.words,?_,(),by simpa [guard,Bounded.bytes] using pinned,rfl⟩
    cases input with
    | full ys =>
      obtain ⟨rfl,ok⟩ := valid
      simp [validate,r.ready,guard,(exact_iff ..).mpr ok]
    | compact data =>
      obtain ⟨decoded,ok⟩ := valid
      simp only [check,r.ready] at ok
      simp [validate,r.ready,decoded,guard,ok,-List.all_eq_true]

variable {p : Plan} {m : Mode}

theorem prepare_iff {source p m digest nonce pin cast input} {s : Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32) :
    prepare m p digest nonce pin cast input = some s ↔
      (active .expanded p).isEmpty = false ∧
      ∃ r : Bounded p, r.planHash = digest ∧ r.nonce = nonce ∧ input.Valid m r ∧
        pin r.bytes = true ∧ s = pack m p cast r.bytes := by
  rw [prepare, Option.map_eq_some_iff]
  constructor
  · rintro ⟨bytes,ok,rfl⟩
    obtain ⟨rows,r,h,salt,valid,pinned,rfl⟩ := (preimage_iff parsed hashSize nonceSize).mp ok
    exact ⟨rows,r,h,salt,valid,pinned,rfl⟩
  · rintro ⟨rows,r,h,salt,valid,pinned,rfl⟩
    exact ⟨r.bytes,(preimage_iff parsed hashSize nonceSize).mpr
      ⟨rows,r,h,salt,valid,pinned,rfl⟩,rfl⟩

theorem word_eq (r : Bounded p) {i} (bound : i < p.slots.length) :
    word p r.bytes i = values r.words i := by
  rw [word,WireStream.displacement r bound,roundtrip (WireStream.byte_bound r bound)]

theorem packed (m : Mode) (r : Bounded p) (cast : Nat → F) :
    (pack m p cast r.bytes).projected = ExactSweep.cells (chosen m p) cast r.words := by
  simp only [pack,ids,ExactSweep.cells,(Record.prepare_iff.mp r.ready).1.width]
  congr 2
  apply List.map_congr_left
  intro i h
  exact congrArg cast (word_eq r (List.mem_range.mp (List.mem_filter.mp h).1))

-- The same original wire index controls the byte displacement, the
-- distinct-value vector position and every row reference to this slot.
theorem address (r : Bounded p) (cast : Nat → F) {i} (hit : i ∈ ids m p) :
    let j := slot (chosen m p) i
    let a := WireStream.offset p i
    let s := pack m p cast r.bytes
    (ids m p)[j-2]? = some i ∧ 2 ≤ j ∧ j < s.projected.length ∧
      a + p.width / 8 ≤ r.bytes.length ∧
      s.projected[j]? = some (cast (decode ((r.bytes.drop a).take (p.width / 8)))) ∧
      s.projected[j]? = some (cast (values r.words i)) := by
  obtain ⟨bound,yes⟩ := List.mem_filter.mp hit
  have lt := List.mem_range.mp bound
  have index : i < r.words.length := by rwa [(Record.prepare_iff.mp r.ready).1.width]
  have value := ExactSweep.position cast index yes
  have inside := (List.getElem?_eq_some_iff.mp value).choose
  dsimp only
  rw [packed]
  refine ⟨ExactSweep.rank lt yes,Nat.le_add_left ..,inside,?_,?_,value⟩
  · have step := Nat.mul_le_mul_right (p.width / 8) (show i+1 ≤ p.slots.length from lt)
    rw [Nat.succ_mul] at step
    rw [message_size,WireStream.offset,Nat.add_assoc]
    exact Nat.add_le_add_left step _
  · rw [← word_eq r lt] at value
    exact value

theorem activeBytes_eq (m : Mode) (r : Bounded p) :
    activeBytes m p r.bytes = cells r.limbs ((ids m p).map (values r.words)) := by
  rw [activeBytes,cells,List.flatMap_map,List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i hit
  rw [two_bytes,WireStream.displacement r (List.mem_range.mp (List.mem_filter.mp hit).1)]

private theorem cells_size (n : Nat) (xs : List Nat) :
    (cells n xs).length = xs.length * (2*n) := by
  induction xs with
  | nil => simp [cells]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,← ih,cells,List.flatMap_cons,
      List.length_append,two_bytes,little_length]
    rfl

theorem activeBytes_size (m : Mode) (r : Bounded p) :
    (activeBytes m p r.bytes).length = (ids m p).length * (p.width/8) := by
  rw [activeBytes_eq,cells_size,List.length_map,show p.width/8 = 2*r.limbs by have := r.width; omega]

private theorem cells_slice (n : Nat) {xs : List Nat} {j x} (atIndex : xs[j]? = some x) :
    ((cells n xs).drop (j * (2*n))).take (2*n) = little (2*n) x := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  have len := cells_size n (xs.take j)
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)] at len
  rw [← List.take_append_drop j xs,cells,List.flatMap_append,← len,cells,List.drop_left,
    List.drop_eq_getElem_cons lt,eq,List.flatMap_cons,two_bytes]
  simpa only [little_length] using List.take_left (l₁:=little (2*n) x) (l₂:=cells n (xs.drop (j+1)))

theorem active_address (r : Bounded p) (cast : Nat → F) {i} (hit : i ∈ ids m p) :
    let j := slot (chosen m p) i
    let a := (j-2) * (p.width/8)
    let b := ((activeBytes m p r.bytes).drop a).take (p.width/8)
    a + p.width/8 ≤ (activeBytes m p r.bytes).length ∧
      b = (r.bytes.drop (WireStream.offset p i)).take (p.width/8) ∧
      decode b = word p r.bytes i ∧ decode b = values r.words i ∧
      (pack m p cast r.bytes).projected[j]? = some (cast (decode b)) := by
  obtain ⟨rank,_,_,_,value,_⟩ := address r cast hit
  have bound := List.mem_range.mp (List.mem_filter.mp hit).1
  have width : p.width/8 = 2*r.limbs := by have := r.width; omega
  dsimp only
  constructor
  · rw [activeBytes_size,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (List.getElem?_eq_some_iff.mp rank).choose
  have same := cells_slice r.limbs (show ((ids m p).map (values r.words))[_]? =
    some (values r.words i) by rw [List.getElem?_map,rank]; rfl)
  rw [word_eq r bound,activeBytes_eq,WireStream.displacement r bound,width,same]
  rw [WireStream.displacement r bound] at value
  have decoded := roundtrip (WireStream.byte_bound r bound)
  exact ⟨rfl,decoded,decoded,value⟩

-- Compare the two payloads for exactly the same K declarations. The
-- pin and all validation still apply to the complete original message.
theorem storage {source digest nonce pin cast input} {s : Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (ok : prepare m p digest nonce pin cast input = some s) :
    ∃ r : Bounded p, r.planHash = digest ∧ r.nonce = nonce ∧ input.Valid m r ∧ pin r.bytes ∧
      s = pack m p cast r.bytes ∧ s.projected = ExactSweep.cells (chosen m p) cast r.words ∧
      let k := (ids m p).length
      let bs := activeBytes m p r.bytes
      bs.length = k * (p.width/8) ∧
      ∃ ws, ((ids m p).map (values r.words)).mapM (RecordLimbs.digits (p.width/16)) = some ws ∧
        ws.flatMap RecordLimbs.emit = bs ∧
        ws.flatten.length * 8 = k * (p.width/16) * 8 ∧ ws.flatten.length * 8 = 4 * bs.length := by
  obtain ⟨r,h,salt,valid,pinned,rfl⟩ := ((prepare_iff parsed hashSize nonceSize).mp ok).2
  refine ⟨r,h,salt,valid,pinned,rfl,packed m r cast,?_⟩
  let xs := (ids m p).map (values r.words)
  have fit : ∀ x ∈ xs, x < 2^(16*r.limbs) := by
    intro x hx
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hx
    rw [Nat.pow_mul]
    have cap := WireStream.byte_bound r (List.mem_range.mp (List.mem_filter.mp hit).1)
    rwa [Nat.pow_mul] at cap
  obtain ⟨ws,got,emitted⟩ := Option.bind_eq_some_iff.mp (RecordLimbs.emitAll_eq fit)
  have flat : RecordLimbs.Inputs.flat r.limbs xs = some ws.flatten.toArray := by
    simp [RecordLimbs.Inputs.flat,got]
  have checked := (RecordLimbs.Inputs.valid_iff r.limbs xs.length _).mpr ⟨xs,rfl,flat⟩
  have len := beq_iff_eq.mp (Bool.and_eq_true_iff.mp checked).1
  simp only [List.size_toArray,xs,List.length_map] at len
  have width := r.width
  dsimp only
  rw [activeBytes_size,activeBytes_eq,show p.width/16 = r.limbs by omega,
    show p.width/8 = 2*r.limbs by omega]
  refine ⟨rfl,ws,got,Option.some.inj emitted,by rw [len],?_⟩
  rw [len,Nat.mul_left_comm _ 2]
  omega

private theorem selected (m : Mode) (p : Plan) : ∀ g ∈ chosen m p, g ∈ p.gates := by
  cases m with
  | expanded => exact fun _ h => h
  | residual => exact fun g h => (Residual.covers (Boundary.partition .affine p) g).mpr (.inr h)

theorem readback (m : Mode) (r : Bounded p) (cast : Nat → F) :
    (pack m p cast r.bytes).read =
      (active m p).map (Wiring.gather (cast ∘ values r.words)) := by
  rw [Stored.read,packed,active,Wiring.layout_agrees]
  exact ExactSweep.prepared r.ready _ (selected m p) cast

-- Numbering never aliases distinct declarations. This includes equal
-- integers, public literals and words that coincide only after projection.
theorem capacity {source} (parsed : TextRecord.decodePlan source = some p) (m : Mode) :
    (ids m p).Nodup ∧ (ids m p).length + 2 ≤ 4098 ∧
      ∀ i ∈ ids m p, ∀ j ∈ ids m p,
        slot (chosen m p) i = slot (chosen m p) j → i = j := by
  obtain ⟨_,_,_,_,limit,_⟩ := TextRecord.decoded_layout parsed
  refine ⟨List.Pairwise.filter _ List.nodup_range,?_,?_⟩
  · have size : (ids m p).length ≤ p.slots.length := by
      simpa using List.length_filter_le (used (chosen m p)) (List.range p.slots.length)
    omega
  · intro i hi j hj eq
    obtain ⟨a,x⟩ := List.mem_filter.mp hi
    obtain ⟨b,y⟩ := List.mem_filter.mp hj
    have left := ExactSweep.rank (List.mem_range.mp a) x
    rw [eq,ExactSweep.rank (List.mem_range.mp b) y] at left
    exact (Option.some.inj left).symm

-- All five indices, selectors included, were checked before use. The
-- fallback of the executable array lookup is unreachable.
theorem in_bounds (m : Mode) (r : Bounded p) (cast : Nat → F) :
    let s := pack m p cast r.bytes
    ∀ row ∈ s.rows, ∀ j ∈ [row.x,row.y,row.z,row.add,row.mul], j < s.projected.length := by
  intro s row hr j hj
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  have hit : j ∈ ([a.x,a.y,a.z,a.add,a.mul].map (Wiring.address (slot (chosen m p)))) := hj
  obtain ⟨src,hsrc,rfl⟩ := List.mem_map.mp hit
  cases src with
  | zero => exact Nat.zero_lt_succ _
  | one => exact Nat.succ_lt_succ (Nat.zero_lt_succ _)
  | wire i =>
    obtain ⟨lt,used⟩ := ExactSweep.supported r.ready (selected m p) ha hsrc
    have live : i ∈ ids m p := List.mem_filter.mpr ⟨List.mem_range.mpr lt,used⟩
    exact (address r cast live).2.2.1

-- A single successful preparation works for all subsequent choices of
-- roots and outside point. The same padded table answers every column.
theorem openings {source digest nonce pin cast input} {s : Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (ok : prepare m p digest nonce pin cast input = some s) :
    ∃ r : Bounded p, r.planHash = digest ∧ r.nonce = nonce ∧ input.Valid m r ∧ pin r.bytes ∧
      ∀ (n : Nat) (xs pad : List F), xs.length = (active m p).length →
      Extraction.Roots n (xs ++ pad) → ∃ table : F → Air.Row F,
        (xs ++ pad).map table = (active m p).map (Wiring.gather (cast ∘ values r.words)) ++
          List.replicate pad.length (Air.idle 0 0 0) ∧
        ∀ z, z^n ≠ 1 → ForwardSweep.evaluate s.read n z xs =
          some (fun j => Opening.interpolate n (Extraction.column table j) (xs ++ pad) z) := by
  obtain ⟨r,h,salt,valid,pinned,rfl⟩ := ((prepare_iff parsed hashSize nonceSize).mp ok).2
  refine ⟨r,h,salt,valid,pinned,?_⟩
  intro n xs pad count roots
  let rows := (active m p).map (Wiring.gather (cast ∘ values r.words))
  obtain ⟨table,order⟩ := ForwardSweep.prescribe
    (rows := rows ++ List.replicate pad.length (Air.idle 0 0 0)) roots.distinct (by simp [rows,count])
  refine ⟨table,order,?_⟩
  intro z away
  rw [readback]
  obtain ⟨hit,all⟩ := ForwardSweep.evaluate_eq (by simp [rows,count]) roots away table order
  exact hit.trans (congrArg some (funext all))

-- Compare against a fresh compact verifier for an arbitrary row
-- consumer, including a stateful fold selected after preparation.
theorem compact_fold {source digest nonce pin cast data} {s : Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (ok : prepare m p digest nonce pin cast (.compact data) = some s)
    {scratch field} (exactOk : ExactSweep.validate p scratch = true)
    (fieldOk : SlotSweep.check p field = true)
    {A : Type} (emit : A → Air.Row F → A) (init : A) :
    ∃ log, ForwardSweep.checkedFold m p scratch field data cast emit init
      (collect (p.width/16) digest nonce pin) = some (log,s.read.foldl emit init) ∧
      log.Nodup ∧ ∀ i, i ∈ log ↔ i ∈ ids m p := by
  obtain ⟨r,rfl,rfl,⟨decoded,valid⟩,pinned,rfl⟩ := ((prepare_iff parsed hashSize nonceSize).mp ok).2
  have replay := (ExactSweep.replay_iff exactOk).mpr ⟨r.inputs,decoded,r.ready,valid⟩
  let d := collect (p.width/16) r.planHash r.nonce pin
  have fresh : (ForwardSweep.checkedFold m p scratch field data cast emit init d).isSome := by
    rw [ForwardSweep.barrier exactOk,replay,Option.any_some]
    unfold d
    rw [collected,show p.width/16 = r.limbs by have := r.width; omega]
    exact pinned
  obtain ⟨⟨log,result⟩,hit⟩ := Option.isSome_iff_exists.mp fresh
  obtain ⟨full,words,built,ready,_,_,nd,used,eq⟩ := ForwardSweep.release exactOk fieldOk hit
  rw [decoded] at built
  cases built
  rw [r.ready] at ready
  cases ready
  rw [readback,← eq]
  refine ⟨log,hit,nd,?_⟩
  intro i
  rw [used,ids,List.mem_filter,List.mem_range,and_iff_right_of_imp]
  intro yes
  obtain ⟨g,hg,ok⟩ := List.any_eq_true.mp yes
  have read := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨bind,fit⟩ := Record.prepare_iff.mp r.ready
  rw [← bind.width]
  exact fit.2 g (selected m p g hg) i read

-- Start with the packed byte reader and the actual two allocators.
-- Only the public input and immutable message cross the preparation
-- boundary. Neither an allocation nor a row visitor is supplied upfront.
theorem bytes_fold {source raw body digest nonce} (m : Mode)
    (pin : Bytes → Bool) (cast : Nat → F)
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (activeRows : (active .expanded p).isEmpty = false)
    (accepted : RecordLimbs.compactBytes source raw = some body)
    (pinned : pin (message (p.width/16) digest nonce [] ++ body) = true) :
    let s := pack m p cast (message (p.width/16) digest nonce [] ++ body)
    ∃ text, ∃ data : List Nat, String.fromUTF8? raw = some text ∧
      Boundary.compactFields text = some (data.map toString) ∧
      prepare m p digest nonce pin cast (.compact data) = some s ∧
      ∀ {A : Type} (emit : A → Air.Row F → A) (init : A),
        ∃ log, ForwardSweep.checkedFold m p (ExactAllocation.allocate p)
          (FieldAllocation.allocate p) data cast emit init (collect (p.width/16) digest nonce pin) =
          some (log,s.read.foldl emit init) ∧ log.Nodup ∧ ∀ i, i ∈ log ↔ i ∈ ids m p := by
  obtain ⟨plan,text,full,words,decoded,read,tag,record,ready,valid,rfl⟩ :=
    RecordLimbs.compactBytes_iff.mp accepted
  rw [parsed] at decoded
  cases decoded
  obtain ⟨tokens,fields⟩ := Option.isSome_iff_exists.mp tag
  simp [Boundary.record,fields,guard,Option.bind_eq_some_iff] at record
  obtain ⟨data,_,rfl,built⟩ := record
  obtain ⟨k,width,_⟩ := TextRecord.decoded_layout parsed
  let r : Bounded p := ⟨full,words,p.width/16,digest,nonce,hashSize,nonceSize,by omega,ready⟩
  have same : message (p.width/16) digest nonce [] ++ cells (p.width/16) words = r.bytes :=
    (framed r).2.symm
  rw [same] at pinned
  dsimp only
  rw [same]
  have ok : prepare m p digest nonce pin cast (.compact data) = some (pack m p cast r.bytes) :=
    (prepare_iff parsed hashSize nonceSize).mpr ⟨activeRows,r,rfl,rfl,⟨built,valid⟩,pinned,rfl⟩
  exact ⟨text,data,read,fields,ok,fun emit init =>
    compact_fold parsed hashSize nonceSize ok
      (ExactAllocation.checked parsed) (FieldAllocation.checked parsed) emit init⟩

private theorem fixed {input : Input} {r : Bounded p} (valid : input.Valid .residual r) :
    ∃ a : Fixed p, a.toBounded = r := by
  cases input with
  | compact data => exact ⟨r.fixed valid.2,rfl⟩
  | full ys => exact ⟨⟨r,valid.2.2 rfl,valid.2.1⟩,rfl⟩

-- In residual mode the three disclosed linear replies and public
-- selectors answer the same five queries as the resident verifier.
theorem residual {source digest nonce pin q input} (e : Air.Encoding F q) {s : Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (ok : prepare .residual p digest nonce pin e.cast input = some s) :
    ∃ r : Fixed p, r.planHash = digest ∧ r.nonce = nonce ∧ input.Valid .residual r.toBounded ∧
      pin r.bytes ∧ ∀ {n : Nat} {xs pad : List F} {z a},
      xs.length = (Residual.active (Boundary.residuals p)).length →
      Extraction.Roots n (xs ++ pad) → z^n ≠ 1 → Answers r e.cast n xs z a →
      ForwardSweep.evaluate s.read n z xs = some (claims e.cast p n xs z a) := by
  obtain ⟨b,h,salt,valid,pinned,query⟩ := openings parsed hashSize nonceSize ok
  obtain ⟨r,rfl⟩ := fixed valid
  refine ⟨r,h,salt,valid,pinned,?_⟩
  intro n xs pad z a count roots away answers
  obtain ⟨table,order,compute⟩ := query n xs pad count roots
  have rows : (xs ++ pad).map table = Residual.table p (e.cast ∘ values r.words) n := by
    have len : n - (Residual.active (Boundary.residuals p)).length = pad.length := by
      rw [← roots.length,List.length_append]; omega
    rw [order]
    simp only [Residual.table,List.length_map,len]
    rfl
  rw [compute z away,replies r e count roots.length table rows answers]
  exact congrArg some (funext fun j => (Opening.eval _ _ roots.roots away).symm)

#print axioms preimage_iff
#print axioms prepare_iff
#print axioms capacity
#print axioms address
#print axioms activeBytes_eq
#print axioms activeBytes_size
#print axioms active_address
#print axioms storage
#print axioms in_bounds
#print axioms readback
#print axioms openings
#print axioms compact_fold
#print axioms bytes_fold
#print axioms residual
end No.PreparedProjection
