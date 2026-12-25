import WireStream
import ChangeCount

/- Separate the bytes addressed by a coefficient consumer from the
   complete disclosed traversal. A successful pin comparison identifies
   a matching message for this run. It supplies no authentication for a
   different byte provider. -/
namespace No.WireReads
open Record WireOpening WireStream Encoding

def wires (p : Plan) :=
  (ids p (ResidualSweep.timeline p.slots.toArray .x p.gates ∅ [])).reverse

def lanes (p : Plan) (i : Nat) := (List.range (p.width / 8)).map (offset p i + ·)

def addresses (p : Plan) := (wires p).flatMap (lanes p)

def needed (p : Plan) (i : Nat) :=
  fixed p i = false ∧ i ∉ (Boundary.definitions .affine p).map AffineTape.Def.z ∧
    ExactSweep.used p.gates i

def sample (p : Plan) (get : Nat → UInt8) :=
  (wires p).map fun i => (lanes p i).map get

theorem reads (p : Plan) (get : Nat → UInt8) :
    (sample p get).flatten = (addresses p).map get := by
  simp [sample,addresses,List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]

theorem count (p : Plan) :
    (addresses p).length = (wires p).length * (p.width / 8) := by
  unfold addresses
  induction wires p with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [lanes,Nat.add_comm]

private theorem within {p i j} (hit : j ∈ lanes p i) :
    offset p i ≤ j ∧ j < offset p i + p.width / 8 := by
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hit
  have := List.mem_range.mp mem
  omega

private theorem separate (p : Plan) {i j : Nat} (lt : i < j) :
    offset p i + p.width / 8 ≤ offset p j := by
  have h := Nat.mul_le_mul_right (p.width / 8) (show i + 1 ≤ j from lt)
  rw [Nat.succ_mul] at h
  unfold offset
  omega

private theorem disjoint {p : Plan} {i j k} (a : k ∈ lanes p i) (b : k ∈ lanes p j) : i = j := by
  have first := within a
  have second := within b
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := separate p lt; omega
  · exact eq
  · have := separate p gt; omega

private theorem once (p : Plan) {is : List Nat} (nd : is.Nodup) :
    (is.flatMap (lanes p)).Nodup := by
  induction is with
  | nil => exact .nil
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih tail,?_⟩
    · apply List.pairwise_map.mpr
      refine List.pairwise_lt_range.imp ?_
      intro j k lt
      exact Nat.ne_of_lt (Nat.add_lt_add_left lt _)
    · rintro k hk _ mem rfl
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp mem
      exact fresh ((disjoint h hk) ▸ hj)

structure Footprint (p : Plan) : Prop where
  unique : (wires p).Nodup
  exactly : ∀ i, i ∈ wires p ↔ needed p i
  distinct : (addresses p).Nodup
  bounded : ∀ j ∈ addresses p, headerSize ≤ j ∧ j < headerSize + p.slots.length * (p.width / 8)

variable {F : Type} [Lean.Grind.Field F]

theorem footprint {p : Plan} {c cast n rs u j} {out : Output F}
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (hit : run p c cast n rs u j = some out) :
    out.reversed.reverse.map Prod.fst = wires p ∧ Footprint p := by
  obtain ⟨order,unique,exactly⟩ := provenance scope hit
  have eq : out.reversed.reverse.map Prod.fst = wires p := by rw [List.map_reverse,order]; rfl
  have nd : (wires p).Nodup := (List.reverse_perm _).nodup_iff.mpr (order ▸ unique)
  refine ⟨eq,nd,?_,once p nd,?_⟩
  · intro i
    rw [wires,List.mem_reverse,← order,exactly]
    rfl
  · intro k use
    obtain ⟨i,hi,here⟩ := List.mem_flatMap.mp use
    rw [wires,List.mem_reverse,← order] at hi
    have active := ((exactly i).mp hi).2.2
    simp [ExactSweep.used,List.any_eq_true] at active
    obtain ⟨g,mem,_,read⟩ := active
    have limits := within here
    have upper := separate p (scope g mem i read)
    unfold offset at *
    omega

-- The retained private words have two sources. Those omitted from
-- transmission are exactly the product suffix of the tape buffer.
def supplied (p : Plan) :=
  let omitted := Std.HashSet.ofList ((Boundary.definitions .opening p).map AffineTape.Def.z)
  (wires p).filter fun i => !omitted.contains i

-- Exactly the variable positions left by the compact mask that
-- occur in a ring gate. A comparison by itself cannot trigger a read.
theorem supplied_iff {p} (r : Fixed p) (spec : Footprint p) (i : Nat) :
    i ∈ supplied p ↔
      (Boundary.mask p.slots (Boundary.definitions .opening p))[i]? = some none ∧
      ExactSweep.used p.gates i := by
  have iff : i ∈ supplied p ↔ needed p i ∧
      i ∉ (Boundary.definitions .opening p).map AffineTape.Def.z := by
    simp [supplied,spec.exactly,-List.mem_map]
  rw [iff]
  by_cases used : ExactSweep.used p.gates i
  · have n : i < p.slots.length := by
      obtain ⟨bind,scope⟩ := prepare_iff.mp r.ready
      simp [ExactSweep.used,List.any_eq_true] at used
      obtain ⟨g,h,_,read⟩ := used
      rw [← bind.width]
      exact scope.2 g h i read
    by_cases hidden : i ∈ (Boundary.definitions .opening p).map AffineTape.Def.z
    · simp [Boundary.mask,n,hidden,-List.mem_map]
    · have shown : i ∉ (Boundary.definitions .affine p).map AffineTape.Def.z :=
        fun h => hidden (Boundary.affine_hidden h)
      simp only [Boundary.mask,List.getElem?_mapIdx,List.getElem?_eq_getElem n]
      cases hs : p.slots[i] <;> simp [needed,fixed,n,shown,used,hidden,hs,-List.mem_map]
  · simp [needed,used]

theorem partition {p} (spec : Footprint p) :
    (wires p).Perm (supplied p ++ Boundary.cutOrder p) := by
  have sent (i) : i ∈ supplied p ↔ i ∈ wires p ∧
      i ∉ (Boundary.definitions .opening p).map AffineTape.Def.z := by
    simp [supplied,-List.mem_map]
  have recovered : (Boundary.cutOrder p).Nodup := List.Pairwise.filter _ List.nodup_range
  have both : (supplied p ++ Boundary.cutOrder p).Nodup := by
    refine List.nodup_append.mpr ⟨List.Pairwise.filter _ spec.unique,recovered,?_⟩
    rintro i hi _ hj rfl
    exact ((sent i).mp hi).2 ((Boundary.mem_cutOrder p i).mp hj).1
  apply List.perm_iff_count.mpr
  intro i
  have same : i ∈ wires p ↔ i ∈ supplied p ++ Boundary.cutOrder p := by
    rw [List.mem_append,sent,Boundary.mem_cutOrder,spec.exactly]
    constructor
    · intro used
      by_cases hidden : i ∈ (Boundary.definitions .opening p).map AffineTape.Def.z
      · exact .inr ⟨hidden,used.2.1⟩
      · exact .inl ⟨used,hidden⟩
    · rintro (⟨used,_⟩ | ⟨hidden,kept⟩)
      · exact used
      refine ⟨by simp [fixed,Boundary.private_slot .opening p i hidden],kept,?_⟩
      obtain ⟨d,member,rfl⟩ := List.mem_map.mp hidden
      apply List.any_eq_true.mpr
      refine ⟨d.gate,Boundary.included .opening p _ (List.mem_map_of_mem member),?_⟩
      cases h : d.op <;> simp [AffineTape.Def.gate,h,Wiring.layout,Gate.reads]
  rw [spec.unique.count,both.count]
  simp only [same]

theorem byte_count {p} (spec : Footprint p) :
    (addresses p).length =
      ((supplied p).length + (Boundary.cutOrder p).length) * (p.width / 8) := by
  rw [count,(partition spec).length_eq,List.length_append]

-- Read a single collection of blocks for all three data columns.
-- Agreement is required only at the original addresses in the trace.
def Matches {p} (r : Fixed p) (get : Nat → UInt8) :=
  ∀ j ∈ addresses p, r.bytes[j]? = some (get j)

theorem array (r : Fixed p) (spec : Footprint p) :
    Matches r (fun i => r.bytes.toArray[i]?.getD 0) := by
  intro i hi
  have bound : i < r.bytes.length := by rw [message_size]; exact (spec.bounded i hi).2
  simp [bound]

private theorem sampled {p} {r : Fixed p} {get} (agree : Matches r get) :
    sample p get = (wires p).map
      (fun i => (r.bytes.drop (offset p i)).take (p.width / 8)) := by
  apply List.map_congr_left
  intro i mem
  apply List.ext_getElem?
  intro k
  simp only [lanes,List.getElem?_take,List.getElem?_drop,List.getElem?_map]
  split
  · rename_i ok
    rw [List.getElem?_range ok,Option.map_some,Option.map_some,agree]
    exact List.mem_flatMap.mpr ⟨i,mem,List.mem_map.mpr ⟨k,List.mem_range.mpr ok,rfl⟩⟩
  · rename_i large
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt large)]
    rfl

theorem block_bytes {p} {r : Fixed p} {get} (agree : Matches r get)
    (spec : Footprint p) (i) (touched : i ∈ wires p) :
    (lanes p i).map get = little (2*r.limbs) (values r.words i) := by
  have active := ((spec.exactly i).mp touched).2.2
  simp [ExactSweep.used,List.any_eq_true] at active
  obtain ⟨g,h,_,read⟩ := active
  obtain ⟨bind,scope⟩ := prepare_iff.mp r.ready
  rw [← displacement r.toBounded (show i < p.slots.length by rw [← bind.width]; exact scope.2 g h i read)]
  exact List.map_eq_map_iff.mp (sampled agree) i touched

def component (p : Plan) (cast : Nat → F) (blocks : List Bytes) (out : Output F) :=
  (out.reversed.zip blocks.reverse).foldr (fun t acc =>
    acc + linear cast (block cast (p.width / 8) t.1.2) t.2) 0

def assemble (p : Plan) (cast : Nat → F) (get : Nat → UInt8) (out : Extraction.Slot → Output F) :=
  let blocks := sample p get
  let apply := fun j => component p cast blocks (out j)
  let reply := Reply.mk (apply .x) (apply .y) (apply .z)
  fun j => (out j).state.bias + reply.get j

private theorem readback {p} {r : Fixed p} {get} (agree : Matches r get)
    (out : Output F) (order : out.reversed.reverse.map Prod.fst = wires p)
    (cast : Nat → F) :
    component p cast (sample p get) out = respond cast p r.bytes out.reversed := by
  rw [component,sampled agree,← order,List.map_reverse,List.map_reverse,List.reverse_reverse]
  generalize out.reversed = log
  induction log with
  | nil => rfl
  | cons a log ih =>
    obtain ⟨i,x⟩ := a
    rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.foldr_cons,ih]
    rfl

-- A getter can, for example, index an array directly. Its behavior
-- elsewhere has no bearing on these answers, including both selectors.
theorem evaluated {p : Plan} {q n rs u} (r : Fixed p)
    (e : Air.Encoding F q) (large : 1 < q) {c} (safe : SlotSweep.check p c = true)
    (count : List.length rs = (Residual.active (Boundary.residuals p)).length) :
    Footprint p ∧ ∃ out : Extraction.Slot → Output F,
      (∀ j, run p c e.cast n rs u j = some (out j) ∧
        (out j).reversed.reverse.map Prod.fst = wires p) ∧
      ∀ get, Matches r get →
        assemble p e.cast get out = claims e.cast p n rs u (direct e.cast p n rs u r.bytes) := by
  have scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length := by
    obtain ⟨bind,fit⟩ := prepare_iff.mp r.ready
    rw [← bind.width]
    exact fit.2
  have witness (j : Extraction.Slot) := WireStream.bytes (j:=j) (n:=n) (z:=u) r e large safe count
  let out := fun j => (witness j).choose
  have hit (j) : run p c e.cast n rs u j = some (out j) := (witness j).choose_spec.1
  have common (j) := footprint scope (hit j)
  refine ⟨(common .x).2,out,fun j => ⟨hit j,(common j).1⟩,?_⟩
  intro get agree
  have offset (j) : (out j).state.bias = (query e.cast p n rs u j).bias :=
    (witness j).choose_spec.2.1
  have reply (j) := (readback agree (out j) (common j).1 e.cast).trans
    (witness j).choose_spec.2.2.2
  funext j
  cases j <;> simp [assemble,claims,direct,Reply.get,offset,reply]

-- Count exact arithmetic operand loads separately from visits to the
-- hash and projections into field slots. A definition writes z, while
-- a repeated constraint reads z. Both still have one original gate.
def operands : ExactSweep.Event → List Nat
  | .define d => [d.x,d.y]
  | .test g => g.reads
  | .emit _ => []

theorem arithmetic (p : Plan) :
    ((ExactSweep.events p).flatMap operands).length +
      (Boundary.definitions .opening p).length = (p.gates.flatMap Gate.reads).length := by
  rw [← (ExactSweep.traversal p).1,← ExactSweep.gate_order p]
  generalize ExactSweep.events p = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | emit i => simpa [operands,ExactSweep.Event.gate,ExactSweep.Event.definition] using ih
    | test g => simp [-List.length_flatMap,operands,ExactSweep.Event.gate,ExactSweep.Event.definition]; omega
    | define d =>
      cases h : d.op <;>
        simp [-List.length_flatMap,operands,ExactSweep.Event.gate,ExactSweep.Event.definition,AffineTape.Def.gate,h,
          Gate.reads] <;> omega

-- In the pinned compact verifier every original integer gate is
-- checked and every declaration is hashed. Field projections and
-- reverse requests have separate, generally different read sets.
theorem disclosed {p : Plan} {q k n} (e : Air.Encoding F q) (large : 1 < q)
    {digest nonce : Bytes} (pin : Bytes → Bool)
    (hashSize : digest.length = 32) (nonceSize : nonce.length = 32)
    (width : p.width = 16*k) {exactSlots field data}
    (exactOk : ExactSweep.validate p exactSlots = true)
    (fieldOk : SlotSweep.check p field = true)
    {rs pad : List F} (count : rs.length = (Residual.active (Boundary.residuals p)).length)
    (roots : Extraction.Roots n (rs ++ pad)) {u : F} (away : u^n ≠ 1)
    {log result} (ok : ForwardSweep.openings .residual p exactSlots field data
      e.cast (WireOpening.collect k digest nonce pin) n u rs = some (log,result)) :
    Footprint p ∧ data.length = (Boundary.mask p.slots (Boundary.definitions .opening p)).count none ∧
    log.Nodup ∧ (∀ i, i ∈ log ↔ ExactSweep.used (Boundary.residuals p) i) ∧
    ∃ (r : Fixed p) (out : Extraction.Slot → Output F),
      r.planHash = digest ∧ r.nonce = nonce ∧ pin r.bytes ∧
      Boundary.reconstruct p data = some r.inputs ∧ Record.check p r.inputs = true ∧
      ExactSweep.replayExact p exactSlots data = some r.words ∧ r.words.length = p.slots.length ∧
      r.bytes.length = headerSize + p.slots.length * (p.width / 8) ∧
      (∀ j, run p field e.cast n rs u j = some (out j) ∧
        (out j).reversed.reverse.map Prod.fst = wires p) ∧
      ∀ get, Matches r get → assemble p e.cast get out = result := by
  obtain ⟨r,hash,salt,pinned,decoded,valid,nd,used,sums⟩ :=
    WireOpening.disclosed e pin hashSize nonceSize width exactOk fieldOk count roots away ok
  obtain ⟨accesses,out,traces,answers⟩ := evaluated (u:=u) (n:=n) r e large fieldOk count
  have length := (prepare_iff.mp r.ready).1.width
  refine ⟨accesses,?_,nd,used,r,out,hash,salt,pinned,decoded,valid,?_,length,message_size r.toBounded,
    traces,fun get agree => (answers get agree).trans sums⟩
  · rw [(Boundary.unique_payload r.ready valid data).mp decoded,Boundary.pack_length length]
  · exact (ExactSweep.replay_iff exactOk).mpr ⟨r.inputs,decoded,r.ready,valid⟩

#print axioms reads
#print axioms count
#print axioms footprint
#print axioms supplied_iff
#print axioms partition
#print axioms byte_count
#print axioms block_bytes
#print axioms evaluated
#print axioms arithmetic
#print axioms disclosed
end No.WireReads
