import AffinePartition
import WireOpening
import RetainedRecord

/- Transpose all five residual columns to the variable-width payload.
   The reply relation describes three linear evaluations. It supplies
   neither authentication nor a check of the residual equations. -/
namespace No.RetainedOpening
open Record Encoding Wiring WireOpening

open RetainedRecord (idsFor encodeFor Fits Profile)

variable {p : Plan} {allow : Nat → Bool} {size : Nat → Nat} {v : Values}
variable {F : Type} [Lean.Grind.Field F]

private theorem packed_dot {q} (e : Air.Encoding F q) (n : Nat)
    (keep : Nat → Bool) (k w : Nat → Nat) (c : Nat → F)
    (fit : ∀ i < n, keep i → w i < 256^(k i))
    (gone : ∀ i < n, ¬keep i → c i = 0) :
    let is := (List.range n).filter keep
    linear e.cast (is.flatMap fun i => block e.cast (k i) (c i))
        (is.flatMap fun i => little (k i) (w i)) = dot (e.cast ∘ w) c n := by
  induction n generalizing keep k w c with
  | zero => rfl
  | succ n ih =>
    have more := ih (keep ∘ Nat.succ) (k ∘ Nat.succ) (w ∘ Nat.succ) (c ∘ Nat.succ)
      (fun i hi => fit (i+1) (by omega)) (fun i hi => gone (i+1) (by omega))
    simp only [List.range_succ_eq_map,List.filter_cons,List.filter_map,dot_first,Function.comp_def] at *
    cases hit : keep 0
    · simp only [Bool.false_eq_true,if_false,List.flatMap_map,gone 0 (by omega) (by simp [hit])]
      exact more.trans (by grind)
    · have bound := fit 0 (by omega) hit
      have first (bs : Bytes) (later : List F) := block_eval e (c 0) (little (k 0) (w 0)) bs later
      simp only [little_length,roundtrip bound] at first
      simp only [if_true,List.flatMap_cons,List.flatMap_map,first]
      exact congrArg (c 0 * e.cast (w 0) + ·) more

theorem index_iff {i} : i ∈ idsFor p allow ↔
    p.slots[i]? = some none ∧ i ∉ (AffinePartition.definitions p allow).map AffineTape.Def.z :=
  RetainedRecord.mask_index_iff

-- A declaration contributes the same number of coefficients and bytes.
def weights (p : Plan) (allow : Nat → Bool) (size : Nat → Nat)
    (cast : Nat → F) (a : Form F) :=
  (idsFor p allow).flatMap fun i => block cast (size i) (a.coeff i)

theorem length (p : Plan) (allow : Nat → Bool) (size : Nat → Nat)
    (cast : Nat → F) (a : Form F) (v : Values) :
    (weights p allow size cast a).length = (encodeFor p allow size v).length ∧
    (encodeFor p allow size v).length = ((idsFor p allow).map size).sum := by
  simp [weights,encodeFor,List.length_flatMap,block_length,little_length]

theorem bytes_dot {q} (e : Air.Encoding F q) (fit : Fits p allow size v)
    (a : Form F) :
    let b := AffinePartition.request p allow e.cast a
    linear e.cast (weights p allow size e.cast b) (encodeFor p allow size v) =
      dot (e.cast ∘ v) b.coeff p.slots.length := by
  let slots := Boundary.mask p.slots (AffinePartition.definitions p allow)
  let keep := fun i : Nat => slots[i]? == some none
  have len : slots.length = p.slots.length := by simp [slots,Boundary.mask]
  have mem (i : Nat) (lt : i < p.slots.length) : i ∈ idsFor p allow ↔ keep i := by
    change i ∈ (List.range slots.length).filter keep ↔ _
    simp [len,lt]
  unfold weights encodeFor idsFor RetainedRecord.indices
  rw [len]
  apply packed_dot e
  · exact fun i lt h => fit i ((mem i lt).mpr h)
  · intro i lt h
    apply AffinePartition.support
    by_cases omitted : i ∈ (AffinePartition.definitions p allow).map AffineTape.Def.z
    · exact .inr omitted
    apply Or.inl
    have kept := (mem i lt).mp
    rw [index_iff] at kept
    rw [List.getElem?_eq_getElem lt] at kept ⊢
    cases eq : p.slots[i] with
    | none => exact (h (kept ⟨congrArg some eq,omitted⟩)).elim
    | some _ => rfl

def query (p : Plan) (allow : Nat → Bool) (cast : Nat → F)
    (n : Nat) (rs : List F) (u : F) (j : Extraction.Slot) :=
  AffinePartition.request p allow cast
    (scatterRows (AffinePartition.residuals p allow) n rs u j)

def request (p : Plan) (allow : Nat → Bool) (size : Nat → Nat) (cast : Nat → F)
    (n : Nat) (rs : List F) (u : F) (j : Extraction.Slot) :=
  weights p allow size cast (query p allow cast n rs u j)

def direct (p : Plan) (allow : Nat → Bool) (size : Nat → Nat) (cast : Nat → F)
    (n : Nat) (rs : List F) (u : F) (bs : Bytes) : Reply F :=
  let apply := fun j => linear cast (request p allow size cast n rs u j) bs
  ⟨apply .x,apply .y,apply .z⟩

def claims (p : Plan) (allow : Nat → Bool) (cast : Nat → F)
    (n : Nat) (rs : List F) (u : F) (reply : Reply F) :=
  fun j => (query p allow cast n rs u j).bias + reply.get j

def table (p : Plan) (allow : Nat → Bool) (w : Nat → F) (n : Nat) :=
  let rows := Residual.active (AffinePartition.residuals p allow)
  rows.map (Wiring.gather w) ++ List.replicate (n - rows.length) (Air.idle 0 0 0)

-- The request is public. It depends on the same active row order as
-- the supplied table, with one position for each retained occurrence.
theorem replies {q n} (e : Air.Encoding F q)
    {inputs xs} (ready : prepare p inputs = some xs) {seed : Values}
    (ran : values xs = AffineTape.replay (AffinePartition.definitions p allow) seed)
    (fit : Fits p allow size v) (agree : ∀ i ∈ idsFor p allow, v i = seed i)
    {rs pad : List F} (count : rs.length = (Residual.active (AffinePartition.residuals p allow)).length)
    (len : (rs ++ pad).length = n) (t : F → Air.Row F)
    (rows : (rs ++ pad).map t = table p allow (e.cast ∘ values xs) n)
    (u : F) (reply : Reply F)
    (answers : ∀ j ∈ [Extraction.Slot.x,.y,.z],
      reply.get j = linear e.cast (request p allow size e.cast n rs u j) (encodeFor p allow size v)) :
    claims p allow e.cast n rs u reply = Extraction.expected n (rs ++ pad) t u := by
  obtain ⟨binding,_,scope⟩ := prepare_iff.mp ready
  rw [binding.width] at scope
  have covered := Residual.covers (AffinePartition.partition p allow)
  funext j
  have eval := AffinePartition.payload_eval e allow ready ran
    (scatterRows (AffinePartition.residuals p allow) n rs u j) v
    (fun i _ slot live => agree i (index_iff.mpr ⟨slot,live⟩))
  rw [← scatter_expected _ _ (width:=p.slots.length)
    (fun g hg => scope g ((covered g).mpr (.inr hg))) count len t rows u j, ← eval]
  by_cases flag : j = .add ∨ j = .mul
  · have zero : ∀ i, (query p allow e.cast n rs u j).coeff i = 0 :=
      selector_for (AffinePartition.residuals p allow) (AffinePartition.definitions p allow)
        e.cast p n rs u j flag
    change _ = Wiring.eval _ _ (query p allow e.cast n rs u j)
    rw [eval_zero _ _ _ zero]
    rcases flag with rfl|rfl <;> simp [claims,Reply.get,query] <;> grind
  · have data : j ∈ [Extraction.Slot.x,.y,.z] := by cases j <;> simp_all
    rw [claims,answers _ data,request,query,bytes_dot e fit]
    rfl

-- With the supplied domain in root order, the same calculation gives
-- the five actual interpolants at the outside point.
theorem openings {q n} (e : Air.Encoding F q)
    {inputs xs} (ready : prepare p inputs = some xs) {seed : Values}
    (ran : values xs = AffineTape.replay (AffinePartition.definitions p allow) seed)
    (fit : Fits p allow size (values xs)) {b} (bytes : encodeFor p allow size (values xs) = b)
    {rs pad : List F} (count : rs.length = (Residual.active (AffinePartition.residuals p allow)).length)
    (roots : Extraction.Roots n (rs ++ pad)) (t : F → Air.Row F)
    (rows : (rs ++ pad).map t = table p allow (e.cast ∘ values xs) n)
    {u : F} (away : u^n ≠ 1) :
    claims p allow e.cast n rs u (direct p allow size e.cast n rs u b) =
      fun j => Opening.interpolate n (Extraction.column t j) (rs ++ pad) u := by
  subst b
  have bound := ((AffineTape.replay_iff (AffinePartition.ordered p allow) _ _).mpr ran).1
  have agree : ∀ i ∈ idsFor p allow, values xs i = seed i :=
    fun i h => bound i (index_iff.mp h).2
  rw [replies e ready ran fit agree count roots.length t rows u]
  · exact funext fun j => Opening.eval (Extraction.column t j) u roots.roots away
  · intro j hj
    cases j <;> first | rfl | simp at hj

-- A successful read gives every payload premise, including when
-- the supplied candidate fails a retained gate.
theorem reconstructed {q n} (e : Air.Encoding F q)
    {inputs xs b} {c : Profile p} (read : RetainedRecord.reconstructWith p c b = some (inputs,xs))
    {rs pad : List F}
    (count : rs.length = (Residual.active (AffinePartition.residuals p c.allow)).length)
    (roots : Extraction.Roots n (rs ++ pad)) (t : F → Air.Row F)
    (rows : (rs ++ pad).map t = table p c.allow (e.cast ∘ values xs) n)
    {u : F} (away : u^n ≠ 1) :
    claims p c.allow e.cast n rs u (direct p c.allow c.bytes e.cast n rs u b) =
      fun j => Opening.interpolate n (Extraction.column t j) (rs ++ pad) u := by
  obtain ⟨_,ready,bytes,fit,_,ran⟩ := RetainedRecord.priorWith read
  exact openings e ready ran fit bytes count roots t rows away

-- At roots 1 and -1 the weights for u = 3 are 2 and -1.
-- The private product is deliberately false. Wire 6 is a zero-width
-- retained input with a nonzero weight. Wire 2 is written twice.
private def control : Plan :=
  ⟨32,[none,some 3,none,none,none,none,none,some 65535,some 255,some 0],
    [.mul 1 0 2,.add 2 2 3,.add 3 1 4,.mul 4 0 5,.add 6 1 2,.le 0 7,.le 5 8,.le 6 9]⟩

-- Supply a two-byte first input to test little-endian transpose.
-- The honest analysis now derives a tighter bound for that wire.
private def wide : Profile control :=
  let k := fun i : Nat => if i = 6 then 0 else if i = 5 then 1 else 2
  ⟨AffineWidth.policy control (fun i => 8 * k i),k,
    fun _ i => by dsimp [k,control]; split <;> first | decide | split <;> decide,fun _ => rfl⟩

#guard !check control [257,771,1542,1545,13,0]
#guard Id.run do
  let c := wide
  let some (inputs,xs) := RetainedRecord.reconstructWith control c [1,1,13] | return false
  let v := values xs
  let allow := c.allow
  let k := c.bytes
  let cast := fun x : Nat => (x : Rat)
  let bytes := encodeFor control allow k v
  let q := query control allow cast 2 [1,-1] 3
  let r := request control allow k cast 2 [1,-1] 3
  let reply := direct control allow k cast 2 [1,-1] 3 bytes
  return inputs == [257,771,1542,1545,13,0] && RetainedRecord.widths control c == [2,1,0] &&
    idsFor control allow == [0,5,6] && bytes == [1,1,13] &&
    (q .x).coeff 6 == -1 && (q .x).bias == 6 && r .x == [12,3072,0] &&
    (q .y).bias == -3 && r .z == [-3,-768,2] &&
    Extraction.slots.map (claims control allow cast 2 [1,-1] 3 reply) ==
      [3090,511,-745,-1,2]

-- In the inferred profile, the second definition forces wire 2
-- below four. Its positive literal multiplier then bounds wire 0.
#guard Id.run do
  let c := Profile.honest control
  let read := RetainedRecord.reconstructWith control c
  let some (inputs,xs) := read [1,13] | return false
  let cast := fun x : Nat => (x : Rat)
  let reply := direct control c.allow c.bytes cast 2 [1,-1] 3 [1,13]
  return inputs == [1,3,6,9,13,0] && !check control inputs &&
    RetainedRecord.widths control c == [1,1,0] && (read [1,1,13]).isNone &&
    encodeFor control c.allow c.bytes (values xs) == [1,13] &&
    Extraction.slots.map (claims control c.allow cast 2 [1,-1] 3 reply) ==
      [18,-1,23,-1,2]

-- Refuse the affine sum at address 4. It now has its own two-byte
-- block and a consistency row before the product.
#guard Id.run do
  let allow := fun i : Nat => i != 4
  let v := values [257,3,771,1542,1545,13,0,65535,255,0]
  let k := fun i : Nat => if i = 6 then 0 else if i = 5 then 1 else 2
  return idsFor control allow == [0,4,5,6] &&
    encodeFor control allow k v == [1,1,9,6,13] &&
    AffinePartition.residuals control allow == control.gates.drop 2

#print axioms length
#print axioms bytes_dot
#print axioms replies
#print axioms openings
#print axioms reconstructed
end No.RetainedOpening
