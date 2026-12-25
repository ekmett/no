import PreparedProjection
import WireReads

/- Retain the requested byte blocks in declaration order. A later
   reverse sweep reads a different order, indexed by the original wire.
   No field, outside point or claimed answer enters the packing map. -/
namespace No.WireBlocks
open Record Encoding WireOpening WireReads

structure Packed where
  slots : List Nat
  data : Bytes

def ids (p : Plan) := (wires p).mergeSort

private def blocks (p : Plan) (get : Nat → UInt8) (is : List Nat) :=
  is.flatMap fun i => (lanes p i).map get

-- The zero slot is absent. Block numbers in the retained array start
-- at one so a zero-valued word never doubles as an unused marker.
def pack (p : Plan) (message : Bytes) : Packed :=
  let ks := ids p
  let slots := (List.range p.slots.length).map fun i => if i ∈ ks then ks.idxOf i + 1 else 0
  let raw := message.toArray
  ⟨slots,blocks p (fun j => raw[j]?.getD 0) ks⟩

def Packed.read (s : Packed) (p : Plan) (j : Nat) :=
  let width := p.width / 8
  let k := j - headerSize
  let slot := s.slots[k / width]?.getD 0
  if slot = 0 then 0 else s.data[(slot-1)*width + k%width]?.getD 0

variable {p : Plan}

private theorem address {is : List Nat} {i k : Nat} (hit : i ∈ is)
    (lane : k < p.width / 8) (get : Nat → UInt8) :
    (blocks p get is)[is.idxOf i * (p.width/8) + k]? =
      some (get (WireStream.offset p i + k)) := by
  induction is with
  | nil => contradiction
  | cons j rest ih =>
    rw [blocks,List.flatMap_cons]
    have len : ((lanes p j).map get).length = p.width / 8 := by simp [lanes]
    by_cases same : j = i
    · subst j
      rw [List.idxOf_cons_self,Nat.zero_mul,Nat.zero_add,
        List.getElem?_append_left (by simpa [len])]
      simp [lanes,List.getElem?_map,List.getElem?_range lane]
    · rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr same]
      simp only [Bool.cond_false,Nat.add_mul,Nat.one_mul]
      rw [List.getElem?_append_right (by rw [len]; omega),len]
      have shift : rest.idxOf i * (p.width/8) + p.width/8 + k - p.width/8 =
          rest.idxOf i * (p.width/8) + k := by omega
      rw [shift]
      exact ih ((List.mem_cons.mp hit).resolve_left (Ne.symm same))

theorem footprint (p : Plan) (message : Bytes) :
    (pack p message).slots.length = p.slots.length ∧
    (pack p message).data.length = (addresses p).length := by
  have size (ks : List Nat) (get : Nat → UInt8) :
      (blocks p get ks).length = ks.length * (p.width / 8) := by
    induction ks with
    | nil => simp [blocks]
    | cons i ks ih =>
      simp only [blocks,List.flatMap_cons,List.length_append,List.length_map,
        lanes,List.length_range,List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simp [pack,size,ids,count]

-- Slot numbers identify declarations even when two byte blocks agree.
-- The callback order is reversed by the tape, but storage stays in
-- declaration order and fits the checked plan's index bound.
private theorem at_index {xs : List Nat} {i} (h : i ∈ xs) : xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : a = i
    · subst a; simp
    · rw [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))

theorem placement {source} (parsed : TextRecord.decodePlan source = some p)
    (r : Fixed p) (spec : Footprint p) :
    (ids p).length ≤ 4096 ∧ ∀ i ∈ wires p, ∃ j, j < (ids p).length ∧
      (ids p)[j]? = some i ∧ (pack p r.bytes).slots[i]? = some (j+1) := by
  have bound (i) (mem : i ∈ wires p) : i < p.slots.length := by
    have used := ((spec.exactly i).mp mem).2.2
    simp [ExactSweep.used,List.any_eq_true] at used
    obtain ⟨g,seen,_,read⟩ := used
    obtain ⟨binding,scope⟩ := prepare_iff.mp r.ready
    rw [←binding.width]
    exact scope.2 g seen i read
  constructor
  · let chosen := (List.range p.slots.length).filter (wires p).contains
    have eq : (wires p).Perm chosen := by
      apply List.perm_iff_count.mpr
      intro i
      have distinct : chosen.Nodup := List.Pairwise.filter _ List.nodup_range
      have same : i ∈ chosen ↔ i ∈ wires p := by
        simp only [chosen,List.mem_filter,List.mem_range,List.contains_iff_mem]
        exact ⟨And.right,fun h => ⟨bound i h,h⟩⟩
      rw [spec.unique.count,distinct.count]
      simp only [same]
    obtain ⟨_,_,_,_,limit,_⟩ := TextRecord.decoded_layout parsed
    rw [ids,List.length_mergeSort,eq.length_eq]
    exact Nat.le_trans (List.length_filter_le _ _) (by simpa)
  · intro i mem
    have h : i ∈ ids p := by simpa [ids]
    exact ⟨_,List.idxOf_lt_length_of_mem h,at_index h,
      by simp [pack,List.getElem?_map,List.getElem?_range (bound i mem),h]⟩

theorem agrees (r : Fixed p) (spec : Footprint p) :
    Matches r ((pack p r.bytes).read p) := by
  intro j used
  have fit := (spec.bounded _ used).2
  have reference := WireReads.array r spec j used
  obtain ⟨i,mem,here⟩ := List.mem_flatMap.mp used
  obtain ⟨k,pos,rfl⟩ := List.mem_map.mp here
  have lane := List.mem_range.mp pos
  have lt : i < p.slots.length := by
    apply Nat.lt_of_mul_lt_mul_right (a := p.width/8)
    unfold WireStream.offset at fit
    omega
  have known : i ∈ ids p := by simpa [ids]
  have entry : (pack p r.bytes).slots[i]? = some ((ids p).idxOf i + 1) := by
    simp [pack,List.getElem?_map,List.getElem?_range lt,known]
  have off : WireStream.offset p i + k - headerSize = k + i * (p.width/8) := by
    unfold WireStream.offset
    omega
  rw [reference]
  simp only [Packed.read,off,Nat.add_mul_div_right _ _ (by omega : 0 < p.width/8),
    Nat.div_eq_of_lt lane,Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lane,
    entry,Option.getD_some,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  simp [pack,address known lane]

-- Fix the checked record and retained bytes once. Every eligible
-- subsequent challenge gives the resident verifier's five answers.
theorem prepared {F : Type} [Lean.Grind.Field F] {source digest nonce pin q input}
    (e : Air.Encoding F q) (large : 1 < q) {s : PreparedProjection.Stored F}
    (parsed : TextRecord.decodePlan source = some p)
    (hashSize : List.length digest = 32) (nonceSize : List.length nonce = 32)
    (ok : PreparedProjection.prepare .residual p digest nonce pin e.cast input = some s) :
    ∃ r : Fixed p, r.planHash = digest ∧ r.nonce = nonce ∧
      input.Valid .residual r.toBounded ∧ pin r.bytes ∧
      ∀ {n : Nat} {xs pad : List F} {z : F},
        xs.length = (Residual.active (Boundary.residuals p)).length →
        Extraction.Roots n (xs ++ pad) → z^n ≠ 1 →
        ∃ out : Extraction.Slot → WireStream.Output F,
          (∀ j, WireStream.run p (FieldAllocation.allocate p) e.cast n xs z j = some (out j) ∧
            (out j).reversed.reverse.map Prod.fst = wires p) ∧
          ForwardSweep.evaluate s.read n z xs =
            some (assemble p e.cast ((pack p r.bytes).read p) out) := by
  obtain ⟨r,h,salt,valid,pinned,query⟩ :=
    PreparedProjection.residual e parsed hashSize nonceSize ok
  refine ⟨r,h,salt,valid,pinned,?_⟩
  intro n xs pad z count roots away
  obtain ⟨seen,out,steps,equal⟩ :=
    evaluated (n:=n) (u:=z) r e large (FieldAllocation.checked parsed) count
  refine ⟨out,steps,?_⟩
  rw [equal _ (agrees r seen)]
  exact query count roots away (direct_answers r e.cast n xs z)

#print axioms footprint
#print axioms placement
#print axioms agrees
#print axioms prepared
end No.WireBlocks
