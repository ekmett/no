import HonestWidths
import RetainedRecord
import Triangle

/- Reuse accepted source bounds after comparison compilation. These
   widths justify encoding an honest opening. They establish no facts
   about the omitted equations of an arbitrary candidate record. -/
namespace No.CompareWidths
open Record Compare

-- Same order as aux. In a disequality at most one directed slack
-- is nonzero, so the sum needs no carry bit.
def block (base : Nat → Nat) : Gate → List Nat
  | .le _ y => [base y]
  | .lt _ y => [base y,base y]
  | .ne x y =>
    let both := max (base x) (base y)
    [base y,base x,both,both,both]
  | _ => []

def scratch (base : Nat → Nat) (gs : List Gate) :=
  (basis gs).flatMap (block base)

def table (p : Plan) (base : Nat → Nat) :=
  let widths := scratch base p.gates
  (List.range p.slots.length).map base ++ (constants widths.length ++ widths)

@[macro_inline] def bytes (p : Plan) (base : Nat → Nat) : Nat → Nat :=
  let widths := (table p base).toArray
  fun i => widths[i]?.getD 0

theorem old {p : Plan} (base : Nat → Nat) {i : Nat} (live : i < p.slots.length) :
    bytes p base i = base i := by
  simp [bytes,table,List.getElem?_append_left,live]

theorem block_length (base : Nat → Nat) (g : Gate) : (block base g).length = arity g := by
  cases g <;> rfl

theorem scratch_length (base : Nat → Nat) (gs : List Gate) :
    (scratch base gs).length = extra gs := by
  rw [← witness_length (fun _ => 0) gs]
  change ((basis gs).flatMap (block base)).length =
    ((basis gs).flatMap (aux (fun _ => 0))).length
  simp [List.length_flatMap,block_length,aux_length]

theorem size (p : Plan) (base : Nat → Nat) :
    (table p base).length = (compile p).slots.length := by
  simp [table,compile,scratch_length,extra]

private def Sized (xs widths : List Nat) :=
  xs.length = widths.length ∧ ∀ i, values xs i < 256^(values widths i)

private theorem empty : Sized [] [] := by
  simp [Sized,values]

private theorem push {xs widths x b} (here : x < 256^b) (tail : Sized xs widths) :
    Sized (x::xs) (b::widths) := by
  refine ⟨congrArg Nat.succ tail.1,?_⟩
  rintro (_|i)
  · simpa [values] using here
  · simpa [values] using tail.2 i

private theorem append {xs ys left right} (a : Sized xs left) (b : Sized ys right) :
    Sized (xs ++ ys) (left ++ right) := by
  refine ⟨by simp [a.1,b.1],fun i => ?_⟩
  by_cases h : i < xs.length
  · have h' : i < left.length := a.1 ▸ h
    simpa only [values,List.getElem?_toArray,List.getElem?_append_left h,
      List.getElem?_append_left h'] using a.2 i
  · have le := Nat.le_of_not_gt h
    have le' : left.length ≤ i := a.1 ▸ le
    simpa only [values,List.getElem?_toArray,List.getElem?_append_right le,
      List.getElem?_append_right le',a.1] using b.2 (i-xs.length)

variable {base : Nat → Nat} {v : Values} {p : Plan}

private theorem gate (g : Gate)
    (cap : ∀ i ∈ g.reads, v i < 256^base i) : Sized (aux v g) (block base g) := by
  cases g with
  | le x y => exact push (Nat.lt_of_le_of_lt (Nat.sub_le ..) (cap y (by simp [Gate.reads]))) empty
  | lt x y =>
    have d := Nat.lt_of_le_of_lt (Nat.sub_le (v y) (v x)) (cap y (by simp [Gate.reads]))
    exact push d (push (Nat.lt_of_le_of_lt (Nat.sub_le ..) d) empty)
  | ne x y =>
    have bx := cap x (by simp [Gate.reads])
    have by' := cap y (by simp [Gate.reads])
    have bound := fits (w:=v) (limit:=256^max (base x) (base y)) (.ne x y) (by
      intro i hi
      apply Nat.lt_of_lt_of_le (cap i hi)
      apply Nat.pow_le_pow_right (by decide)
      simp [Gate.reads] at hi
      rcases hi with rfl | rfl <;> omega)
    exact push (Nat.lt_of_le_of_lt (Nat.sub_le ..) by')
      (push (Nat.lt_of_le_of_lt (Nat.sub_le ..) bx)
        (push (bound _ (by simp [aux])) (push (bound _ (by simp [aux]))
          (push (bound _ (by simp [aux])) empty))))
  | _ => exact empty

private theorem emitted (gs : List Gate)
    (cap : ∀ g ∈ gs, ∀ i ∈ g.reads, v i < 256^base i) :
    Sized (witness v gs) (scratch base gs) := by
  have bounded := basis_reads cap
  change Sized ((basis gs).flatMap (aux v)) ((basis gs).flatMap (block base))
  generalize basis gs = effective at bounded ⊢
  induction effective with
  | nil => exact empty
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bounded
    exact append (gate g head) (ih tail)

def Honest (p : Plan) (base : Nat → Nat) :=
  ∀ {inputs xs}, prepare p inputs = some xs → check p inputs = true →
    ∀ i, values xs i < 2^(8*base i)

-- Preserve the source prefix. Append the two constants exactly when
-- the reduced basis needs scratch. The scope premise concerns original gates
-- before new slot addresses have been assigned.
theorem honest (bounds : Honest p base)
    (scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length)
    (positive : 0 < p.width) :
    Honest (compile p) (bytes p base) := by
  intro full ys ready checked
  have expanded := Compare.recover_expansion scope positive checked
  obtain ⟨xs,source,_,ok,same⟩ := expand_iff.mp expanded
  have binding := (prepare_iff.mp source).1
  have exacts := (prepare_iff.mp ready).1
  rw [same] at exacts
  have eq := exacts.unique (compiled_binding binding (witness_length _ _))
  have bound (i : Nat) : values xs i < 256^base i := by
    rw [show 256 = 2^8 from rfl,← Nat.pow_mul]
    exact bounds source ok i
  have before : Sized xs ((List.range p.slots.length).map base) := by
    refine ⟨by simp [binding.width],?_⟩
    intro i
    by_cases live : i < p.slots.length
    · simpa [values,live] using bound i
    · have past : xs.length ≤ i := by rw [binding.width]; omega
      simp [values,List.getElem?_eq_none past,Nat.pow_pos]
  have after := emitted (v:=values xs) (base:=base) p.gates (fun _ _ i _ => bound i)
  have all : Sized ys (table p base) := by
    rw [eq,extended,table,scratch_length]
    apply append before
    unfold constants
    split
    · exact after
    · exact push (by decide) (push (by decide) after)
  intro i
  rw [Nat.pow_mul]
  exact all.2 i

@[macro_inline] def compiled (p : Plan) := bytes p (HonestWidths.bytes p)

theorem decoded {src} (parsed : TextRecord.decodePlan src = some p) :
    Honest (compile p) (compiled p) := by
  obtain ⟨_,width,lo,_⟩ := TextRecord.decoded_layout parsed
  exact honest (p:=p) (base:=HonestWidths.bytes p)
    (fun ready valid => HonestWidths.honest ready valid) (TextRecord.decoded_scope parsed) (by omega)

theorem fits_bytes {src inputs xs} (parsed : TextRecord.decodePlan src = some p)
    (ready : prepare (compile p) inputs = some xs)
    (checked : check (compile p) inputs = true) (i : Nat) :
    values xs i < 256^compiled p i := by
  have cap := decoded parsed ready checked i
  rw [Nat.pow_mul] at cap
  exact cap

-- This upper bound is public and does not depend on an assignment.
theorem capped {n : Nat} (positive : 0 < n) (small : ∀ i, base i ≤ n) (p : Plan) (i : Nat) :
    bytes p base i ≤ n := by
  have all (b) (mem : b ∈ table p base) : b ≤ n := by
    rcases List.mem_append.mp mem with src|aux
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp src
      exact small j
    rcases List.mem_append.mp aux with fixed|more
    · unfold constants at fixed
      split at fixed <;> simp at fixed
      rcases fixed with rfl|rfl <;> omega
    obtain ⟨g,_,inBlock⟩ := List.mem_flatMap.mp more
    cases g <;> simp [block] at inBlock
    all_goals grind [Nat.max_le]
  simp only [bytes,List.getElem?_toArray]
  cases hit : (table p base)[i]? with
  | some b => exact all _ (List.mem_of_getElem? hit)
  | none => exact Nat.zero_le _

@[macro_inline] def capacity (p : Plan) : Nat → Nat :=
  let widths := compiled p
  fun i => 8 * widths i

@[macro_inline] def allow (p : Plan) := AffineWidth.policy (compile p) (capacity p)

theorem fits_width (positive : 0 < p.width) (aligned : 8 ∣ p.width) (i : Nat) :
    8 * compiled p i ≤ (compile p).width := by
  have small := capped (n:=(p.width + 7)/8) (by omega) (HonestWidths.capped p) p i
  change 8 * bytes p (HonestWidths.bytes p) i ≤ p.width
  omega

open RetainedRecord (Valid Profile encodeFor reconstructWith roundtripWith compiledWith priorWith)

def profile (p : Plan) : Profile (compile p) where
  allow := allow p
  bytes := compiled p
  fit ring :=
    have lo : 16 ≤ p.width := ring.1
    have step : p.width % 16 = 0 := ring.2.2.1
    fits_width (by omega) (by omega)
  safe _ := rfl

variable {full xs : List Nat} {b : Encoding.Bytes}

-- Only the forward packing direction uses the bounds learned from
-- the original equations.
theorem roundtrip (ok : Valid p)
    (ready : prepare (compile p) full = some xs) (pass : check (compile p) full = true) :
    reconstructWith (compile p) (profile p)
      (encodeFor (compile p) (allow p) (compiled p) (values xs)) = some (full,xs) := by
  apply roundtripWith ok.compile ready ((AffinePartition.check_iff (allow p) ready).mp pass).1
  intro i _
  have small := honest (base:=HonestWidths.bytes p)
    (fun prep yes => HonestWidths.honest prep yes) ok.2.2.2.2
    (by have := ok.1; omega) ready pass i
  rw [Nat.pow_mul] at small
  exact small

/-- On supplied bytes, replay and the remaining equations together
    characterize an accepted source record and the unique scratch.
    Replay alone need not establish any source comparison. -/
theorem accepted_iff (ok : Valid p) :
    let orig := full.take (p.slots.count none)
    reconstructWith (compile p) (profile p) b = some (full,xs) ∧
        Accept (AffinePartition.residuals (compile p) (allow p)) (values xs) ↔
      ∃ ys, prepare p orig = some ys ∧ check p orig = true ∧
        full = orig ++ witness (values ys) p.gates ∧
        xs = extended p ys (witness (values ys) p.gates) ∧
        encodeFor (compile p) (allow p) (compiled p) (values xs) = b := by
  intro orig
  constructor
  · rintro ⟨read,tested⟩
    obtain ⟨_,ready,packed,_⟩ := priorWith read
    obtain ⟨prepared,_,iff⟩ := compiledWith ok read
    obtain ⟨checked,extra⟩ := iff.mp tested
    have eq : full = orig ++ witness (values (xs.take p.slots.length)) p.gates := by
      rw [← extra]; exact (List.take_append_drop ..).symm
    have bind := (prepare_iff.mp ready).1
    rw [eq] at bind
    exact ⟨_,prepared,checked,eq,
      bind.unique (compiled_binding (prepare_iff.mp prepared).1 (witness_length ..)),packed⟩
  · rintro ⟨ys,prepared,checked,eq,same,rfl⟩
    have positive : 0 < p.width := Nat.lt_of_lt_of_le (by decide) ok.1
    have ready : prepare (compile p) full = some xs := by
      rw [eq,same]
      exact prepare_iff.mpr ⟨compiled_binding (prepare_iff.mp prepared).1 (witness_length ..),
        range prepared positive⟩
    have pass : check (compile p) full = true := by
      rw [eq]
      exact (compile_iff prepared positive _).mpr ⟨checked,rfl⟩
    exact ⟨roundtrip ok ready pass,((AffinePartition.check_iff _ ready).mp pass).2⟩

-- Count retained variables in declaration order. Literal and omitted
-- positions are still present in the table but occupy no payload bytes.
private def retained (p : Plan) (allowed : Nat → Bool) (width : Nat → Nat) :=
  (RetainedRecord.idsFor p allowed).map fun i => (i,width i)

private def triangle := Lowering.compile (Triangle.program 256)

#guard
  let p := triangle
  let ring := compile p
  let small := retained ring (allow p) (compiled p)
  let plain := retained ring (HonestWidths.allow ring) (HonestWidths.bytes ring)
  check ring [7,24,625,49,576,625,6,17,23,0,17,16] &&
    (AffinePartition.definitions ring (allow p)).map AffineTape.Def.z == [0,1,5,8] &&
    small == [(6,2),(7,2),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1)] &&
    (small.map Prod.snd).sum == 10 && (plain.map Prod.snd).sum == 10

-- A 10-byte encoding of the checked triangle. A different 10-byte
-- input is still decodable even though x = 256 exceeds its honest
-- one-byte cap. The residual equations reject it.
#guard Id.run do
  let p := triangle
  let ring := compile p
  let input := [7,24,625,49,576,625,6,17,23,0,17,16]
  let some words := prepare ring input | return false
  let bs := encodeFor ring (allow p) (compiled p) (values words)
  let read := reconstructWith ring (profile p)
  let some (bad,other) := read (List.replicate 10 255) | return false
  return bs == [49,0,64,2,6,17,23,0,17,16] && read bs == some (input,words) &&
    (read bs.tail).isNone && (read (0::bs)).isNone &&
    values other 0 == 256 && !check ring bad &&
    !(AffinePartition.residuals ring (allow p)).all (test (values other))

-- The reversed repetition shares one five-cell block. Its second
-- directed slack has the smaller width even when it is nonzero.
#guard
  let p : Plan := ⟨256,[none,none,some 200,some 300],
    [.ne 0 1,.le 0 2,.ne 1 0,.le 1 3]⟩
  let r := compile p
  table p (HonestWidths.bytes p) == [1,2,1,2,0,1,2,1,2,2,2,1,2] &&
    check r [7,300,293,0,300,293,292,193,0] &&
    check r [200,1,0,199,200,199,198,0,299] &&
    !check r [7,300,293,1,300,293,292,193,0]

-- Strict plus weak order shares two slacks. Opposing weak orders
-- require equality and consume none.
#guard
  let gs := [Gate.ne 1 0,.le 0 1,.le 1 2,.le 2 1,.lt 0 1]
  basis gs == [.lt 0 1,.eq 1 2] && scratch (fun i => i+1) gs == [2,2]

#print axioms roundtrip
#print axioms accepted_iff
#print axioms old
#print axioms size
#print axioms honest
#print axioms decoded
#print axioms fits_bytes
#print axioms capped
#print axioms fits_width
end No.CompareWidths
