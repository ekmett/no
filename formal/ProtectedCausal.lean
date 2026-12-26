import GoldAvailable
import ProtectedPrivacy
import SaltedOracle

/- Choose the three prior words, early free cells, and masks before
   reading any occupied label. Late draws can use the selected field
   but have no argument for an outside point or for a label. -/
namespace No.ProtectedCausal
open ProtectedPrefix
open ProtectedSetup (Limits Chosen script)
open ProtectedPrivacy (run)
open SaltedBatch (Tag Site Salts Word Parents Key)
open SaltedMerkle (Tree)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open Encoding (Bytes)
open ProtectedSelection (PriorDraw bitsRow traceRow auxRow labelRoot)
open GoldEnvelope (geometry)
noncomputable section
set_option exponentiation.threshold 520

abbrev base (P : Record.Plan) := ProtectedBatch.schedule (height P) (gold P)
def rank (a : Site) := a.1.stage

abbrev NativeMask (P : Record.Plan) (sel : Selection) :=
  let d := layout P
  MaskedView.Space (d.late sel).n
    (CausalFri.extension (d.late sel).n (generator sel (d.used sel)) (d.shift sel))

abbrev EarlyMask (P : Record.Plan) :=
  let w := EarlyMasked.width (GoldSample.bytes P 1) 2048
  MaskedView.Space (2^EarlyGeometry.depth w)
    ((EarlyRows.points Goldilocks.encoding w).map GoldCubic.embed)

structure Tape (P : Record.Plan) where
  bs : List LateMask.Coin
  raw : bs ∈ LateMask.raw 3
  prior : PriorDraw P 2048
  reserve : (sel : Selection) → ((layout P).late sel).Coins
  lateMask : (sel : Selection) → NativeMask P sel
  earlyMask : EarlyMask P

variable {P : Record.Plan} {sel : Selection} {u : Field sel}

namespace Tape
variable (t : Tape P) (p : Prefix) (lim : Limits P) (ok : Chosen P sel u)

def input : (script lim ok).Input :=
  (t.reserve sel,t.bs,t.lateMask sel,t.prior,t.earlyMask)

theorem three : t.bs.length = 3 := LateMask.draw_length t.raw

theorem member :
    let a := run p lim ok
    t.input lim ok ∈ a.c.p.inputs a.c.rand (LateMask.raw 3) := by
  let q := script lim ok
  have reserve : t.reserve sel ∈ q.draws :=
    (FrameView.reserves_uniform q.late.s q.late.layout.valid rfl).2 _
  have mask : t.lateMask sel ∈ q.vectors :=
    (MaskSampler.exact_space sel.field q.late.cosets.domain).2.2 _
  exact List.mem_flatMap.mpr ⟨_,reserve,List.mem_flatMap.mpr ⟨_,t.raw,
    List.mem_flatMap.mpr ⟨_,mask,List.mem_flatMap.mpr ⟨_,(ProtectedRandom.draws q).full t.prior,
      List.mem_map.mpr ⟨_,(ProtectedRandom.draws q).all t.earlyMask,rfl⟩⟩⟩⟩⟩
end Tape

variable (p : Prefix) (lim : Limits P) (nonce : p.nonce.length = 32)
    (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (tape : Tape P) (node : Parents)

-- Before any selection, the bit header has only fixed Goldilocks
-- parameters. In both native trees the selected modulus is part of
-- the key, not just an input to a later verification condition.
private def bits (i : Nat) : Bytes :=
  let h := GoldMerkle.early.format (gold P+2)
    (Nat.le_trans (Nat.add_le_add_right (GoldEnvelope.depth_bounds lim).2 2) (by decide))
  h.header ++ bitsRow r Goldilocks.encoding 2048 tape.bs tape.prior ((layout P).earlyPoint i)

private theorem reserve_pos (P : Record.Plan) (sel : Selection) :
    0 < ((layout P).late sel).reserve.length := by
  rw [(ProtectedDraws.Profile.sizes P sel).2]
  exact Nat.lt_of_lt_of_le (by decide) (GoldRequest.spares_spec P).1

private def native (b : Word) (a : Site) : Bytes :=
  match field p P b with
  | none => []
  | some sel =>
    let d := layout P
    let shape := geometry p sel nonce lim
    let sc := ProtectedSetup.schedule_specification lim sel
    let x := d.latePoint sel a.2
    if a.1.purpose = 0 then
      shape.header .trace ++ traceRow r sel (d.late sel) (d.b sel) sc.1 sc.2 tape.bs
        (tape.reserve sel) x
    else
      shape.header .aux ++ auxRow sel (d.late sel) (TwoCoset.scale sel (d.used sel) (d.shift sel))
        sc.1 (reserve_pos P sel) (tape.reserve sel) (tape.lateMask sel).val x

private def last (b tr aux : Word) (a : Site) : Bytes :=
  match field p P b with
  | none => []
  | some sel =>
    match got : outside p P sel b tr aux with
    | none => []
    | some _ =>
      let ok := ProtectedSetup.accepted p got
      let t : Tree := if a.1.purpose = 0 then .helper else .mask
      (geometry p sel nonce lim).header t ++ (run p lim ok).rows r valid (tape.input lim ok) a

-- Unreached rows after an abort are filled by a fixed dummy value.
-- This totalizes the swap without advancing the public protocol.
private def stages (P : Record.Plan) (node : Parents)
    (first : Nat → Bytes) (native : Word → Site → Bytes)
    (last : Word → Word → Word → Site → Bytes) (labels : Salts) (a : Site) : Bytes :=
  let root := labelRoot (base P) labels node
  match a.1.stage with
  | 0 => first a.2
  | 1 => native (root Tree.bits.tag) a
  | _ => last (root Tree.bits.tag) (root Tree.trace.tag) (root Tree.aux.tag) a

private theorem staged (first : Nat → Bytes) (n : Word → Site → Bytes)
    (f : Word → Word → Word → Site → Bytes) :
    SaltedOracle.Causal (base P) rank (stages P node first n f) := by
  intro a _ x y earlier
  have same (t : Tag) (mem : t ∈ (base P).trees) (lt : t.stage < a.1.stage) :
      labelRoot (base P) x node t = labelRoot (base P) y node t :=
    ProtectedSelection.root_eq node t (fun i hi => earlier (t,i) ⟨mem,hi⟩ lt)
  have bit : Tree.bits.tag ∈ (base P).trees :=
    (by change Tree.bits.tag ∈ ProtectedBatch.tags; decide)
  have tr : Tree.trace.tag ∈ (base P).trees :=
    (by change Tree.trace.tag ∈ ProtectedBatch.tags; decide)
  have aux : Tree.aux.tag ∈ (base P).trees :=
    (by change Tree.aux.tag ∈ ProtectedBatch.tags; decide)
  rcases a with ⟨⟨_|(_|k),purpose⟩,i⟩
  · rfl
  · exact congrArg (fun b => n b (⟨1,purpose⟩,i))
      (same _ bit (by decide : 0 < 1))
  · exact congrArg (fun f => f (⟨k+2,purpose⟩,i))
      (congr (congr (congrArg f
        (same _ bit (Nat.zero_lt_succ _))) (same _ tr (Nat.succ_lt_succ (Nat.zero_lt_succ _))))
        (same _ aux (Nat.succ_lt_succ (Nat.zero_lt_succ _))))

def rows := stages P node (bits lim r tape) (native p lim nonce r tape) (last p lim nonce r valid tape)

-- The staged payloads depend on the public suite only through the
-- two selectors. Failure can activate the dummy rows on either side.
theorem congruent (full : NativeFri.Suite)
    (first : ∀ b, field {p with hash := full} P b = field p P b)
    (second : ∀ s b x y, outside {p with hash := full} P s b x y = outside p P s b x y) :
    rows {p with hash := full} lim nonce r valid tape node =
      rows p lim nonce r valid tape node := by
  let q := {p with hash := full}
  have same : native q lim nonce r tape = native p lim nonce r tape := by
    funext b a
    rw [native,native,first]
    split <;> rfl
  have later : last q lim nonce r valid tape = last p lim nonce r valid tape := by
    funext b tr aux a
    unfold last
    rw [first]
    split
    · rfl
    · rename_i s _
      have eq := second s b tr aux
      split <;> symm <;> split
      · rfl
      · rename_i hv u hu; exact (Option.noConfusion (hv.symm.trans (eq.trans hu)))
      · rename_i u hv hu; exact (Option.noConfusion (hv.symm.trans (eq.trans hu)))
      · rename_i v hv u hu
        cases Option.some.inj (hv.symm.trans (eq.trans hu))
        rfl
  unfold rows
  rw [same,later]

theorem causal : SaltedOracle.Causal (base P) rank (rows p lim nonce r valid tape node) :=
  staged node _ _ _

private theorem later {b tr aux : Word} (ok : Chosen P sel u)
    (chosen : field p P b = some sel) (point : outside p P sel b tr aux = some u)
    (a : Site) :
    last p lim nonce r valid tape b tr aux a =
      (geometry p sel nonce lim).header (if a.1.purpose = 0 then .helper else .mask) ++
      (run p lim ok).rows r valid (tape.input lim ok) a := by
  unfold last
  rw [chosen]
  dsimp only
  split
  · rename_i bad; rw [bad] at point; contradiction
  · rename_i u' drawn
    cases Option.some.inj (drawn.symm.trans point)
    rfl

-- Field selection fixes both rows before the outside-point draw.
theorem selectedNative (labels : Salts) (ok : Chosen P sel u)
    (chosen : field p P (((base P).roots labels node)[0]?.getD 0) = some sel)
    (t : Tree) (nativeStage : t.tag.stage = 1) (i : Nat) :
    rows p lim nonce r valid tape node labels (t.tag,i) =
      (geometry p sel nonce lim).header t ++
      (run p lim ok).rows r valid (tape.input lim ok) (t.tag,i) := by
  let root := labelRoot (base P) labels node
  change field p P (root Tree.bits.tag) = some sel at chosen
  cases t with
  | bits | helper | mask => contradiction
  | trace =>
    rw [Tree.tag,(run p lim ok).trace r valid _ i]
    change native p lim nonce r tape (root Tree.bits.tag) (Tree.trace.tag,i) = _
    rw [native,chosen]
    rfl
  | aux =>
    rw [Tree.tag,(run p lim ok).aux r valid _ i]
    change native p lim nonce r tape (root Tree.bits.tag) (Tree.aux.tag,i) = _
    rw [native,chosen]
    rfl

theorem selected (labels : Salts) (ok : Chosen P sel u)
    (chosen : field p P (((base P).roots labels node)[0]?.getD 0) = some sel)
    (point : outside p P sel (((base P).roots labels node)[0]?.getD 0)
      (((base P).roots labels node)[1]?.getD 0)
      (((base P).roots labels node)[2]?.getD 0) = some u) (t : Tree) (i : Nat) :
    rows p lim nonce r valid tape node labels (t.tag,i) =
      (geometry p sel nonce lim).header t ++
      (run p lim ok).rows r valid (tape.input lim ok) (t.tag,i) := by
  let root := labelRoot (base P) labels node
  change field p P (root Tree.bits.tag) = some sel at chosen
  change outside p P sel (root Tree.bits.tag) (root Tree.trace.tag) (root Tree.aux.tag) =
    some u at point
  cases t with
  | bits =>
    rw [Tree.tag,(run p lim ok).bits r valid _ (tape.member p lim ok) i]
    rfl
  | trace => exact selectedNative p lim nonce r valid tape node labels ok chosen .trace rfl i
  | aux => exact selectedNative p lim nonce r valid tape node labels ok chosen .aux rfl i
  | helper => exact later p lim nonce r valid tape ok chosen point (Tree.helper.tag,i)
  | mask => exact later p lim nonce r valid tape ok chosen point (Tree.mask.tag,i)

-- The zero reserve and mask choices witness inhabitance even
-- before any public field or outside point has been selected.
theorem available (P : Record.Plan) : Nonempty (Tape P) := by
  have size : 0 < (LateMask.raw 3).length := by
    rw [LateMask.raw_size]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  obtain ⟨bs,mem⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp size)
  exact ⟨bs,mem,fun _ _ => 0,fun _ _ => 0,
    fun _ => ⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩,
    ⟨fun _ => 0,⟨_,Polynomial.const _ 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩⟩

-- Pair the exact relabeling with the arithmetic guarantees for
-- every admissible canonical branch of this same checked record.
theorem joint (checked : Record.check (Compare.compile P) r.inputs = true)
    (support : List Key) (salts : Salts) (nd : support.Nodup)
    (covers : SaltedOracle.Covers (base P) support salts (rows p lim nonce r valid tape node)) :
    let w := rows p lim nonce r valid tape node
    let all := SaltedOracle.population (base P) support
    ((all.map fun t =>
      (t.1,(base P).real ⟨salts,t.1,t.2,node⟩ (w t.1) salts)).Perm
      (all.map fun t => (SaltedOracle.induced (base P) rank salts w t.2,t.2))) ∧
    ∀ sel u (ok : Chosen P sel u),
      let a := (run p lim ok).c
      (script lim ok).Represents r (a.data r) ∧
      (script lim ok).Honest r tape.bs (a.witness r valid tape.bs) := by
  exact ⟨SaltedOracle.joint _ _ _ _ _ _ nd covers (causal p lim nonce r valid tape node),
    fun _ _ ok => ⟨(run p lim ok).c.represents r checked,
      (run p lim ok).c.honest r valid tape.three⟩⟩

open Encoding (little little_length)
open ProtectedWire.Shape (payloadBytes)

private theorem goldHeader {A : Type} (c : GoldMerkle.Code A) (d : Nat) (le : d ≤ 32) :
    (c.format d le).header.length = 45 := by
  simp only [GoldMerkle.Code.format,List.length_append,little_length]
  rfl

private theorem fixedHeader (q h w : Nat) :
    (MerklePrefix.nativeHeader q h w).length = 64 := by
  simp only [MerklePrefix.nativeHeader,List.length_append,little_length]
  rfl

private theorem bits_width (i : Nat) : (bits lim r tape i).length ≤ 261 := by
  have w (x) : (GoldMerkle.early.emit x).length = 64 := by
    simp only [GoldMerkle.Code.emit,GoldMerkle.Code.repr,Encoding.cells,List.length_flatMap,
      Encoding.two_bytes,little_length,List.map_const',
      List.sum_replicate_nat,List.length_map,List.length_ofFn]
    rfl
  simp only [bits,List.length_append,goldHeader,bitsRow,w]
  decide

private theorem native_width (b : Word) (a : Site) :
    (native p lim nonce r tape b a).length ≤ 261 := by
  have w {q : PrimeField.Modulus} (x : GoldRotatedLate.Aux q) :
      (GoldRotatedLate.auxBytes x).length = 128 := by
    let emit := fun y => little 32 (PrimeField.val q y)
    change (emit x.1 ++ [x.2 .x,x.2 .y,x.2 .z].flatMap emit).length = 128
    simp [emit,little_length]
  unfold native
  split
  · decide
  · dsimp only
    split
    · simp [traceRow,BatchBytes.rowBytes,ProtectedWire.Shape.header,fixedHeader,little_length]
    · simp [auxRow,ProtectedWire.Shape.header,fixedHeader,w]

private theorem last_width (b tr aux : Word) (t : Tree) (i : Nat) :
    (last p lim nonce r valid tape b tr aux (t.tag,i)).length ≤ 261 := by
  unfold last
  split
  · decide
  · split
    · decide
    · rename_i _ got
      let ok := ProtectedSetup.accepted p got
      let c := (run p lim ok).c
      have len (a : Tree) : ((run p lim ok).rows r valid (tape.input lim ok) (a.tag,i)).length =
          payloadBytes a :=
        (geometry p _ nonce lim).payload_size c.p _ _ (c.witness r valid) (c.data r)
          (tape.input lim ok) a i
      dsimp only
      rw [List.length_append,len]
      have bound : payloadBytes t ≤ 216 := by cases t <;> decide
      split <;> simp only [ProtectedWire.Shape.header,goldHeader] <;> omega

-- Cover all typed leaf payloads including dummy values on aborted
-- branches. 261 bytes is the 45-byte Gold header plus 27 base cells.
theorem width (labels : Salts) (a : Site) (live : (base P).live a) :
    (rows p lim nonce r valid tape node labels a).length ≤ 261 := by
  rcases a with ⟨tag,i⟩
  have inOrder : tag ∈ ProtectedWire.order.map Tree.tag := live.1
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp inOrder
  let root := labelRoot (base P) labels node
  cases t with
  | bits => exact bits_width lim r tape i
  | trace => exact native_width p lim nonce r tape (root Tree.bits.tag) (Tree.trace.tag,i)
  | aux => exact native_width p lim nonce r tape (root Tree.bits.tag) (Tree.aux.tag,i)
  | helper =>
    exact last_width p lim nonce r valid tape (root Tree.bits.tag)
      (root Tree.trace.tag) (root Tree.aux.tag) .helper i
  | mask =>
    exact last_width p lim nonce r valid tape (root Tree.bits.tag)
      (root Tree.trace.tag) (root Tree.aux.tag) .mask i

-- The manifest may be fixed before any record or oracle answers
-- are chosen. Extra observer queries can be included at this point.
theorem manifest (P : Record.Plan) (extra : List Key) :
    ∃ ks : List Key, ks.Nodup ∧ extra ⊆ ks ∧
    ∀ (p : Prefix) (lim : Limits P) (nonce : p.nonce.length = 32)
      (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
      (tape : Tape P) (node : Parents) (salts : Salts),
      SaltedOracle.Covers (base P) ks salts (rows p lim nonce r valid tape node) := by
  classical
  let keys := (base P).sites.flatMap fun a =>
    (List.range (2^256)).flatMap fun u => (List.range 262).flatMap fun n =>
      (List.range (256^n)).map fun v => Key.mk a (Fin.ofNat (2^256) u) (little n v)
  refine ⟨(extra ++ keys).eraseDups,Permutation.nodup_eraseDups _,
    fun _ h => Permutation.mem_eraseDups.mpr (List.mem_append_left _ h),?_⟩
  intro p lim nonce r valid tape node salts labels a live
  refine Permutation.mem_eraseDups.mpr (List.mem_append_right _ ?_)
  have here : a ∈ (base P).sites := List.mem_flatMap.mpr ⟨_,live.1,
    List.mem_map.mpr ⟨_,List.mem_range.mpr live.2,rfl⟩⟩
  let row := rows p lim nonce r valid tape node labels a
  have len : row.length < 262 := Nat.lt_succ_of_le (width p lim nonce r valid tape node labels a live)
  refine List.mem_flatMap.mpr ⟨a,here,List.mem_flatMap.mpr ⟨(salts a).val,
    List.mem_range.mpr (salts a).isLt,List.mem_flatMap.mpr ⟨_,List.mem_range.mpr len,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Encoding.decode_lt row),?_⟩⟩⟩⟩
  rw [Encoding.little_decode]
  have same : Fin.ofNat (2^256) (salts a).val = salts a := Fin.ext (Nat.mod_eq_of_lt (salts a).isLt)
  rw [same]
  rfl

#print axioms congruent
#print axioms available
#print axioms causal
#print axioms selected
#print axioms joint
#print axioms manifest
end
end No.ProtectedCausal
