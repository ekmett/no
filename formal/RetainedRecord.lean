import HonestWidths
import ExactSweep
import PlanLayout
import Encoding
import WireOpening
import ChangeCount

/- A mathematical payload for the public width policy. Positions are
   the original variable slots, minus the admitted affine destinations.
   This is independent of a field, commitment and evidence format. -/
namespace No.RetainedRecord
open Record Encoding AffineTape
open AffineWidth (allow omitted remaining)

def Valid (p : Plan) :=
  16 ≤ p.width ∧ p.width ≤ 512 ∧ p.width % 16 = 0 ∧
  (∀ s ∈ p.slots, s.getD 0 < 2^p.width) ∧
  ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length

instance (p : Plan) : Decidable (Valid p) := by unfold Valid; infer_instance

variable {p : Plan} {ins xs seed data : List Nat} {b : Bytes} {i n : Nat}

theorem valid {src : String} (decoded : TextRecord.decodePlan src = some p) : Valid p := by
  obtain ⟨n,width,lo,hi,_⟩ := TextRecord.decoded_layout decoded
  refine ⟨by omega,by omega,by omega,?_,TextRecord.decoded_scope decoded⟩
  rintro (_|v) h
  · exact Nat.two_pow_pos _
  · exact TextRecord.decoded_literal decoded v h

def slots (p : Plan) := Boundary.mask p.slots (omitted p)

def indices (ss : Slots) :=
  (List.range ss.length).filter fun i => ss[i]? == some none

-- Scan the mask once. The output contains only the unpinned positions,
-- in the same order as the filtered range.
private def indicesTR (ss : Slots) := go ss 0 [] where
  go : Slots → Nat → List Nat → List Nat
    | [],_,acc => acc.reverse
    | none::rest,i,acc => go rest (i+1) (i::acc)
    | some _::rest,i,acc => go rest (i+1) acc

@[csimp] private theorem indices_eq : indices = indicesTR := by
  funext ss
  have go (xs i acc) : indicesTR.go xs i acc = acc.reverse ++ (indices xs).map (i+·) := by
    induction xs generalizing i acc with
    | nil => simp [indicesTR.go,indices]
    | cons x xs ih =>
      cases x <;> simp [indicesTR.go,ih,indices,List.range_succ_eq_map,List.filter_map,
        List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
  simpa [indicesTR] using (go ss 0 []).symm

#print axioms indices_eq

def ids (p : Plan) := indices (slots p)
def size (p : Plan) := (ids p).length * (p.width/8)
def encode (p : Plan) (xs : List Nat) :=
  (Boundary.collect (slots p) xs).flatMap (little (p.width/8))

theorem mask_index_iff {ss : Slots} {ds : List Def} :
    i ∈ indices (Boundary.mask ss ds) ↔ ss[i]? = some none ∧ i ∉ ds.map Def.z := by
  simp only [indices,List.mem_filter,List.mem_range,beq_iff_eq,
    Boundary.mask,List.length_mapIdx,List.getElem?_mapIdx]
  by_cases here : i < ss.length
  · rw [List.getElem?_eq_getElem here]
    by_cases hit : i ∈ ds.map Def.z <;> simp [here,hit,-List.mem_map]
  · simp [here]

theorem index_iff : i ∈ ids p ↔ p.slots[i]? = some none ∧ i ∉ (omitted p).map Def.z :=
  mask_index_iff

-- In particular every non-affine product cut gets a word, regardless
-- of the validity of the equation producing that cut.
theorem cut (hit : i ∈ Boundary.cutOrder p) : i ∈ ids p := by
  obtain ⟨hidden,kept⟩ := (Boundary.mem_cutOrder p i).mp hit
  exact index_iff.mpr ⟨Boundary.private_slot .opening p i hidden,fun h =>
    kept (((AffinePartition.sublist p (allow p)).map Def.z).subset h)⟩

theorem counts (ss : Slots) : (indices ss).length = ss.count none := by
  induction ss with
  | nil => simp [indices]
  | cons s ss ih =>
    unfold indices at *
    cases s <;> simp [List.range_succ_eq_map,List.filter_map,Function.comp_def,ih]

theorem collected (ss : Slots) (len : xs.length = ss.length) :
    Boundary.collect ss xs = (indices ss).map (values xs) := by
  induction ss generalizing xs with
  | nil => cases xs <;> simp_all [indices,Boundary.collect]
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      specialize ih (Nat.succ.inj len)
      unfold indices at *
      cases s <;> simp [List.range_succ_eq_map,List.filter_map,Function.comp_def,
        Boundary.collect,ih,List.map_map,values]

theorem layout (len : xs.length = p.slots.length) :
    encode p xs = (ids p).flatMap (fun i => little (p.width/8) (values xs i)) ∧
    (encode p xs).length = size p := by
  have eq := collected (slots p) (xs:=xs) (by simpa [slots,Boundary.mask] using len)
  rw [encode,eq,List.flatMap_map]
  exact ⟨rfl,by simp [List.length_flatMap,little_length,List.map_const',List.sum_replicate_nat,size,ids]⟩

-- A profile is chosen from public information before the payload.
-- The decision to omit a gate must use its actual byte capacities.
structure Profile (p : Plan) where
  allow : Nat → Bool
  bytes : Nat → Nat
  fit : Valid p → ∀ i, 8 * bytes i ≤ p.width
  safe : Valid p → allow = AffineWidth.policy p (fun i => 8 * bytes i)

def Profile.full (p : Plan) : Profile p where
  allow := AffineWidth.allow p
  bytes := fun _ => p.width / 8
  fit _ _ := by omega
  safe ok := by
    have eq : 8*(p.width/8) = p.width := by have := ok.2.2.1; omega
    rw [eq]; rfl

def Profile.honest (p : Plan) : Profile p where
  allow := HonestWidths.allow p
  bytes := HonestWidths.bytes p
  fit ok := HonestWidths.fits (by have := ok.2.2.1; omega)
  safe _ := rfl

def idsFor (p : Plan) (allow : Nat → Bool) :=
  indices (Boundary.mask p.slots (AffinePartition.definitions p allow))

def encodeFor (p : Plan) (allow : Nat → Bool) (size : Nat → Nat) (v : Values) :=
  (idsFor p allow).flatMap fun i => little (size i) (v i)

def Fits (p : Plan) (allow : Nat → Bool) (size : Nat → Nat) (v : Values) :=
  ∀ i ∈ idsFor p allow, v i < 256^(size i)

def widths (p : Plan) (c : Profile p) := (idsFor p c.allow).map c.bytes

theorem encode_size (c : Profile p) (v : Values) :
    (encodeFor p c.allow c.bytes v).length = (widths p c).sum := by
  simp [encodeFor,widths,List.length_flatMap,little_length]

variable {c : Profile p}

-- Walk the length list, not the bytes. A zero-width variable occupies
-- its own slot and consumes no bytes. Its only permitted value is zero.
def unpackWidths : List Nat → Bytes → List Nat
  | [], _ => []
  | n::ns, bs => decode (bs.take n) :: unpackWidths ns (bs.drop n)

def unpack (n k : Nat) := unpackWidths (List.replicate k n)

private theorem count_words (ns : List Nat) (b : Bytes) :
    (unpackWidths ns b).length = ns.length := by
  induction ns generalizing b <;> simp_all [unpackWidths]

private theorem slices {is : List Nat} {size : Nat → Nat} {v : Values}
    (len : b.length = (is.map size).sum)
    (same : unpackWidths (is.map size) b = is.map v) :
    (∀ i ∈ is, v i < 256^(size i)) ∧
      (is.flatMap fun i => little (size i) (v i)) = b := by
  induction is generalizing b with
  | nil =>
    have empty : b = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    simp [empty]
  | cons i is ih =>
    rw [List.map_cons,List.sum_cons] at len
    rw [List.map_cons,unpackWidths,List.map_cons,List.cons.injEq] at same
    obtain ⟨rest,repack⟩ := ih (by rw [List.length_drop]; omega) same.2
    have width : (b.take (size i)).length = size i := by rw [List.length_take]; omega
    have low := Encoding.decode_lt (b.take (size i))
    have first := Encoding.little_decode (b.take (size i))
    rw [width,same.1] at low first
    exact ⟨List.forall_mem_cons.mpr ⟨low,rest⟩,by rw [List.flatMap_cons,first,repack,List.take_append_drop]⟩

private theorem unpack_eq {is : List Nat} {size : Nat → Nat} {v : Values}
    (fit : ∀ i ∈ is, v i < 256^size i) :
    unpackWidths (is.map size) (is.flatMap fun i => little (size i) (v i)) = is.map v := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨low,rest⟩ := List.forall_mem_cons.mp fit
    let tail := is.flatMap fun j => little (size j) (v j)
    have first := List.take_left (l₁:=little (size i) (v i)) (l₂:=tail)
    have more := List.drop_left (l₁:=little (size i) (v i)) (l₂:=tail)
    rw [little_length] at first more
    rw [List.map_cons,List.flatMap_cons,unpackWidths,first,more,Encoding.roundtrip low,
      List.map_cons,ih rest]

private theorem fill_total {ss : Slots} (len : data.length = ss.count none) :
    ∃ seed, Binds ss data seed := by
  induction ss generalizing data with
  | nil =>
    have empty : data = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst data
    exact ⟨[],.nil⟩
  | cons s ss ih =>
    cases s with
    | some k =>
      obtain ⟨xs,h⟩ := ih (by simpa using len : data.length = ss.count none)
      exact ⟨_,.constant h⟩
    | none =>
      cases data with
      | nil => simp at len
      | cons x xs =>
        obtain ⟨ys,h⟩ := ih (by simpa using len : xs.length = ss.count none)
        exact ⟨_,.variableSlot h⟩

def positions (p : Plan) (c : Profile p) :=
  Boundary.mask p.slots (AffinePartition.definitions p c.allow)

private theorem collect_binds {ss : Slots} (bound : Binds ss ins xs) :
    Boundary.collect ss xs = ins := by induction bound <;> simp_all [Boundary.collect]

private theorem seed_size (ok : Valid p) (init : Binds (positions p c) data seed)
    (fit : Fits p c.allow c.bytes (values seed)) :
    AffineWidth.Sized p (fun i => 8 * c.bytes i) (values seed) := by
  constructor
  · intro i k slot
    have free : i ∉ (AffinePartition.definitions p c.allow).map Def.z := by
      intro hit
      rw [AffinePartition.private_slot p c.allow _ hit] at slot
      simp at slot
    have eq : (positions p c)[i]? = p.slots[i]? := by
      simp [positions,Boundary.mask,free,-List.mem_map]
    have bound := ok.2.2.2.1 _ (List.mem_of_getElem? slot)
    exact ⟨Scalar.constant init (eq.trans slot),bound⟩
  · intro i slot free
    rw [← c.safe ok] at free
    rw [Nat.min_eq_right (c.fit ok i),Nat.pow_mul]
    exact fit i (mask_index_iff.mpr ⟨slot,free⟩)

def reconstructWith (p : Plan) (c : Profile p) (b : Bytes) : Option (List Nat × List Nat) := do
  guard (Valid p ∧ b.length = (widths p c).sum)
  let data := unpackWidths (widths p c) b
  let seed ← fill (positions p c) data
  let xs ← Boundary.materialize (2^p.width) (AffinePartition.definitions p c.allow) seed
  return (Boundary.collect p.slots xs,xs)

private theorem build (b : Bytes) (c : Profile p) :
    ∃ seed, fill (positions p c) (unpackWidths (widths p c) b) = some seed := by
  have count := count_words (widths p c) b
  rw [widths,List.length_map] at count
  obtain ⟨seed,hit⟩ := fill_total (count.trans (counts (positions p c)))
  exact ⟨_,fill_iff.mpr hit⟩

private theorem computed (ok : Valid p) (len : b.length = (widths p c).sum)
    (read : fill (positions p c) (unpackWidths (widths p c) b) = some seed) :
    let result := replay (AffinePartition.definitions p c.allow) (values seed)
    let words := (List.range p.slots.length).map result
    let inputs := Boundary.collect p.slots words
    reconstructWith p c b = some (inputs,words) ∧ prepare p inputs = some words ∧
      values words = result ∧ encodeFor p c.allow c.bytes (values words) = b ∧
      Fits p c.allow c.bytes (values words) := by
  intro result words inputs
  have start := fill_iff.mp read
  have scope := ok.2.2.2.2
  have ord := AffinePartition.ordered p c.allow
  have privateSlot := AffinePartition.private_slot p c.allow
  have init := ((replay_iff ord (values seed) result).mpr rfl).1
  obtain ⟨same,⟨full,bind⟩,packed⟩ := ExactSweep.readback_for privateSlot start init
  have sizeSeed : seed.length = p.slots.length := by simpa [positions,Boundary.mask] using start.width
  have mapped : unpackWidths (widths p c) b = (idsFor p c.allow).map (values seed) :=
    (collect_binds start).symm.trans (collected _ start.width)
  obtain ⟨fits,_⟩ := slices (size:=c.bytes) (is:=idsFor p c.allow) len mapped
  have safe := AffineWidth.bounded_by scope (seed_size ok start fits)
  rw [← c.safe ok] at safe
  have made : Boundary.materialize (2^p.width) (AffinePartition.definitions p c.allow) seed = some words := by
    unfold words
    rw [← sizeSeed]
    apply Boundary.materialize_eq ord
    intro d hd
    have inside := (List.getElem?_eq_some_iff.mp (privateSlot _ (List.mem_map_of_mem hd))).choose
    exact ⟨sizeSeed.symm ▸ inside,safe _ inside⟩
  refine ⟨?_,?_,same,?_⟩
  · simp only [reconstructWith,guard,if_pos (And.intro ok len),Option.bind_eq_bind,
        Option.bind_some,read,made]
    rfl
  · unfold inputs
    rw [collect_binds bind]
    apply prepare_iff.mpr
    refine ⟨bind,?_,by simpa [words] using scope⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact safe i (List.mem_range.mp hi)
  · have eq := collected (positions p c) (xs:=words) (by simp [positions,Boundary.mask,words])
    exact (slices (size:=c.bytes) (is:=idsFor p c.allow) len (packed.trans eq)).symm

theorem exact_sizeWith :
    (reconstructWith p c b).isSome ↔ Valid p ∧ b.length = (widths p c).sum := by
  constructor
  · intro ok
    obtain ⟨_,read⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨_,cond,_⟩ := Option.bind_eq_some_iff.mp read
    simpa [guard] using cond
  · rintro ⟨ok,len⟩
    obtain ⟨seed,read⟩ := build b c
    exact Option.isSome_iff_exists.mpr ⟨_,(computed ok len read).1⟩

private theorem decoded (read : reconstructWith p c b = some (ins,xs)) :
    Valid p ∧ prepare p ins = some xs ∧ encodeFor p c.allow c.bytes (values xs) = b ∧
      Fits p c.allow c.bytes (values xs) ∧
      ∃ seed, fill (positions p c) (unpackWidths (widths p c) b) = some seed ∧
        values xs = replay (AffinePartition.definitions p c.allow) (values seed) := by
  obtain ⟨ok,len⟩ := exact_sizeWith.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)
  obtain ⟨seed,start⟩ := build b c
  obtain ⟨made,ready,same,packed,fit⟩ := computed ok len start
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (made.symm.trans read))
  exact ⟨ok,ready,packed,fit,seed,start,same⟩

theorem priorWith (read : reconstructWith p c b = some (ins,xs)) :
    Valid p ∧ prepare p ins = some xs ∧ encodeFor p c.allow c.bytes (values xs) = b ∧
      Fits p c.allow c.bytes (values xs) ∧
      ∃ seed : Values, values xs = replay (AffinePartition.definitions p c.allow) seed := by
  obtain ⟨ok,ready,eq,fit,seed,_,same⟩ := decoded read
  exact ⟨ok,ready,eq,fit,values seed,same⟩

theorem residualWith (read : reconstructWith p c b = some (ins,xs)) :
    Accept ((AffinePartition.definitions p c.allow).map Def.gate) (values xs) ∧
      (check p ins = true ↔ Accept (AffinePartition.residuals p c.allow) (values xs)) := by
  obtain ⟨_,ready,_,_,_,eq⟩ := priorWith read
  exact ⟨((replay_iff (AffinePartition.ordered p c.allow) _ _).mpr eq).2,
    AffinePartition.replayed_iff c.allow ready eq⟩

theorem roundtripWith (ok : Valid p) (ready : prepare p ins = some xs)
    (agree : Accept ((AffinePartition.definitions p c.allow).map Def.gate) (values xs))
    (fit : Fits p c.allow c.bytes (values xs)) :
    reconstructWith p c (encodeFor p c.allow c.bytes (values xs)) = some (ins,xs) := by
  obtain ⟨bind,_⟩ := prepare_iff.mp ready
  obtain ⟨seed,init,boundary⟩ := Boundary.seed_for (AffinePartition.definitions p c.allow) bind
  have eq := (replay_iff (AffinePartition.ordered p c.allow) _ _).mp ⟨boundary,agree⟩
  have start : fill (positions p c) (unpackWidths (widths p c)
      (encodeFor p c.allow c.bytes (values xs))) = some seed := by
    have same := collected (positions p c) (xs:=xs)
      (by simpa [positions,Boundary.mask] using bind.width)
    rw [widths,encodeFor,unpack_eq fit]
    change fill (positions p c) ((indices (positions p c)).map (values xs)) = some seed
    rw [← same]
    exact fill_iff.mpr init
  have made := (computed ok (encode_size c _) start).1
  have whole : (List.range p.slots.length).map (values xs) = xs := by
    apply List.ext_getElem (by simp [bind.width])
    intro i hi hx
    simp [values,hx]
  rw [← eq,whole,collect_binds bind] at made
  exact made

theorem reconstructWith_iff :
    reconstructWith p c b = some (ins,xs) ↔ Valid p ∧ prepare p ins = some xs ∧
      Accept ((AffinePartition.definitions p c.allow).map Def.gate) (values xs) ∧
      Fits p c.allow c.bytes (values xs) ∧ encodeFor p c.allow c.bytes (values xs) = b := by
  constructor
  · intro read
    obtain ⟨ok,ready,eq,fit,_⟩ := priorWith read
    exact ⟨ok,ready,(residualWith read).1,fit,eq⟩
  · rintro ⟨ok,ready,eq,fit,rfl⟩
    exact roundtripWith ok ready eq fit

-- Honest bounds justify writing the short words. The reverse result
-- above assumes no honest bound on the omitted values or residuals.
theorem short_honest (ok : Valid p) (ready : prepare p ins = some xs) (yes : check p ins = true) :
    reconstructWith p (.honest p)
      (encodeFor p (HonestWidths.allow p) (HonestWidths.bytes p) (values xs)) = some (ins,xs) := by
  refine roundtripWith (c:=.honest p) ok ready
    ((AffinePartition.check_iff _ ready).mp yes).1 ?_
  intro i _
  have h := HonestWidths.honest ready yes i
  rw [Nat.pow_mul] at h
  exact h

-- The full-width fallback uses the same reader, without a separate
-- capacity hypothesis on the retained inputs.
def reconstruct (p : Plan) := reconstructWith p (.full p)

theorem full_widths (p : Plan) :
    widths p (.full p) = List.replicate (ids p).length (p.width/8) :=
  List.map_const'

theorem exact_size : (reconstruct p b).isSome ↔ Valid p ∧ b.length = size p := by
  rw [reconstruct,exact_sizeWith,full_widths,List.sum_replicate_nat,size]

theorem prior (read : reconstruct p b = some (ins,xs)) :
    Valid p ∧ prepare p ins = some xs ∧ encode p xs = b ∧
      ∃ seed, fill (slots p) (unpack (p.width/8) (ids p).length b) = some seed ∧
        values xs = replay (omitted p) (values seed) := by
  obtain ⟨ok,ready,eq,_,seed,start,same⟩ := decoded (c:=.full p) read
  rw [full_widths] at start
  exact ⟨ok,ready,(layout (prepare_iff.mp ready).1.width).1.trans eq,seed,start,same⟩

theorem residual (read : reconstruct p b = some (ins,xs)) :
    Accept ((omitted p).map Def.gate) (values xs) ∧
      (check p ins = true ↔ Accept (remaining p) (values xs)) :=
  residualWith (c:=.full p) read

theorem roundtrip (ok : Valid p) (ready : prepare p ins = some xs)
    (agree : Accept ((omitted p).map Def.gate) (values xs)) :
    reconstruct p (encode p xs) = some (ins,xs) := by
  obtain ⟨bind,fit,_⟩ := prepare_iff.mp ready
  rw [(layout bind.width).1]
  apply roundtripWith (c:=.full p) ok ready agree
  intro i hit
  have lt : i < xs.length := bind.width.symm ▸
    (List.getElem?_eq_some_iff.mp (index_iff.mp hit).1).choose
  have small := fit _ (List.getElem_mem lt)
  change values xs i < 256^(p.width/8)
  rw [show 256 = 2^8 from rfl,← Nat.pow_mul,show 8*(p.width/8) = p.width by
    have := ok.2.2.1; omega]
  simpa [values,lt] using small

theorem reconstruct_iff :
    reconstruct p b = some (ins,xs) ↔ Valid p ∧ prepare p ins = some xs ∧
      Accept ((omitted p).map Def.gate) (values xs) ∧ encode p xs = b := by
  constructor
  · intro read
    obtain ⟨ok,ready,eq,_⟩ := prior read
    exact ⟨ok,ready,(residual read).1,eq⟩
  · rintro ⟨ok,ready,eq,rfl⟩
    exact roundtrip ok ready eq

-- The byte vector and public plan alone identify the inputs and all
-- original words. No characteristic, nonce or candidate appears here.
theorem unique {other ys} (read : reconstruct p b = some (ins,xs))
    (ready : prepare p other = some ys)
    (agree : Accept ((omitted p).map Def.gate) (values ys)) (same : encode p ys = b) :
    ins = other ∧ xs = ys :=
  Prod.mk.inj (Option.some.inj (read.symm.trans
    (reconstruct_iff.mpr ⟨(prior read).1,ready,agree,same⟩)))

theorem honest (ok : Valid p) (ready : prepare p ins = some xs) (yes : check p ins = true) :
    reconstruct p (encode p xs) = some (ins,xs) :=
  roundtrip ok ready ((AffinePartition.check_iff (allow p) ready).mp yes).1

-- Metadata for a surrounding argument must be supplied separately.
-- This constructor does not compare a hash or authenticate the bytes.
def boundedWith (read : reconstructWith p c b = some (ins,xs)) {digest nonce : Bytes}
    (hd : digest.length = 32) (hn : nonce.length = 32) : WireOpening.Bounded p where
  inputs := ins
  words := xs
  limbs := p.width/16
  planHash := digest
  nonce := nonce
  hashSize := hd
  nonceSize := hn
  width := by have := (priorWith read).1.2.2.1; omega
  ready := (priorWith read).2.1

def bounded (read : reconstruct p b = some (ins,xs)) {digest nonce : Bytes}
    (hd : digest.length = 32) (hn : nonce.length = 32) : WireOpening.Bounded p :=
  boundedWith (c:=.full p) read hd hn

theorem Valid.compile (ok : Valid p) : Valid (Compare.compile p) := by
  obtain ⟨lo,hi,step,literals,scope⟩ := ok
  refine ⟨lo,hi,step,?_,Compare.compiled_scope scope⟩
  have large := Nat.one_lt_two_pow (show p.width ≠ 0 by omega)
  intro s hit
  rcases List.mem_append.mp hit with orig|extra
  · exact literals s orig
  change s.getD 0 < 2^p.width
  rcases List.mem_append.mp extra with fixed|variableSlot
  · unfold Compare.constants at fixed
    split at fixed <;> simp at fixed
    rcases fixed with rfl|rfl <;> simp <;> omega
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp variableSlot
  simp; omega

/-- On a compiled ring plan every comparison has been lowered. The
    reconstructed prefix is prepared even for invalid scratch words.
    Acceptance still enforces the exact scratch on that same prefix. -/
theorem compiledWith {c : Profile (Compare.compile p)} (ok : Valid p)
    (read : reconstructWith (Compare.compile p) c b = some (ins,xs)) :
    let n := p.slots.count none
    let orig := ins.take n
    let words := xs.take p.slots.length
    prepare p orig = some words ∧
      (∀ g ∈ AffinePartition.residuals (Compare.compile p) c.allow, Air.side (values xs) g) ∧
      (Accept (AffinePartition.residuals (Compare.compile p) c.allow) (values xs) ↔
        check p orig = true ∧ ins.drop n = Compare.witness (values words) p.gates) := by
  intro n orig words
  have ready : prepare p orig = some words := Compare.prepared_prefix ok.2.2.2.2 (priorWith read).2.1
  refine ⟨ready,?_,?_⟩
  · intro g h
    have sub := Residual.covers (AffinePartition.partition (Compare.compile p)
      c.allow)
    exact Compare.no_side (p:=p) (values xs) g ((sub g).mpr (.inr h))
  · rw [← (residualWith read).2,← Compare.compile_iff ready (by have := ok.1; omega) (ins.drop n)]
    unfold orig
    rw [List.take_append_drop]

theorem compiled (ok : Valid p)
    (read : reconstruct (Compare.compile p) b = some (ins,xs)) :
    let n := p.slots.count none
    let orig := ins.take n
    let words := xs.take p.slots.length
    prepare p orig = some words ∧
      (∀ g ∈ remaining (Compare.compile p), Air.side (values xs) g) ∧
      (Accept (remaining (Compare.compile p)) (values xs) ↔
        check p orig = true ∧ ins.drop n = Compare.witness (values words) p.gates) :=
  compiledWith (c:=.full _) ok read

-- Copying and multiplying by one are safe. Doubling a full-width
-- variable is not. Its result and the nonlinear square each stay in
-- the payload, even if either equation or the equality is false.
private def sample : Plan :=
  ⟨16,[none,some 0,none,none,some 1,none,none],
    [.add 0 1 2,.mul 0 2 3,.mul 4 3 5,.add 3 5 6,.eq 2 3]⟩

#guard ids sample == [0,3,6]
#guard size sample == 6
#guard reconstruct sample [1,0,1,0,2,0] == some ([1,1,1,1,2],[1,0,1,1,1,1,2])
#guard reconstruct sample [3,0,9,0,18,0] == some ([3,3,9,9,18],[3,0,3,9,1,9,18])
#guard !check sample [3,3,9,9,18]
#guard reconstruct sample [1,2,255,255,0,0] ==
  some ([513,513,65535,65535,0],[513,0,513,65535,1,65535,0])
#guard (reconstruct sample [3,0,9,0]).isNone
#guard (reconstruct sample [3,0,9,0,18]).isNone
#guard (reconstruct sample [3,0,9,0,18,0,0]).isNone
#guard (reconstruct sample [3,0,9,0,18,0,0,0]).isNone
#guard
  let p : Plan := ⟨16,[none,some 7,some 0],[.add 1 2 0]⟩
  size p == 0 && reconstruct p [] == some ([7],[7,7,0]) && (reconstruct p [0]).isNone
#guard
  let p : Plan := ⟨16,[some 65536,none],[.eq 1 1]⟩
  (reconstruct p [0,0]).isNone
#guard
  let p : Plan := ⟨16,[none],[.lt 0 1]⟩
  (reconstruct p [1,0]).isNone
#guard
  let p : Plan := ⟨512,[none],[.eq 0 0]⟩
  let bytes := 1 :: List.replicate 62 0 ++ [128]
  reconstruct p bytes == some ([2^511+1],[2^511+1])

-- A zero-byte coordinate still occupies its own position in the
-- declaration list. Nonzero words to its right retain their order.
#guard
  let p : Plan := ⟨16,[none,some 0,none,none],[.mul 0 0 2,.le 0 1]⟩
  let profile := Profile.honest p
  idsFor p profile.allow == [0,2,3] && widths p profile == [0,0,2] &&
    reconstructWith p profile [12,34] == some ([0,0,8716],[0,0,0,8716]) &&
    (reconstructWith p profile [12]).isNone &&
    (reconstructWith p profile [0,12,34]).isNone

-- One supplied byte may exceed its honest estimate. The omitted sum
-- is still in range, while the following scale is checked separately.
#guard
  let p : Plan := ⟨16,[none,some 1,some 256,none,none],
    [.add 0 1 3,.mul 2 3 4,.lt 0 2,.le 3 1]⟩
  let profile := Profile.honest p
  widths p profile == [1,2] &&
    reconstructWith p profile [255,0,0] == some ([255,256,0],[255,1,256,256,0]) &&
    !check p [255,256,0] &&
    reconstructWith p profile [0,0,1] == some ([0,1,256],[0,1,256,1,256]) && check p [0,1,256]

#guard
  let p : Plan := ⟨256,[none,none,some 25,some 1,some 24,none,none,none,none],
    [.le 3 0,.le 0 4,.le 3 1,.le 1 4,.lt 0 1,.mul 2 2 5,.mul 0 0 6,
      .mul 1 1 7,.add 6 7 8,.eq 8 5]⟩
  let c := Profile.honest p
  widths p c == [1,1,2,2] &&
    reconstructWith p c [7,24,49,0,64,2] ==
      some ([7,24,625,49,576,625],[7,24,25,1,24,625,49,576,625]) &&
    reconstructWith p c [15,20,225,0,144,1] ==
      some ([15,20,625,225,400,625],[15,20,25,1,24,625,225,400,625])

#print axioms exact_sizeWith
#print axioms priorWith
#print axioms residualWith
#print axioms roundtripWith
#print axioms reconstructWith_iff
#print axioms short_honest
#print axioms boundedWith
#print axioms compiledWith
#print axioms valid
#print axioms mask_index_iff
#print axioms cut
#print axioms layout
#print axioms exact_size
#print axioms prior
#print axioms residual
#print axioms reconstruct_iff
#print axioms unique
#print axioms honest
#print axioms bounded
#print axioms Valid.compile
#print axioms compiled
end No.RetainedRecord
