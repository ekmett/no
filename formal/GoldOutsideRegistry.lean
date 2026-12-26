import GoldReaders
import GoldReplay

/- Inputs for the outside-point sampler. The descriptor contains
   public geometry and root bytes. It omits the initial FRI commitment,
   outside value, claims and all later draws and authentication paths. -/
namespace No.GoldOutsideRegistry
open GoldLink GoldProtocol GoldAgenda LinkedTrial Encoding GoldJournal
open NativeMerkle (points pin)
open GoldRequest (active spares)
open GoldFirstDecode (group outsideKey sample)
open NativeAddress (Address scope)

structure Data (m : Mode) (P : Record.Plan) (sel : NativeProjection.Selection) where
  fuel : Nat
  nonce : Bytes
  integer : Bytes
  early : Bytes
  trace : Bytes
  mask : Bytes
  size : Nat
  commitment : Bytes
  g : FieldOf sel
  shift : FieldOf sel
  fit : Fit m P
  aligned : NativeFri.cosetShift sel.field size = some shift
  height : size = 4*(params m P).late
  small : NativeProjection.depth (active P + m.h P) ≤ 127
  domain : Extraction.Domain (params m P).late
    (Combined.domain (Coset.points (2*(params m P).late) g shift))
  radix : (Coset.points (2*(params m P).late) g shift).length = 2^(size.log2-1)
  nonzero : m = .padded → GoldRotatedLate.rotation sel size shift ≠ 0

structure Descriptor (m : Mode) (P : Record.Plan) where
  sel : NativeProjection.Selection
  data : Data m P sel

variable {m : Mode} {P : Record.Plan}

def head (d : Descriptor m P) : NativeFri.Public := ⟨none,d.data.size,d.data.commitment,[]⟩

def inputs (d : Descriptor m P) : NativeRaw.Support := group d.data.integer (head d) d.data.shift

def roots (d : Descriptor m P) : List MerklePrefix.Pin := [pin d.data.early,pin d.data.trace,pin d.data.mask]

noncomputable def first (d : Descriptor m P) (tree : MerklePrefix.History) :
    GoldSample.First GoldCubic.E := fun i x => GoldCubic.embed
  (GoldTables.fixed (m.saltNonce d.data.nonce) .bits GoldMerkle.early (width m P) d.data.fit
    tree (pin d.data.early) x i)

structure Oracles (s : NativeProjection.Selection) where
  initial : GoldSample.First GoldCubic.E
  rows : FieldOf s → Air.Row (FieldOf s)
  mask : FieldOf s → FieldOf s
  rotated : PaddingMask.Column → FieldOf s → FieldOf s

noncomputable def oracles (d : Descriptor m P) (tree : MerklePrefix.History) :
    Oracles d.sel :=
  match m with
  | .plain =>
    ⟨first d tree,points tree (NativeMerkle.trace d.sel.passed d.data.size.log2).schema
      .raw d.data.trace d.data.g d.data.shift,
      points tree (NativeMerkle.scalar d.sel.passed d.data.size.log2).schema
        .raw d.data.mask d.data.g d.data.shift,fun _ _ => 0⟩
  | .padded =>
    let blind := fun x => (points tree
      (GoldRotatedLate.auxSchema d.data.nonce d.sel d.data.size.log2)
      .raw d.data.mask d.data.g d.data.shift x).2
    ⟨first d tree,fun x => (points tree
      (GoldRotatedLate.traceSchema d.data.nonce d.sel d.data.size.log2)
      .raw d.data.trace d.data.g d.data.shift x).2,
      fun x => (blind x).1,fun j x => (blind x).2 j⟩

noncomputable def build (d : Descriptor m P) (t : Oracles d.sel) :
    Late (exp m P t.initial) (params m P).late d.sel := by
  cases m with
  | plain =>
    have room := GoldReplay.plainRoom P
    have layout := GoldRequest.schedule_spec P 0 d.sel room d.data.small
    exact {
      sched := GoldRequest.schedule P 0 d.sel
      aux := ()
      ready := trivial
      size := layout.2.2.1
      valid := layout.1
      reserve := (GoldRequest.lengths P 0 d.sel room).2
      order := layout.2.1
      pairs := Coset.points (2*(params .plain P).late) d.data.g d.data.shift
      arity := Coset.length ..
      dom := d.data.domain
      depth := d.data.size.log2-1
      radix := d.data.radix
      mask := t.mask
      table := t.rows }
  | padded =>
    have room := Nat.le_of_eq (GoldRequest.spares_spec P).2.symm
    have layout := GoldRequest.schedule_spec P (spares P) d.sel room d.data.small
    exact {
      sched := GoldRequest.schedule P (spares P) d.sel
      aux := ReserveTrial.Aux.mk (GoldRequest.firstRoot P (spares P) d.sel)
        (GoldRotatedLate.rotation d.sel d.data.size d.data.shift) t.rotated
      ready := ⟨d.data.nonzero rfl,(GoldRequest.scalar_layout P d.sel).2⟩
      size := layout.2.2.1
      valid := layout.1
      reserve := (GoldRequest.lengths P (spares P) d.sel room).2
      order := layout.2.1
      pairs := Coset.points (2*(params .padded P).late) d.data.g d.data.shift
      arity := Coset.length ..
      dom := d.data.domain
      depth := d.data.size.log2-1
      radix := d.data.radix
      mask := t.mask
      table := t.rows }

noncomputable def late (d : Descriptor m P) (tree : MerklePrefix.History) :=
  build d (oracles d tree)

def value (d : Descriptor m P) (r : GoldJournal.Reply) :=
  sample d.data.fuel d.sel d.data.integer (head d) d.data.shift none r

noncomputable def added (d : Descriptor m P) (tree : MerklePrefix.History)
    (r : GoldJournal.Reply) : List (Draw (params m P)) :=
  if (value d r).isSome then
    [GoldFirst.point _ (late d tree) d.data.integer (head d) d.data.shift ((value d r).getD 0)]
  else []

theorem stable (d : Descriptor m P) (tree : MerklePrefix.History)
    (r : GoldJournal.Reply) (later : MerklePrefix.History)
    (decl : ∀ root ∈ roots d, MerklePrefix.Event.declare root ∈ tree) :
    added d (later ++ tree) r = added d tree r := by
  have early := decl (pin d.data.early) (by simp [roots])
  have tr := decl (pin d.data.trace) (by simp [roots])
  have aux := decl (pin d.data.mask) (by simp [roots])
  have eq : first d (later ++ tree) = first d tree := by
    unfold first
    rw [GoldTables.stable early later]
  have same : oracles d (later ++ tree) = oracles d tree := by
    cases m <;> simp only [oracles,eq,NativeMerkle.stable tr later,NativeMerkle.stable aux later]
  unfold added late
  rw [same]

def left (d : Descriptor m P) (z rest : List LinkedRetry.Stage) (r : GoldJournal.Reply) :=
  if (value d r).isSome then rest else z

def Fresh (cache : Cache (params m P)) (d : Descriptor m P) :=
  GoldReaders.FreshKey cache (outsideKey d.data.integer (head d) d.data.shift)

def Valid (fuel : Nat) (d : Descriptor m P) :=
  fuel = d.data.fuel ∧ NativeOwnership.Admitted
    (.outside (scope d.data.integer (head d) d.data.shift) 0)

theorem reader (d : Descriptor m P) (tree : MerklePrefix.History)
    {fuel : Nat} {cache : Cache (params m P)} {z rest : List LinkedRetry.Stage}
    (valid : Valid fuel d) (new : Fresh cache d)
    (spent : z.Perm (.outside::rest)) :
    GoldReaders.Reader fuel cache z (inputs d) (fun r => added d tree r ++ cache)
      (left d z rest) := by
  obtain ⟨rfl,size⟩ := valid
  have cost : 5 ≤ (params m P).exclusions := by
    cases m
    · exact Nat.le_refl _
    · exact (by decide : 5 ≤ 9)
  have ok := GoldReaders.Reader.outside (fuel:=d.data.fuel) (late d tree) d.data.integer
    (head d) d.data.shift none cost d.data.height size d.data.aligned new spent
  have eq : (fun r => added d tree r ++ cache) = fun r =>
      if (value d r).isSome then GoldFirst.point _ (late d tree) d.data.integer
        (head d) d.data.shift ((value d r).getD 0) :: cache else cache := by
    funext r
    unfold added
    split <;> rfl
  rw [eq]
  exact ok

variable {hash : NativeFri.Suite} {fuel : Nat} {source : String} {proof : Bytes} {v : View}

private theorem geometry (call : GoldReplay.Routed hash fuel m P source v) :
    GoldPaths.Shape P (m.h P) v.run.late := by
  cases m
  · exact GoldPaths.shape (GoldProtocol.plain call).1
  · exact (GoldRotation.geometry (GoldReplay.padded call)).shape

def pointAt (fit : Fit m P) (call : GoldReplay.Routed hash fuel m P source v) : Descriptor m P :=
  let t := v.run.late.transcript
  ⟨v.run.late.sel,{
    fuel := fuel
    nonce := v.frame.nonce
    integer := v.run.pin
    early := v.frame.early
    trace := v.frame.late.trace
    mask := v.frame.late.mask
    size := t.header.size
    commitment := match m with
      | .plain => t.header.table
      | .padded => (GoldReplay.rotatedHead hash P source v).table
    g := t.g
    shift := t.shift
    fit := fit
    aligned := by
      cases m with
      | plain =>
        obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources (GoldProtocol.plain call).1
        exact (NativeFri.sources derived).2.2.2.1
      | padded =>
        obtain ⟨_,_,_,_,_,derived⟩ := GoldRotatedLate.sources (GoldReplay.padded call)
        obtain ⟨len,_,_,shift,_⟩ := GoldRotatedLate.derived derived
        change t.header.size = _ at len
        rw [len]
        exact shift
    height := by
      cases m with
      | plain => exact GoldLate.header_size (GoldProtocol.plain call).1
      | padded =>
        change t.header.size = 4*GoldTrial.rows P (spares P)
        rw [show GoldTrial.rows P (spares P) = active P + spares P from
          (GoldRequest.spares_spec P).2]
        exact GoldRotatedLate.header_size (GoldReplay.padded call)
    small := (geometry call).small
    domain := (geometry call).domain
    radix := (geometry call).radix
    nonzero := by
      rintro rfl
      exact (GoldRotation.geometry (GoldReplay.padded call)).nz }⟩

def point (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) : Descriptor m P :=
  pointAt (facts parsed read).2.2.2.1 (GoldReplay.routedGeneral parsed read)

-- The buffered read completes before the extra padded-coset test.
-- On either mode its key and sampler ignore the later initial root.
private theorem observedAt (fit : Fit m P) (call : GoldReplay.Routed hash fuel m P source v) :
    value (pointAt fit call)
      (observe (fun _ : Unit => hash) (inputs (pointAt fit call)) ()) =
      some v.run.late.transcript.outside := by
  unfold value
  rw [GoldFirstDecode.point_read (keys:=inputs (pointAt fit call))
    (List.Subset.refl _) (pointAt fit call).data.aligned]
  have ok := GoldReplay.outside (log:=[]) call
  cases m <;> exact congrArg Except.toOption ok

theorem replayAt (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (fit : Fit m P) (call : GoldReplay.Routed hash fuel m P source v) :
    let d := pointAt fit call
    let A := oracle m P fit (GoldTableHistory.prefixes hist) v.frame
    let replayed := GoldReplay.late proper fuel source P hist v A m call
    replayed.draws.take 1 =
      added d hist (observe (fun _ : Unit => hash) (inputs d) ()) := by
  dsimp only
  unfold added
  rw [observedAt fit call]
  cases m <;> rfl

theorem observed (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) :
    value (point parsed read)
      (observe (fun _ : Unit => hash) (inputs (point parsed read)) ()) =
      some v.run.late.transcript.outside :=
  observedAt (facts parsed read).2.2.2.1 (GoldReplay.routedGeneral parsed read)

theorem replay (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) :
    let d := point parsed read
    let A := oracle m P (facts parsed read).2.2.2.1 (GoldTableHistory.prefixes hist) v.frame
    let replayed := GoldReplay.late proper fuel source P hist v A m (GoldReplay.routedGeneral parsed read)
    replayed.draws.take 1 =
      added d hist (observe (fun _ : Unit => hash) (inputs d) ()) :=
  replayAt proper hist (facts parsed read).2.2.2.1 (GoldReplay.routedGeneral parsed read)

theorem cover (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) :
    let d := point parsed read
    let A := oracle m P (facts parsed read).2.2.2.1 (GoldTableHistory.prefixes hist) v.frame
    let replayed := GoldReplay.late proper fuel source P hist v A m (GoldReplay.routedGeneral parsed read)
    replayed.draws.take 1 ⊆
      added d hist (observe (fun _ : Unit => hash) (inputs d) ()) := by
  intro d A replayed x hx
  rw [← replay proper hist parsed read]
  exact hx

private theorem binding_size {n h b : Nat} {src comp input output : Bytes}
    {packet : GoldLate.Packet}
    (bind : GoldLate.binding hash src comp input n h b packet = some output) :
    output.length = 32 := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp bind
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  simpa [guard] using ok

private theorem rotated_size {n h b : Nat} {src comp input output : Bytes}
    {packet : GoldLate.Packet}
    (bind : GoldRotatedLate.binding hash src comp input n h b packet = some output) :
    output.length = 32 := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp bind
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  simpa [guard] using ok

theorem valid (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) : Valid fuel (point parsed read) := by
  have call := GoldReplay.routedGeneral parsed read
  have pinLen : v.run.pin.length = 32 := by
    rw [(facts parsed read).1]
    exact proper _
  have bounds : NativeOwnership.Size v.run.late.transcript.header.size ∧
      (point parsed read).data.commitment.length = 32 := by
    cases m with
    | plain =>
      have checked := (GoldProtocol.plain call).1
      obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources checked
      exact ⟨NativeFri.parse_size (NativeFri.sources derived).2.1,
        binding_size (GoldLate.header checked).2.1⟩
    | padded =>
      obtain ⟨_,_,cap,table,bind,derived⟩ := GoldRotatedLate.sources (GoldReplay.padded call)
      have size := (GoldRotatedLate.derived derived).1
      change v.run.late.transcript.header.size = _ at size
      constructor
      · rw [size]
        have low : 2 ≤ NativeProjection.size (active P + 2049) := Nat.le_max_left _ _
        refine ⟨by omega,by omega,?_⟩
        have pow := (LinkedComplete.dimensions _ cap).1
        rw [pow,show ∀ d : Nat, 4*(2*2^d) = 2^(d+3) by intro d; rw [Nat.pow_add]; omega,
          Nat.log2_two_pow]
      · change (GoldReplay.rotatedHead hash P source v).table.length = 32
        rw [GoldReplay.rotatedHead,bind]
        exact rotated_size bind
  have len : (point parsed read).data.size < 256^8 :=
    Nat.lt_of_le_of_lt bounds.1.2.1 (by decide)
  exact ⟨rfl,⟨⟨pinLen,little_length ..,little_length ..,len,bounds.2⟩,by decide⟩,bounds.1⟩

-- These are exactly the three declarations needed by the sampler.
-- Membership in the replay alone supplies no timing guarantee.
theorem declared (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) :
    (roots (point parsed read)).map MerklePrefix.Event.declare ⊆
      (GoldReplay.layers proper hist (facts parsed read).2.2.2.1 (GoldReplay.routedGeneral parsed read) []).roots := by
  have same : pin v.frame.early = v.keys.first := by
    obtain ⟨_,_,_,_,_,f,found,_,_,_,_,eq,_⟩ := GoldProtocol.linkedMember read.2.1
    obtain rfl := Option.some.inj (found.symm.trans read.1)
    rw [eq]
    exact (root_eq read.2.2.1).1.symm
  intro x hx
  change x ∈ [pin v.frame.early,pin v.frame.late.trace,pin v.frame.late.mask].map
    MerklePrefix.Event.declare at hx
  rw [same] at hx
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  · apply List.mem_append_left
    cases m <;> exact List.mem_append_left _ List.mem_cons_self
  · apply List.mem_append_left
    cases m <;> exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

#print axioms declared
#print axioms valid
#print axioms stable
#print axioms reader
#print axioms observed
#print axioms replay
#print axioms cover
end No.GoldOutsideRegistry
