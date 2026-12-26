import GoldOrigin
import NativeLift

/- Recover the outside request before revealing any counter stream.
   The full selection, including its certified witness and winning
   counter, comes from replaying the selector on the recovered pin. -/
namespace No.GoldOutsideRecovery
open GoldLink GoldOrigin NativeAddress Encoding
open GoldOutsideRegistry (Descriptor point)
open GoldProtocol (Mode)
open NativeProjection (Selection)
open LinkedTrial (FieldOf)
open NativeMerkle (pin Proper)
open MerklePrefix (History Pin)
open GoldReferences (watch)
open GoldWatch (Depends)
open GoldLateRoles (parse)
open GoldOuterReplay (columns)
open NativeRaw (Support)
open GoldJournal (Reply)

def size (m : Mode) (P : Record.Plan) := 4*(params m P).late

def g (m : Mode) (P : Record.Plan) (s : Selection) : FieldOf s :=
  PrimeField.radix s.passed ((size m P).log2-1)

def shift (m : Mode) (P : Record.Plan) (s : Selection) : FieldOf s :=
  (NativeFri.cosetShift s.field (size m P)).getD 0

def head (m : Mode) (P : Record.Plan) (B : Bytes) : NativeFri.Public :=
  ⟨none,size m P,B,[]⟩

def inputs (m : Mode) (P : Record.Plan) (f : Frame) (s : Selection) (B : Bytes) : Support :=
  GoldFirstDecode.group f.integer.val (head m P B) (shift m P s)

def value (fuel : Nat) (m : Mode) (P : Record.Plan) (f : Frame) (s : Selection)
    (B : Bytes) (r : Reply) : Option (FieldOf s) :=
  GoldFirstDecode.sample fuel s f.integer.val (head m P B) (shift m P s) none r

-- For the padded header, the earlier pair and the three extra
-- scalar encodings are part of the same rotated-columns preimage.
noncomputable def base (pre : History) (table : Bytes) : Bytes :=
  match load pre (pin table) with
  | some (.columns b _) => b.val
  | _ => table

noncomputable def extra (pre : History) (table : Bytes) : Option Bytes := do
  let .columns _ words ← load pre (pin table) | failure
  return words.val.drop (32+32+160)

def group (b : Bytes) : Option Support := do
  let .outside s _ ← parse b | failure
  return (NativeJoint.blocks (.outside s 0)).map (NativeJoint.Engine.blake,·)

variable {hash : NativeFri.Suite} {proper : Proper hash} {fuel : Nat} {source : String}
  {m : Mode} {P : Record.Plan} {v : View} {proof : Bytes} {hist pre : History} {origin : Pin}

private theorem pin_val {b : Bytes} (h : b.length = 32) : (pin b).val = b := by simp [pin,h]

private theorem names {d : Pin} {b : Bytes} (eq : d.val = b) : d = pin b := by
  subst b
  exact Subtype.ext (pin_val d.property).symm

private theorem loaded (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist)
    (access : Access hist pre origin) {r : GoldOuterRole.Role}
    (used : r ∈ GoldOuterReplay.calls proper m P source v)
    (dep : Depends watch hist origin (NativeMerkle.digest proper r.bytes)) :
    load pre (NativeMerkle.digest proper r.bytes) = some r := by
  rw [load,access _ dep _ (linked.event used)]
  exact GoldOuterRole.read_iff.mpr ⟨GoldOuterReplay.valid proper linked.parsed linked.decoded _ used,rfl⟩

theorem base_ok (linked : GoldOuterLinks.Linked proper m P source fuel proof v watch hist)
    (access : Access hist pre origin) (table : Bytes)
    (ref : table = v.run.late.transcript.header.table ∨
      table = GoldOuterReplay.base hash m P source v)
    (dep : Depends watch hist origin (pin table)) :
    base pre table = GoldOuterReplay.base hash m P source v := by
  have ok := GoldOuterReplay.paired proper linked.parsed linked.decoded
  have recover (reach : Depends watch hist origin (pin (GoldOuterReplay.base hash m P source v))) :
      base pre (GoldOuterReplay.base hash m P source v) = GoldOuterReplay.base hash m P source v := by
    rw [base,← names ok]
    rw [← names ok] at reach
    rw [loaded linked access (by simp [GoldOuterReplay.calls]) reach]
    rfl
  rcases ref with rfl | rfl
  · cases m
    · exact recover dep
    · have eq := names (GoldOuterReplay.rotated_columns proper linked.parsed linked.decoded).1
      rw [← eq] at dep
      rw [base,← eq,loaded linked access (by simp [GoldOuterReplay.calls]) dep]
      exact pin_val (ok ▸ (NativeMerkle.digest proper _).property)
  · exact recover dep

theorem extra_ok (linked : GoldOuterLinks.Linked proper .padded P source fuel proof v watch hist)
    (access : Access hist pre origin)
    (dep : Depends watch hist origin (pin v.run.late.transcript.header.table)) :
    extra pre v.run.late.transcript.header.table =
      some (GoldRotatedLate.threeBytes (GoldReplay.rotated v).values) := by
  have eq := names (GoldOuterReplay.rotated_columns proper linked.parsed linked.decoded).1
  rw [← eq] at dep
  rw [extra,← eq,loaded linked access (by simp [GoldOuterReplay.calls]) dep]
  let t := v.run.late.transcript
  let stem := cell t.outside ++ cell (GoldReplay.rotated v).scale ++ row t.claim
  let tail := GoldRotatedLate.threeBytes (GoldReplay.rotated v).values
  have h : stem.length = 32+32+160 := by simp [stem,cell,little_length,NativeAddress.row_length]
  change some ((stem ++ tail).drop (32+32+160)) = some tail
  rw [← h,List.drop_left]

theorem size_ok (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    size m P = v.run.late.transcript.header.size :=
  (point parsed read).data.height.symm

theorem g_ok (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    g m P v.run.late.sel = v.run.late.transcript.g := by
  rw [g,size_ok parsed read]
  have call := GoldReplay.routedGeneral parsed read
  cases m with
  | plain =>
    obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources (GoldProtocol.plain call).1
    exact (NativeFri.sources derived).2.2.1.symm
  | padded =>
    obtain ⟨_,_,_,_,_,derived⟩ := GoldRotatedLate.sources (GoldReplay.padded call)
    obtain ⟨len,_,gen,_⟩ := GoldRotatedLate.derived derived
    change v.run.late.transcript.header.size = _ at len
    rw [len]
    exact gen.symm

theorem shift_ok (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    shift m P v.run.late.sel = v.run.late.transcript.shift := by
  have align : NativeFri.cosetShift v.run.late.sel.field v.run.late.transcript.header.size =
      some v.run.late.transcript.shift := (point parsed read).data.aligned
  rw [shift,size_ok parsed read,align]
  rfl

theorem integer_ok (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    (frame m v).integer.val = v.run.pin := by
  apply pin_val
  rw [(facts parsed read).1]
  exact proper _

theorem inputs_ok (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    inputs m P (frame m v) v.run.late.sel (GoldOuterReplay.base hash m P source v) =
      GoldOutsideRegistry.inputs (point parsed read) := by
  rw [inputs,integer_ok proper parsed read,head,size_ok parsed read,shift_ok parsed read]
  cases m <;> rfl

theorem value_ok (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    value fuel m P (frame m v) v.run.late.sel (GoldOuterReplay.base hash m P source v)
      (NativeJoint.stream hash) = some v.run.late.transcript.outside := by
  rw [value,integer_ok proper parsed read,head,size_ok parsed read,shift_ok parsed read]
  have ok := GoldReplay.outside (log:=[]) (GoldReplay.routedGeneral parsed read)
  cases m <;> exact congrArg Except.toOption ok

theorem observed (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    let f := frame m v
    let s := v.run.late.sel
    let B := GoldOuterReplay.base hash m P source v
    value fuel m P f s B (GoldJournal.observe (fun _ : Unit => hash) (inputs m P f s B) ()) =
      some v.run.late.transcript.outside := by
  dsimp only
  rw [inputs_ok proper parsed read,value,integer_ok proper parsed read,head,
    size_ok parsed read,shift_ok parsed read]
  cases m <;> exact GoldOutsideRegistry.observed parsed read

-- All counters identify the whole ordered group. The statement only
-- requires admissibility of a descriptor, even before replay succeeds.
theorem group_of_valid {d : Descriptor m P} (ok : GoldOutsideRegistry.Valid fuel d)
    {engine msg} (hit : (engine,msg) ∈ GoldOutsideRegistry.inputs d) :
    engine = .blake ∧ (∃ i < 128, parse msg = some (.outside (GoldLateRoles.outer d) i)) ∧
      group msg = some (GoldOutsideRegistry.inputs d) := by
  obtain ⟨eq,⟨i,hi,name⟩,_⟩ := GoldLateRoles.outside ok hit
  exact ⟨eq,⟨i,hi,name⟩,by rw [group,name]; rfl⟩

theorem group_ok (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) {engine msg}
    (hit : (engine,msg) ∈ GoldOutsideRegistry.inputs (point parsed read)) :
    group msg = some (GoldOutsideRegistry.inputs (point parsed read)) :=
  (group_of_valid (GoldOutsideRegistry.valid proper parsed read) hit).2.2

theorem unique {m' : Mode} {P' : Record.Plan} {d : Descriptor m P}
    {e : Descriptor m' P'} {fuel' engine engine' msg}
    (left : GoldOutsideRegistry.Valid fuel d) (right : GoldOutsideRegistry.Valid fuel' e)
    (ha : (engine,msg) ∈ GoldOutsideRegistry.inputs d)
    (hb : (engine',msg) ∈ GoldOutsideRegistry.inputs e) :
    GoldOutsideRegistry.inputs d = GoldOutsideRegistry.inputs e :=
  Option.some.inj ((group_of_valid left ha).2.2.symm.trans (group_of_valid right hb).2.2)

theorem group_iff {b : Bytes} {xs : Support} :
    group b = some xs ↔ ∃ s i, parse b = some (.outside s i) ∧
      xs = (NativeJoint.blocks (.outside s 0)).map (NativeJoint.Engine.blake,·) := by
  constructor
  · intro ok
    obtain ⟨role,found,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases role <;> try contradiction
    exact ⟨_,_,found,(Option.some.inj ok).symm⟩
  · rintro ⟨_,_,hit,rfl⟩
    rw [group,hit]
    rfl

theorem member {b : Bytes} {xs : Support} (ok : group b = some xs) :
    (.blake,b) ∈ xs ∧ xs.length = 128 ∧ xs.Nodup := by
  obtain ⟨s,i,hit,rfl⟩ := group_iff.mp ok
  obtain ⟨valid,rfl⟩ := GoldLateRoles.parse_iff.mp hit
  have val : NativeOwnership.Admitted (.outside s i) := valid
  refine ⟨List.mem_map_of_mem (NativeOwnership.in_blocks val rfl),?_,?_⟩
  · simp [NativeJoint.blocks]
  · rw [NativeJoint.blocks,List.Nodup,List.pairwise_map,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro x y hx hy ne eq
    apply ne
    have admitted (j) (hj : j ∈ List.range 128) : (GoldLateRoles.Role.outside s j).Valid :=
      ⟨⟨val.1.1,List.mem_range.mp hj⟩,val.2⟩
    exact (GoldLateRoles.Role.outside.inj (GoldLateRoles.unique
      (admitted x hx) (admitted y hy) (Prod.mk.inj eq).2)).2

-- The first raw read can be any of the 128 counters.
private theorem common {b msg : Bytes} {xs : Support} {engine}
    (ok : group b = some xs) (hit : (engine,msg) ∈ xs) :
    engine = .blake ∧ ∃ sc i j, parse b = some (.outside sc i) ∧ parse msg = some (.outside sc j) := by
  obtain ⟨sc,i,name,rfl⟩ := group_iff.mp ok
  have val : NativeOwnership.Admitted (.outside sc i) := (GoldLateRoles.parse_iff.mp name).1
  obtain ⟨_,mem,eq⟩ := List.mem_map.mp hit
  cases eq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have valid : (GoldLateRoles.Role.outside sc j).Valid :=
    ⟨⟨val.1.1,List.mem_range.mp hj⟩,val.2⟩
  exact ⟨rfl,sc,i,j,name,GoldLateRoles.parse_iff.mpr ⟨valid,rfl⟩⟩

theorem regroup {b msg : Bytes} {xs : Support} {engine}
    (ok : group b = some xs) (hit : (engine,msg) ∈ xs) :
    engine = .blake ∧ group msg = some xs := by
  obtain ⟨blake,_,_,_,name,other⟩ := common ok hit
  refine ⟨blake,Eq.trans ?_ ok⟩
  unfold group
  rw [name,other]
  rfl

local instance domainDecision {F : Type} [Lean.Grind.Field F] [DecidableEq F]
    (n : Nat) (xs : List F) : Decidable (Extraction.Domain n xs) :=
  decidable_of_iff (2 ≤ n ∧ xs.length = 4*n ∧ xs.Nodup ∧ (∀ x ∈ xs, x ≠ 0) ∧
    (∀ x ∈ xs, x^n ≠ 1))
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.size,h.length,h.distinct,h.nonzero,h.coset⟩⟩

def Ready (m : Mode) (P : Record.Plan) (s : Selection) :=
  let pairs := Coset.points (2*(params m P).late) (g m P s) (shift m P s)
  Fit m P ∧ NativeFri.cosetShift s.field (size m P) = some (shift m P s) ∧
  NativeProjection.depth (GoldRequest.active P + m.h P) ≤ 127 ∧
  Extraction.Domain (params m P).late (Combined.domain pairs) ∧
  pairs.length = 2^((size m P).log2-1) ∧
  (m = .padded → GoldRotatedLate.rotation s (size m P) (shift m P s) ≠ 0)

local instance (m : Mode) (P : Record.Plan) (s : Selection) : Decidable (Ready m P s) := by
  unfold Ready; infer_instance

local instance : DecidableEq Scope := by
  intro a b
  cases a; cases b
  simp only [Scope.mk.injEq]
  infer_instance

def request (fuel : Nat) (m : Mode) (P : Record.Plan) (f : Frame) (s : Selection)
    (msg : Bytes) : Option (Descriptor m P) := do
  let .outside sc _ ← parse msg | failure
  guard (f.mode = m ∧ sc = scope f.integer.val (head m P sc.table) (shift m P s))
  if h : Ready m P s then
    return ⟨s,⟨fuel,f.nonce.val,f.integer.val,f.early.val,f.trace.val,f.mask.val,
      size m P,sc.table,g m P s,shift m P s,h.1,h.2.1,rfl,h.2.2.1,h.2.2.2.1,
      h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
  else failure

noncomputable def resolve (fuel : Nat) (m : Mode) (P : Record.Plan) (pre : History)
    (s : Selection) (msg : Bytes) : Option (Descriptor m P) := do
  request fuel m P (← GoldOrigin.resolve pre msg) s msg

theorem ready (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    Ready m P v.run.late.sel := by
  let d := point parsed read
  unfold Ready
  rw [size_ok parsed read,shift_ok parsed read,g_ok parsed read]
  exact ⟨d.data.fit,d.data.aligned,d.data.small,d.data.domain,d.data.radix,d.data.nonzero⟩

private theorem data_eq {s : Selection} (x y : GoldOutsideRegistry.Data m P s)
    (fuel : x.fuel = y.fuel) (nonce : x.nonce = y.nonce) (key : x.integer = y.integer)
    (e : x.early = y.early) (t : x.trace = y.trace) (a : x.mask = y.mask)
    (sz : x.size = y.size) (b : x.commitment = y.commitment) (gen : x.g = y.g)
    (off : x.shift = y.shift) : x = y := by
  cases x; cases y
  simp only at *
  subst_vars
  rfl

theorem request_ok (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) {engine msg}
    (hit : (engine,msg) ∈ GoldOutsideRegistry.inputs (point parsed read)) :
    request fuel m P (frame m v) v.run.late.sel msg = some (point parsed read) := by
  obtain ⟨_,⟨i,_,name⟩,_⟩ := group_of_valid (GoldOutsideRegistry.valid proper parsed read) hit
  let d := point parsed read
  let sc := GoldLateRoles.outer d
  have h : (frame m v).mode = m ∧
      sc = scope (frame m v).integer.val (head m P sc.table) (shift m P v.run.late.sel) := by
    rw [integer_ok proper parsed read,head,size_ok parsed read,shift_ok parsed read]
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,_,nn,ne,nt,nm,_⟩ := GoldProtocol.canonical read.1
  dsimp only [sc,d] at h
  rw [request,name]
  simp only [Option.bind_eq_bind,Option.bind_some,guard,if_pos h,dif_pos (ready parsed read),
    pure,Option.some.injEq]
  apply congrArg (GoldOutsideRegistry.Descriptor.mk v.run.late.sel)
  exact data_eq _ _ rfl (pin_val nn) (integer_ok proper parsed read) (pin_val ne)
    (pin_val nt) (pin_val nm) (size_ok parsed read) rfl (g_ok parsed read) (shift_ok parsed read)

theorem resolve_ok (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) {msg}
    (hit : (.blake,msg) ∈ GoldOutsideRegistry.inputs (point parsed read))
    (found : GoldOrigin.resolve pre msg = some (frame m v)) :
    resolve fuel m P pre v.run.late.sel msg = some (point parsed read) := by
  rw [resolve,found]
  exact request_ok proper parsed read hit

theorem from_prefix (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (logged : GoldPriorBytes.Logged proper m P source v hist) {msg}
    (hit : (.blake,msg) ∈ GoldOutsideRegistry.inputs (point parsed read))
    (prior : ∀ key ∈ watch msg, Access hist pre key) :
    resolve fuel m P pre v.run.late.sel msg = some (point parsed read) := by
  exact resolve_ok proper parsed read hit (GoldOrigin.from_prefix proper parsed read logged
    (id:=.outside (point parsed read)) (List.mem_append_left _ List.mem_cons_self) hit prior)

theorem same_request (fuel : Nat) (m : Mode) (P : Record.Plan) (f : Frame) (s : Selection)
    {b msg : Bytes} {xs : Support} {engine}
    (ok : group b = some xs) (hit : (engine,msg) ∈ xs) :
    request fuel m P f s msg = request fuel m P f s b := by
  obtain ⟨_,_,_,_,l,r⟩ := common ok hit
  unfold request
  rw [l,r]
  rfl

theorem same_origin (pre : History) {b msg : Bytes} {xs : Support} {engine}
    (ok : group b = some xs) (hit : (engine,msg) ∈ xs) :
    GoldOrigin.resolve pre msg = GoldOrigin.resolve pre b := by
  obtain ⟨_,_,_,_,l,r⟩ := common ok hit
  unfold GoldOrigin.resolve
  rw [l,r]
  rfl

theorem same_resolve (fuel : Nat) (m : Mode) (P : Record.Plan) (pre : History) (s : Selection)
    {b msg : Bytes} {xs : Support} {engine}
    (ok : group b = some xs) (hit : (engine,msg) ∈ xs) :
    resolve fuel m P pre s msg = resolve fuel m P pre s b := by
  unfold resolve
  rw [same_origin pre ok hit]
  cases GoldOrigin.resolve pre b
  · rfl
  · exact same_request fuel m P _ s ok hit

theorem valid_request {f : Frame} {s : Selection} {msg : Bytes} {d : Descriptor m P}
    (ok : request fuel m P f s msg = some d) :
    d.sel = s ∧ GoldOutsideRegistry.Valid fuel d ∧ group msg = some (GoldOutsideRegistry.inputs d) := by
  obtain ⟨role,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases role <;> try contradiction
  rename_i sc i
  have val : NativeOwnership.Admitted (.outside sc i) := (GoldLateRoles.parse_iff.mp found).1
  obtain ⟨_,check,ok⟩ := Option.bind_eq_some_iff.mp ok
  have aligned : sc = scope f.integer.val (head m P sc.table) (shift m P s) := by
    simp [guard] at check
    exact check.2
  have zero : NativeOwnership.Admitted (.outside sc 0) :=
    ⟨⟨val.1.1,by decide⟩,val.2⟩
  split at ok
  · cases ok
    refine ⟨rfl,⟨rfl,?_⟩,group_iff.mpr ⟨_,_,found,?_⟩⟩
    · rw [aligned] at zero
      exact zero
    · exact congrArg (fun q => (NativeJoint.blocks (.outside q 0)).map
        (NativeJoint.Engine.blake,·)) aligned.symm
  · contradiction

-- The original manifest must already list every counter. This holds
-- even when the first raw request asks for a zero-length prefix.
theorem listed {support xs : Support} {msg : Bytes} {n : Nat}
    (ok : group msg = some xs) (available : NativeLift.Listed support ⟨.blake,msg,n⟩) :
    xs ⊆ support := by
  obtain ⟨sc,i,found,rfl⟩ := group_iff.mp ok
  obtain ⟨valid,rfl⟩ := GoldLateRoles.parse_iff.mp found
  have own : NativeOwnership.owner .blake (GoldLateRoles.Role.outside sc i).bytes =
      some (.outside sc 0) :=
    NativeOwnership.owner_iff.mpr ⟨.outside sc i,valid,rfl,rfl,rfl⟩
  unfold NativeLift.Listed at available
  dsimp only at available
  rw [own] at available
  intro x mem
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
  exact available.2 (.outside sc 0) List.mem_cons_self _ hit

theorem full_support (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) {engine msg n} {support : Support}
    (hit : (engine,msg) ∈ GoldOutsideRegistry.inputs (point parsed read))
    (available : NativeLift.Listed support ⟨engine,msg,n⟩) :
    GoldOutsideRegistry.inputs (point parsed read) ⊆ support := by
  obtain ⟨rfl,_,ok⟩ := group_of_valid (GoldOutsideRegistry.valid proper parsed read) hit
  exact listed ok available

#print axioms base_ok
#print axioms extra_ok
#print axioms value_ok
#print axioms member
#print axioms regroup
#print axioms request_ok
#print axioms from_prefix
#print axioms same_resolve
#print axioms valid_request
#print axioms full_support
end No.GoldOutsideRecovery
