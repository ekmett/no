import GoldOrigin

/- First-contact reconstruction of an early request. The descriptor
   does not use any answer from the stream it is about to open. -/
namespace No.GoldEarlyResolve
open Encoding GoldLink
open GoldProtocol (Mode)
open GoldOrigin (Frame load frame)
open GoldEarlyRegistry (Descriptor Base Geometry requests publicData)
open GoldEarlyRole (Role Seed seed message)
open MerklePrefix (History Pin)
open NativeMerkle (Proper pin digest)
open NativeProjection (Selection)
open PrimeField (Residue encoding)
open GoldOuterReplay (word)
noncomputable section

-- In plain mode the late commitment contains the complete opening.
-- Its paired root is computable from the selector's two public digests,
-- the active count, and the two raw roots of the recovered frame.
def plainPair (P : Record.Plan) (o : Frame) (raw compiled : Pin) (hash : NativeFri.Suite) :=
  let profile := GoldOuterRole.Role.profile .plain raw compiled (word (GoldProtocol.total P .plain))
  let trace := GoldOuterRole.Role.trace o.integer (word (GoldRequest.active P)) o.trace
  let root := fun r : GoldOuterRole.Role => pin (hash.b3 r.bytes 32)
  let pair := GoldOuterRole.Role.pair .plain (root profile) (root trace) (word 0) o.mask
  hash.b3 pair.bytes 32

-- GoldRequest consumes only the claim and the point. No hypothesized
-- fold sequence, path answers or masks enter this projection.
private def projection {M : PrimeField.Modulus} (u : Residue M) (row : Air.Row (Residue M)) :
    NativeFri.Transcript M := ⟨⟨none,0,[],[]⟩,row,0,0,u,[],[],[],0,[]⟩

def plain (P : Record.Plan) (fuel : Nat) (o : Frame) (sel : Selection)
    (pre : History) (proof : Bytes) (hash : NativeFri.Suite) : Option GoldMix.Spec := do
  let .selector _ raw compiled .. ← load pre o.integer | failure
  let M := sel.field
  let (claim,_) ← BatchBytes.readRow M.q (encoding M).cast proof
  let size := 4 * NativeProjection.size (GoldRequest.active P + 0)
  let shift ← NativeFri.cosetShift M size
  let head : NativeFri.Public := ⟨none,size,plainPair P o raw compiled hash,[]⟩
  let u ← (NativeFri.outsidePoint hash fuel M o.integer.val head shift).toOption
  GoldRequest.derive P 0 sel (projection u claim)

-- The padded context stores u after five 8-byte counts and the 32-byte
-- modulus. Its prefix begins with three R values and the five raw claims.
def openings (M : PrimeField.Modulus) (geometry native : Bytes) :
    Option (Residue M × (PaddingMask.Column → Residue M) × Air.Row (Residue M)) := do
  let (u,_) ← BatchBytes.readCell M.q (encoding M).cast (geometry.drop 72)
  let (values,tail) ← GoldRotatedLate.readThree M native
  let (claim,_) ← BatchBytes.readRow M.q (encoding M).cast tail
  return (u,values,claim)

def padded (P : Record.Plan) (sel : Selection) (geometry native : Bytes) :
    Option GoldMix.Spec := do
  let (u,values,claim) ← openings sel.field geometry native
  GoldRequest.deriveScalar P (GoldRequest.spares P) sel (projection u claim) values

def spec (m : Mode) (P : Record.Plan) (fuel : Nat) (o : Frame) (sel : Selection)
    (pre : History) (late : Pin) (hash : NativeFri.Suite) : Option GoldMix.Spec := do
  match m, ← load pre late with
  | .plain, .packet _ _ _ _ proof => plain P fuel o sel pre proof hash
  | .padded, .context _ geometry _ _ _ native .. => padded P sel geometry.val native
  | _, _ => failure

def roots (m : Mode) (o : Frame) (s : Seed) : GoldTables.Roots :=
  ⟨o.early,s.helper,s.mask,m.saltNonce o.nonce.val⟩

def restore (m : Mode) (P : Record.Plan) (s : Seed) (r : Role) (keys : GoldTables.Roots)
    (st : GoldMix.Spec) (hash : NativeFri.Suite) : Option (Descriptor (params m P)) :=
  let w := GoldMix.width m.r st
  if fit : EarlyGeometry.depth w ≤ 30 then
    let b : Base := ⟨w,fit,publicData st,keys⟩
    let ws := match r with
      | .paths .. => (GoldMix.weights hash.b3 s.late.val keys).getD []
      | _ => []
    GoldEarlyRole.resolve b ws r
  else none

def recover (m : Mode) (P : Record.Plan) (fuel : Nat) (o : Frame) (sel : Selection)
    (pre : History) (msg : Bytes) (hash : NativeFri.Suite) :
    Option (Descriptor (params m P)) := do
  let r ← GoldEarlyRole.parse msg
  match r with
  | .fold _ d past root =>
    return .fold msg (d-(past.length+1)) root
      (GoldEarlyRole.square (GoldFri.generator d) past.length)
      (GoldEarlyRole.square GoldFri.shift past.length)
  | .context _ => failure
  | _ =>
    let s ← GoldEarlyRole.seedBefore pre r
    let st ← spec m P fuel o sel pre s.late hash
    restore m P s r (roots m o s) st hash

variable {m : Mode} {P : Record.Plan} {hash alt : NativeFri.Suite}
    {fuel : Nat} {source : String} {proof b : Bytes} {v : View}
    {pre hist : History} {d : Descriptor (params m P)}

def Same (b : Bytes) (hash alt : NativeFri.Suite) :=
  ∀ msg, msg ≠ b → ∀ n, hash.b3 msg n = alt.b3 msg n

private theorem plain_pair (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .plain source proof v)
    (early : GoldRoleSeparation.Issued .early b) (same : Same b hash alt) :
    plainPair P (frame .plain v) (GoldOuterReplay.publicSource proper source)
      (GoldOuterReplay.publicPlan proper P) alt = v.run.late.transcript.header.table := by
  have fixed (r : GoldOuterRole.Role) (valid : r.Valid) :
      alt.b3 r.bytes 32 = hash.b3 r.bytes 32 :=
    (same _ (GoldRoleSeparation.distinct (GoldOuterRole.issued valid) early (by decide)) 32).symm
  have parent (r : GoldOuterRole.Role) (valid : r.Valid) :
      pin (alt.b3 r.bytes 32) = digest proper r.bytes := by
    rw [fixed r valid]
    exact Subtype.ext (by simp [pin,digest,proper])
  let profile := GoldOuterReplay.profile proper .plain P source
  let trace := GoldOuterReplay.trace P v
  change alt.b3 (GoldOuterRole.Role.pair .plain (pin (alt.b3 profile.bytes 32))
    (pin (alt.b3 trace.bytes 32)) (word 0) (pin v.frame.late.mask)).bytes 32 = _
  rw [parent profile trivial,parent trace trivial]
  exact (fixed (GoldOuterReplay.pair proper .plain P source v) trivial).trans
    (GoldOuterReplay.paired proper parsed read)

private theorem outside_agrees (sel : Selection) {root : Bytes} {head : NativeFri.Public}
    {shift : Residue sel.field} (aligned : NativeFri.cosetShift sel.field head.size = some shift)
    (early : GoldRoleSeparation.Issued .early b) (same : Same b hash alt) :
    (NativeFri.outsidePoint alt fuel sel.field root head shift).toOption =
      (NativeFri.outsidePoint hash fuel sel.field root head shift).toOption := by
  symm
  apply GoldFirst.point_agrees aligned
  intro i _ n
  apply same
  apply GoldRoleSeparation.distinct (g:=.late) _ early (by decide)
  refine ⟨GoldRoleSeparation.tag "No/trace/open/v1",by decide,?_,?_⟩
  · rw [NativeAddress.Address.bytes]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  · simp [GoldRoleSeparation.Framing,
      show GoldRoleSeparation.tag "No/trace/open/v1" ≠ GoldRoleSeparation.tag "No/fri/radix2/half/v4" by decide,
      show GoldRoleSeparation.tag "No/trace/open/v1" ≠ GoldRoleSeparation.tag "No/gold/rotated-columns/v3" by decide]

private theorem plain_spec (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .plain source proof v)
    (selector : load pre (pin v.run.pin) = some (GoldOuterReplay.selector proper .plain P source v.frame))
    (early : GoldRoleSeparation.Issued .early b) (same : Same b hash alt) :
    plain P fuel (frame .plain v) v.run.late.sel pre v.frame.late.proof alt = some v.spec := by
  obtain ⟨late,none⟩ := GoldProtocol.plain (GoldReplay.routedGeneral parsed read)
  obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources late
  obtain ⟨len,_,_,shift,_,out,_,_,_,_,_,_,_,row,_⟩ := NativeFri.sources derived
  have pair := plain_pair proper parsed read early same
  have size := GoldLate.header_size late
  have request := read.2.2.2.1
  have plan := Option.some.inj ((GoldProtocol.linkedMember read.2.1).1.symm.trans parsed)
  unfold GoldVerifier.request at request
  rw [show v.run.values = _ from none,plan] at request
  unfold plain
  refine Option.bind_eq_some_iff.mpr ⟨_,selector,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,row,?_⟩
  rw [← size]
  refine Option.bind_eq_some_iff.mpr ⟨_,shift,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨v.run.late.transcript.outside,?_,request⟩
  dsimp only [GoldOuterReplay.selector]
  rw [pair,show (frame .plain v).integer.val = v.run.pin by simp [frame,pin,len]]
  exact (outside_agrees v.run.late.sel shift early same).trans (congrArg Except.toOption out)

-- The first 72 bytes select five public counts and q, followed by
-- the canonical outside point, then the rotation. The remaining native
-- prefix after R and T is not needed for any public weight.
private theorem cells {p : PrimeField.Modulus} (fits : p.q ≤ 256^32)
    (t : NativeFri.Transcript p) (r : PaddingMask.Column → Residue p)
    (tail : Bytes) :
    let last := t.roots.tail.flatten ++ NativeAddress.cell t.terminal
    BatchBytes.readCell p.q (encoding p).cast (NativeAddress.cell t.outside ++ tail) =
      some (t.outside,tail) ∧
    GoldRotatedLate.readThree p (GoldRotatedLate.nativePrefix t r) =
      some (r,GoldRotatedLate.rowBytes t.claim ++ last) ∧
    BatchBytes.readRow p.q (encoding p).cast (GoldRotatedLate.rowBytes t.claim ++ last) =
      some (t.claim,last) := by
  have cell (x : Residue p) :
      BatchBytes.RoundTrip (BatchBytes.readCell p.q (encoding p).cast) NativeAddress.cell x :=
    BatchBytes.cell_roundtrip fits
      (PrimeField.val_lt _ _) (PrimeField.cast_val _ _)
  have three (rest : Bytes) :
      GoldRotatedLate.readThree p (GoldRotatedLate.threeBytes r ++ rest) = some (r,rest) := by
    change GoldRotatedLate.readThree p ((NativeAddress.cell (r .x) ++
      (NativeAddress.cell (r .y) ++ (NativeAddress.cell (r .z) ++ []))) ++ rest) = _
    simp only [GoldRotatedLate.readThree,List.append_nil,List.append_assoc,cell _ _,
      Option.bind_eq_bind,Option.bind_some]
    apply congrArg some
    apply Prod.ext
    · funext j; cases j <;> rfl
    · rfl
  have row (rest : Bytes) :
      BatchBytes.readRow p.q (encoding p).cast (GoldRotatedLate.rowBytes t.claim ++ rest) =
        some (t.claim,rest) := BatchBytes.row_roundtrip cell t.claim rest
  refine ⟨cell _ _,?_,row _⟩
  rw [GoldRotatedLate.nativePrefix,List.append_assoc,List.append_assoc,three]
  rfl

private theorem reduced (P : Record.Plan) (sel : Selection)
    (t : NativeFri.Transcript sel.field) (r : PaddingMask.Column → Residue sel.field) :
    GoldRequest.deriveScalar P (GoldRequest.spares P) sel (projection t.outside t.claim) r =
      GoldRequest.deriveScalar P (GoldRequest.spares P) sel t r := rfl

private theorem read_padded {M : PrimeField.Modulus} (fit : M.q ≤ 256^32)
    (t : NativeFri.Transcript M) (r : PaddingMask.Column → Residue M)
    (geometry : Bytes) (length : geometry.length = 72) (tail : Bytes) :
    openings M (geometry ++ NativeAddress.cell t.outside ++ tail)
      (GoldRotatedLate.nativePrefix t r) = some (t.outside,r,t.claim) := by
  obtain ⟨first,second,third⟩ := cells fit t r tail
  have drop : (geometry ++ NativeAddress.cell t.outside ++ tail).drop 72 =
      NativeAddress.cell t.outside ++ tail := by rw [List.append_assoc,← length,List.drop_left]
  unfold openings
  refine Option.bind_eq_some_iff.mpr ⟨_,by rw [drop]; exact first,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,second,?_⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,third,rfl⟩

private theorem padded_spec (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel .padded source proof v) :
    let t := v.run.late.transcript
    let r := GoldReplay.rotated v
    let fields := [GoldRequest.active P,GoldRequest.spares P,GoldRequest.scalarBytes P,
      GoldRequest.active P + GoldRequest.spares P,2^GoldProtocol.depth P .padded].flatMap (little 8)
    padded P v.run.late.sel (fields ++ little 32 v.run.late.sel.field.q ++
        NativeAddress.cell t.outside ++ NativeAddress.cell r.scale)
      (GoldRotatedLate.nativePrefix t r.values) = some v.spec := by
  intro t r fields
  unfold padded
  refine Option.bind_eq_some_iff.mpr ⟨_,read_padded (PrimeField.checked_fits v.run.late.sel.passed).width
    t r.values (fields ++ little 32 v.run.late.sel.field.q) (by simp [fields,little_length]) _,?_⟩
  dsimp only
  rw [reduced]
  obtain ⟨values,_,has⟩ := GoldProtocol.padded (GoldReplay.routedGeneral parsed read)
  have request := read.2.2.2.1
  have plan := Option.some.inj ((GoldProtocol.linkedMember read.2.1).1.symm.trans parsed)
  unfold GoldVerifier.request at request
  rw [show v.run.values = _ from has,plan] at request
  unfold r GoldReplay.rotated
  rw [show v.run.values = _ from has]
  exact request

private theorem keys (read : General hash fuel m source proof v) :
    roots m (frame m v) (seed v.run.late.context v.keys) = v.keys := by
  obtain ⟨_,_,_,_,_,f,parsed,_,_,_,_,first,_,_,_,_,salt⟩ := GoldProtocol.linkedMember read.2.1
  obtain rfl : f = v.frame := Option.some.inj (parsed.symm.trans read.1)
  obtain ⟨head,mode⟩ := root_eq read.2.2.1
  have nonce := (GoldProtocol.canonical read.1).2.2.2.1
  rw [← first] at head
  rw [salt] at mode
  simp only [roots,frame,seed,show (pin v.frame.nonce).val = v.frame.nonce by simp [pin,nonce],
    ← mode,← head]

private theorem loaded (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (logged : GoldPriorBytes.Logged proper m P source v hist)
    (requested : d ∈ requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec)
    (prior : ∀ key ∈ GoldReferences.watch (message d), GoldOrigin.Access hist pre key) :
    load pre (pin v.run.late.context) = some (GoldOuterReplay.last proper m P v) ∧
    load pre (pin v.run.pin) = some (GoldOuterReplay.selector proper m P source v.frame) := by
  have links : GoldOuterLinks.Linked proper m P source fuel proof v GoldReferences.watch hist :=
    ⟨parsed,read,fun {_ _} h => by rw [GoldReferences.outer h]; exact List.Subset.refl _,logged.external⟩
  obtain ⟨origin,mark,ctx⟩ := GoldPriorBytes.early_ref read logged.context requested
  have first := (links.context ctx).1
  have recover (r : GoldOuterRole.Role)
      (hit : r ∈ GoldOuterReplay.calls proper m P source v)
      (dep : GoldWatch.Depends GoldReferences.watch hist origin (digest proper r.bytes)) :
      load pre (digest proper r.bytes) = some r := by
    rw [load,prior _ mark _ dep _ (links.event hit)]
    exact GoldOuterRole.read_iff.mpr ⟨GoldOuterReplay.valid proper parsed read _ hit,rfl⟩
  have last : digest proper (GoldOuterReplay.last proper m P v).bytes =
      pin v.run.late.context := by
    rw [← GoldOuterReplay.late_context proper parsed read]
    exact Subtype.ext (by simp [pin,digest,proper])
  rw [← last] at ctx ⊢
  rw [← (GoldOuterReplay.selected proper parsed read).2] at first ⊢
  exact ⟨recover _ (by simp [GoldOuterReplay.calls]) ctx,
    recover _ (by simp [GoldOuterReplay.calls]) first⟩

private theorem via_packet {o : Frame} {sel : Selection} {late : Pin} {i t m a : Pin}
    {bs : Bytes} (eq : load pre late = some (.packet i t m a bs)) :
    spec .plain P fuel o sel pre late alt = plain P fuel o sel pre bs alt := by
  unfold spec; rw [eq]; rfl

private theorem via_context {o : Frame} {sel : Selection} {late : Pin} {i t m a d : Pin}
    {g : GoldOuterRole.Block 136} {bs : Bytes} {y : GoldOuterRole.Block 96}
    (eq : load pre late = some (.context i g t m a bs y d)) :
    spec .padded P fuel o sel pre late alt = padded P sel g.val bs := by
  unfold spec; rw [eq]; rfl

theorem reconstructed (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (logged : GoldPriorBytes.Logged proper m P source v hist)
    (requested : d ∈ requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec)
    (prior : ∀ key ∈ GoldReferences.watch (message d), GoldOrigin.Access hist pre key)
    (same : Same (message d) hash alt) :
    spec m P fuel (frame m v) v.run.late.sel pre (pin v.run.late.context) alt = some v.spec := by
  obtain ⟨last,sel⟩ := loaded proper parsed read logged requested prior
  cases m with
  | plain =>
    unfold GoldOuterReplay.last GoldOuterReplay.packet at last
    rw [via_packet last]
    exact plain_spec proper parsed read sel
      (GoldEarlyRole.recovered_input read.2.2.2.2 requested) same
  | padded =>
    simp only [GoldOuterReplay.last,GoldOuterReplay.context] at last
    rw [via_context last]
    exact padded_spec parsed read

private theorem restore_eq {role : Role} (read : General hash fuel m source proof v)
    (name : GoldEarlyRole.parse (message d) = some role)
    {fit : EarlyGeometry.depth (GoldMix.width m.r v.spec) ≤ 30}
    (resolved : GoldEarlyRole.resolve
      ⟨GoldMix.width m.r v.spec,fit,publicData v.spec,v.keys⟩
      ((GoldMix.weights hash.b3 v.run.late.context v.keys).getD []) role = some d)
    (same : Same (message d) hash alt) :
    restore m P (seed v.run.late.context v.keys) role v.keys v.spec alt = some d := by
  unfold restore
  dsimp only
  rw [dif_pos fit]
  cases role with
  | weights | fold | context => exact resolved
  | paths ctx k ls y =>
    have width := (GoldEarlyRole.sizes read.2.2.2.2).1
    have key : GoldEarlyAgenda.weightInput v.run.late.context v.keys ≠ message d := by
      intro eq
      have bad := GoldEarlyRole.injective
        (a:=.weights (seed v.run.late.context v.keys)) trivial
        (GoldEarlyRole.parse_iff.mp name).1 (by
          rw [GoldEarlyRole.bytes,GoldEarlyRole.seed_eq width]
          exact eq.trans (GoldEarlyRole.parse_iff.mp name).2.symm)
      contradiction
    have ws : GoldMix.weights alt.b3 v.run.late.context v.keys =
        GoldMix.weights hash.b3 v.run.late.context v.keys := by
      unfold GoldMix.weights
      rw [show alt.b3 (GoldMix.seed v.run.late.context v.keys ++ "weights".toUTF8.data.toList)
        (8*1024) = _ from (same _ key _).symm]
      rfl
    dsimp only
    rw [show (seed v.run.late.context v.keys).late.val = v.run.late.context by
      simp [seed,pin,width]]
    exact (show GoldEarlyRole.resolve _
      ((GoldMix.weights alt.b3 v.run.late.context v.keys).getD []) (.paths ctx k ls y) = some d by
      rw [ws];exact resolved)

theorem recovered (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (logged : GoldPriorBytes.Logged proper m P source v hist)
    (requested : d ∈ requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec)
    (prior : ∀ key ∈ GoldReferences.watch (message d), GoldOrigin.Access hist pre key)
    (same : Same (message d) hash alt) :
    recover m P fuel (frame m v) v.run.late.sel pre (message d) alt = some d := by
  obtain ⟨fit,role,found,_,_,resolved⟩ := GoldEarlyRole.recovered read.2.2.2.2 requested
  obtain ⟨r,name,seedRead⟩ := GoldOrigin.early_name read logged.context requested prior
  have eq : r = role := Option.some.inj (name.symm.trans found)
  subst r
  have data := reconstructed proper parsed read logged requested prior same
  have back := restore_eq read found resolved same
  have canonical := (GoldEarlyRole.parse_iff.mp found).2
  unfold recover
  refine Option.bind_eq_some_iff.mpr ⟨_,found,?_⟩
  cases role with
  | context => contradiction
  | fold =>
    rw [← canonical]
    exact resolved
  | weights | paths =>
    refine Option.bind_eq_some_iff.mpr ⟨_,seedRead,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨_,data,?_⟩
    rw [keys read]
    exact back

theorem geometry (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (requested : d ∈ requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec) :
    Geometry d := by
  apply GoldEarlyRegistry.geometry read.2.2.2.2 _ _ requested
  have plan := Option.some.inj ((GoldProtocol.linkedMember read.2.1).1.symm.trans parsed)
  have request := read.2.2.2.1
  unfold GoldVerifier.request at request
  rw [plan] at request
  have bytes : v.spec.bytes = GoldSample.bytes P (stored m) := by
    cases m with
    | plain =>
      obtain ⟨_,none⟩ := GoldProtocol.plain (GoldReplay.routedGeneral parsed read)
      rw [show v.run.values = _ from none] at request
      obtain ⟨_,_,_,eq⟩ := (GoldRequest.derive_iff ..).mp request
      rw [eq]; rfl
    | padded =>
      obtain ⟨_,_,has⟩ := GoldProtocol.padded (GoldReplay.routedGeneral parsed read)
      rw [show v.run.values = _ from has] at request
      obtain ⟨_,_,_,eq⟩ := (GoldRequest.deriveScalar_iff ..).mp request
      rw [eq]; rfl
  rw [GoldMix.width,bytes];rfl

-- The two accepted files and the histories after first use may differ.
-- Equality of the earlier public information fixes the entire descriptor,
-- including the 177 coefficient replies used by an early path request.
theorem matching {proof' : Bytes} {v' : View} {hist' : History} {e : Descriptor (params m P)}
    (proper : Proper hash) (proper' : Proper alt) (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) (read' : General alt fuel m source proof' v')
    (logged : GoldPriorBytes.Logged proper m P source v hist)
    (logged' : GoldPriorBytes.Logged proper' m P source v' hist')
    (requested : d ∈ requests (params m P) hash v.keys v.packet v.run.late.context m.r v.spec)
    (requested' : e ∈ requests (params m P) alt v'.keys v'.packet v'.run.late.context m.r v'.spec)
    (prior : ∀ key ∈ GoldReferences.watch (message d), GoldOrigin.Access hist pre key)
    (prior' : ∀ key ∈ GoldReferences.watch (message e), GoldOrigin.Access hist' pre key)
    (origin : frame m v = frame m v') (sel : v.run.late.sel = v'.run.late.sel)
    (eq : message d = message e) (same : Same (message d) hash alt) : d = e := by
  have left := recovered proper parsed read logged requested prior same
  have right := recovered proper' parsed read' logged' requested' prior' (alt:=alt)
    (fun _ _ _ => rfl)
  rw [origin,sel,eq] at left
  exact Option.some.inj (left.symm.trans right)

#print axioms reconstructed
#print axioms recovered
#print axioms geometry
#print axioms matching
end
end No.GoldEarlyResolve
