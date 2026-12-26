import GoldRotation

/- Semantic reads of the plain and padded profiles. Both physical modes use
   the masked early equations. In plain mode the early reserve is zero
   and the authenticated mask is the zero column. -/
namespace No.GoldLink
open Encoding LinkedRetry LinkedTrial GoldPaths GoldProtocol
open GoldMerkle (enc)
open GoldCubic (E)

abbrev mode (m : Mode) := GoldSample.Mode.masked m.r
abbrev stored : Mode → Nat | .plain => 0 | .padded => 1
abbrev width (m : Mode) (P : Record.Plan) :=
  (mode m).width (GoldSample.bytes P (stored m))
abbrev params (m : Mode) (P : Record.Plan) : Parameters :=
  ⟨GoldTrial.cap P, GoldTrial.rows P (m.h P), 2^EarlyGeometry.depth (width m P),
    GoldRate.N, match m with | .plain => 5 | .padded => 9⟩
abbrev Log (m : Mode) (P : Record.Plan) := History (params m P)
abbrev Fit (m : Mode) (P : Record.Plan) := EarlyGeometry.depth (width m P) ≤ 30

-- The authenticated table uses the frame nonce and bits tag only in
-- padded mode. In both modes it is fixed at the first declaration.
noncomputable def prior (m : Mode) (P : Record.Plan) (fit : Fit m P)
    (hist : MerklePrefix.History) (f : Frame) : GoldSample.First E :=
  fun i x => GoldCubic.embed
    (GoldTables.fixed (m.saltNonce f.nonce) .bits GoldMerkle.early (width m P) fit
      hist (NativeMerkle.pin f.early) x i)

noncomputable def oracle (m : Mode) (P : Record.Plan) (fit : Fit m P)
    (pre : GoldTables.Prefixes) (f : Frame) : GoldSample.First E :=
  prior m P fit pre.first f

abbrev exp (m : Mode) (P : Record.Plan) (first : GoldSample.First E) :=
  match m with
  | .plain => GoldTrial.experiment (Ω:=Unit) enc (mode .plain) P 0 first GoldRate.N 177
  | .padded => GoldRotation.experiment P first

variable {P : Record.Plan} {m : Mode} {r : GoldLate.Result}
  {hist : MerklePrefix.History} {f : Frame}

noncomputable def plainTable (first : GoldSample.First E) (hist : MerklePrefix.History)
    (f : Frame) (r : GoldLate.Result)
    (geo : Shape P 0 r)
    (room : GoldRequest.active P + 0 ≤ NativeProjection.size (GoldRequest.active P + 0)) :
    Late (exp .plain P first) (GoldTrial.rows P 0) r.sel where
  sched := GoldRequest.schedule P 0 r.sel
  aux := ()
  ready := trivial
  size := (GoldRequest.schedule_spec P 0 r.sel room geo.small).2.2.1
  valid := (GoldRequest.schedule_spec P 0 r.sel room geo.small).1
  reserve := (GoldRequest.lengths P 0 r.sel room).2
  order := (GoldRequest.schedule_spec P 0 r.sel room geo.small).2.1
  pairs := GoldPaths.pairs (GoldTrial.rows P 0) r
  arity := Coset.length ..
  dom := geo.domain
  depth := r.transcript.header.size.log2-1
  radix := geo.radix
  mask := GoldLate.mask hist f.late r
  table := GoldLate.rows hist f.late r

theorem length (P : Record.Plan) (m : Mode) :
    GoldProtocol.total P m = GoldSample.bytes P (stored m) := by
  cases m
  · change GoldRequest.payload P = GoldRequest.payload P + 3*0*64
    omega
  · rfl

theorem root_eq {run : Result} {keys : GoldTables.Roots}
    (ok : GoldVerifier.roots run = some keys) :
    keys.first = NativeMerkle.pin run.early ∧ keys.saltNonce = run.saltNonce := by
  obtain ⟨p,hp,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  change (if fit : run.early.length = 32 then some (⟨run.early,fit⟩ : MerklePrefix.Pin)
    else none) = some p at hp
  split at hp
  · rename_i fit
    cases hp
    split at ok <;> simp only [pure,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at ok <;> simp [NativeMerkle.pin,fit] <;> grind
  · contradiction

structure View where
  frame : Frame
  run : Result
  keys : GoldTables.Roots
  spec : GoldMix.Spec
  packet : GoldTables.Packet

variable {hash : NativeFri.Suite} {fuel : Nat} {source : String} {proof : Bytes}
  {pre : GoldTables.Prefixes} {log : Log m P} {v : View}

def Decoded (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source : String) (proof : Bytes) (v : View) :=
  GoldProtocol.parse m (NativeProjection.digest hash source) proof = some v.frame ∧
  GoldProtocol.readChecked hash fuel m source proof = some v.run ∧
  GoldVerifier.roots v.run = some v.keys ∧
  GoldVerifier.request m v.run = some v.spec ∧
  GoldMix.readChecked hash.b3 m.r v.spec v.run.late.context v.keys v.run.opening = some v.packet

def General (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source : String) (proof : Bytes) (v : View) :=
  GoldProtocol.parse m (NativeProjection.digest hash source) proof = some v.frame ∧
  GoldProtocol.readMember hash fuel m source proof = some v.run ∧
  GoldVerifier.roots v.run = some v.keys ∧
  GoldVerifier.request m v.run = some v.spec ∧
  GoldMix.readChecked hash.b3 m.r v.spec v.run.late.context v.keys v.run.opening = some v.packet

theorem Decoded.general (read : Decoded hash fuel m source proof v) :
    General hash fuel m source proof v :=
  ⟨read.1,(GoldProtocol.read_member read.2.1).1,read.2.2⟩

theorem decoded (passed : GoldVerifier.verify hash fuel m source proof = true) :
    ∃ v, Decoded hash fuel m source proof v := by
  obtain ⟨run,keys,st,pkt,h,k,r,_,early⟩ := GoldVerifier.verify_iff.mp passed
  obtain ⟨_,_,_,_,_,_,frame,parsed,_⟩ := linked h
  exact ⟨⟨frame,run,keys,st,pkt⟩,parsed,h,k,r,early⟩

def LateIssued (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (m : Mode) (P : Record.Plan) (hist : MerklePrefix.History) (log : Log m P)
    (v : View) (first : GoldSample.First E) : Prop :=
  match m with
  | .plain =>
    GoldLate.Logged proper hist v.frame.late v.run.late ∧
    LateCalls hash fuel log hist v.frame.late v.run.late ∧
    ∀ (geo : Shape P 0 v.run.late)
      (room : GoldRequest.active P + 0 ≤ NativeProjection.size (GoldRequest.active P + 0)),
      Seen log (.outside (plainTable first hist v.frame v.run.late geo room))
        v.run.late.transcript.outside
  | .padded =>
    ∀ values, v.run.values = some values →
      let r : GoldRotatedLate.Result := ⟨v.run.late,values⟩
      GoldRotatedLate.Logged proper hist v.frame.nonce v.frame.late r ∧
      GoldRotation.Calls hash fuel log hist v.frame.nonce P (NativeProjection.digest hash source)
        (NativeProjection.digest hash (Compare.render (GoldRequest.ring P)))
        v.run.pin v.frame.late r ∧
      ∀ geo : GoldRotation.Geometry P r,
        Seen log (.outside (GoldRotation.table P first hist v.frame.nonce v.frame.late r geo))
          v.run.late.transcript.outside

-- Both released profiles check that the projection cap vanishes.
-- The concrete selector is still checked by readChecked. Its SHAKE
-- inputs do not need typed entries in the soundness experiment.
structure AfterSelection (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (pre : GoldTables.Prefixes) (hist : MerklePrefix.History)
    (log : Log m P) (v : View) : Prop where
  earlyRoots : GoldTables.Logged v.keys pre hist v.packet
  early : EarlyCalls hash log pre v.keys v.packet v.run.late.context m.r v.spec
  late : ∀ fit : Fit m P,
    LateIssued proper fuel source m P hist log v (oracle m P fit pre v.frame)

structure Coverage (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (pre : GoldTables.Prefixes) (hist : MerklePrefix.History)
    (log : Log m P) (v : View) : Prop where
  earlyRoots : GoldTables.Logged v.keys pre hist v.packet
  early : EarlyCalls hash log pre v.keys v.packet v.run.late.context m.r v.spec
  candidates : ∀ (fit : Fit m P) (i : PriorFixation.Counter), i.val ≤ v.run.late.sel.counter →
    Seen log (.candidate (exp m P (oracle m P fit pre v.frame)))
      (NativeRetry.pair (hash.shake (PriorFixation.projection (NativeMerkle.pin v.run.pin) i) 32))
  late : ∀ fit : Fit m P,
    LateIssued proper fuel source m P hist log v (oracle m P fit pre v.frame)

theorem Coverage.after {proper : NativeMerkle.Proper hash}
    (c : Coverage proper fuel source pre hist log v) :
    AfterSelection proper fuel source pre hist log v :=
  ⟨c.earlyRoots,c.early,c.late⟩

def preimageFor (hash : NativeFri.Suite) (m : Mode) (P : Record.Plan) (source : String)
    (frame : Frame) :=
  preimage m P (NativeProjection.digest hash source)
    (NativeProjection.digest hash (Compare.render (GoldRequest.ring P))) frame.nonce frame.early

theorem facts (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) :
    v.run.pin = hash.b3 (preimageFor hash m P source v.frame) 32 ∧
    GoldSample.bytes P (stored m) ≤ 2^20 ∧ width m P < 2^30 ∧ Fit m P ∧
    0 < outsideSize (params m P).late (params m P).exclusions := by
  obtain ⟨found,checked,_⟩ := read
  obtain ⟨plan,_,limit,_,_,f,hit,_,pin,lateOk,_⟩ := linkedMember checked
  obtain rfl : P = v.run.plan := Option.some.inj (parsed.symm.trans plan)
  have same := Option.some.inj (hit.symm.trans found)
  subst f
  rw [length] at limit
  have room : width m v.run.plan < 2^30 := by
    simp only [width,GoldSample.Mode.width,EarlyMasked.width]
    omega
  refine ⟨pin,by omega,room,(EarlyGeometry.fits _).mpr room,?_⟩
  cases m with
  | plain =>
    have verified := (GoldProtocol.plain lateOk).1
    obtain ⟨_,_,_,_,_,derive⟩ := GoldLate.sources verified
    have header : v.run.reply.late.transcript.header.size = 4*GoldTrial.rows v.run.plan 0 :=
      GoldLate.header_size verified
    have size := (NativeFri.parse_size (NativeFri.sources derive).2.1).2.1
    change 0 < outsideSize (GoldTrial.rows v.run.plan 0) 5
    unfold outsideSize
    omega
  | padded =>
    obtain ⟨_,verified,_⟩ := GoldProtocol.padded lateOk
    obtain ⟨_,_,cap,_⟩ := GoldRotatedLate.sources verified
    change 0 < outsideSize (GoldTrial.rows v.run.plan (GoldRequest.spares v.run.plan)) 9
    rw [GoldRotation.row_count]
    unfold outsideSize GoldRotation.used
    omega

theorem properties (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v) :
    v.run.pin = hash.b3 (preimageFor hash m P source v.frame) 32 ∧
    GoldSample.bytes P (stored m) ≤ 2^20 ∧ width m P < 2^30 ∧ Fit m P ∧
    GoldTrial.cap P = 0 ∧ 0 < outsideSize (params m P).late (params m P).exclusions := by
  obtain ⟨pin,limit,room,fit,space⟩ := facts parsed read.general
  have mem := GoldProtocol.read_member read.2.1
  have same := Option.some.inj (parsed.symm.trans (linkedMember mem.1).1)
  refine ⟨pin,limit,room,fit,?_,space⟩
  rw [same]
  exact eq_of_beq mem.2

def Accepted (P : Record.Plan) (first : GoldSample.First E) : (m : Mode) → Log m P → Prop
  | .plain, h => GoldRetry.Accepted enc (mode .plain) P 0 GoldRate.N h first
  | .padded, h => ReserveRetry.Accepted enc (mode .padded) P (GoldRequest.spares P) GoldRate.N h first

def Agrees (P : Record.Plan) (header : Bytes) (first : GoldSample.First E) :
    (m : Mode) → Log m P → Prop
  | .plain, h => GoldRetry.Agrees enc (mode .plain) P 0 GoldRate.N h header first
  | .padded, h => ReserveRetry.Agrees enc (mode .padded) P (GoldRequest.spares P) GoldRate.N h header first

theorem initial_of_calls (proper : NativeMerkle.Proper hash)
    (safe : MerklePrefix.Safe hist) (roots : GoldTables.Logged v.keys pre hist v.packet)
    (early : EarlyCalls hash log pre v.keys v.packet v.run.late.context m.r v.spec)
    (fit : Fit m P) (root : v.frame.early = v.run.early)
    (nonce : v.run.saltNonce = m.saltNonce v.frame.nonce)
    (keys : GoldVerifier.roots v.run = some v.keys)
    (earlyRead : GoldMix.readChecked hash.b3 m.r v.spec v.run.late.context
      v.keys v.run.opening = some v.packet)
    (len : v.spec.bytes = GoldSample.bytes P (stored m)) :
    GoldRetry.EarlyFor enc (mode m) (GoldSample.bytes P (stored m)) log
      (oracle m P fit pre v.frame) v.spec 177 := by
  have widthEq : GoldMix.width m.r v.spec = width m P := by rw [GoldMix.width,len]; rfl
  have fits : EarlyGeometry.depth (GoldMix.width m.r v.spec) ≤ 30 := by rw [widthEq]; exact fit
  have proof := GoldPaths.early proper safe roots earlyRead early fits
    (by rw [widthEq])
  have eq : first (GoldMix.width m.r v.spec) fits pre v.keys = oracle m P fit pre v.frame := by
    obtain ⟨same,salt⟩ := root_eq keys
    rw [← root] at same
    unfold first oracle prior
    rw [same,salt,nonce]
    generalize GoldMix.width m.r v.spec = w at widthEq fits ⊢
    subst w
    rfl
  rw [eq,len] at proof
  exact proof

theorem initial (proper : NativeMerkle.Proper hash)
    (safe : MerklePrefix.Safe hist) (logged : Coverage proper fuel source pre hist log v)
    (fit : Fit m P) (root : v.frame.early = v.run.early)
    (nonce : v.run.saltNonce = m.saltNonce v.frame.nonce)
    (keys : GoldVerifier.roots v.run = some v.keys)
    (earlyRead : GoldMix.readChecked hash.b3 m.r v.spec v.run.late.context
      v.keys v.run.opening = some v.packet)
    (len : v.spec.bytes = GoldSample.bytes P (stored m)) :
    GoldRetry.EarlyFor enc (mode m) (GoldSample.bytes P (stored m)) log
      (oracle m P fit pre v.frame) v.spec 177 :=
  initial_of_calls proper safe logged.earlyRoots logged.early fit root nonce keys earlyRead len

theorem accepted_after (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v)
    (safe : MerklePrefix.Safe hist) (logged : AfterSelection proper fuel source pre hist log v)
    (fit : Fit m P) :
    Accepted P (oracle m P fit pre v.frame) m log := by
  have zero := (properties parsed read).2.2.2.2.1
  obtain ⟨found,checked,keys,request,earlyRead⟩ := read
  obtain ⟨plan,_,_,_,_,chosen,f,hit,_,pin,lateOk,_,root,_,_,_,_,nonce⟩ := linked checked
  obtain rfl : P = v.run.plan := Option.some.inj (parsed.symm.trans plan)
  have same := Option.some.inj (hit.symm.trans found)
  subst f
  let A := oracle m v.run.plan fit pre v.frame
  have selected : Allowed log (exp m v.run.plan A) v.run.late.sel := .inl zero
  have start := initial_of_calls proper safe logged.earlyRoots logged.early fit root nonce keys earlyRead
  have issued := logged.late fit
  unfold GoldVerifier.request at request
  cases m with
  | plain =>
    obtain ⟨lateRead,none⟩ := GoldProtocol.plain lateOk
    rw [show v.run.values = _ from none] at request
    obtain ⟨room,reply,agree,spec⟩ := (GoldRequest.derive_iff ..).mp request
    obtain ⟨loggedRoots,calls,point⟩ := issued
    have geo := shape lateRead
    let L := plainTable A hist v.frame v.run.late geo room
    have early := start (by rw [spec]; rfl)
    rw [spec] at early
    exact ⟨177,v.run.late.sel,L,v.run.late.transcript.outside,
      (v.run.late.transcript.claimAt,reply),selected,point geo room,geo.outside,agree,
      GoldPaths.late proper safe lateRead loggedRoots rfl calls,early⟩
  | padded =>
    obtain ⟨vals,lateRead,someValues⟩ := GoldProtocol.padded lateOk
    rw [show v.run.values = _ from someValues] at request
    obtain ⟨_,reply,agree,spec⟩ := (GoldRequest.deriveScalar_iff ..).mp request
    obtain ⟨loggedRoots,calls,point⟩ := issued vals someValues
    let res : GoldRotatedLate.Result := ⟨v.run.late,vals⟩
    have geo := GoldRotation.geometry lateRead
    let L := GoldRotation.table v.run.plan A hist v.frame.nonce v.frame.late res geo
    let msg : ReserveTrial.Reply v.run.late.sel := ⟨v.run.late.transcript.claimAt,vals,reply⟩
    have early := start (by rw [spec]; rfl)
    rw [spec] at early
    refine ⟨177,v.run.late.sel,L,v.run.late.transcript.outside,msg,selected,point geo,
      ⟨geo.shape.outside.1,geo.shape.outside.2.1,fun x hx =>
        ⟨geo.shape.outside.2.2 x hx,geo.extra x hx⟩⟩,agree,?_,early⟩
    change Checked log .late L.pairs L.mask
      (ScaledMix.columns _ L.sched.reserve.length _ _ _ _ _ _)
    rw [L.reserve]
    exact GoldRotation.checked proper safe lateRead loggedRoots rfl calls

theorem accepted (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v)
    (safe : MerklePrefix.Safe hist) (logged : Coverage proper fuel source pre hist log v)
    (fit : Fit m P) :
    Accepted P (oracle m P fit pre v.frame) m log :=
  accepted_after proper parsed read safe logged.after fit

-- After a declaration the rest of the history cannot change the first
-- oracle. Express the conclusion without choosing any log cut.
theorem unchanged (fit : Fit m P) (root : v.keys.first = NativeMerkle.pin v.frame.early)
    (logged : GoldTables.Logged v.keys pre hist v.packet) :
    prior m P fit hist v.frame = oracle m P fit pre v.frame := by
  obtain ⟨⟨later,rfl⟩,decl⟩ := logged.first
  funext i x
  simp only [oracle,prior,← root]
  rw [GoldTables.stable decl later]

def Covered (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (source : String) (proof : Bytes) (hist : MerklePrefix.History) (log : Log m P) :=
  ∀ v, Decoded hash fuel m source proof v → ∃ pre, Coverage proper fuel source pre hist log v

def Meaning (hash : NativeFri.Suite) (fuel : Nat) (source : String) (proof : Bytes)
    (hist : MerklePrefix.History) (log : Log m P) :=
  ∃ (v : View) (fit : Fit m P), Decoded hash fuel m source proof v ∧
    v.run.plan = P ∧ proof = emit m (NativeProjection.digest hash source) v.frame ∧
    v.run.pin = hash.b3 (preimageFor hash m P source v.frame) 32 ∧
    NativeProjection.First hash v.run.pin v.run.late.sel ∧
    Agrees P (preimageFor hash m P source v.frame) (prior m P fit hist v.frame) m log

def Linked (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (source : String) (proof : Bytes) (hist : MerklePrefix.History) (log : Log m P) :=
  ∀ v, Decoded hash fuel m source proof v → ∃ pre, AfterSelection proper fuel source pre hist log v

theorem Covered.linked {proper : NativeMerkle.Proper hash}
    (c : Covered proper fuel source proof hist log) :
    Linked proper fuel source proof hist log := by
  intro v read
  obtain ⟨pre,all⟩ := c v read
  exact ⟨pre,all.after⟩

theorem coherent_after (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (rootsSafe : MerklePrefix.Safe hist) (safe : Safe log)
    (coverage : Linked proper fuel source proof hist log)
    (passed : GoldVerifier.verify hash fuel m source proof = true) :
    Meaning hash fuel source proof hist log := by
  obtain ⟨v,read⟩ := decoded passed
  obtain ⟨pre,logged⟩ := coverage v read
  obtain ⟨pin,limit,room,fit,_⟩ := properties parsed read
  have evidence := accepted_after proper parsed read rootsSafe logged fit
  obtain ⟨plan,_,_,_,_,selected,f,parsedFrame,canonical,_,_,_,early,_⟩ := linked read.2.1
  have same := Option.some.inj (parsedFrame.symm.trans read.1)
  subst f
  refine ⟨v,fit,read,Option.some.inj (plan.symm.trans parsed),canonical,pin,selected,?_⟩
  rw [unchanged fit (by rw [early]; exact (root_eq read.2.2.1).1) logged.earlyRoots]
  cases m with
  | plain => exact GoldRetry.coherent (RetainedRecord.valid parsed) _ limit room safe evidence
  | padded => exact ReserveRetry.coherent (RetainedRecord.valid parsed) _ limit room safe evidence

theorem coherent (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (rootsSafe : MerklePrefix.Safe hist) (safe : Safe log)
    (coverage : Covered proper fuel source proof hist log)
    (passed : GoldVerifier.verify hash fuel m source proof = true) :
    Meaning hash fuel source proof hist log :=
  coherent_after proper parsed rootsSafe safe coverage.linked passed

-- First-issuance laws hold on the full population, including rejected
-- attempts. A tape can submit many files. We charge it only once.
theorem sound_after {Ω : Type} {suite : Ω → NativeFri.Suite} {files : Ω → List Bytes}
    {tapes : List Ω} {z : List Stage} {result : Ω → Log m P}
    {digests : Ω → MerklePrefix.History} {D R : Nat}
    (proper : ∀ ω, NativeMerkle.Proper (suite ω))
    (parsed : TextRecord.decodePlan source = some P)
    (coverage : ∀ ω ∈ tapes, MerklePrefix.Safe (digests ω) → ∀ b ∈ files ω,
      Linked (proper ω) fuel source b (digests ω) (result ω))
    (roots : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (proper ω) msg)
      digests tapes [] D R)
    (search : Search z tapes result) :
    let p := params m P
    let bad := fun ω => ∃ b ∈ files ω, GoldVerifier.verify (suite ω) fuel m source b = true ∧
      ¬Meaning (suite ω) fuel source b (digests ω) (result ω)
    2^256 * p.den * Distance.count tapes bad ≤
      (p.den * (D*R + 3*(D*(D-1)/2)) + 2^256 * LinkedRetry.total p z) * tapes.length := by
  intro p bad
  have cost := MerklePrefix.bound roots
  by_cases live : ∃ ω ∈ tapes, bad ω
  · obtain ⟨ω,_,b,_,hit,_⟩ := live
    obtain ⟨v,read⟩ := decoded hit
    have room := (properties parsed read).2.2.2.2.2
    have risky := unsafe_bound (p:=p) (show 0 < GoldRate.N from by decide)
      room search
    have both := Distance.union tapes (P:=fun ω => ¬MerklePrefix.Safe (digests ω))
      (Q:=fun ω => ¬Safe (result ω))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Distance.mono _) both))
    · rw [Nat.mul_add,Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.mul_comm (2^256),Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ cost
      · rw [Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ risky
    · rintro t mem ⟨file,submitted,pass,wrong⟩
      apply Classical.or_iff_not_imp_left.mpr
      intro ok
      exact fun safe => wrong
        (coherent_after _ parsed (Classical.byContradiction ok) safe (coverage t mem (Classical.byContradiction ok) file submitted) pass)
  · rw [Distance.count_zero (fun ω mem hit => live ⟨ω,mem,hit⟩),Nat.mul_zero]
    exact Nat.zero_le _

theorem sound {Ω : Type} {suite : Ω → NativeFri.Suite} {files : Ω → List Bytes}
    {tapes : List Ω} {z : List Stage} {result : Ω → Log m P}
    {digests : Ω → MerklePrefix.History} {D R : Nat}
    (proper : ∀ ω, NativeMerkle.Proper (suite ω))
    (parsed : TextRecord.decodePlan source = some P)
    (coverage : ∀ ω ∈ tapes, ∀ b ∈ files ω,
      Covered (proper ω) fuel source b (digests ω) (result ω))
    (roots : MerklePrefix.Run (fun msg ω => NativeMerkle.digest (proper ω) msg)
      digests tapes [] D R)
    (search : Search z tapes result) :
    let p := params m P
    let bad := fun ω => ∃ b ∈ files ω, GoldVerifier.verify (suite ω) fuel m source b = true ∧
      ¬Meaning (suite ω) fuel source b (digests ω) (result ω)
    2^256 * p.den * Distance.count tapes bad ≤
      (p.den * (D*R + 3*(D*(D-1)/2)) + 2^256 * LinkedRetry.total p z) * tapes.length :=
  sound_after proper parsed (fun w hw _ b hb => (coverage w hw b hb).linked) roots search

#print axioms accepted_after
#print axioms coherent_after
#print axioms sound_after
#print axioms decoded
#print axioms properties
#print axioms initial
#print axioms accepted
#print axioms unchanged
#print axioms coherent
#print axioms sound
end No.GoldLink
