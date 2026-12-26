import JointRounds
import WordOpening

/- One fixed script. The earlier trace observations and the later
   masked packet share their reserve and first reply. The transcript
   omits commitments, authentication evidence and the integer input. -/
namespace No.TraceRounds
open PrimeField PaddingMask RetainedRecord Encoding
open LateMask (Coin ideal reduce Close)
open FrameView (withMask)
noncomputable section
set_option exponentiation.threshold 512

variable {P : Record.Plan} {c : Profile P} {h : Nat} {Q : Modulus}
  {s : Schedule (Residue Q)} {xs : List (Residue Q)}
  {header payload : Bytes} {ins words : List Nat}

abbrev rows (P : Record.Plan) (c : Profile P) := Rows.retained P c
abbrev draws (P : Record.Plan) (c : Profile P) (h : Nat) :=
  SupportOpening.draws (rows P c) h

structure Script (P : Record.Plan) (c : Profile P) (h : Nat)
    {Q : Modulus} (s : Schedule (Residue Q)) where
  u : Residue Q
  weights : List (Residue Q)
  ask : MaskedView.Ask (Residue Q)
  steps : Nat
  a : Residue Q
  b : Residue Q
  r : List (Residue Q)
  scale : Residue Q
  z : List (Residue Q)
  valid : s.Valid
  size : s.reserve.length = h
  order : s.active.map s.selectors = MaskedWire.selectors (rows P c)
  opening : ∃ ks, s.points = u::ks
  width : weights.length = 16
  lane : 0 < (SupportFrame.shape (rows P c) h).positions.length
  rLen : r.length = WordWeights.depth P c h
  zLen : z.length = WordWeights.depth P c h
  good : ByteRound.eqWeights z (8*(widths P c).sum+(draws P c h-1)) ≠ 0

variable (d : Script P c h s)

def publicData : JointRounds.Public (Residue Q) (MaskedView.View (Residue Q)) 4 where
  rule := ByteRound.prefixFor 2 (encoding Q).cast
  support := PayloadBits.support _ (widths P c).sum
  request _ := WordOpening.requests P c h s (encoding Q).cast d.u d.a d.b
  target v := WireSumcheck.combine d.a d.b (JointOpening.first v)
  r := d.r
  scale := d.scale

def trace (record : Rows.Witness (rows P c)) (m : MaskedView.Space s.n xs)
    (pair : s.Coins × Residue Q) :=
  (MaskedView.actual s record (encoding Q) xs d.u d.weights d.ask d.steps pair.1 m,pair.2)

def pair (record : Rows.Witness (rows P c)) (payload : Bytes)
    (sample : MaskedView.Space s.n xs × List Coin) :=
  trace d record sample.1 (WordTerminal.view (encoding Q).cast payload (draws P c h) d.z
    (FrameView.reserve s h) (reduce Q sample.2))

-- This is direct equality to an evaluation on the actual table. It is
-- used only to construct the honest arithmetic packet.
def direct : PublicCheck.Authenticator (Residue Q) (WireSumcheck.Vector (Residue Q)) Unit :=
  fun v z y _ => decide (y = WireSumcheck.evaluate v z)

def physical (payload : Bytes) (cs : List Coin) :=
  payload ++ cs.flatMap (fun t => little 64 t.val)

def table (P : Record.Plan) (c : Profile P) (h : Nat) (Q : Modulus)
    (payload : Bytes) (cs : List Coin) :=
  WordWeights.cells P c h (encoding Q).cast (physical payload cs)

theorem scatter (header : Bytes) (read : reconstructWith P c payload = some (ins,words))
    {cs : List Coin} (len : cs.length = draws P c h) :
    SupportBody.read P c h header (physical payload cs) =
      some (SupportFrame.witness header (.ofRead read) h cs) := by
  obtain ⟨ok,_,eq,_⟩ := priorWith read
  refine SupportBody.read_iff.mpr ⟨ok,rfl,SupportFrame.zero_padding _ _ _ _,?_⟩
  rw [SupportBody.body,SupportFrame.packed_eq header (.ofRead read) len]
  exact congrArg (· ++ _) eq

theorem paired (header : Bytes) (read : reconstructWith P c payload = some (ins,words))
    (m : MaskedView.Space s.n xs) {cs : List Coin} (len : cs.length = draws P c h) :
    let t := pair d (.ofRead read) payload (m,cs)
    let x := SupportFrame.witness header (Rows.Witness.ofRead read) h cs
    JointOpening.first t.1 =
      MaskedWire.respond s x.record (encoding Q).cast (PublicMatrix.coins x s (encoding Q).cast d.size) d.u ∧
    t.2 = WireSumcheck.evaluate (table P c h Q payload cs) d.z := by
  obtain ⟨_,start⟩ := d.opening
  constructor
  · simp only [pair,trace,WordTerminal.view]
    rw [JointOpening.first_eq s _ _ start]
    exact WordTerminal.reply_eq header _ s d.size cs len d.lane d.u
  · have hit := scatter header read len
    have pre := List.take_left (l₁:=payload) (l₂:=cs.flatMap fun t => little 64 t.val)
    have size := (exact_sizeWith.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)).2
    rw [size] at pre
    rw [table,WordWeights.packed _ hit,SupportFrame.packed_eq header (.ofRead read) len,physical,pre]
    rfl

abbrev Tapes (d : Script P c h s) := RoundMask.Tape (Residue Q) 4 d.z.length

def Compatible (record : Rows.Witness (rows P c)) (payload : Bytes)
    (make : List Coin → Tapes d) : Prop :=
  ∀ cs, cs.length = draws P c h → ∀ {xs} (m : MaskedView.Space s.n xs),
    JointRounds.Accepted (publicData d) d.z direct (table P c h Q payload cs)
      (pair d record payload (m,cs)) (make cs)

private def blank (F : Type) [OfNat F 0] : (n : Nat) → RoundMask.Tape F 4 n
  | 0 => ()
  | n+1 => (fun _ => 0,blank F n)

-- WordOpening.complete supplies the original, ordered packet. The same
-- unmasked coefficients work for every independent polynomial mask.
theorem honest (header : Bytes) (read : reconstructWith P c payload = some (ins,words)) :
    ∃ make, Compatible d (.ofRead read) payload make := by
  have one (cs : List Coin) :
      ∃ t : Tapes d, cs.length = draws P c h → ∀ {xs} (m : MaskedView.Space s.n xs),
        JointRounds.Accepted (publicData d) d.z direct (table P c h Q payload cs)
          (pair d (.ofRead read) payload (m,cs)) t := by
    by_cases len : cs.length = draws P c h
    case neg => exact ⟨blank _ _,fun eq => False.elim (len eq)⟩
    let key := table P c h Q payload cs
    have hit := scatter header read len
    obtain ⟨_,opening⟩ := d.opening
    have away := d.valid.outside d.u (by rw [opening]; simp)
    obtain ⟨_,pack⟩ := WordOpening.complete (auth:=direct) (key:=key)
      (encoding Q) hit d.valid d.size away (fun _ _ => ⟨(),by simp [direct,key,table]⟩)
    obtain ⟨pkt,_,ok⟩ := pack (d.a::d.b::(d.r ++ d.scale::d.z))
      (by simp only [List.length_cons,List.length_append,d.rLen,d.zLen])
    rw [CombinedPacket.verify,← d.rLen] at ok
    have check := ok
    simp only [CombinedPacket.verifyOne,List.drop_left,List.take_left,Bool.and_eq_true] at check
    have scalar : pkt.terminal = WireSumcheck.evaluate key d.z := by
      have evidence := check.1.2
      cases eq : pkt.opening with
      | none => rw [eq] at evidence; contradiction
      | some _ => rw [eq] at evidence; exact of_decide_eq_true evidence
    obtain ⟨t,flat,_⟩ := RoundMask.original (of_decide_eq_true check.2)
    refine ⟨t,fun _ _ m => ⟨pkt.opening,?_⟩⟩
    obtain ⟨reply,value⟩ := paired d header read m len
    simp only [publicData,flat,reply,value]
    rw [← show pkt.terminal = WireSumcheck.evaluate (table P c h Q payload cs) d.z from scalar]
    exact ok
  exact ⟨fun cs => (one cs).choose,fun cs => (one cs).choose_spec⟩

-- The unused lane draws contribute only multiplicity to the reference.
-- The newly sampled terminal scalar is independent of the trace view.
def extend (Q : Modulus) (k h : Nat) (v : MaskedView.View (Residue Q)) :=
  (ideal Q (k-1-3*h)).flatMap fun _ => (WordTerminal.field Q).map (v,·)

def reference (dom : Extraction.Domain s.n xs) :=
  let prior := (MaskSampler.vectors Q dom).flatMap fun m =>
    (FrameView.reserves s h).map (MaskedView.simulate s (encoding Q) (rows P c) xs
      d.u d.weights d.ask d.steps m)
  prior.flatMap (extend Q (draws P c h) h)

private theorem reserve_order (s : Schedule (Residue Q)) {k h : Nat}
    (size : s.reserve.length = h) (live : 3*h < k) :
    WordTerminal.reference Q k (FrameView.reserve s h) =
      (FrameView.reserves s h).flatMap fun c =>
        (ideal Q (k-1-3*h)).flatMap fun _ => (WordTerminal.field Q).map (c,·) := by
  have eq := FrameView.split_order s (k-1-3*h) (fun _ => ()) size
  rw [show 3*h+(k-1-3*h) = k-1 by omega] at eq
  have res := congrArg (List.flatMap fun t : s.Coins × Unit =>
    (WordTerminal.field Q).map (t.1,·)) eq
  simpa only [WordTerminal.reference,List.flatMap_map,List.flatMap_assoc] using res

theorem trace_uniform (record : Rows.Witness (rows P c))
    (yes : Record.check P record.inputs = true) (dom : Extraction.Domain s.n xs)
    (away : ∀ t ∈ xs, t ≠ d.u) :
    (withMask (MaskSampler.vectors Q dom) (trace d record)
      (WordTerminal.reference Q (draws P c h) (FrameView.reserve s h))).Perm (reference d dom) := by
  obtain ⟨_,start⟩ := d.opening
  obtain ⟨once,full⟩ := FrameView.reserves_uniform s d.valid d.size
  obtain ⟨_,unique,complete⟩ := MaskSampler.exact_space Q dom
  have perm := MaskedView.uniform s record (encoding Q) d.valid start d.order yes dom away
    d.width d.ask d.steps _ once full _ unique complete
  let real := MaskedView.actual s record (encoding Q) xs d.u d.weights d.ask d.steps
  have swap := MaskedView.swap (MaskSampler.vectors Q dom) (FrameView.reserves s h)
    (fun m c => real c m)
  have joint := (swap.trans perm).flatMap_right (extend Q (draws P c h) h)
  rw [reserve_order s d.size (WordTerminal.last_lane.mpr d.lane)]
  simpa only [withMask,List.map_flatMap,List.map_map,Function.comp_def,List.flatMap_assoc,
    List.flatMap_map,extend,real,trace,reference] using joint

def real (record : Rows.Witness (rows P c)) (payload : Bytes) (dom : Extraction.Domain s.n xs)
    (all : List (Tapes d)) (make : List Coin → Tapes d) (raw : List (List Coin)) :=
  let inputs := withMask (MaskSampler.vectors Q dom) Prod.mk raw
  withMask all (JointRounds.observe d.z (pair d record payload (xs:=xs))
    (fun sample => make sample.2)) inputs

def simulate (dom : Extraction.Domain s.n xs) (all : List (Tapes d)) :=
  withMask all (JointRounds.simulate (publicData d) d.z) (reference d dom)

/-- All original chunks are masked using the same public path. The
    scalar in the simulation determines the final public check. -/
theorem packets (record : Rows.Witness (rows P c)) (dom : Extraction.Domain s.n xs)
    (odd : (2 : Residue Q) ≠ 0)
    (all : List (Tapes d)) (once : all.Nodup) (full : ∀ t, t ∈ all)
    (make : List Coin → Tapes d) (correct : Compatible d record payload make)
    (raw : List (List Coin)) (len : ∀ cs ∈ raw, cs.length = draws P c h) :
    let observations := (raw.map (reduce Q)).map
      (WordTerminal.view (encoding Q).cast payload (draws P c h) d.z (FrameView.reserve s h))
    (real d record payload dom all make raw).Perm
      (withMask all (JointRounds.simulate (publicData d) d.z)
        (withMask (MaskSampler.vectors Q dom) (trace d record) observations)) := by
  intro observations
  let inputs := withMask (MaskSampler.vectors Q dom) Prod.mk raw
  let data := pair d record payload (xs:=xs)
  let key := fun t : MaskedView.Space s.n xs × List Coin => table P c h Q payload t.2
  have move := JointRounds.replaceAt (publicData d) d.z (auth:=direct) (key:=key)
    odd all once full inputs data (fun t => make t.2) (by
      intro t mem
      obtain ⟨m,_,rest⟩ := List.mem_flatMap.mp mem
      obtain ⟨cs,hit,rfl⟩ := List.mem_map.mp rest
      exact correct cs (len cs hit) m)
  simpa only [inputs,data,pair,real,withMask,List.map_flatMap,List.map_map,Function.comp_def,
    observations] using move

-- Transfer the one shared selected input first. Multiplying by either
-- independent mask population incurs no additional reduction loss.
theorem selected (header : Bytes) (read : reconstructWith P c payload = some (ins,words))
    (yes : Record.check P ins = true)
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    (d : Script P c h s) {xs : List (Residue sel.field)} (dom : Extraction.Domain s.n xs)
    (away : ∀ t ∈ xs, t ≠ d.u)
    (all : List (Tapes d)) (once : all.Nodup) (full : ∀ t, t ∈ all)
    (make : List Coin → Tapes d) (correct : Compatible d (.ofRead read) payload make)
    {copies : Nat} {worlds : LateMask.Worlds}
    (joint : LateMask.Joint (draws P c h) copies (SupportFrame.input header payload) worlds) :
    let k := draws P c h
    let raw := LateMask.branch k (SupportFrame.input header payload) worlds (some sel)
    let actual := real d (.ofRead read) payload dom all make raw
    let sim := simulate d dom all
    sel.field.q < 2^254 ∧ Close k sel.field.q actual sim ∧ Close k sel.field.q sim actual := by
  intro k raw actual sim
  let record := Rows.Witness.ofRead read
  have len := (exact_sizeWith.mp (Option.isSome_iff_exists.mpr ⟨_,read⟩)).2
  obtain ⟨short,_,near⟩ := WordTerminal.selected header payload (rows P c) h d.lane sel d.z
    (by rw [len]; exact d.zLen) (by rw [len]; exact d.good) (FrameView.reserve s h) joint
  have prior := FrameView.product near (MaskSampler.vectors sel.field dom) (trace d record)
  have masked := FrameView.permute prior.symm (trace_uniform d record yes dom away)
  have extended := FrameView.product masked.symm all (JointRounds.simulate (publicData d) d.z)
  have size (cs) (mem : cs ∈ raw) : cs.length = k := by
    obtain ⟨_,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ys,input,more⟩ := List.mem_flatMap.mp (List.mem_filter.mp hit).1
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp more
    exact LateMask.draw_length input
  have move := packets d record dom (checked_odd sel.passed) all once full make correct raw size
  have result := FrameView.permute extended move.symm
  exact ⟨short,result.symm,result⟩

-- Four independent field elements per round. This population is a
-- symbolic finite product, in the same order as RoundMask.flat.
def quartics (Q : Modulus) : (n : Nat) → List (RoundMask.Tape (Residue Q) 4 n)
  | 0 => [()]
  | n+1 =>
    let rows := (ideal Q 4).map fun cs (i : Fin 4) => cs[i.val]?.getD 0
    rows.flatMap fun row => (quartics Q n).map (row,·)

theorem quartics_uniform (Q : Modulus) (n : Nat) :
    (quartics Q n).Nodup ∧ ∀ t, t ∈ quartics Q n := by
  induction n with
  | zero => simp [quartics]; intro t; cases t; rfl
  | succ n ih =>
    obtain ⟨once,full⟩ := FrameView.cells_uniform Q 4
    rw [quartics]
    constructor
    · apply List.pairwise_flatMap.mpr
      constructor
      · exact fun _ _ => List.pairwise_map.mpr (List.Pairwise.imp
          (fun ne eq => ne (Prod.mk.inj eq).2) ih.1)
      · apply List.Pairwise.imp _ once
        intro a b ne x hx y hy
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        exact fun eq => ne (Prod.mk.inj eq).1
    · rintro ⟨head,tail⟩
      exact List.mem_flatMap.mpr ⟨head,full _,List.mem_map.mpr ⟨tail,ih.2 _,rfl⟩⟩

/-- One honest record and one fixed, good path. The reference has no
    private record or integer body. The observation excludes all
    commitment and authentication data, and covers a single packet. -/
theorem joined (header : Bytes) (read : reconstructWith P c payload = some (ins,words))
    (yes : Record.check P ins = true)
    (sel : NativeProjection.Selection) {s : Schedule (Residue sel.field)}
    (d : Script P c h s) {xs : List (Residue sel.field)} (dom : Extraction.Domain s.n xs)
    (away : ∀ t ∈ xs, t ≠ d.u)
    {copies : Nat} {worlds : LateMask.Worlds}
    (joint : LateMask.Joint (draws P c h) copies (SupportFrame.input header payload) worlds) :
    let k := draws P c h
    let raw := LateMask.branch k (SupportFrame.input header payload) worlds (some sel)
    let all := quartics sel.field d.z.length
    let actual := real d (.ofRead read) payload dom all (honest d header read).choose raw
    let sim := simulate d dom all
    sel.field.q < 2^254 ∧ Close k sel.field.q actual sim ∧ Close k sel.field.q sim actual := by
  obtain ⟨once,full⟩ := quartics_uniform sel.field d.z.length
  exact selected header read yes sel d dom away _ once full _ (honest d header read).choose_spec joint

#print axioms paired
#print axioms honest
#print axioms trace_uniform
#print axioms packets
#print axioms selected
#print axioms quartics_uniform
#print axioms joined
end
end No.TraceRounds
