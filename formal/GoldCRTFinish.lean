import GoldFinishCost
import GoldCRTTyped

/- Run the plain CRT verifier as byte queries. Read members in transport
   order, including repeated accesses and partial executions. -/
namespace No.GoldCRTFinish
open NativeCalls (Program)
open NativeWorld (Tape hashes xof)
open Encoding (Bytes)
open MerklePrefix (Pin)
open GoldCRTReader
open GoldLink (View)
open GoldCRTPlain (Entry Member)
open GoldFinish (Observer)
open GoldRouteCalls (Step eval ask load cost step skip test cap)
variable {hash : NativeFri.Suite} {P : Record.Plan} {source : String}
    {fuel : Nat} {b : Bytes} {v : View} {key : Pin} {e : Entry}

def one (fuel : Nat) (P : Record.Plan) (source : String) (proof : Bytes) : Step View := do
  let raw ← ask source.toUTF8.data.toList 32
  let f ← load (GoldProtocol.parse .plain raw proof)
  let r ← GoldFinish.assemble fuel .plain P raw f
  let keys ← load (GoldVerifier.roots r)
  let spec ← load (GoldVerifier.request .plain r)
  guard (GoldVerifier.shape .plain r spec)
  let pkt ← OptionT.mk (GoldEarlyCalls.program 0 spec r.late.context keys r.opening)
  return ⟨f,r,keys,spec,pkt⟩

theorem one_value (law : NativeJoint.Xof hash) (fuel : Nat) (P : Record.Plan)
    (source : String) (b : Bytes) :
    (one fuel P source b).run.value hash = readOne hash fuel P source b := by
  change eval hash (one ..) = _
  simp only [one,GoldFinish.assemble,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_load,
    GoldRouteCalls.eval_ask,GoldRouteCalls.eval_guard,GoldRouteCalls.eval_pure,
    GoldFinish.eval_option,GoldRouteCalls.value law,GoldEarlyCalls.value law,
    readOne,GoldProtocol.assemble,GoldProtocol.bindPlan,GoldVerifier.finish,Option.bind_eq_bind,Option.bind_some,Option.bind_assoc]
  rfl

def member (fuel : Nat) (P : Record.Plan) (source : String) (b : Bytes) :
    Program (Option View) := do
  match ← (one fuel P source b).run with
  | none => return none
  | some v =>
    GoldFinalAudit.program .plain P source v
    return some v

theorem member_value (law : NativeJoint.Xof hash) (fuel : Nat) (P : Record.Plan)
    (source : String) (b : Bytes) :
    (member fuel P source b).value hash = readOne hash fuel P source b := by
  rw [member,Program.value_bind,one_value law]
  split <;> simp_all

def scan (fuel : Nat) (P : Record.Plan) (source : String) :
    Nat → Option Pin → List Nat → Bytes → Program (Option Pin)
  | 0, prior, _, bs => .done (if bs.isEmpty then prior else none)
  | n+1, prior, seen, bs =>
    match GoldCRTReader.split bs with
    | none => .done none
    | some (raw,tail) => do
      match ← member fuel P source raw with
      | none => return none
      | some v =>
        let q := v.run.late.sel.field.q
        if (prior = none ∨ prior = some v.keys.first) ∧ q ∉ seen then
          scan fuel P source n (some v.keys.first) (q::seen) tail
        else return none

theorem scan_value (law : NativeJoint.Xof hash) (fuel : Nat) (P : Record.Plan) (source : String)
    (n : Nat) (prior : Option Pin) (seen : List Nat) (b : Bytes) :
    (scan fuel P source n prior seen b).value hash =
      (GoldCRTReader.scan hash fuel P source n prior seen).run b := by
  induction n generalizing prior seen b with
  | zero => rfl
  | succ n ih =>
    rw [scan,GoldCRTReader.scan,Reader.run]
    cases GoldCRTReader.split b with
    | none => rfl
    | some pair =>
      obtain ⟨raw,tail⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some,Program.value_bind,member_value law]
      cases readOne hash fuel P source raw
      · simp [Reader.run]
      · dsimp only
        split
        · exact ih ..
        · simp [Reader.run]

def program (fuel : Nat) (P : Record.Plan) (source : String) (b : Bytes) :
    Program (Option Pin) :=
  match prepare .plain source with
  | none => .done none
  | some (_,c) => if 0 < c then scan fuel P source (c+1) none [] b else .done none

theorem read_eq (law : NativeJoint.Xof hash) (parsed : TextRecord.decodePlan source = some P)
    (fuel : Nat) (b : Bytes) :
    (program fuel P source b).value hash = readChecked hash fuel source b := by
  rw [program,readChecked]
  cases h : prepare .plain source with
  | none => rfl
  | some pr =>
    obtain ⟨p,c⟩ := pr
    have hs := (prepared h).1
    cases Option.some.inj (hs.symm.trans parsed)
    by_cases pos : 0 < c
    · simp [guard,pos,scan_value law]
    · simp only [guard,pos,Option.bind_eq_bind,Option.bind_some,↓reduceIte]
      rfl

private theorem requested (law : NativeJoint.Xof hash) (ok : Member hash fuel P source b v) :
    GoldFinalAudit.entries (show NativeMerkle.Proper hash from fun b => law.size .blake b 32)
      .plain P source v ⊆ ((member fuel P source b).run hash).1 := by
  rw [member,Program.run_bind]
  have eq := (one_value law fuel P source b).trans (one_eq ok)
  unfold Program.value at eq
  rw [eq]
  simp only [Program.run_bind,GoldFinalAudit.run (fun b => law.size .blake b 32) ok.parsed ok.general]
  exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)

private theorem visited (law : NativeJoint.Xof hash) {n prior seen}
    (ok : Member hash fuel P source e.raw e.view)
    (pass : (GoldCRTReader.scan hash fuel P source n prior seen).run b = some key)
    (hit : e ∈ (GoldCRTFiles.members hash fuel P source n b).getD []) :
    ((member fuel P source e.raw).run hash).1 ⊆ ((scan fuel P source n prior seen b).run hash).1 := by
  induction n generalizing prior seen b with
  | zero =>
    rw [GoldCRTFiles.members] at hit
    split at hit <;> contradiction
  | succ n ih =>
    rw [GoldCRTReader.scan,Reader.run] at pass
    rw [scan]
    rw [GoldCRTFiles.members] at hit
    cases eq : GoldCRTReader.split b with
    | none => rw [eq] at pass; contradiction
    | some pair =>
      obtain ⟨raw,tail⟩ := pair
      rw [eq] at hit pass
      simp only [Option.bind_eq_bind,Option.bind_some] at hit pass
      rw [Program.run_bind]
      have val := member_value law fuel P source raw
      unfold Program.value at val
      rw [val]
      cases current : readOne hash fuel P source raw with
      | none => rw [current] at hit; contradiction
      | some child =>
        rw [current] at hit pass
        dsimp only at pass ⊢
        split at pass
        · rename_i test
          rw [if_pos test]
          cases older : GoldCRTFiles.members hash fuel P source n tail with
          | none => rw [older] at hit; contradiction
          | some xs =>
            rw [older] at hit
            rcases List.mem_cons.mp hit with rfl | later
            · exact List.subset_append_left ..
            · exact fun _ mem => List.mem_append_right _
                (ih pass (by rw [older]; exact later) mem)
        · simp [Reader.run] at pass

def verify (fuel : Nat) (P : Record.Plan) (source : String) (b : Bytes) : Program Bool := do
  return (← program fuel P source b).isSome

theorem verdict (law : NativeJoint.Xof hash) (parsed : TextRecord.decodePlan source = some P)
    (wide : 0 < GoldTrial.cap P) (fuel : Nat) (b : Bytes) :
    (verify fuel P source b).value hash = GoldCRTReader.verify hash fuel .plain source b := by
  rw [verify,Program.value_bind,Program.value_pure,read_eq law parsed,positive parsed wide]

theorem single (law : NativeJoint.Xof hash) (parsed : TextRecord.decodePlan source = some P)
    (mem : e ∈ GoldCRTTyped.views hash fuel P source b) :
    GoldFinalAudit.entries (show NativeMerkle.Proper hash from fun b => law.size .blake b 32)
      .plain P source e.view ⊆ ((verify fuel P source b).run hash).1 := by
  have ok := GoldCRTTyped.member parsed mem
  rw [verify,Program.run_bind]
  refine List.Subset.trans (requested law ok) ?_
  intro a atA
  apply List.mem_append_left
  rw [program]
  obtain ⟨root,pass⟩ : ∃ root, readChecked hash fuel source b = some root := by
    cases h : readChecked hash fuel source b with
    | none => simp [GoldCRTTyped.views,h] at mem
    | some r => exact ⟨r,rfl⟩
  simp only [GoldCRTTyped.views,pass,Option.isSome_some,if_true] at mem
  obtain ⟨⟨p,c⟩,hit,more⟩ := Option.bind_eq_some_iff.mp pass
  obtain ⟨_,pos,accepted⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨hp,rfl,_⟩ := prepared hit
  cases Option.some.inj (hp.symm.trans parsed)
  rw [hit]
  dsimp only
  rw [if_pos (Nat.pos_of_ne_zero (by simpa [guard] using pos))]
  exact visited law ok accepted mem atA

def compile (fuel : Nat) (P : Record.Plan) (source : String) :=
  GoldFinish.attach (verify fuel P source)

theorem compiled (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan)
    (source : String) (obs : Observer) :
    (compile fuel P source obs).run hash =
      ((obs.run hash).1 ++ (obs.value hash).flatMap
        fun b => ((verify fuel P source b).run hash).1,obs.value hash) :=
  GoldFinish.attach_eq ..

theorem value (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan)
    (source : String) (obs : Observer) :
    (compile fuel P source obs).value hash = obs.value hash := by
  rw [Program.value,compiled]

theorem completed (parsed : TextRecord.decodePlan source = some P) (obs : Observer)
    (ω : Tape) (sent : b ∈ obs.value (hashes ω))
    (mem : e ∈ GoldCRTTyped.views (hashes ω) fuel P source b) :
    let es := ((compile fuel P source obs).run (hashes ω)).1
    GoldRaw.Wrappers .plain P source ω e.view es ∧
    (∀ id ∈ GoldZero.requests parsed (GoldCRTTyped.member parsed mem).general,
      ∃ k ∈ GoldTyped.inputs id, GoldRaw.Asked es k) ∧
    (∀ msg d, MerklePrefix.Event.digest msg d ∈ GoldRelease.traffic (NativeJoint.proper xof ω)
      .plain e.view → GoldRaw.Asked es (.blake,msg)) := by
  apply GoldFinalAudit.complete parsed ω (GoldCRTTyped.member parsed mem).general
  rw [compiled]
  intro event present
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨b,sent,single (xof ω) parsed mem present⟩)

theorem declared (parsed : TextRecord.decodePlan source = some P) (obs : Observer)
    (ω : Tape) (sent : b ∈ obs.value (hashes ω))
    (mem : e ∈ GoldCRTTyped.views (hashes ω) fuel P source b) {d : Pin}
    (hit : MerklePrefix.Event.declare d ∈ GoldRelease.traffic (NativeJoint.proper xof ω)
      .plain e.view) :
    let es := ((compile fuel P source obs).run (hashes ω)).1
    ∃ msg, GoldRaw.Asked es (.blake,msg) ∧ d ∈ GoldPublication.windows msg := by
  obtain ⟨wrapped,asked,_⟩ := completed parsed obs ω sent mem
  exact GoldDeclarations.declarations ω parsed (GoldCRTTyped.member parsed mem).general
    wrapped asked hit

private theorem one_count (law : NativeJoint.Xof hash) :
    cost hash (one fuel P source b) ≤ cap fuel + 3 + GoldEarlyCalls.limit := by
  unfold one
  refine step (n:=1) (m:=cap fuel + 2 + GoldEarlyCalls.limit) (Nat.le_refl _) (by omega) ?_
  intro raw _
  apply skip
  intro f _
  refine step (GoldFinish.assembling law ..) (m:=GoldEarlyCalls.limit) (Nat.le_refl _) ?_
  intro r _
  apply skip
  intro keys _
  apply skip
  intro spec _
  apply test
  intro _
  exact step (GoldEarlyCalls.count law 0 spec r.late.context keys r.opening)
    (m:=0) (Nat.le_refl _) (fun _ _ => Nat.zero_le _)

private theorem member_count (law : NativeJoint.Xof hash)
    (parsed : TextRecord.decodePlan source = some P)
    (ready : Compare.supported P) (small : GoldProtocol.total P .plain + 0 < 2^18) :
    ((member fuel P source b).run hash).1.length ≤ GoldFinish.perFile fuel := by
  rw [member,Program.run_bind,List.length_append]
  refine Nat.add_le_add (Nat.le_trans (one_count law) (by omega)) ?_
  have eq := one_value law fuel P source b
  unfold Program.value at eq
  rw [eq]
  cases ok : readOne hash fuel P source b with
  | none => exact Nat.zero_le _
  | some v =>
    have read := (one_ok parsed ready small ok).general
    simp only [Program.run_bind,
      show ∀ x : Option View, (pure x : Program _).run hash = ([],x) from fun _ => rfl,
      List.append_nil,GoldFinalAudit.run (fun msg => law.size .blake msg 32) parsed read]
    exact GoldFinish.audit _ parsed read

private theorem scan_count (law : NativeJoint.Xof hash)
    (parsed : TextRecord.decodePlan source = some P)
    (ready : Compare.supported P) (small : GoldProtocol.total P .plain + 0 < 2^18)
    (n : Nat) (prior : Option Pin) (seen : List Nat) :
    ((scan fuel P source n prior seen b).run hash).1.length ≤ n * GoldFinish.perFile fuel := by
  induction n generalizing prior seen b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [scan,Nat.succ_mul,Nat.add_comm]
    split
    · exact Nat.zero_le _
    · rw [Program.run_bind,List.length_append]
      refine Nat.add_le_add (member_count law parsed ready small) ?_
      split
      · exact Nat.zero_le _
      · dsimp only
        split
        · exact ih ..
        · exact Nat.zero_le _

theorem verify_budget (parsed : TextRecord.decodePlan source = some P) (fuel : Nat) (b : Bytes) :
    NativeIdeal.Budget (verify fuel P source b) ((GoldTrial.cap P + 1) * GoldFinish.perFile fuel) := by
  intro hash law
  rw [verify,Program.run_bind]
  simp only [show ∀ x : Bool, (pure x : Program _).run hash = ([],x) from fun _ => rfl,
    List.append_nil]
  rw [program]
  cases prep : prepare .plain source with
  | none => exact Nat.zero_le _
  | some pc =>
    obtain ⟨p,c⟩ := pc
    obtain ⟨hp,rfl,_⟩ := prepared prep
    cases Option.some.inj (hp.symm.trans parsed)
    unfold prepare at prep
    simp only [parsed,Option.bind_eq_bind,Option.bind_some] at prep
    obtain ⟨_,supported,prep⟩ := Option.bind_eq_some_iff.mp prep
    obtain ⟨_,size,_⟩ := Option.bind_eq_some_iff.mp prep
    dsimp only
    split
    · exact scan_count law parsed (by simpa [guard] using supported)
        (by simpa [guard,GoldProtocol.Mode.r] using size) _ _ _
    · exact Nat.zero_le _

theorem counted {obs : Observer} {Q F : Nat} (parsed : TextRecord.decodePlan source = some P)
    (old : NativeIdeal.Budget obs Q)
    (count : ∀ h, NativeJoint.Xof h → (obs.value h).length ≤ F) :
    NativeIdeal.Budget (compile fuel P source obs)
      (Q + F*((GoldTrial.cap P + 1)*GoldFinish.perFile fuel)) :=
  GoldFinish.attach_budget old count (verify_budget parsed fuel)

theorem runtime (parsed : TextRecord.decodePlan source = some P) :
    (GoldTrial.cap P + 1)*GoldFinish.perFile 256 ≤ 116060275 := by
  rw [GoldFinish.runtime]
  have := cap_le parsed
  omega

#print axioms read_eq
#print axioms verdict
#print axioms compiled
#print axioms completed
#print axioms declared
#print axioms counted
#print axioms runtime
end No.GoldCRTFinish
