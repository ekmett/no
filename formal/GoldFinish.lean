import GoldFinalAudit
import GoldRouteCalls
import GoldEarlyCalls
import GoldDeclarations

/- Append a verifier run to arbitrary emitted files. Re-read public
   chain inputs and the two replay agendas before reporting each verdict.
   The observer sees its original replies and receives no new inputs. -/
namespace No.GoldFinish
open NativeCalls (Program Entry)
open NativeWorld (Tape hashes xof)
open Encoding (Bytes)
open GoldProtocol (Mode)
open GoldLink (View Decoded)
open GoldRouteCalls (Step eval ask load)
variable {m : Mode} {P : Record.Plan} {source : String} {fuel : Nat}
    {proof : Bytes} {v : View} {hash : NativeFri.Suite}

def assemble (fuel : Nat) (m : Mode) (p : Record.Plan) (raw : Bytes) (f : GoldProtocol.Frame) :
    Step GoldProtocol.Result := do
  let compiled ← ask (Compare.render (GoldRequest.ring p)).toUTF8.data.toList 32
  let pin ← ask (GoldProtocol.preimage m p raw compiled f.nonce f.early) 32
  let result ← OptionT.mk (GoldRouteCalls.program fuel m p raw compiled pin f.nonce f.late)
  return ⟨p,2^GoldProtocol.depth p m,pin,f.nonce,result,f.early,f.helper,f.mask,f.opening⟩

def check (fuel : Nat) (m : Mode) (source : String) (proof : Bytes) : Step GoldProtocol.Result := do
  let p ← load (TextRecord.decodePlan source)
  let raw ← ask source.toUTF8.data.toList 32
  let f ← load (GoldProtocol.parse m raw proof)
  guard (Compare.supported p && GoldRequest.zeroCap p)
  guard (GoldProtocol.total p m + m.r < 2^18)
  assemble fuel m p raw f

theorem eval_option {A : Type} (hash : NativeFri.Suite) (p : Program (Option A)) :
    eval hash (OptionT.mk p) = p.value hash := rfl

theorem check_eq (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (source : String) (b : Bytes) :
    eval hash (check fuel m source b) = GoldProtocol.readChecked hash fuel m source b := by
  simp only [check,assemble,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_load,GoldRouteCalls.eval_ask,
    GoldRouteCalls.eval_guard,GoldRouteCalls.eval_pure,eval_option,GoldRouteCalls.value law,
    GoldProtocol.readChecked,GoldProtocol.readWith,GoldProtocol.assemble,Option.bind_eq_bind,Option.bind_some]
  rfl

def replay (fuel : Nat) (m : Mode) (source : String) (proof : Bytes) : Step View := do
  let r ← check fuel m source proof
  let raw ← ask source.toUTF8.data.toList 32
  let f ← load (GoldProtocol.parse m raw proof)
  let keys ← load (GoldVerifier.roots r)
  let spec ← load (GoldVerifier.request m r)
  let pkt ← OptionT.mk (GoldEarlyCalls.program m.r spec r.late.context keys r.opening)
  return ⟨f,r,keys,spec,pkt⟩

theorem replay_eq (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (source : String) (b : Bytes) :
    (replay fuel m source b).run.value hash = GoldReplay.replay hash fuel m source b := by
  change eval hash (replay ..) = _
  simp only [replay,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_load,GoldRouteCalls.eval_ask,
    GoldRouteCalls.eval_pure,eval_option,GoldEarlyCalls.value law,check_eq law,
    GoldReplay.replay,Option.bind_eq_bind,Option.bind_some]
  rfl

def verify (fuel : Nat) (m : Mode) (P : Record.Plan) (source : String) (b : Bytes) :
    Program Bool := do
  match ← (replay fuel m source b).run with
  | none => return false
  | some v =>
    GoldFinalAudit.program m P source v
    return GoldVerifier.shape m v.run v.spec

theorem verdict (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (b : Bytes) :
    (verify fuel m P source b).value hash = GoldVerifier.verify hash fuel m source b := by
  rw [verify,Program.value_bind,replay_eq law]
  apply Bool.eq_iff_iff.mpr
  rw [GoldVerifier.verify_iff]
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i v someView
      obtain ⟨_,h,k,r,g⟩ := GoldReplay.replay_iff.mp someView
      rw [Program.value_bind,Program.value_pure] at ok
      exact ⟨_,_,_,_,h,k,r,ok,g⟩
  · rintro ⟨r,k,s,p,h,j,a,shape,ok⟩
    obtain ⟨_,_,_,_,_,_,f,found,_⟩ := GoldProtocol.linked h
    rw [(GoldReplay.replay_iff (v:=⟨f,r,k,s,p⟩) (hash:=hash) (fuel:=fuel) (m:=m) (source:=source) (proof:=b)).mpr ⟨found,h,j,a,ok⟩]
    exact (Program.value_bind ..).trans shape

def mapFiles (visit : Bytes → Program Bool) : List Bytes → Program (List Bool)
  | [] => .done []
  | b::bs => do
    let head ← visit b
    let tail ← mapFiles visit bs
    return head::tail

theorem mapFiles_eq (h : NativeFri.Suite) (visit : Bytes → Program Bool) (files : List Bytes) :
    (mapFiles visit files).run h =
      (files.flatMap fun b => ((visit b).run h).1,files.map fun b => (visit b).value h) := by
  induction files with
  | nil => rfl
  | cons b bs ih =>
    rw [mapFiles,Program.run_bind,Program.run_bind,ih]
    simp only [List.flatMap_cons,List.map_cons,Program.value,
      show ∀ x : List Bool, (pure x : Program _).run h = ([],x) from fun _ => rfl,List.append_nil]

def batch (fuel : Nat) (m : Mode) (P : Record.Plan) (source : String) :=
  mapFiles (verify fuel m P source)

def calls (hash : NativeFri.Suite) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (files : List Bytes) :=
  files.flatMap fun b => ((verify fuel m P source b).run hash).1

theorem batch_eq (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (files : List Bytes) :
    (batch fuel m P source files).run hash =
      (calls hash fuel m P source files,files.map (GoldVerifier.verify hash fuel m source)) := by
  simp only [batch,mapFiles_eq,calls,verdict law]

abbrev Observer := Program (List Bytes)

def attach (visit : Bytes → Program Bool) (obs : Observer) : Observer := do
  let files ← obs
  let _ ← mapFiles visit files
  return files

theorem attach_eq (visit : Bytes → Program Bool) (obs : Observer) (h : NativeFri.Suite) :
    (attach visit obs).run h =
      ((obs.run h).1 ++ (obs.value h).flatMap fun b => ((visit b).run h).1,obs.value h) := by
  rw [attach,Program.run_bind,Program.run_bind,mapFiles_eq]
  simp only [show ∀ b : List Bytes, (pure b : Program _).run h = ([],b) from fun _ => rfl,
    List.append_nil,Program.value]

def compile (fuel : Nat) (m : Mode) (P : Record.Plan) (source : String) :=
  attach (verify fuel m P source)

theorem compiled (_law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (obs : Observer) :
    (compile fuel m P source obs).run hash =
      ((obs.run hash).1 ++ calls hash fuel m P source (obs.value hash),obs.value hash) := by
  exact attach_eq ..

theorem value (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (obs : Observer) :
    (compile fuel m P source obs).value hash = obs.value hash := by
  rw [Program.value,compiled law]

theorem single (law : NativeJoint.Xof hash) (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v) :
    ((verify fuel m P source proof).run hash).1 =
      ((replay fuel m source proof).run.run hash).1 ++
      GoldFinalAudit.entries (show NativeMerkle.Proper hash from fun b => law.size .blake b 32) m P source v := by
  rw [verify,Program.run_bind]
  have ok := (replay_eq law fuel m source proof).trans (GoldReplay.replay_iff.mpr read)
  unfold Program.value at ok
  rw [ok]
  simp only [Program.run_bind,GoldFinalAudit.run (fun b => law.size .blake b 32) parsed read.general,
    show ∀ b : Bool, (pure b : Program _).run hash = ([],b) from fun _ => rfl,List.append_nil]

theorem completed (parsed : TextRecord.decodePlan source = some P) (obs : Observer)
    (ω : Tape) (sent : proof ∈ obs.value (hashes ω))
    (read : Decoded (hashes ω) fuel m source proof v) :
    let es := ((compile fuel m P source obs).run (hashes ω)).1
    GoldRaw.Wrappers m P source ω v es ∧
    (∀ id ∈ GoldZero.requests parsed read.general, ∃ k ∈ GoldTyped.inputs id, GoldRaw.Asked es k) ∧
    (∀ b d, MerklePrefix.Event.digest b d ∈ GoldRelease.traffic (NativeJoint.proper xof ω) m v →
      GoldRaw.Asked es (.blake,b)) := by
  apply GoldFinalAudit.complete parsed ω read.general
  rw [compiled (xof ω)]
  intro e mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨proof,sent,by rw [single (xof ω) parsed read]; exact List.mem_append_right _ mem⟩

theorem declared (parsed : TextRecord.decodePlan source = some P) (obs : Observer)
    (ω : Tape) (sent : proof ∈ obs.value (hashes ω))
    (read : Decoded (hashes ω) fuel m source proof v) {d : MerklePrefix.Pin}
    (hit : MerklePrefix.Event.declare d ∈ GoldRelease.traffic (NativeJoint.proper xof ω) m v) :
    let es := ((compile fuel m P source obs).run (hashes ω)).1
    ∃ b, GoldRaw.Asked es (.blake,b) ∧ d ∈ GoldPublication.windows b := by
  obtain ⟨wrapped,asked,_⟩ := completed parsed obs ω sent read
  exact GoldDeclarations.declarations ω parsed read.general wrapped asked hit

-- Keep multiplicities. Every submitted copy incurs its own verification
-- and audit, regardless of whether any stream was already exposed.
theorem multiplicity (law : NativeJoint.Xof hash) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (obs : Observer) :
    ((compile fuel m P source obs).run hash).1.length = (obs.run hash).1.length +
      ((obs.value hash).map fun b => ((verify fuel m P source b).run hash).1.length).sum := by
  rw [compiled law]
  simp only [calls,List.length_append,List.length_flatMap]

theorem attach_budget {visit : Bytes → Program Bool} {obs : Observer} {Q F B : Nat}
    (old : NativeIdeal.Budget obs Q)
    (count : ∀ h, NativeJoint.Xof h → (obs.value h).length ≤ F)
    (perFile : ∀ b, NativeIdeal.Budget (visit b) B) :
    NativeIdeal.Budget (attach visit obs) (Q+F*B) := by
  intro h law
  rw [attach_eq,List.length_append,List.length_flatMap]
  refine Nat.add_le_add (old h law) (Nat.le_trans ?_ (Nat.mul_le_mul_right _ (count h law)))
  generalize obs.value h = bs
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ B]
    exact Nat.add_le_add (perFile b h law) ih

theorem budget {obs : Observer} {Q F B : Nat} (old : NativeIdeal.Budget obs Q)
    (count : ∀ h, NativeJoint.Xof h → (obs.value h).length ≤ F)
    (perFile : ∀ b, NativeIdeal.Budget (verify fuel m P source b) B) :
    NativeIdeal.Budget (compile fuel m P source obs) (Q+F*B) := by
  exact attach_budget old count perFile

#print axioms replay_eq
#print axioms verdict
#print axioms batch_eq
#print axioms compiled
#print axioms completed
#print axioms declared
#print axioms multiplicity
#print axioms budget
end No.GoldFinish
