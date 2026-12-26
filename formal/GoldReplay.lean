import GoldLink
import GoldFirst
import GoldTableHistory
import GoldLateReplay
import GoldLateAgenda
import GoldEarlyAgenda

/- Compute the digest events and semantic draws for a verifier view.
   The finalized history fixes the oracles used to label the draws.
   Presence of the listed entries suffices for GoldLink.Covered.
   First-issuance order and probability laws are separate obligations. -/
namespace No.GoldReplay
open GoldLink GoldProtocol Encoding GoldAgenda

structure Requirements (p : LinkedRetry.Parameters) where
  roots : MerklePrefix.History
  draws : List (Draw p)

variable {P : Record.Plan} {m : Mode} {hash : NativeFri.Suite} {fuel : Nat}
    {source : String} {proof : Bytes} {hist : MerklePrefix.History}
    {log : Log m P} {v : View}

def replay (hash : NativeFri.Suite) (fuel : Nat) (m : Mode) (source : String) (proof : Bytes) :
    Option View := do
  let run ← GoldProtocol.readChecked hash fuel m source proof
  let frame ← GoldProtocol.parse m (NativeProjection.digest hash source) proof
  let keys ← GoldVerifier.roots run
  let spec ← GoldVerifier.request m run
  let packet ← GoldMix.readChecked hash.b3 m.r spec run.late.context keys run.opening
  return ⟨frame,run,keys,spec,packet⟩

theorem replay_iff :
    replay hash fuel m source proof = some v ↔ GoldLink.Decoded hash fuel m source proof v := by
  unfold replay
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq]
  constructor
  · rintro ⟨run,r,frame,f,keys,k,spec,s,pkt,p,rfl⟩
    exact ⟨f,r,k,s,p⟩
  · rintro ⟨f,r,k,s,p⟩
    exact ⟨_,r,_,f,_,k,_,s,_,p,rfl⟩

def raw (hash : NativeFri.Suite) (source : String) := NativeProjection.digest hash source

def compiled (hash : NativeFri.Suite) (P : Record.Plan) :=
  NativeProjection.digest hash (Compare.render (GoldRequest.ring P))

def Routed (hash : NativeFri.Suite) (fuel : Nat) (m : Mode) (P : Record.Plan)
    (source : String) (v : View) :=
  GoldProtocol.route hash fuel m P (raw hash source) (compiled hash P) v.run.pin v.frame.nonce
    v.frame.late = some v.run.reply

theorem routedGeneral (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.General hash fuel m source proof v) :
    Routed hash fuel m P source v := by
  obtain ⟨frame,check,_⟩ := read
  obtain ⟨plan,_,_,_,_,f,found,_,_,call,_⟩ := GoldProtocol.linkedMember check
  obtain rfl := Option.some.inj (found.symm.trans frame)
  obtain rfl := Option.some.inj (parsed.symm.trans plan)
  exact call

theorem routed (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v) :
    Routed hash fuel m P source v :=
  routedGeneral parsed read.general

theorem plainRoom (P : Record.Plan) :
    GoldRequest.active P + 0 ≤ NativeProjection.size (GoldRequest.active P + 0) :=
  (FriSize.padded_to (Nat.succ_pos _) _ (Nat.le_of_lt Nat.lt_log2_self)).1

def rotated (v : View) : GoldRotatedLate.Result :=
  ⟨v.run.late,v.run.values.getD (fun _ => 0)⟩

theorem padded (call : Routed hash fuel .padded P source v) :
    GoldRotatedLate.verify hash fuel (raw hash source) (compiled hash P) v.run.pin v.frame.nonce
      (GoldRequest.active P) (GoldRequest.spares P) (GoldRequest.scalarBytes P)
      (2^GoldProtocol.depth P .padded) v.frame.late P = some (rotated v) := by
  obtain ⟨values,hit,eq⟩ := GoldProtocol.padded call
  rw [rotated,show v.run.values = _ from eq]
  exact hit

-- The padded outside point precedes the extra claims. Its hash uses
-- the original binding, before absorption of the rotated values.
def rotatedHead (hash : NativeFri.Suite) (P : Record.Plan) (source : String) (v : View) :
    NativeFri.Public :=
  let table := GoldRotatedLate.binding hash (raw hash source) (compiled hash P) v.run.pin
    (GoldRequest.active P) (GoldRequest.spares P) (GoldRequest.scalarBytes P) v.frame.late
  ⟨none,v.run.late.transcript.header.size,table.getD [],v.frame.late.initial⟩

-- Replaying the outside stream uses precisely the public table
-- bytes from this step, even when the later header binds more data.
theorem outside (call : Routed hash fuel m P source v) :
    let r := v.run.late
    let t := r.transcript
    let head := match m with
      | .plain => t.header
      | .padded => rotatedHead hash P source v
    NativeFri.outsidePoint hash fuel r.sel.field v.run.pin head t.shift = .ok t.outside := by
  cases m with
  | plain =>
    obtain ⟨_,_,_,_,_,derived⟩ := GoldLate.sources (GoldProtocol.plain call).1
    exact (NativeFri.sources derived).2.2.2.2.2.1
  | padded =>
    obtain ⟨_,_,_,_,table,derived⟩ := GoldRotatedLate.sources (padded call)
    obtain ⟨size,_,_,_,point,_⟩ := GoldRotatedLate.derived derived
    change v.run.late.transcript.header.size = _ at size
    dsimp only
    rw [rotatedHead,table,size]
    exact point

noncomputable def late (proper : NativeMerkle.Proper hash) (fuel : Nat) (source : String)
    (P : Record.Plan) (hist : MerklePrefix.History) (v : View) (first : GoldSample.First GoldCubic.E) :
    (m : Mode) → Routed hash fuel m P source v → Requirements (params m P)
  | .plain, call =>
    let geo := GoldPaths.shape (GoldProtocol.plain call).1
    let L := plainTable first hist v.frame v.run.late geo (plainRoom P)
    let t := v.run.late.transcript
    ⟨GoldLate.events proper v.frame.late v.run.late,
      GoldFirst.point _ L v.run.pin t.header t.shift t.outside ::
      GoldLateAgenda.plain _ hash fuel hist v.run.pin v.frame.late v.run.late⟩
  | .padded, call =>
    let geo := GoldRotation.geometry (padded call)
    let L := GoldRotation.table P first hist v.frame.nonce v.frame.late (rotated v) geo
    let t := v.run.late.transcript
    ⟨GoldRotatedLate.events proper v.frame.nonce v.frame.late (rotated v),
      GoldFirst.point _ L v.run.pin (rotatedHead hash P source v) t.shift t.outside ::
      GoldLateAgenda.padded _ hash fuel hist v.frame.nonce P (raw hash source) (compiled hash P)
        v.run.pin v.frame.late (rotated v)⟩

theorem late_issued (proper : NativeMerkle.Proper hash) (first : GoldSample.First GoldCubic.E)
    (call : Routed hash fuel m P source v)
    (roots : (late proper fuel source P hist v first m call).roots ⊆ hist)
    (draws : Recorded log (late proper fuel source P hist v first m call).draws) :
    LateIssued proper fuel source m P hist log v first := by
  cases m with
  | plain =>
    rw [late] at roots draws
    exact ⟨GoldLate.logged_of_replay (GoldProtocol.plain call).1 proper roots,
      GoldLateAgenda.plain_recorded (pin:=v.run.pin) (fun _ mem => draws _ (.tail _ mem)),
      fun _ _ => draws _ List.mem_cons_self⟩
  | padded =>
    intro values eq
    have same : values = v.run.values.getD (fun _ => 0) := by rw [eq]; rfl
    subst values
    rw [late] at roots draws
    exact ⟨GoldRotatedLate.logged_of_replay (padded call) proper roots,
      GoldLateAgenda.padded_recorded (fun _ mem => draws _ (.tail _ mem)),
      fun _ => draws _ List.mem_cons_self⟩

-- These are membership requirements. The chronological journal
-- independently enforces the first issue of each grouped request.
-- The CRT checker reuses both layers with an empty candidate agenda.
-- Its coverage comes from distinct verified moduli on one shared root.
noncomputable def layers (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (fit : Fit m P) (call : Routed hash fuel m P source v)
    (candidates : List (Draw (params m P))) : Requirements (params m P) :=
  let pre := GoldTableHistory.prefixes hist
  let first := oracle m P fit pre v.frame
  let left := late proper fuel source P hist v first m call
  let right := GoldEarlyAgenda.draws (params m P) hash pre v.keys v.packet v.run.late.context
    m.r v.spec
  ⟨left.roots ++ GoldTableHistory.events v.keys v.packet, candidates ++ left.draws ++ right⟩

theorem layers_issued (proper : NativeMerkle.Proper hash)
    (fit : Fit m P) (call : Routed hash fuel m P source v)
    (candidates : List (Draw (params m P)))
    (opened : GoldMix.readChecked hash.b3 m.r v.spec v.run.late.context v.keys
      v.run.opening = some v.packet)
    (roots : (layers proper hist fit call candidates).roots ⊆ hist)
    (draws : Recorded log (layers proper hist fit call candidates).draws) :
    let pre := GoldTableHistory.prefixes hist
    Recorded log candidates ∧ GoldTables.Logged v.keys pre hist v.packet ∧
    GoldPaths.EarlyCalls hash log pre v.keys v.packet v.run.late.context m.r v.spec ∧
    ∀ fit : Fit m P, LateIssued proper fuel source m P hist log v (oracle m P fit pre v.frame) := by
  dsimp only [layers] at roots draws
  obtain ⟨⟨first,middle⟩,early⟩ := (GoldAgenda.append.mp draws).imp_left GoldAgenda.append.mp
  exact ⟨first,GoldTableHistory.logged (fun _ mem => roots (List.mem_append_right _ mem)),
    GoldEarlyAgenda.calls opened early,
    fun _ => late_issued proper _ call (fun _ mem => roots (List.mem_append_left _ mem)) middle⟩

noncomputable def assemble (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v) : Requirements (params m P) :=
  let fit := (properties parsed read).2.2.2.1
  let first := oracle m P fit (GoldTableHistory.prefixes hist) v.frame
  let candidates := GoldFirst.candidates (params m P) hash (exp m P first)
    (NativeMerkle.pin v.run.pin) v.run.late.sel
  layers proper hist fit (routed parsed read) candidates

noncomputable def required (proper : NativeMerkle.Proper hash) (fuel : Nat)
    (m : Mode) (P : Record.Plan) (source : String) (proof : Bytes) (hist : MerklePrefix.History) :
    Requirements (params m P) :=
  if parsed : TextRecord.decodePlan source = some P then
    match h : replay hash fuel m source proof with
    | none => ⟨[],[]⟩
    | some _ => assemble proper hist parsed (replay_iff.mp h)
  else ⟨[],[]⟩

theorem required_eq (proper : NativeMerkle.Proper hash) (hist : MerklePrefix.History)
    (parsed : TextRecord.decodePlan source = some P)
    (read : GoldLink.Decoded hash fuel m source proof v) :
    required proper fuel m P source proof hist = assemble proper hist parsed read := by
  rw [required,dif_pos parsed]
  split
  · rename_i empty
    rw [replay_iff.mpr read] at empty
    contradiction
  · rename_i v' got
    obtain rfl := Option.some.inj (got.symm.trans (replay_iff.mpr read))
    rfl

theorem covered (proper : NativeMerkle.Proper hash)
    (parsed : TextRecord.decodePlan source = some P)
    (roots : (required proper fuel m P source proof hist).roots ⊆ hist)
    (draws : Recorded log (required proper fuel m P source proof hist).draws) :
    GoldLink.Covered proper fuel source proof hist log := by
  intro v read
  rw [required_eq proper hist parsed read] at roots draws
  obtain ⟨candidates,early,calls,issued⟩ := layers_issued proper (properties parsed read).2.2.2.1
    (routed parsed read) _ read.2.2.2.2 roots draws
  exact ⟨GoldTableHistory.prefixes hist,early,calls,fun _ => GoldFirst.candidates_seen candidates,
    issued⟩

#print axioms replay_iff
#print axioms outside
#print axioms late_issued
#print axioms layers_issued
#print axioms required_eq
#print axioms covered
end No.GoldReplay
