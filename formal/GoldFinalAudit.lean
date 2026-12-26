import GoldFinalMerkle

/- Byte requests for the public digest chain and the challenge
   descriptors. This audit is run only after decoding. It needs one
   prefix per stream, including those the verifier has already read. -/
namespace No.GoldFinalAudit
open Encoding GoldLink GoldOuterReplay GoldProtocol
open NativeCalls (Entry Program Request)
open NativeMerkle (Proper digest pin)
open MerklePrefix (Pin)
open GoldOuterRole (Role)
open NativeWorld (Tape hashes xof)

variable {m : Mode} {P : Record.Plan} {source : String} {fuel : Nat}
    {proof : Bytes} {v : View} {hash : NativeFri.Suite}

def call (b : Bytes) : Program Pin :=
  .ask ⟨.blake,b,32⟩ fun r => .done (pin r)

def entry (h : NativeFri.Suite) (b : Bytes) : Entry :=
  ⟨⟨.blake,b,32⟩,h.b3 b 32⟩

theorem call_eq (proper : Proper hash) (b : Bytes) :
    (call b).run hash = ([entry hash b],digest proper b) := by
  simp [call,Program.run,entry,Request.answer,NativeJoint.stream,pin,proper b,digest]

def fri (v : View) :=
  GoldMix.seed v.run.late.context v.keys ++ "fri".toUTF8.data.toList

def rotation (v : View) (base : Bytes) :=
  let t := v.run.late.transcript
  GoldRotatedLate.message base t.outside (GoldReplay.rotated v).scale t.claim
    (GoldReplay.rotated v).values

def headers (m : Mode) (P : Record.Plan) (source : String) (v : View) : Program (Bytes × Bytes) := do
  let raw ← call source.toUTF8.data.toList
  let compiled ← call (Compare.render (GoldRequest.ring P)).toUTF8.data.toList
  let _ ← call (Role.selector m raw compiled (pin v.frame.nonce) (metadata m P)
    (pin v.frame.early)).bytes
  let left ← call (Role.profile m raw compiled (word (total P m))).bytes
  let right ← call (trace P v).bytes
  let base ← call (Role.pair m left right (word (m.h P)) (pin v.frame.late.mask)).bytes
  let _ ← match m with
    | .plain => call (packet v).bytes
    | .padded => do
      let _ ← call (rotation v base.val)
      let d ← call (draw v).bytes
      call (context P v d).bytes
  let c ← call (fri v)
  return (base.val,c.val)

def targets (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String) (v : View) :=
  [src.toUTF8.data.toList,(Compare.render (GoldRequest.ring P)).toUTF8.data.toList,
    (selector proper m P src v.frame).bytes,(profile proper m P src).bytes,(trace P v).bytes,
    (pair proper m P src v).bytes] ++
    (match m with | .plain => [] | .padded => [(columns hash P src v).bytes,(draw v).bytes]) ++
    [(last proper m P v).bytes,fri v]

private theorem rotated_eq (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel .padded source proof v) :
    rotation v (base hash .padded P source v) = (columns hash P source v).bytes := by
  have len : (base hash .padded P source v).length = 32 := by
    rw [← paired proper parsed read]
    exact proper _
  simp only [rotation,columns,Role.bytes,Role.body,Role.kind,GoldOuterRole.cat,pin,dif_pos len,
    GoldRotatedLate.message,List.append_assoc]
  rfl

private theorem pure_eq {X : Type} (hash : NativeFri.Suite) (x : X) :
    (pure x : Program X).run hash = ([],x) := rfl

theorem run_headers (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v) :
    (headers m P source v).run hash =
      ((targets proper m P source v).map (entry hash),
        (base hash m P source v,GoldMix.context hash.b3 v.run.late.context v.keys)) := by
  cases m <;>
    simp only [headers,Program.run_bind,call_eq proper,selector,profile,pair,publicPlan,publicSource,
      targets,last,List.map_cons,List.map_nil,List.append_nil,List.cons_append,List.nil_append,pure_eq]
  · rw [← paired proper parsed read]
    rfl
  · rw [← paired proper parsed read,← rotated_eq proper parsed read,← paired proper parsed read]
    rfl

def outside (v : View) (base : Bytes) :=
  let t := v.run.late.transcript
  (GoldFirstDecode.outsideKey (sel:=v.run.late.sel) v.run.pin
    ⟨none,t.header.size,base,[]⟩ t.shift).message

def native (m : Mode) (v : View) (base : Bytes) :=
  let t := v.run.late.transcript
  let extra := match m with
    | .plain => []
    | .padded => GoldLateAgenda.extra (rotation v base)
  GoldLateAgenda.common v.run.pin t ++ extra ++
    (GoldLateAgenda.seeds v.run.pin t).1 ++ [GoldLateAgenda.last v.run.pin t]

def early (m : Mode) (P : Record.Plan) (v : View) (ctx : Bytes) :=
  let w := GoldMix.width m.r v.spec
  let state := GoldFri.start ctx (2^EarlyGeometry.depth w) (EarlyGeometry.depth w+1)
  let folds := GoldEarlyRegistry.foldRequests (params m P) state
    (EarlyGeometry.outer GoldMerkle.enc w) GoldFri.shift v.packet.fri.commitments
  GoldEarlyAgenda.weightInput v.run.late.context v.keys ::
    ((folds.flatMap GoldEarlyRegistry.inputs).map Prod.snd ++
      [GoldEarlyAgenda.pathInput state v.packet])

def messages (m : Mode) (P : Record.Plan) (v : View) (base ctx : Bytes) :=
  outside v base :: (native m v base ++ early m P v ctx)

section Late
open GoldLateRegistry
variable {p : LinkedRetry.Parameters} {s : NativeProjection.Selection} {d : Descriptor p}

private theorem weight_msg (f : GoldLateRegistry.Frame s) (prior : List (F s))
    (msgs : List Bytes) (ws : List (F s)) (hit : d ∈ weights p fuel f prior msgs ws) :
    d.msg ∈ msgs := by
  induction msgs generalizing prior ws with
  | nil => simp [weights] at hit
  | cons b bs ih =>
    cases ws with
    | nil => simp [weights] at hit
    | cons w ws =>
      rw [weights] at hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ more)

private theorem fold_msg (g z : F s) (msgs : List Bytes) (ls : List (Bytes × F s))
    (hit : d ∈ folds p fuel s g z msgs ls) : d.msg ∈ msgs := by
  induction msgs generalizing g z ls with
  | nil => simp [folds] at hit
  | cons b bs ih =>
    cases ls with
    | nil => simp [folds] at hit
    | cons x xs =>
      rw [folds] at hit
      rcases List.mem_cons.mp hit with rfl | more
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ _ more)

private theorem native_msg {d : Descriptor (params m P)}
    (hit : d ∈ GoldTyped.late hash fuel P source v m) :
    d.msg ∈ native m v (base hash m P source v) := by
  have all {p : LinkedRetry.Parameters} {r : GoldLate.Result} {msgs : List Bytes} {f : GoldLateRegistry.Frame r.sel}
      {ws : List (F r.sel)} {k : Bytes} {e : Descriptor p}
      (mem : e ∈ requests p fuel k r f msgs ws) :
      e.msg ∈ msgs ++ (GoldLateAgenda.seeds k r.transcript).1 ++ [GoldLateAgenda.last k r.transcript] := by
    simp only [requests,List.mem_append,List.mem_singleton] at mem
    rcases mem with (w | g) | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (weight_msg _ _ _ _ w))
    · exact List.mem_append_left _ (List.mem_append_right _ (fold_msg _ _ _ _ g))
    · exact List.mem_append_right _ List.mem_cons_self
  cases m with
  | plain =>
    rw [GoldTyped.late,GoldLateRegistry.plain] at hit
    split at hit <;> try contradiction
    simpa only [native,List.append_nil] using all hit
  | padded =>
    rw [GoldTyped.late,GoldLateRegistry.padded] at hit
    dsimp only at hit
    split at hit <;> try contradiction
    rename_i value eq
    split at hit <;> try contradiction
    unfold native base GoldReplay.rotatedHead
    dsimp only
    rw [eq]
    exact all hit
end Late

private theorem early_msg {d : GoldEarlyRegistry.Descriptor (params m P)}
    (hit : d ∈ GoldEarlyRegistry.requests (params m P) hash v.keys v.packet
      v.run.late.context m.r v.spec) :
    ∃ b ∈ early m P v (GoldMix.context hash.b3 v.run.late.context v.keys),
      (NativeJoint.Engine.blake,b) ∈ GoldEarlyRegistry.inputs d := by
  unfold GoldEarlyRegistry.requests at hit
  dsimp only at hit
  split at hit <;> try contradiction
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | fold | rfl
  · exact ⟨_,List.mem_cons_self,List.mem_cons_self⟩
  · obtain ⟨b,atKey⟩ : ∃ b, (NativeJoint.Engine.blake,b) ∈ GoldEarlyRegistry.inputs d := by
      cases d <;> exact ⟨_,List.mem_cons_self⟩
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨d,fold,atKey⟩,rfl⟩)),atKey⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self),List.mem_cons_self⟩

theorem descriptor (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v)
    (id : GoldTyped.Request m P) (hit : id ∈ GoldZero.requests parsed read) :
    ∃ b ∈ messages m P v (base hash m P source v) (GoldMix.context hash.b3 v.run.late.context v.keys),
      (NativeJoint.Engine.blake,b) ∈ GoldTyped.inputs id := by
  simp only [GoldZero.requests,List.mem_append,List.mem_cons,List.mem_map] at hit
  rcases hit with (rfl | ⟨d,late,rfl⟩) | ⟨d,mem,rfl⟩
  · refine ⟨_,List.mem_cons_self,?_⟩
    let pt := GoldOutsideRegistry.point parsed read
    have h := GoldFirstDecode.member (sel:=pt.sel) (pin:=pt.data.integer)
      (head:=GoldOutsideRegistry.head pt) (shift:=pt.data.shift) 0 (by decide)
    cases m <;> exact h
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ (native_msg late)),List.mem_cons_self⟩
  · obtain ⟨b,found,key⟩ := early_msg mem
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ found),key⟩

def query : List Bytes → Program Unit
  | [] => .done ()
  | b::bs => .ask ⟨.blake,b,32⟩ fun _ => query bs

theorem run_query (hash : NativeFri.Suite) (bs : List Bytes) :
    (query bs).run hash = (bs.map (entry hash),()) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [query,Program.run,ih]; rfl

def program (m : Mode) (P : Record.Plan) (source : String) (v : View) : Program Unit := do
  let (table,ctx) ← headers m P source v
  query (messages m P v table ctx)
  GoldFinalMerkle.audit m v

noncomputable def entries (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String)
    (v : View) :=
  (targets proper m P src v).map (entry hash) ++
  ((messages m P v (base hash m P src v) (GoldMix.context hash.b3 v.run.late.context v.keys)).map
    (entry hash) ++ (GoldRelease.traffic proper m v).filterMap NativeBatchCalls.convert)

theorem run (proper : Proper hash) (parsed : TextRecord.decodePlan source = some P)
    (read : Decoded hash fuel m source proof v) :
    ((program m P source v).run hash).1 = entries proper m P source v := by
  simp only [program,Program.run_bind,run_headers proper parsed read,run_query,
    GoldFinalMerkle.audit_eq proper read,entries]

theorem count (proper : Proper hash) (m : Mode) (P : Record.Plan) (src : String) (v : View) :
    (entries proper m P src v).length =
      (match m with | .plain => 8 | .padded => 10) +
      ((messages m P v (base hash m P src v)
        (GoldMix.context hash.b3 v.run.late.context v.keys)).length +
        ((GoldRelease.traffic proper m v).filterMap NativeBatchCalls.convert).length) := by
  rw [entries,List.length_append,List.length_map,List.length_append,List.length_map]
  cases m <;> rfl

theorem complete (parsed : TextRecord.decodePlan source = some P) (ω : Tape)
    (read : Decoded (hashes ω) fuel m source proof v) {es : List Entry}
    (sub : entries (NativeJoint.proper xof ω) m P source v ⊆ es) :
    GoldRaw.Wrappers m P source ω v es ∧
    (∀ id ∈ GoldZero.requests parsed read, ∃ k ∈ GoldTyped.inputs id, GoldRaw.Asked es k) ∧
    (∀ b d, MerklePrefix.Event.digest b d ∈ GoldRelease.traffic (NativeJoint.proper xof ω) m v →
      GoldRaw.Asked es (.blake,b)) := by
  let proper := NativeJoint.proper xof ω
  have wrapped (b) (hit : b ∈ targets proper m P source v) :
      GoldRaw.Asked es (.blake,b) :=
    ⟨_,sub (List.mem_append_left _ (List.mem_map.mpr ⟨b,hit,rfl⟩)),rfl⟩
  refine ⟨⟨?_,wrapped _ ?_⟩,?_,?_⟩
  · intro r member
    apply wrapped
    cases m <;> simp [calls] at member <;> simp [targets] <;> grind
  · simp [targets,fri]
  · intro id member
    obtain ⟨b,found,key⟩ := descriptor parsed read id member
    exact ⟨_,key,_,sub (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨b,found,rfl⟩))),rfl⟩
  · intro b d hit
    exact ⟨NativeBatchCalls.emitted b d,
      sub (List.mem_append_right _ (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨_,hit,rfl⟩))),rfl⟩

#print axioms run_headers
#print axioms descriptor
#print axioms run
#print axioms count
#print axioms complete
end No.GoldFinalAudit
