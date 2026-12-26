import GoldPlainComplete
import GoldPlainPrior
import GoldPlainNative
import GoldPlainEarlyWriter

/- Build all members from one checked assignment and one early root.
   The ordered nonce list is supplied explicitly. A failed draw or a
   duplicate CRT characteristic fails the whole file. -/
namespace No.GoldPlainWriter
open Encoding (Bytes little)
open MerklePrefix (Pin)
open NativeFri (Suite)
open GoldPlainPrior (Prior Valid)
open GoldPlain (Source Data Draw Issued Success Distinct stamp raw compiled frame start)
open GoldCRTPlain (Entry)

variable {P : Record.Plan} (hash : Suite) (fuel : Nat) (src : Source P)

def member (z : Prior) (nonce : Pin) : Option (Draw × Bytes) := do
  let (pin,sel) ← GoldPlainPrior.select hash src z nonce
  let digest := raw hash src
  let (u,packet) ← GoldPlainNative.native hash fuel pin digest (compiled hash P) P z.words sel
  let ctx ← packet.context hash pin
  let spec ← GoldPlainNative.spec P z.words sel u
  let (helper,opening) ← GoldPlainEarlyWriter.early hash z spec ctx
  return (⟨nonce,sel⟩,GoldProtocol.emit .plain digest (frame z.first nonce helper packet opening))

private def encode (P : Record.Plan) (bs : List (Draw × Bytes)) : Bytes :=
  if GoldTrial.cap P = 0 then (bs.head?.map Prod.snd).getD []
  else bs.flatMap fun e => little 4 e.2.length ++ e.2

def file (xs : List Nat) (nonces : List Pin) : Option Bytes := do
  guard (nonces.length = GoldTrial.cap P + 1)
  let z ← GoldPlainPrior.prepare hash src xs
  let bs ← nonces.mapM (member hash fuel src z)
  guard ((bs.map fun e => e.1.q).Nodup)
  return encode P bs

def Receipt (d : Data P) (draws : List Draw) (b : Bytes) : Prop :=
  ∃ es : List Entry, es.map stamp = draws ∧
    (∀ e ∈ es, Issued hash fuel src d e) ∧ b = GoldPlain.file P es ∧
    GoldCRTReader.verify hash fuel .plain src.text b = true ∧
    (0 < GoldTrial.cap P → GoldCRTReader.readChecked hash fuel src.text b =
      some (GoldPlainEarly.first hash d)) ∧
    b.length ≤ (GoldTrial.cap P + 1) * (4 + GoldCRTReader.limit)

private def pair (e : Entry) := (stamp e,e.raw)

private theorem encode_eq (P : Record.Plan) (es : List Entry) :
    encode P (es.map pair) = GoldPlain.file P es := by
  simp only [encode,GoldPlain.file,List.head?_map,Option.map_map,
    GoldCRTPlain.pack,List.flatMap_map,Function.comp_def,pair]

-- A successful Gold fold read consumed a challenge at every input
-- of the actual path, including when the eventual proof is a singleton.
private theorem played {h : GoldFri.Hash} {g s : GoldCubic.E} {msg final : Bytes}
    {d : Nat} {v : GoldCubic.E → GoldCubic.E} {a : CausalFri.Strategy GoldCubic.E d v}
    {t : Sampling.Transcript GoldCubic.E}
    (ok : GoldFriBuild.play h g s msg a = some (t,final)) :
    ∀ input ∈ GoldFriBuild.requests h g s msg a,
      ∃ b, GoldSampler.challenge (h input (8*256)) = some b := by
  induction a generalizing g s msg t with
  | last c => simp [GoldFriBuild.requests]
  | step v _ _ more ih =>
    rw [GoldFriBuild.play] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨tail,last⟩,next,done⟩ := Option.bind_eq_some_iff.mp ok
    cases done
    rw [GoldFriBuild.requests,List.forall_mem_cons]
    refine ⟨⟨_,hit⟩,?_⟩
    rw [hit]
    exact ih b next

private theorem sampled {h : GoldFri.Hash} {n : Nat} {ctx : Bytes}
    {v : GoldCubic.E → GoldCubic.E} {out : GoldFriBuild.Output}
    (built : GoldFriBuild.build h n ctx v = some out) :
    ∀ input ∈ GoldFriBuild.inputs h n ctx v,
      ∃ b, GoldSampler.challenge (h input (8*256)) = some b := by
  unfold GoldFriBuild.build GoldFriBuild.run at built
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · rename_i fit
    obtain ⟨⟨_,_⟩,ok,_⟩ := Option.bind_eq_some_iff.mp built
    unfold GoldFriBuild.inputs
    dsimp only
    rw [dif_pos fit]
    exact played ok
  · contradiction

private theorem drawn {d : Data P} {s : NativeProjection.Selection}
    {u : LinkedComplete.Field s} {ctx helper opening : Bytes}
    (issued : GoldPlainEarly.Produced hash d s u ctx helper opening) :
    GoldPlainEarly.Success hash d s u ctx := by
  obtain ⟨away,ws,out,found,built,_⟩ := issued
  intro _
  unfold GoldMix.weights at found
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ws',hit,found⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨ws',hit,?_⟩
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp found
  cases done
  exact sampled built

private theorem away {d : Data P} {s : NativeProjection.Selection} {u : LinkedComplete.Field s}
    {pin digest plan : Bytes} {packet : GoldLate.Packet}
    (rendered : GoldPlainLate.Rendered hash fuel pin digest plan d s u (· = packet)) :
    u^(GoldRequest.schedule P 0 s).n ≠ 1 := by
  obtain ⟨_,_,_,_,_,outside,_⟩ := rendered
  obtain ⟨_,_,_,eligible,_⟩ := NativeAddress.outside outside
  rw [d.sized,← (GoldPlainLate.shape d s).2.2.1]
  have quarters (n : Nat) : 4*n/4 = n := by omega
  have h := eligible.2.1
  simp only [GoldLateHonest.header,quarters] at h
  exact h

-- The reader's accepted frame determines the same pin and late context.
private theorem fields {d : Data P} {e : Entry} (ok : Issued hash fuel src d e) :
    let first := GoldPlainEarly.first hash d
    let a := stamp e
    let pin := start hash src first a.nonce
    NativeProjection.select hash pin = some a.sel ∧
      e.view.frame.late.context hash pin = some e.view.run.late.context ∧
      ∃ h : Pin, e.view.frame = frame first a.nonce h e.view.frame.late e.view.frame.opening := by
  intro first a pin
  obtain ⟨_,_,_,hn,hf,_,_,_,_,_,hh,mask,_⟩ := GoldProtocol.canonical ok.member.frame
  have nonce : a.nonce.val = e.view.frame.nonce := by
    change (NativeMerkle.pin e.view.frame.nonce).val = _
    simp [NativeMerkle.pin,hn]
  have early : first.val = e.view.frame.early := by
    rw [show first = e.view.keys.first from ok.shared.symm,(GoldLink.root_eq ok.member.keys).1,
      ok.member.assembled]
    change (NativeMerkle.pin e.view.frame.early).val = _
    simp [NativeMerkle.pin,hf]
  have key : pin = hash.b3 (GoldLink.preimageFor hash .plain P src.text e.view.frame) 32 := by
    unfold pin start
    rw [nonce,early]
    rfl
  rw [key]
  obtain ⟨sel,ctx⟩ := GoldLate.pinned (GoldProtocol.plain ok.member.late).1
  have none : e.view.frame.mask = Option.none := by
    cases val : e.view.frame.mask <;> simp [val] at mask ⊢
  refine ⟨sel,ctx,⟨e.view.frame.helper,hh⟩,?_⟩
  unfold frame
  rw [nonce,early,← none]

theorem member_ok {d : Data P} {z : Prior}
    (v : Valid hash d z) {e : Entry} (ok : Issued hash fuel src d e) :
    member hash fuel src z (stamp e).nonce = some (stamp e,e.raw) := by
  obtain ⟨sel,ctx,h,eq⟩ := fields hash fuel src ok
  let key := start hash src (GoldPlainEarly.first hash d) (stamp e).nonce
  let s := (stamp e).sel
  let u := e.view.run.late.transcript.outside
  have out := away hash fuel ok.native
  have native := (GoldPlainNative.native_iff hash fuel key (raw hash src)
    (compiled hash P) d s u e.view.frame.late).mpr ok.native
  unfold key s u at native
  have helper : h.val = e.view.frame.helper := congrArg GoldProtocol.Frame.helper eq.symm
  have opened := ok.early
  rw [← helper] at opened
  have hit := (GoldPlainEarlyWriter.early_iff v out).mpr opened
  unfold member
  rw [GoldPlainPrior.select_eq src v]
  simp only [sel,Option.map_some,Option.bind_eq_bind,Option.bind_some,v.words,native,ctx,
    GoldPlainNative.spec_eq d (stamp e).sel e.view.run.late.transcript.outside out,v.first]
  refine Option.bind_eq_some_iff.mpr ⟨_,hit,?_⟩
  rw [← eq,ok.canonical]
  rfl

theorem member_success {d : Data P} {z : Prior} (v : Valid hash d z)
    {nonce : Pin} {bs : Draw × Bytes} (made : member hash fuel src z nonce = some bs) :
    bs.1.nonce = nonce ∧ Success hash fuel src d bs.1 := by
  unfold member at made
  rw [GoldPlainPrior.select_eq src v] at made
  obtain ⟨_,chosen,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨s,selected,he⟩ := Option.map_eq_some_iff.mp chosen
  cases he
  obtain ⟨⟨u,packet⟩,late,made⟩ := Option.bind_eq_some_iff.mp made
  rw [v.words] at late
  have rendered := (GoldPlainNative.native_iff hash fuel _ _ _ d s u packet).mp late
  obtain ⟨ctx,read,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,request,made⟩ := Option.bind_eq_some_iff.mp made
  have out := away hash fuel rendered
  rw [v.words,GoldPlainNative.spec_eq d s u out] at request
  cases request
  obtain ⟨⟨h,b⟩,opened,done⟩ := Option.bind_eq_some_iff.mp made
  cases done
  have produced := (GoldPlainEarlyWriter.early_iff v out).mp opened
  refine ⟨rfl,selected,u,ctx,?_,drawn hash produced⟩
  obtain ⟨table,ws,c,tape,bound,point,mix,weight,fold,rfl⟩ := rendered
  exact ⟨table,ws,c,tape,bound,point,mix,weight,fold,read⟩

private theorem listed {d : Data P} {z : Prior} (v : Valid hash d z) (es : List Entry)
    (issued : ∀ e ∈ es, Issued hash fuel src d e) :
    ((es.map stamp).map Draw.nonce).mapM (member hash fuel src z) = some (es.map pair) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp issued
    rw [List.map_cons,List.map_cons,List.mapM_cons,member_ok hash fuel src v first,ih rest]
    rfl

private theorem moduli {draws : List Draw}
    (count : draws.length = GoldTrial.cap P + 1) (distinct : Distinct P draws) :
    (draws.map Draw.q).Nodup := by
  by_cases many : 0 < GoldTrial.cap P
  · exact distinct many
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show draws.length = 1 by omega)
    simp

theorem file_of (xs : List Nat) (law : NativeJoint.Xof hash) {d : Data P}
    (expanded : Compare.expand P xs = some d.x.record.inputs)
    (packed : d.bytes = GoldOpening.pack P d.x.record.words [])
    (draws : List Draw) (count : draws.length = GoldTrial.cap P + 1)
    (distinct : Distinct P draws) (good : ∀ a ∈ draws, Success hash fuel src d a) :
    ∃ b, file hash fuel src xs (draws.map Draw.nonce) = some b ∧
      Receipt hash fuel src d draws b := by
  obtain ⟨z,ready,v⟩ := GoldPlainPrior.prepare_eq (d:=d) hash src expanded packed
  obtain ⟨es,rfl,issued,accepted⟩ := GoldPlain.accepted hash fuel src d law draws count distinct good
  refine ⟨GoldPlain.file P es,?_,es,rfl,issued,rfl,accepted⟩
  have nd : ((es.map pair).map fun e => e.1.q).Nodup := by
    simpa only [List.map_map,Function.comp_def,pair] using moduli count distinct
  unfold file
  refine Option.bind_eq_some_iff.mpr ⟨(),by rw [List.length_map,count]; simp [guard],?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨z,ready,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,listed hash fuel src v es issued,?_⟩
  simp only [guard,if_pos nd,Option.bind_eq_bind,encode_eq]
  rfl

/-- The writer succeeds with the reader's exact bytes when the actual
    samplers succeed on the given nonce list and the CRT fields are distinct. -/
theorem file_ok (xs : List Nat) (law : NativeJoint.Xof hash)
    (valid : Record.check P xs = true) :
    ∃ d : Data P, Compare.expand P xs = some d.x.record.inputs ∧
      d.bytes = GoldOpening.pack P d.x.record.words [] ∧
      ∀ draws : List Draw, draws.length = GoldTrial.cap P + 1 → Distinct P draws →
        (∀ a ∈ draws, Success hash fuel src d a) →
          ∃ b, file hash fuel src xs (draws.map Draw.nonce) = some b ∧
            Receipt hash fuel src d draws b := by
  obtain ⟨d,expanded,packed⟩ := GoldPlain.prepare src xs valid
  exact ⟨d,expanded,packed,file_of hash fuel src xs law expanded packed⟩

private theorem members {d : Data P} {z : Prior} (v : Valid hash d z)
    (nonces : List Pin) {bs : List (Draw × Bytes)}
    (made : nonces.mapM (member hash fuel src z) = some bs) :
    (bs.map Prod.fst).map Draw.nonce = nonces ∧
      ∀ a ∈ bs.map Prod.fst, Success hash fuel src d a := by
  induction nonces generalizing bs with
  | nil => cases made; simp
  | cons n ns ih =>
    rw [List.mapM_cons] at made
    obtain ⟨a,hit,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨tail,found,done⟩ := Option.bind_eq_some_iff.mp made
    cases done
    obtain ⟨same,one⟩ := member_success hash fuel src v hit
    obtain ⟨order,rest⟩ := ih found
    rw [List.map_cons,List.map_cons,same,order,List.forall_mem_cons]
    exact ⟨rfl,one,rest⟩

/-- Every returned byte stream verifies. The receipt also identifies the
    ordered nonces, selected fields and the single original assignment. -/
theorem file_sound (xs : List Nat) (nonces : List Pin) (b : Bytes)
    (law : NativeJoint.Xof hash) (hit : file hash fuel src xs nonces = some b) :
    Record.check P xs = true ∧ ∃ (d : Data P) (draws : List Draw),
      Compare.expand P xs = some d.x.record.inputs ∧
      d.bytes = GoldOpening.pack P d.x.record.words [] ∧
      draws.map Draw.nonce = nonces ∧ draws.length = GoldTrial.cap P + 1 ∧
      Distinct P draws ∧ (∀ a ∈ draws, Success hash fuel src d a) ∧
      Receipt hash fuel src d draws b := by
  have made := hit
  unfold file at made
  obtain ⟨_,count,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨z,prior,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨bs,issued,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,nd,_⟩ := Option.bind_eq_some_iff.mp made
  have checked := GoldPlainPrior.checked prior
  obtain ⟨d,z',expanded,packed,ready,v⟩ := GoldPlainPrior.prepare_ok hash src xs checked
  obtain rfl := Option.some.inj (prior.symm.trans ready)
  obtain ⟨order,good⟩ := members hash fuel src v nonces issued
  have size : (bs.map Prod.fst).length = GoldTrial.cap P + 1 := by
    rw [← List.length_map (f:=Draw.nonce),order]
    simpa [guard] using count
  have distinct : Distinct P (bs.map Prod.fst) := by
    intro _
    simpa [guard,List.map_map,Function.comp_def] using nd
  obtain ⟨b',printed,receipt⟩ :=
    file_of hash fuel src xs law expanded packed _ size distinct good
  rw [order,hit] at printed
  cases printed
  exact ⟨checked,d,_,expanded,packed,order,size,distinct,good,receipt⟩

#print axioms member_ok
#print axioms file_of
#print axioms file_ok
#print axioms file_sound
end No.GoldPlainWriter
