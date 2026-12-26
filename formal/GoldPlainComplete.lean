import GoldPlainFrame
import GoldPlainLate
import GoldPlainEarly

/- Each nonce is public and selects the first admissible characteristic
   on the same early root. The late packet determines the early draws.
   Repeated moduli never count toward the required number of members. -/
namespace No.GoldPlain
open GoldCRTPlain
open MerklePrefix (Pin)
open NativeProjection (Selection)
open GoldPlainEarly (first)
open Encoding
noncomputable section

structure Draw where
  nonce : Pin
  sel : Selection

def Draw.q (a : Draw) := a.sel.field.q

variable {P : Record.Plan} (hash : NativeFri.Suite) (fuel : Nat) (src : Source P) (d : Data P)

def pin (a : Draw) := start hash src (first hash d) a.nonce

def Success (a : Draw) : Prop :=
  let key := pin hash src d a
  NativeProjection.select hash key = some a.sel ∧
  ∃ u ctx, GoldPlainLate.Reached hash fuel key (raw hash src) (compiled hash P) d a.sel u ctx ∧
    GoldPlainEarly.Success hash d a.sel u ctx

private theorem all_ok {A B E : Type} (xs : List A) (f : A → Except E B)
    (ok : ∀ a, ∃ b, f a = .ok b) : ∃ bs, xs.mapM f = .ok bs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨b,first⟩ := ok x
    obtain ⟨bs,rest⟩ := ih
    exact ⟨b::bs,by rw [List.mapM_cons,first,rest]; rfl⟩

-- A sufficient condition mentioning only the public samplers. The
-- main theorem needs success only on the messages actually reached.
theorem success_of (law : NativeJoint.Xof hash) (a : Draw)
    (chosen : NativeProjection.select hash (pin hash src d a) = some a.sel)
    (outside : ∀ table, GoldLate.binding hash (raw hash src) (compiled hash P)
      (pin hash src d a) (GoldRequest.active P) 0 (GoldRequest.payload P)
      (GoldPlainLate.initial hash (pin hash src d a) d a.sel) = some table →
      ∃ u, NativeFri.outsidePoint hash fuel a.sel.field (pin hash src d a)
        (GoldLateHonest.header table (height P)) (shift P a.sel) = .ok u)
    (late : ∀ msg, ∃ x, NativeFri.challenge hash fuel a.sel.field msg = .ok x)
    (weights : ∀ msg, ∃ ws, GoldSampler.challenges 177 (hash.b3 msg (8*1024)) = some ws)
    (folds : ∀ msg, ∃ b, GoldSampler.challenge (hash.b3 msg (8*256)) = some b) :
    Success hash fuel src d a := by
  let key := pin hash src d a
  obtain ⟨table,binding,_⟩ := GoldLate.binding_total hash (fun m => law.size .blake m 32)
    (raw hash src) (compiled hash P) key (GoldRequest.active P) 0 (GoldRequest.payload P)
    (GoldPlainLate.initial hash key d a.sel)
  obtain ⟨u,draw⟩ := outside table binding
  have mixed : ∃ ws, NativeFri.mix hash fuel a.sel.field key
      (GoldLateHonest.header table (height P)) (shift P a.sel) (d.trace a.sel u) = .ok ws := by
    unfold NativeFri.mix
    exact all_ok _ _ (fun _ => late _)
  obtain ⟨ws,mix⟩ := mixed
  have option (msg) : ∃ c, (NativeFri.challenge hash fuel a.sel.field msg).toOption = some c := by
    obtain ⟨c,ok⟩ := late msg
    exact ⟨c,by rw [ok]; rfl⟩
  have weight : ∃ c, GoldLate.quotientWeight hash fuel
      (GoldPlainLate.before P a.sel table (d.trace a.sel u) u ws) = some c :=
    option _
  obtain ⟨c,quot⟩ := weight
  rcases GoldPlainLate.available d a.sel law binding draw mix quot with actual | failed
  · obtain ⟨ctx,hit⟩ := actual
    exact ⟨chosen,u,ctx,hit,GoldPlainEarly.success_of hash d a.sel u ctx weights folds⟩
  obtain ⟨msg,_,failure⟩ := failed
  obtain ⟨_,ok⟩ := late msg
  rw [failure] at ok
  contradiction

-- Both instances of Reached replay the same deterministic hash input
-- sequence, including the whole late packet when hashing its context.
theorem reached_unique {key raw compiled : Bytes} {s : Selection} {u v x y}
    (a : GoldPlainLate.Reached hash fuel key raw compiled d s u x)
    (b : GoldPlainLate.Reached hash fuel key raw compiled d s v y) :
    u = v ∧ x = y := by
  obtain ⟨t,w,c,q,binding,outside,mix,weight,play,ctx⟩ := a
  obtain ⟨t',w',c',q',binding',outside',mix',weight',play',ctx'⟩ := b
  cases Option.some.inj (binding.symm.trans binding')
  cases Except.ok.inj (outside.symm.trans outside')
  cases Except.ok.inj (mix.symm.trans mix')
  cases Option.some.inj (weight.symm.trans weight')
  cases Option.some.inj (play.symm.trans play')
  exact ⟨rfl,Option.some.inj (ctx.symm.trans ctx')⟩

def stamp (e : Entry) : Draw := ⟨NativeMerkle.pin e.view.frame.nonce,e.view.run.late.sel⟩

structure Issued (e : Entry) : Prop where
  canonical : e.raw = GoldProtocol.emit .plain (raw hash src) e.view.frame
  member : Member hash fuel P src.text e.raw e.view
  shared : e.view.keys.first = first hash d
  spec : e.view.spec = d.spec e.view.run.late.sel e.view.run.late.transcript.outside
  reached : GoldPlainLate.Reached hash fuel (pin hash src d (stamp e))
    (raw hash src) (compiled hash P) d e.view.run.late.sel
    e.view.run.late.transcript.outside e.view.run.late.context
  claim : e.view.run.late.transcript.claim =
    d.trace e.view.run.late.sel e.view.run.late.transcript.outside
  trace : e.view.frame.late.trace =
    (GoldPlainLate.initial hash (pin hash src d (stamp e)) d e.view.run.late.sel).trace
  mask : e.view.frame.late.mask =
    (GoldPlainLate.initial hash (pin hash src d (stamp e)) d e.view.run.late.sel).mask
  native : GoldPlainLate.Rendered hash fuel (pin hash src d (stamp e))
    (raw hash src) (compiled hash P) d e.view.run.late.sel
    e.view.run.late.transcript.outside (· = e.view.frame.late)
  early : GoldPlainEarly.Produced hash d e.view.run.late.sel e.view.run.late.transcript.outside
    e.view.run.late.context e.view.frame.helper e.view.frame.opening

def Distinct (P : Record.Plan) (draws : List Draw) :=
  0 < GoldTrial.cap P → (draws.map Draw.q).Nodup

-- Preserve the order, nonce and selected field of each successful
-- draw. No assumption is made about accepting a transcript or file.
theorem collect (draws : List Draw)
    (real : ∀ a ∈ draws, ∃ e, stamp e = a ∧ Issued hash fuel src d e) :
    ∃ es : List Entry, es.map stamp = draws ∧ ∀ e ∈ es, Issued hash fuel src d e := by
  induction draws with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a rest ih =>
    obtain ⟨⟨e,first,ok⟩,all⟩ := List.forall_mem_cons.mp real
    obtain ⟨tail,same,valid⟩ := ih all
    exact ⟨e::tail,by simp [first,same],List.forall_mem_cons.mpr ⟨ok,valid⟩⟩

private theorem batch {es : List Entry} {draws : List Draw}
    (same : es.map stamp = draws) (issued : ∀ e ∈ es, Issued hash fuel src d e)
    (count : draws.length = GoldTrial.cap P + 1) (distinct : Distinct P draws) :
    es.length = GoldTrial.cap P + 1 ∧
    Batch hash fuel P src.text (pack es) (first hash d) es := by
  have size : es.length = GoldTrial.cap P + 1 := by rw [← count,← same,List.length_map]
  refine ⟨size,rfl,?_,counted size,fun e mem => ⟨(issued e mem).member,(issued e mem).shared⟩⟩
  by_cases many : 0 < GoldTrial.cap P
  · have nd := distinct many
    rw [← same,List.map_map] at nd
    exact nd
  · have len : es.length = 1 := by omega
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
    simp [moduli]

theorem one (law : NativeJoint.Xof hash) (a : Draw) (drawn : Success hash fuel src d a) :
    ∃ e, stamp e = a ∧ Issued hash fuel src d e := by
  obtain ⟨nonce,s⟩ := a
  let key := start hash src (first hash d) nonce
  obtain ⟨chosen,u,ctx,native,early⟩ := drawn
  obtain ⟨packet,r,checked,selected,⟨_,request,rfl,away⟩,min,align,trace,mask,initial,
      cap,length,reached,claim,tr,ma,rendered⟩ :=
    GoldPlainLate.complete hash fuel (raw hash src) (compiled hash P) key d s law
      (law.size .blake _ _) (law.size .blake _ _) (law.size .blake _ _) chosen ⟨u,ctx,native⟩
  subst s
  obtain ⟨rfl,rfl⟩ := reached_unique hash fuel d reached native
  obtain ⟨helper,opening,pkt,read,pos,fit,eight,produced⟩ :=
    GoldPlainEarly.complete hash d r.sel r.transcript.outside r.context law away length early
  let e := entry hash src (first hash d) nonce helper packet r opening
    (d.spec r.sel r.transcript.outside) pkt
  have mark : stamp e = ⟨nonce,r.sel⟩ := by
    change Draw.mk (NativeMerkle.pin nonce.val) r.sel = _
    simp [NativeMerkle.pin,nonce.property]
  refine ⟨e,mark,rfl,member hash fuel src _ _ _ law checked request (d.spec_bytes ..)
    read min align trace mask initial cap pos fit eight,rfl,rfl,?_,claim,?_,?_,?_,produced⟩
  · rw [mark]
    exact reached
  · rw [mark]
    exact tr
  · rw [mark]
    exact ma
  · rw [mark]
    exact rendered

def Printed (draws : List Draw) :=
  ∃ es : List Entry, es.map stamp = draws ∧
    (∀ e ∈ es, Issued hash fuel src d e) ∧
    GoldCRTReader.verify hash fuel .plain src.text (file P es) = true ∧
    (0 < GoldTrial.cap P → GoldCRTReader.readChecked hash fuel src.text (file P es) =
      some (first hash d)) ∧
    (file P es).length ≤ (GoldTrial.cap P + 1) * (4 + GoldCRTReader.limit)

-- The CRT route agrees with the ordinary single-packet reader when
-- the public bound is zero. Otherwise its manifest fixes the exact
-- number of length-prefixed packets before reading the first one.
theorem accepted (law : NativeJoint.Xof hash) (draws : List Draw)
    (count : draws.length = GoldTrial.cap P + 1) (distinct : Distinct P draws)
    (good : ∀ a ∈ draws, Success hash fuel src d a) :
    Printed hash fuel src d draws := by
  obtain ⟨es,same,all⟩ := collect hash fuel src d draws
    (fun a mem => one hash fuel src d law a (good a mem))
  obtain ⟨size,group⟩ := batch hash fuel src d same all count distinct
  have many (pos : 0 < GoldTrial.cap P) :
      GoldCRTReader.readChecked hash fuel src.text (file P es) = some (first hash d) := by
    rw [file,if_neg (Nat.ne_of_gt pos)]
    exact GoldCRTReader.complete group pos size
  refine ⟨es,same,all,verified hash fuel src _ group size,many,?_⟩
  by_cases pos : 0 < GoldTrial.cap P
  · exact (GoldCRTReader.bounded src.parsed (many pos)).1
  have zero : GoldTrial.cap P = 0 := Nat.eq_zero_of_not_pos pos
  rw [zero] at size
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp size
  have bound := (GoldProtocol.canonical (all e List.mem_cons_self).member.frame).2.1
  rw [file,if_pos zero,zero,Nat.one_mul]
  exact Nat.le_trans bound (Nat.le_add_left ..)

/-- One retained opening is fixed before any field draws. For every
    ordered list of the required number of successful draws with
    distinct CRT characteristics, there is a canonical accepted file
    in the public reader's own encoding. -/
theorem complete (law : NativeJoint.Xof hash) (xs : List Nat)
    (valid : Record.check P xs = true) :
    ∃ z : Data P, Compare.expand P xs = some z.x.record.inputs ∧
      z.bytes = GoldOpening.pack P z.x.record.words [] ∧
      ∀ draws : List Draw, draws.length = GoldTrial.cap P + 1 → Distinct P draws →
        (∀ a ∈ draws, Success hash fuel src z a) → Printed hash fuel src z draws := by
  obtain ⟨z,expanded,packed⟩ := prepare src xs valid
  exact ⟨z,expanded,packed,accepted hash fuel src z law⟩

#print axioms success_of
#print axioms one
#print axioms accepted
#print axioms complete
end
end No.GoldPlain
