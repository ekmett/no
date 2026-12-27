import GoldAdmission
import GoldTransport
import LimbCap
import LimbCost

/- Both the certificate's public relation and the assignment supplied
   to the writer refer to the original bytes. Only the arithmetic reader
   works over the selected, possibly narrower, statement. -/
namespace No.GoldAdmission
set_option autoImplicit false
open GoldProtocol (Mode)
open NativeFri (Suite)
open GoldVerifierInput (Bounded Decoded Relation decode_iff query_iff)
open Encoding (Bytes)
open Record (Plan)

variable {mode : Mode} {text : String} {r : Route mode text} {p : Plan}
  {plan values proof : ByteArray} {rel : Option (Relation ByteArray)}
  {q : Option GoldClaim.Query} {hash : Suite} {fuel : Nat} {xs ys : List Nat}

theorem Route.native (r : Route mode text) (orig : r.lowered = false) : r.text = text := by
  rcases r.policy with same | other
  · exact same.2.2.2.1
  · simp [orig] at other

theorem Route.identity (r : Route mode text) (low : r.lowered = true) :
    LimbSuffix.recover r.plan.slots = some text := by
  rcases r.policy with same | ⟨_,_,_,_,t,plan,_,_⟩
  · simp [low] at same
  · rw [plan]
    exact t.identity r.parsed

theorem Route.injective {text' : String} {r' : Route mode text'}
    (low : r.lowered = true) (low' : r'.lowered = true)
    (eq : r.plan = r'.plan) : text = text' := by
  have h := r.identity low
  rw [eq,r'.identity low'] at h
  exact (Option.some.inj h).symm

def Route.admitted (r : Route .padded text) : GoldShared.PaddedSource r.plan r.text := by
  have fit := r.admittedAt rfl
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at fit
  exact ⟨⟨r.text,256,r.decoded,fit.1.1,beq_iff_eq.mpr fit.2,fit.1.2.1,fit.1.2.2⟩,rfl,rfl⟩

theorem Route.admitted_source (r : Route .padded text) :
    GoldPaddedWriter.source 256 r.text = some ⟨r.plan,r.admitted.val⟩ :=
  GoldPaddedWriter.source_ok r.admitted.val

theorem select_plain (parsed : TextRecord.decodePlan text = some p) :
    ∃ r, select .plain text = some r ∧ r.lowered = false := by
  unfold select
  rw [Option.attach_eq_some_iff.mpr (show TextRecord.decodePlan text = some (⟨p,parsed⟩ :
    {p // TextRecord.decodePlan text = some p}).val from parsed)]
  exact ⟨_,rfl,rfl⟩

theorem select_zero (parsed : TextRecord.decodePlan text = some p)
    (fit : fits p) (zero : GoldTrial.cap p = 0) :
    ∃ r, select .padded text = some r ∧ r.lowered = false := by
  unfold select
  rw [Option.attach_eq_some_iff.mpr (show TextRecord.decodePlan text = some (⟨p,parsed⟩ :
    {p // TextRecord.decodePlan text = some p}).val from parsed)]
  simp only [Option.bind_eq_bind,Option.bind_some,fit,zero,dif_pos]
  exact ⟨_,rfl,rfl⟩

theorem select_positive (parsed : TextRecord.decodePlan text = some p) (fit : fits p)
    (pos : 0 < GoldTrial.cap p) {t : LimbCompiler.Target text p}
    (compiled : LimbCompiler.lower text p = some t)
    (decoded : TextRecord.decodePlan (Compare.render t.plan) = some t.plan)
    (ready : fits t.plan) (zero : GoldTrial.cap t.plan = 0) :
    ∃ r, select .padded text = some r ∧ r.lowered = true ∧ r.plan = t.plan ∧
      r.text = Compare.render t.plan ∧ r.encode = t.encode := by
  unfold select
  rw [Option.attach_eq_some_iff.mpr (show TextRecord.decodePlan text = some (⟨p,parsed⟩ :
    {p // TextRecord.decodePlan text = some p}).val from parsed)]
  simp only [Option.bind_eq_bind,Option.bind_some,dif_pos fit,dif_neg (Nat.ne_of_gt pos),compiled,t.spelling,
    dif_pos (And.intro decoded (And.intro ready zero))]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem reader_native (selected : select mode text = some r) (orig : r.lowered = false)
    (hash : Suite) (fuel : Nat) :
    prepareReader hash fuel mode text = GoldVerifierInput.reader hash fuel mode text := by
  rw [prepareReader,selected]; simp only [r.native orig]

theorem writer_native (bound : Bounded plan text)
    (selected : select mode text = some r) (orig : r.lowered = false)
    (hash : Suite) (fuel : Nat) (values : ByteArray) :
    prepareWriter hash fuel mode plan values =
      GoldWriterInput.prepare hash fuel mode plan values := by
  simp [prepareWriter,decode_iff.mpr bound,routeBytes,selected,guard,orig,write]

theorem reader_zero (parsed : TextRecord.decodePlan text = some p) (fit : fits p)
    (zero : GoldTrial.cap p = 0) (hash : Suite) (fuel : Nat) :
    prepareReader hash fuel .padded text = GoldVerifierInput.reader hash fuel .padded text := by
  obtain ⟨_,ok,nat⟩ := select_zero parsed fit zero
  exact reader_native ok nat hash fuel

theorem writer_zero (parsed : TextRecord.decodePlan text = some p) (fit : fits p)
    (zero : GoldTrial.cap p = 0) (hash : Suite) (fuel : Nat) (values : ByteArray) :
    prepareWriter hash fuel .padded text.toUTF8 values =
      GoldWriterInput.prepare hash fuel .padded text.toUTF8 values := by
  obtain ⟨_,ok,nat⟩ := select_zero parsed fit zero
  exact writer_native ⟨GoldValues.plan_size parsed,Utf8.roundtrip text⟩ ok nat hash fuel values

theorem issue_none (bounded : Bounded plan text) (absent : select mode text = none)
    (hash : Suite) (values : ByteArray) (tape : Bytes) :
    issue hash mode plan values tape = none := by
  simp [issue,prepareWriter,decode_iff.mpr bounded,routeBytes,absent,Except.toOption]

theorem linked (parsed : TextRecord.decodePlan text = some p) :
    GoldVerifierInput.sourceCheck text q = true ↔ GoldShared.Linked q text p := by
  cases q with
  | none => exact ⟨fun _ => parsed,fun _ => rfl⟩
  | some q =>
    cases q with
    | natural src =>
      rw [GoldVerifierInput.sourceCheck,GoldRelation.check_iff]
      exact ⟨fun h => ⟨⟨parsed,h.1⟩,h.2⟩, fun h => ⟨h.linked,h.unmarked⟩⟩
    | signed width src =>
      rw [GoldVerifierInput.sourceCheck,GoldSigned.check_iff]
      exact ⟨fun h => ⟨⟨parsed,h.1⟩,h.2⟩, fun h => ⟨h.linked,h.unmarked⟩⟩

private theorem route_eq (selected : select mode text = some r)
    (bytes : r.lowered = false ∨ text.toUTF8 = plan) :
    routeBytes mode plan text = some r := by
  simp only [routeBytes,selected,Option.bind_eq_bind,Option.bind_some,guard,if_pos bytes]
  rfl

theorem verify_eq (selected : select mode text = some r) (raw : Bounded plan text)
    (bytes : text.toUTF8 = plan) (decoded : Decoded rel q)
    (agree : GoldShared.Linked q text r.original) (h : Suite) (b : Bytes) :
    verify h 256 mode plan rel ⟨b.toArray⟩ = GoldCRTReader.verify h 256 mode r.text b := by
  simp only [verify,prepareVerifier,decode_iff.mpr raw,query_iff.mpr decoded,
    (linked r.parsed).mpr agree,if_pos,route_eq selected (.inr bytes)]
  exact GoldVerifierInput.reader_eq ..

theorem Route.total (r : Route mode text) (ok : Record.check r.original xs = true) :
    ∃ ys, r.encode xs = some ys ∧ Record.check r.plan ys = true := by
  rcases r.policy with ⟨_,_,plan,_,enc⟩ | ⟨_,_,_,_,t,plan,_,enc⟩
  · rw [plan,enc]; exact ⟨_,rfl,ok⟩
  · rw [plan,enc]; exact t.total r.parsed ok

theorem Route.reflect (r : Route mode text) (ok : Record.check r.plan ys = true) :
    ∃ xs, Record.check r.original xs = true ∧ r.encode xs = some ys := by
  rcases r.policy with ⟨_,_,plan,_,enc⟩ | ⟨_,_,_,_,t,plan,_,enc⟩
  · rw [plan] at ok; rw [enc]; exact ⟨_,ok,rfl⟩
  · rw [plan] at ok; rw [enc]; exact t.reflect r.parsed ok

theorem Route.exact (r : Route mode text) :
    (∃ xs, Record.check r.original xs = true) ↔ ∃ ys, Record.check r.plan ys = true := by
  constructor
  · rintro ⟨_,valid⟩
    obtain ⟨_,_,ok⟩ := r.total valid
    exact ⟨_,ok⟩
  · rintro ⟨_,valid⟩
    obtain ⟨_,ok,_⟩ := r.reflect valid
    exact ⟨_,ok⟩

theorem issue_eq (selected : select mode text = some r) (bytes : text.toUTF8 = plan)
    (parsed : GoldWriterInput.parse plan values = .ok (text,xs))
    (valid : Record.check r.original xs = true) (encoded : r.encode xs = some ys)
    (h : Suite) (tape : Bytes) :
    issue h mode plan values tape =
      GoldProducer.issue h mode r.text.toUTF8 (GoldValues.encode ys) tape := by
  have bound : Bounded plan text := bytes ▸ ⟨GoldValues.plan_size r.parsed,Utf8.roundtrip text⟩
  rcases r.policy with ⟨orig,_,_,same,enc⟩ | low
  · rw [enc] at encoded
    cases encoded
    rw [same,bytes,issue,writer_native bound selected orig]
    exact GoldWire.same bound r.parsed valid parsed h mode tape
  · obtain ⟨ys',enc,good⟩ := r.total valid
    rw [encoded] at enc
    cases enc
    simp only [issue,prepareWriter,decode_iff.mpr bound,route_eq selected (.inr bytes),
      write,low.1,if_pos,parsed]
    simp [bind,Except.bind,pure,Except.pure,valid,encoded,good,GoldProducer.issue]

private theorem routed (ok : routeBytes mode plan text = some r) :
    select mode text = some r ∧ (r.lowered = false ∨ text.toUTF8 = plan) := by
  obtain ⟨s,h,b⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,accepted,eq⟩ := Option.bind_eq_some_iff.mp b
  cases eq
  exact ⟨h,by cases e : r.lowered <;> simp_all [guard]⟩

theorem verify_iff :
    verify hash fuel mode plan rel proof = true ↔
      ∃ text q, ∃ r : Route mode text, Bounded plan text ∧ Decoded rel q ∧
        select mode text = some r ∧ (r.lowered = false ∨ text.toUTF8 = plan) ∧
        GoldShared.Linked q text r.original ∧
        GoldCRTReader.verify hash fuel mode r.text proof.data.toList = true := by
  constructor
  · intro pass
    unfold verify prepareVerifier at pass
    cases seen : GoldVerifierInput.decode plan with
    | none => simp [seen] at pass
    | some text =>
      cases read : GoldVerifierInput.query rel with
      | none => simp [seen,read] at pass
      | some q =>
        cases test : GoldVerifierInput.sourceCheck text q with
        | false => simp [seen,read,test] at pass
        | true =>
          cases route : routeBytes mode plan text with
          | none => simp [seen,read,test,route,GoldVerifierInput.Read.run] at pass
          | some r =>
            obtain ⟨chosen,bytes⟩ := routed route
            refine ⟨_,_,r,decode_iff.mp seen,query_iff.mp read,chosen,bytes,
              (linked r.parsed).mp test,?_⟩
            simpa only [seen,read,test,route,if_pos,GoldVerifierInput.reader_eq] using pass
  · rintro ⟨_,_,r,raw,query,chosen,bytes,matchQuery,pass⟩
    simpa only [verify,prepareVerifier,decode_iff.mpr raw,query_iff.mpr query,
      (linked r.parsed).mpr matchQuery,if_pos,route_eq chosen bytes,
      GoldVerifierInput.reader_eq] using pass

variable {job : GoldWriterInput.Job} {tape b : Bytes}

private theorem written (low : r.lowered = true)
    (ok : write r hash fuel plan values = .ok job) :
    ∃ t xs ys, GoldWriterInput.parse plan values = .ok (t,xs) ∧
      Record.check r.original xs = true ∧ r.encode xs = some ys ∧
      Record.check r.plan ys = true ∧
      GoldWriterInput.prepare hash fuel mode r.text.toUTF8 (GoldValues.encode ys) = .ok job := by
  rw [write,if_pos low] at ok
  cases parsed : GoldWriterInput.parse plan values with
  | error => simp [parsed,bind,Except.bind] at ok
  | ok input =>
    obtain ⟨t,xs⟩ := input
    cases valid : Record.check r.original xs with
    | false => simp [parsed,valid,bind,Except.bind] at ok
    | true =>
      cases enc : r.encode xs with
      | none => simp [parsed,valid,enc,bind,Except.bind,pure,Except.pure,throw] at ok
      | some ys =>
        cases good : Record.check r.plan ys with
        | false => simp [parsed,valid,enc,good,bind,Except.bind,pure,Except.pure] at ok
        | true =>
          refine ⟨t,xs,ys,rfl,valid,enc,good,?_⟩
          simpa [parsed,valid,enc,good,bind,Except.bind,pure,Except.pure] using ok

theorem writer_verified (law : NativeJoint.Xof hash)
    (ready : prepareWriter hash fuel mode plan values = .ok job)
    (issued : GoldWriterInput.run job tape = some b) :
    ∃ text, ∃ r : Route mode text, ∃ xs, select mode text = some r ∧
      GoldWriterInput.parse plan values = .ok (text,xs) ∧ Record.check r.original xs = true ∧
      GoldCRTReader.verify hash fuel mode r.text b = true := by
  unfold prepareWriter at ready
  cases seen : GoldVerifierInput.decode plan with
  | none => simp [seen] at ready
  | some text =>
    have bound := decode_iff.mp seen
    cases route : routeBytes mode plan text with
    | none => simp [seen,route] at ready
    | some r =>
      simp only [seen,route] at ready
      have selected := (routed route).1
      cases flag : r.lowered with
      | false =>
        rw [write,if_neg (by simp [flag])] at ready
        obtain ⟨hp,hv,t,d,P,xs,src,rec,parsed,assignment,ok,pass⟩ :=
          GoldWriterInput.verified law ready issued
        have same := Option.some.inj (src.symm.trans bound.2)
        subst t
        have eq := Option.some.inj (parsed.symm.trans r.parsed)
        subst P
        refine ⟨text,r,xs,selected,GoldWriterInput.parse_iff.mpr
          ⟨hp,hv,bound.2,d,rec,assignment⟩,ok,?_⟩
        rwa [r.native flag]
      | true =>
        obtain ⟨t,xs,ys,parsed,ok,_,_,done⟩ := written flag ready
        obtain ⟨_,_,s,_,_,_,seen',_,_,_,_,pass⟩ := GoldWriterInput.verified law done issued
        have same := Option.some.inj ((GoldWriterInput.parse_iff.mp parsed).2.2.1.symm.trans bound.2)
        have eq := Option.some.inj (seen'.symm.trans (Utf8.roundtrip r.text))
        subst t s
        exact ⟨text,r,xs,selected,parsed,ok,pass⟩

theorem verified (law : NativeJoint.Xof hash)
    (ready : prepareWriter hash fuel mode plan values = .ok job)
    (issued : GoldWriterInput.run job tape = some b) :
    ∃ text, String.fromUTF8? plan = some text ∧ (prepareReader hash fuel mode text).run b = true := by
  obtain ⟨_,_,_,chosen,parsed,_,yes⟩ := writer_verified law ready issued
  exact ⟨_,(GoldWriterInput.parse_iff.mp parsed).2.2.1, (reader_eq chosen hash fuel b).trans yes⟩

-- The legacy reader checks the scalar limit directly. Its bound on
-- compiled gates also bounds the padded table, including spare rows.
theorem fits_of_supported (ok : Compare.supported p = true)
    (small : GoldRequest.scalarBytes p + 2048 < 2^18) : fits p := by
  simp only [fits,ok,Bool.and_eq_true,decide_eq_true_eq,true_and]
  simp only [Compare.supported,Bool.and_eq_true,decide_eq_true_eq] at ok
  have active : GoldRequest.active p ≤ 16384 :=
    Nat.le_trans (AffinePartition.active_order (Compare.compile p)
      (CompareWidths.profile p).allow).1.length_le
        (Nat.le_trans (List.length_filterMap_le ..) ok.1.2)
  exact ⟨(FriSize.padded_to (k:=15) (by decide) (GoldRequest.active p + 2049) (by omega)).2,small⟩

-- Masking affine destinations can only remove private positions.
private theorem retained_count (q : Plan) (c : RetainedRecord.Profile q) :
    (RetainedRecord.widths q c).length ≤ q.slots.count none := by
  let ds := AffinePartition.definitions q c.allow
  have size : (Boundary.mask q.slots ds).length = q.slots.length := by simp [Boundary.mask]
  rw [RetainedRecord.widths,List.length_map,← RetainedRecord.counts]
  change (RetainedRecord.indices (Boundary.mask q.slots ds)).length ≤ _
  simp only [RetainedRecord.indices,size,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i mem kept
  have hit : i ∈ RetainedRecord.indices (Boundary.mask q.slots ds) :=
    List.mem_filter.mpr ⟨by rwa [size],kept⟩
  exact beq_iff_eq.mpr (RetainedRecord.mask_index_iff.mp hit).1

-- At most 4096 private words of up to 256 bits leave room for both
-- the packed scalars and the padded writer's fixed overhead.
private theorem fits_packed {m : Nat} {source : String}
    (parsed : TextRecord.decodePlan source = some p)
    (ok : Compare.supported p = true) (width : p.width ≤ 256*m)
    (size : (Compare.compile p).slots.count none*m ≤ 4096) : fits p := by
  obtain ⟨_,w,lo,_,_⟩ := TextRecord.decoded_layout parsed
  apply fits_of_supported ok
  let widths := RetainedRecord.widths (Compare.compile p) (CompareWidths.profile p)
  have packed (ns : List Nat) (small : ∀ n ∈ ns, n ≤ 32*m) :
      ns.sum ≤ ns.length*m*32 := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      obtain ⟨here,later⟩ := List.forall_mem_cons.mp small
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      have := ih later
      omega
  have small (n : Nat) (hit : n ∈ widths) : n ≤ 32*m := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    have bound := CompareWidths.fits_width (p:=p) (by omega) (by omega) i
    change 8 * CompareWidths.compiled p i ≤ p.width at bound
    change CompareWidths.compiled p i ≤ 32*m
    omega
  have len : widths.length ≤ (Compare.compile p).slots.count none :=
    retained_count _ (CompareWidths.profile p)
  have slots := Nat.le_trans (Nat.mul_le_mul_right m len) size
  have bytes := packed widths small
  change widths.sum + 192 + 2048 < 2^18
  omega

theorem fits_256 (parsed : TextRecord.decodePlan text = some p)
    (ok : Compare.supported p) (width : p.width ≤ 256) : fits p := by
  apply fits_packed (m:=1) parsed ok width
  simp only [Nat.mul_one]
  exact Nat.le_trans (List.count_le_length ..)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)

theorem fits_target (parsed : TextRecord.decodePlan text = some p)
    (t : LimbCompiler.Target text p)
    (decoded : TextRecord.decodePlan (Compare.render t.plan) = some t.plan) : fits t.plan := by
  have ring := Compare.compile_ring (t.ring parsed)
  have ok : Compare.supported t.plan = true := by
    simp only [Compare.supported,ring,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨t.lengths,decoded⟩
  apply fits_packed (m:=1) decoded ok
  · rw [t.built]; exact (by decide : 240 ≤ 256*1)
  · rw [ring,Nat.mul_one]
    exact Nat.le_trans List.count_le_length t.lengths.1

theorem fits_original (parsed : TextRecord.decodePlan text = some p)
    (t : LimbCompiler.Target text p) : fits p := by
  -- Every private slot needs at least one digit and one complement.
  -- Even at the maximum original width this leaves room for the payload.
  apply fits_packed (m:=2) parsed (LimbSuffix.admit_supported t.admitted)
  · exact (LimbSuffix.admit_valid t.admitted).2.2
  · let r := Compare.compile p
    let q := LimbSuffix.effective text r
    have pos : 1 ≤ LimbDigits.count q.width :=
      LimbDigits.positive (LimbSuffix.effective_pos text (LimbSuffix.admit_valid t.admitted).2.1)
    have room := t.lengths.1
    rw [t.built] at room
    simp only [LimbCompiler.layout,LimbCompiler.rawLayout,List.length_append,
      LimbLayout.front_length] at room
    have count : q.slots.count none = r.slots.count none := LimbSuffix.selected_count text r
    have one := Nat.mul_le_mul_left (q.slots.count none) pos
    have two := Nat.mul_le_mul_right (LimbDigits.count q.width)
      (List.count_le_length (a := none) (l := q.slots))
    change r.slots.count none * 2 ≤ 4096
    dsimp only [q,r] at one two count ⊢
    omega

theorem select_lowered (parsed : TextRecord.decodePlan text = some p)
    (pos : 0 < GoldTrial.cap p) {t : LimbCompiler.Target text p}
    (compiled : LimbCompiler.lower text p = some t)
    (decoded : TextRecord.decodePlan (Compare.render t.plan) = some t.plan) :
    ∃ r, select .padded text = some r ∧ r.lowered = true ∧ r.plan = t.plan ∧
      r.text = Compare.render t.plan ∧ r.encode = t.encode :=
  select_positive parsed (fits_original parsed t) pos compiled decoded
    (fits_target parsed t decoded) (t.zero_cap parsed)

-- Decoding the actual layout certifies both dimensions counted by the
-- preflight. This is a specification, never an alternate runtime path.
private theorem lower_of_decoded (parsed : TextRecord.decodePlan text = some p)
    (ok : Compare.supported p = true)
    (decoded : let q := LimbCompiler.layout text (Compare.compile p)
      TextRecord.decodePlan (Compare.render q) = some q) :
    ∃ t, LimbCompiler.lower text p = some t := by
  obtain ⟨k,w,lo,hi,slots,gates⟩ := TextRecord.decoded_layout parsed
  have bytes := GoldValues.plan_size parsed
  rw [String.size_toUTF8] at bytes
  change text.utf8ByteSize ≤ 262144 at bytes
  have width : 0 < (Compare.compile p).width ∧ (Compare.compile p).width ≤ 512 := by
    change 0 < p.width ∧ p.width ≤ 512
    omega
  let q := LimbCompiler.layout text (Compare.compile p)
  obtain ⟨_,_,_,_,count,rows⟩ := TextRecord.decoded_layout decoded
  have exactCost := (LimbCompiler.cost_iff text (Compare.compile p) q.slots.length q.gates.length
    ⟨LimbDigits.positive width.1,LimbDigits.count_le width.2⟩).mpr ⟨Compare.ring _ _ _,rfl,rfl⟩
  have ready : LimbSuffix.ready text (Compare.compile p) = true := by
    simp only [LimbSuffix.ready,Bool.and_eq_true,decide_eq_true_eq,LimbSuffix.supported_compile]
    exact ⟨⟨bytes,width⟩,ok⟩
  have output : (LimbSuffix.resolve text (Compare.compile p)).2.output =
      some (q,Compare.render q) := by
    apply LimbSuffix.output_iff.mpr
    exact ⟨⟨_,_,exactCost,count,rows⟩,rfl,rfl,by
      simpa only [String.size_toUTF8] using GoldValues.plan_size decoded⟩
  have room : text.utf8ByteSize ≤ 262144 ∧ 0 < p.width ∧ p.width ≤ 512 ∧
      p.slots.length ≤ 4096 ∧ p.gates.length ≤ 16384 :=
    ⟨bytes,width.1,width.2,slots,gates⟩
  simp only [LimbCompiler.lower,guard,if_pos room,dif_pos ready,Option.bind_eq_bind]
  rw [Option.attach_eq_some_iff.mpr (show (LimbSuffix.resolve text (Compare.compile p)).2.output =
    some (⟨(q,Compare.render q),output⟩ : {a // (LimbSuffix.resolve text (Compare.compile p)).2.output =
      some a}).val from output)]
  exact ⟨_,rfl⟩

theorem select_positive_iff (parsed : TextRecord.decodePlan text = some p)
    (pos : 0 < GoldTrial.cap p) :
    (∃ r, select .padded text = some r) ↔
      Compare.supported p = true ∧
      let q := LimbCompiler.layout text (Compare.compile p)
      TextRecord.decodePlan (Compare.render q) = some q := by
  constructor
  · rintro ⟨r,_⟩
    have same := Option.some.inj (parsed.symm.trans r.parsed)
    subst p
    rcases r.policy with ⟨_,plain|zero,_⟩ | ⟨_,_,_,_,t,plan,render,_⟩
    · contradiction
    · omega
    have decoded := r.decoded
    rw [render,plan,t.built] at decoded
    exact ⟨LimbSuffix.admit_supported t.admitted,decoded⟩
  · rintro ⟨ok,decoded⟩
    obtain ⟨t,compiled⟩ := lower_of_decoded parsed ok decoded
    obtain ⟨r,chosen,_⟩ := select_lowered parsed pos compiled (by rw [t.built]; exact decoded)
    exact ⟨r,chosen⟩

theorem select_prepared {c : Nat} (ready : GoldCRTReader.prepare mode text = some (p,c)) :
    ∃ r, select mode text = some r ∧ r.lowered = false := by
  obtain ⟨parsed,same,allowed⟩ := GoldCRTReader.prepared ready
  cases mode with
  | plain => exact select_plain parsed
  | padded =>
    have zero := same.symm.trans (allowed.resolve_left (by decide))
    obtain ⟨u,read,next⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨_,ok,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨_,small,_⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj (parsed.symm.trans read)
    apply select_zero parsed _ zero
    apply fits_of_supported
    · simpa [guard] using ok
    · simp [guard,GoldProtocol.total,GoldProtocol.Mode.r] at small
      omega

theorem reader_preserved {c : Nat} (ready : GoldCRTReader.prepare mode text = some (p,c))
    (hash : Suite) (fuel : Nat) :
    prepareReader hash fuel mode text = GoldVerifierInput.reader hash fuel mode text := by
  obtain ⟨_,selected,native⟩ := select_prepared ready
  exact reader_native selected native hash fuel

theorem verifier_preserved (pass : GoldVerifierInput.verify hash fuel mode plan rel proof = true) :
    prepareVerifier hash fuel mode plan rel = GoldVerifierInput.prepare hash fuel mode plan rel := by
  obtain ⟨text,q,raw,decoded,yes⟩ := GoldVerifierInput.verify_iff.mp pass
  have eq : GoldVerifierInput.verdict hash fuel mode text q proof.data.toList =
      (GoldVerifierInput.sourceCheck text q &&
        GoldCRTReader.verify hash fuel mode text proof.data.toList) := by
    rcases q with _|⟨_|_⟩ <;> rfl
  have hit := (Bool.and_eq_true_iff.mp (eq.symm.trans yes)).2
  unfold GoldCRTReader.verify at hit
  split at hit
  · contradiction
  rename_i p c ready
  obtain ⟨r,chosen,orig⟩ := select_prepared ready
  simp only [prepareVerifier,GoldVerifierInput.prepare,decode_iff.mpr raw,query_iff.mpr decoded,
    route_eq chosen (Or.inl orig : _ ∨ text.toUTF8 = plan),r.native orig]

theorem verify_preserved (pass : GoldVerifierInput.verify hash fuel mode plan rel proof = true) :
    verify hash fuel mode plan rel proof = true := by
  rw [verify,verifier_preserved pass]
  exact pass

theorem writer_preserved (ready : GoldWriterInput.prepare hash fuel mode plan values = .ok job) :
    prepareWriter hash fuel mode plan values = .ok job := by
  have original := ready
  unfold GoldWriterInput.prepare at ready
  cases parsed : GoldWriterInput.parse plan values with
  | error => simp [parsed] at ready
  | ok input =>
    obtain ⟨t,xs⟩ := input
    obtain ⟨hp,_,seen,_⟩ := GoldWriterInput.parse_iff.mp parsed
    have bound : Bounded plan t := ⟨hp,seen⟩
    suffices ∃ r, select mode t = some r ∧ r.lowered = false by
      obtain ⟨_,ok,same⟩ := this
      exact (writer_native bound ok same hash fuel values).trans original
    cases mode with
    | plain =>
      cases h : GoldPlainPrior.source t with
      | none => simp [parsed,h] at ready
      | some result =>
        obtain ⟨P,src⟩ := result
        rw [← GoldPlainPrior.source_text h]
        exact select_plain src.parsed
    | padded =>
      cases h : GoldPaddedWriter.source fuel t with
      | none => simp [parsed,h] at ready
      | some result =>
        obtain ⟨P,src⟩ := result
        rw [← (GoldPaddedWriter.source_text h).1]
        exact select_zero src.parsed (fits_of_supported src.supported src.limits.early)
          (beq_iff_eq.mp src.zero)

theorem marked {claim : GoldClaim.Query} (input : Decoded rel (some claim))
    (shown : GoldClaim.Marked claim) :
    (prepareVerifier hash fuel mode plan rel).toOption = none := by
  have refused := GoldVerifierInput.marked (hash:=hash) (fuel:=fuel) (mode:=mode)
    (plan:=plan) input shown
  rw [GoldVerifierInput.prepare,query_iff.mpr input] at refused
  rw [prepareVerifier,query_iff.mpr input]
  cases seen : GoldVerifierInput.decode plan with
  | none => rfl
  | some t =>
    cases guard : GoldVerifierInput.sourceCheck t (some claim) with
    | false => simp [guard,Except.toOption]
    | true => simp [seen,guard,Except.toOption] at refused

-- Every accepted proof has exactly the packet budget of the effective
-- plan. In particular, lowering never admits a padded sequence of CRT packets.
open GoldCRTReader (limit)

theorem packets (pass : verify hash fuel mode plan rel proof = true) :
    ∃ text, ∃ r : Route mode text, Bounded plan text ∧ select mode text = some r ∧
      (GoldTrial.cap r.plan = 0 ∧ proof.size ≤ limit ∨
       mode = .plain ∧ 0 < GoldTrial.cap r.plan ∧ proof.size ≤ (GoldTrial.cap r.plan+1)*(4+limit) ∧
         GoldTrial.cap r.plan+1 ≤ 5) := by
  obtain ⟨text,_,r,bound,_,chosen,_,_,ok⟩ := verify_iff.mp pass
  have bare : GoldVerifierInput.verify hash fuel mode r.text.toUTF8 none proof = true := by
    rwa [GoldVerifierInput.verify_eq ⟨GoldValues.plan_size r.decoded,Utf8.roundtrip r.text⟩
      (show Decoded none none from trivial)]
  obtain ⟨t,_,P,seen,_,parsed,_,_,size⟩ := GoldVerifierInput.verified bare
  have same := Option.some.inj (seen.2.symm.trans (Utf8.roundtrip r.text))
  subst t
  cases Option.some.inj (r.decoded.symm.trans parsed)
  exact ⟨text,r,bound,chosen,size⟩

-- Charge the observer once on the selected arithmetic statement, even
-- when its proof is paired with a choice of relation files after the run.
open NativeWorld (Tape hashes pool)
open NativeRaw (Support)
open GoldFinish (Observer)
open Distance (count)

def FalseFile (text : String) (p : Plan) (plan : ByteArray)
    (mode : Mode) (obs : Observer) (ω : Tape) :=
  ∃ b ∈ obs.value (hashes ω), ∃ rel,
    verify (hashes ω) 256 mode plan rel ⟨b.toArray⟩ = true ∧ ¬ GoldWire.TrueClaim text p rel

variable {obs : Observer} {ω : Tape} {s : Support} {h : Nat}

theorem rejected (selected : select mode text = some r) (bound : Bounded plan text)
    (bad : FalseFile text r.original plan mode obs ω) :
    GoldCorrect.Accepts r.text mode 256 obs ω ∧ ∀ ys, Record.check r.plan ys = false := by
  obtain ⟨b,sent,rel,pass,no⟩ := bad
  obtain ⟨t,q,u,seen,query,chosen,_,agree,ok⟩ := verify_iff.mp pass
  have eq := Option.some.inj (bound.2.symm.trans seen.2)
  subst t
  cases Option.some.inj (selected.symm.trans chosen)
  refine ⟨⟨b,sent,ok⟩,fun ys => Bool.eq_false_iff.mpr fun hit => ?_⟩
  exact no ⟨q,query,agree.exact.mpr (r.exact.mpr ⟨ys,hit⟩)⟩

theorem rejected_iff (selected : select mode text = some r) :
    FalseFile text r.original text.toUTF8 mode obs ω ↔
      GoldCorrect.Accepts r.text mode 256 obs ω ∧ ∀ ys, Record.check r.plan ys = false := by
  have bound : Bounded text.toUTF8 text := ⟨GoldValues.plan_size r.parsed,Utf8.roundtrip text⟩
  refine ⟨rejected selected bound,?_⟩
  rintro ⟨⟨b,sent,pass⟩,no⟩
  refine ⟨b,sent,none,?_,?_⟩
  · rwa [verify_eq selected bound rfl (show Decoded none none from trivial) r.parsed]
  · rintro ⟨q,decoded,sat⟩
    cases q with
    | none =>
      obtain ⟨ys,yes⟩ := r.exact.mp sat
      rw [no] at yes
      contradiction
    | some claim => contradiction

def Sound (r : Route mode text) (plan : ByteArray) (obs : Observer) (s : Support) (h : Nat) :=
  let prog := GoldCorrect.completed r.plan mode 256 r.text obs
  let worlds := pool s h
  ∀ Q G, NativeIdeal.Budget prog Q →
    (∀ ω ∈ worlds, GoldRawWindows.charge (prog.run (hashes ω)).1 ≤ G) →
    2^256 * count worlds (FalseFile text r.original plan mode obs) ≤ GoldRawRate.error Q G * worlds.length

theorem sound (selected : select mode text = some r) (bound : Bounded plan text)
    (sub : (NativeManifest.plan (GoldCorrect.completed r.plan mode 256 r.text obs)).support ⊆ s)
    (room : 256 ≤ h) : Sound r plan obs s h := by
  intro Q G calls spent
  exact GoldRelation.transfer (rejected selected bound)
    (fun no => GoldCorrect.raw_on r.decoded no sub room room calls spent)

theorem automatic (law : Sound r plan obs s h) :
    let prog := GoldCorrect.completed r.plan mode 256 r.text obs
    let Q := (NativeManifest.plan prog).queries
    let worlds := pool s h
    2^256 * count worlds (FalseFile text r.original plan mode obs) ≤
      GoldRawRate.error Q (Q*GoldRawRate.maxWindows prog) * worlds.length :=
  law _ _ (NativeIdeal.automatic _) (fun ω _ => GoldRawRate.windows _ (NativeIdeal.automatic _) ω)

#print axioms Route.native
#print axioms Route.identity
#print axioms Route.injective
#print axioms Route.admitted_source
#print axioms select_plain
#print axioms select_zero
#print axioms select_positive
#print axioms reader_native
#print axioms writer_native
#print axioms reader_zero
#print axioms writer_zero
#print axioms issue_none
#print axioms linked
#print axioms verify_eq
#print axioms Route.total
#print axioms Route.reflect
#print axioms Route.exact
#print axioms issue_eq
#print axioms verify_iff
#print axioms writer_verified
#print axioms verified
#print axioms fits_of_supported
#print axioms fits_original
#print axioms fits_target
#print axioms select_lowered
#print axioms select_positive_iff
#print axioms select_prepared
#print axioms reader_preserved
#print axioms verifier_preserved
#print axioms verify_preserved
#print axioms writer_preserved
#print axioms marked
#print axioms packets
#print axioms rejected
#print axioms rejected_iff
#print axioms sound
#print axioms automatic
end No.GoldAdmission
