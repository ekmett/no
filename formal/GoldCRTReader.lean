import GoldCRTPlain

/- Plain CRT transport. The public source determines the number of
   members before reading any proof bytes. The streaming driver retains
   only a common early root and the list of verified characteristics. -/
namespace No.GoldCRTReader
open Encoding GoldProtocol GoldCRTPlain GoldLink
open MerklePrefix (Pin)

variable {hash : NativeFri.Suite} {fuel : Nat} {P : Record.Plan}
  {source : String} {proof : Bytes} {v : View}

-- The plan, support and size guards are checked by prepare. A single
-- member still checks the original header, late packet and all openings.
def readOne (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan)
    (source : String) (proof : Bytes) : Option View := do
  let raw := NativeProjection.digest hash source
  let frame ← parse .plain raw proof
  let r ← assemble hash fuel .plain P raw frame
  let keys ← GoldVerifier.roots r
  let s ← GoldVerifier.request .plain r
  let packet ← GoldVerifier.finish hash .plain r keys s
  return ⟨frame,r,keys,s,packet⟩

theorem one_eq (h : Member hash fuel P source proof v) :
    readOne hash fuel P source proof = some v := by
  have routed : assemble hash fuel .plain P (NativeProjection.digest hash source) v.frame =
      some v.run := by
    exact Option.bind_eq_some_iff.mpr ⟨v.run.reply,h.late,congrArg some h.assembled.symm⟩
  have passed : GoldVerifier.finish hash .plain v.run v.keys v.spec = some v.packet := by
    simp [GoldVerifier.finish,guard,h.shape]
    exact h.opening
  simp [readOne,h.frame,routed,h.keys,h.request,passed]

theorem one_ok (parsed : TextRecord.decodePlan source = some P)
    (supported : Compare.supported P) (small : total P .plain + Mode.plain.r < 2^18)
    (ok : readOne hash fuel P source proof = some v) :
    Member hash fuel P source proof v := by
  obtain ⟨f,frame,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,late,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨keys,roots,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,request,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨packet,valid,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  obtain ⟨reply,pass,eq⟩ := Option.bind_eq_some_iff.mp late
  cases eq
  obtain ⟨_,guarded,opening⟩ := Option.bind_eq_some_iff.mp valid
  exact ⟨parsed,frame,supported,small,pass,rfl,roots,request,by simpa [guard] using guarded,opening⟩

def prepare (m : Mode) (source : String) : Option (Record.Plan × Nat) := do
  let p ← TextRecord.decodePlan source
  guard (Compare.supported p)
  guard (total p m + m.r < 2^18)
  let cap := GoldTrial.cap p
  guard (m = .plain ∨ cap = 0)
  return (p,cap)

def limit := 8*2^20

-- Check the complete LE32 prefix and the per-member bound before
-- requesting or allocating the body.
def extent (head : Bytes) : Option Nat :=
  let n := decode head
  if head.length = 4 ∧ n ≤ limit then some n else none

def split (stream : Bytes) : Option (Bytes × Bytes) := do
  let n ← extent (stream.take 4)
  let rest := stream.drop 4
  let raw := rest.take n
  guard (raw.length = n)
  return (raw,rest.drop n)

theorem split_pack (e : Entry) (tail : List Entry) (fit : e.raw.length ≤ 8*2^20) :
    split (pack (e::tail)) = some (e.raw,pack tail) := by
  have size := roundtrip (n:=4) (x:=e.raw.length) (by omega)
  have head := List.take_left (l₁:=little 4 e.raw.length) (l₂:=e.raw ++ pack tail)
  have rest := List.drop_left (l₁:=little 4 e.raw.length) (l₂:=e.raw ++ pack tail)
  rw [little_length] at head rest
  rw [show pack (e::tail) = little 4 e.raw.length ++ (e.raw ++ pack tail) by simp [pack]]
  simp [split,extent,head,rest,size,limit,fit,little_length,guard]

theorem split_ok {stream raw tail : Bytes} (hit : split stream = some (raw,tail)) :
    stream = little 4 raw.length ++ (raw ++ tail) ∧ raw.length ≤ limit := by
  obtain ⟨n,h,ok⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,len,done⟩ := Option.bind_eq_some_iff.mp ok
  have eq : ((stream.drop 4).take n).length = n := by simpa [guard] using len
  cases done
  simp only [extent] at h
  split at h
  · rename_i fit
    cases h
    have first := little_decode (stream.take 4)
    rw [fit.1] at first
    rw [eq,first,List.take_append_drop,List.take_append_drop]
    exact ⟨rfl,fit.2⟩
  · contradiction

-- One transport program, interpreted here on bytes and in the CLI on
-- an input handle. The EOF check is mandatory even after the last member.
inductive Reader where
  | stop (root : Option Pin)
  | packet (next : Bytes → Reader)

def Reader.run : Reader → Bytes → Option Pin
  | .stop root, b => if b.isEmpty then root else none
  | .packet next, b => do
    let (raw,tail) ← split b
    (next raw).run tail

def scan (hash : NativeFri.Suite) (fuel : Nat) (P : Record.Plan) (source : String) :
    Nat → Option Pin → List Nat → Reader
  | 0, root, _ => .stop root
  | n+1, root, seen => .packet fun raw =>
    match readOne hash fuel P source raw with
    | none => .stop none
    | some view =>
      let q := view.run.late.sel.field.q
      if (root = none ∨ root = some view.keys.first) ∧ q ∉ seen then
        scan hash fuel P source n (some view.keys.first) (q::seen)
      else .stop none

def readChecked (hash : NativeFri.Suite) (fuel : Nat) (source : String)
    (stream : Bytes) : Option Pin := do
  let (p,c) ← prepare .plain source
  guard (0 < c)
  (scan hash fuel p source (c+1) none []).run stream

variable {stream : Bytes} {root : Pin}

private theorem scan_ok (parsed : TextRecord.decodePlan source = some P)
    (supported : Compare.supported P) (small : total P .plain + Mode.plain.r < 2^18)
    {n prior seen} (hit : (scan hash fuel P source n prior seen).run stream = some root) :
    (prior = none ∨ prior = some root) ∧
    ∃ es, es.length = n ∧ stream = pack es ∧ (moduli es).Nodup ∧
      (∀ q ∈ moduli es, q ∉ seen) ∧
      ∀ e ∈ es, Member hash fuel P source e.raw e.view ∧ e.view.keys.first = root := by
  induction n generalizing stream prior seen with
  | zero =>
    cases stream with
    | nil => exact ⟨.inr hit,[],rfl,rfl,by simp [moduli]⟩
    | cons => contradiction
  | succ n ih =>
    rw [scan,Reader.run] at hit
    obtain ⟨⟨raw,tail⟩,framed,result⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at result
    have reject : (Reader.stop none).run tail ≠ some root := by simp [Reader.run]
    split at result <;> try contradiction
    rename_i view ok
    split at result <;> try contradiction
    rename_i check
    obtain ⟨same,es,len,rest,distinct,fresh,passed⟩ := ih result
    have eq := Option.some.inj (same.resolve_left (by simp))
    refine ⟨by rw [← eq]; exact check.1,⟨raw,view⟩::es,by simp [len],?_,?_,?_,?_⟩
    · rw [(split_ok framed).1,rest]; simp [pack]
    · rw [moduli,List.map_cons,List.nodup_cons]
      exact ⟨fun mem => fresh _ mem List.mem_cons_self,distinct⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl | mem
      · exact check.2
      · exact fun old => fresh q mem (List.mem_cons_of_mem _ old)
    · intro e he
      rcases List.mem_cons.mp he with rfl | mem
      · exact ⟨one_ok parsed supported small ok,eq⟩
      · exact passed e mem

theorem exact_count (parsed : TextRecord.decodePlan source = some P)
    (ok : readChecked hash fuel source stream = some root) :
    0 < GoldTrial.cap P ∧ ∃ es, es.length = GoldTrial.cap P + 1 ∧
      Batch hash fuel P source stream root es := by
  obtain ⟨⟨p,c⟩,checked,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,pos,success⟩ := Option.bind_eq_some_iff.mp hit
  unfold prepare at checked
  simp only [parsed,Option.bind_eq_bind,Option.bind_some] at checked
  obtain ⟨_,supported,next⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_,small,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  obtain ⟨_,es,len,pack,distinct,_,passed⟩ := scan_ok parsed
    (by simpa [guard] using supported) (by simpa [guard] using small) success
  exact ⟨by apply Nat.pos_of_ne_zero; simpa [guard] using pos,es,len,pack,distinct,counted len,passed⟩

theorem accepted (parsed : TextRecord.decodePlan source = some P)
    (ok : readChecked hash fuel source stream = some root) :
    ∃ es, Batch hash fuel P source stream root es := by
  obtain ⟨_,es,_,batch⟩ := exact_count parsed ok
  exact ⟨es,batch⟩

theorem cap_le (parsed : TextRecord.decodePlan source = some P) : GoldTrial.cap P ≤ 4 := by
  apply Nat.le_trans (RetainedBound.cap_le_expanded ..)
  apply Nat.le_trans (FirstFailure.cap_le ..)
  have width : (Compare.compile P).width ≤ 512 := (RetainedRecord.valid parsed).2.1
  have bound : Bridge.bits (Compare.compile P).width
      (ForwardSweep.chosen .expanded (Compare.compile P)) ≤ 1024 := by
    apply Bridge.bits_least.mpr
    intro g _
    cases g <;> simp only [Bridge.exponent] <;> omega
  omega

theorem bounded (parsed : TextRecord.decodePlan source = some P)
    (ok : readChecked hash fuel source stream = some root) :
    stream.length ≤ (GoldTrial.cap P + 1) * (4 + limit) ∧ GoldTrial.cap P + 1 ≤ 5 := by
  obtain ⟨_,es,len,batch⟩ := exact_count parsed ok
  refine ⟨?_,Nat.succ_le_succ (cap_le parsed)⟩
  have sizes : ∀ x ∈ es, x.raw.length ≤ limit :=
    fun x hx => (canonical (batch.checked x hx).1.frame).2.1
  rw [batch.framing,← len]
  clear batch len
  induction es with
  | nil => simp [pack]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp sizes
    have e := ih b
    rw [show pack (x::xs) = little 4 x.raw.length ++ (x.raw ++ pack xs) by simp [pack],
      List.length_append,little_length,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def verify (hash : NativeFri.Suite) (fuel : Nat) (m : Mode)
    (source : String) (proof : Bytes) : Bool :=
  match prepare m source with
  | none => false
  | some (p,c) =>
    if c = 0 then GoldVerifier.verify hash fuel m source proof
    else ((scan hash fuel p source (c+1) none []).run proof).isSome

theorem prepared {m p c} (ok : prepare m source = some (p,c)) :
    TextRecord.decodePlan source = some p ∧ c = GoldTrial.cap p ∧ (m = .plain ∨ c = 0) := by
  obtain ⟨plan,h,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,mode,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  refine ⟨h,rfl,?_⟩
  by_cases test : m = .plain
  · exact Or.inl test
  · exact Or.inr (by simpa [guard,test] using mode)

theorem raw (m : Mode) (single : m = .padded ∨
    ∀ p, TextRecord.decodePlan source = some p → GoldTrial.cap p = 0) :
    verify hash fuel m source proof = GoldVerifier.verify hash fuel m source proof := by
  by_cases ok : GoldVerifier.verify hash fuel m source proof = true
  · obtain ⟨r,_,_,_,read,_⟩ := GoldVerifier.verify_iff.mp ok
    obtain ⟨parsed,sup,zero,small,_⟩ := GoldProtocol.linked read
    have eq : GoldTrial.cap r.plan = 0 := eq_of_beq zero
    simp [verify,prepare,parsed,sup,small,eq,guard]
  · rw [Bool.eq_false_iff.mpr ok]
    unfold verify
    split
    · rfl
    next p c prep =>
      obtain ⟨parsed,rfl,mode⟩ := prepared prep
      have eq : GoldTrial.cap p = 0 := by
        rcases single with rfl | zero
        · exact mode.resolve_left (by decide)
        · exact zero p parsed
      rw [if_pos eq,Bool.eq_false_iff.mpr ok]

theorem positive (parsed : TextRecord.decodePlan source = some P)
    (many : 0 < GoldTrial.cap P) :
    verify hash fuel .plain source stream = (readChecked hash fuel source stream).isSome := by
  unfold verify readChecked
  cases h : prepare .plain source with
  | none => rfl
  | some t =>
    obtain ⟨p,c⟩ := t
    obtain ⟨hs,rfl,_⟩ := prepared h
    cases Option.some.inj (hs.symm.trans parsed)
    simp [guard,many,Nat.ne_of_gt many]

-- A complete batch in the byte-level relation with the public exact
-- count passes the stream reader. No search for an ordering is needed.
private theorem scan_complete {es : List Entry}
    (checked : ∀ e ∈ es, Member hash fuel P source e.raw e.view ∧ e.view.keys.first = root)
    (distinct : (moduli es).Nodup) {prior : Option Pin} {seen : List Nat}
    (fresh : ∀ q ∈ moduli es, q ∉ seen)
    (initial : prior = some root ∨ prior = none ∧ es ≠ []) :
    (scan hash fuel P source es.length prior seen).run (pack es) = some root := by
  induction es generalizing prior seen with
  | nil =>
    have eq := initial.resolve_right (by simp)
    rw [eq]; rfl
  | cons e es ih =>
    obtain ⟨⟨mem,same⟩,rest⟩ := List.forall_mem_cons.mp checked
    have fit := (canonical mem.frame).2.1
    have key : prior = none ∨ prior = some e.view.keys.first := by
      rw [same]; exact initial.elim Or.inr fun h => Or.inl h.1
    rw [moduli,List.map_cons,List.nodup_cons] at distinct
    have first := fresh _ List.mem_cons_self
    rw [List.length_cons,scan,Reader.run,split_pack e es fit]
    simp only [Option.bind_eq_bind,Option.bind_some,one_eq mem,if_pos (And.intro key first)]
    apply ih rest distinct.2 _ (Or.inl (congrArg some same))
    intro q hit used
    rcases List.mem_cons.mp used with rfl | old
    · exact distinct.1 hit
    · exact fresh q (List.mem_cons_of_mem _ hit) old

theorem complete {es : List Entry} (batch : Batch hash fuel P source stream root es)
    (many : 0 < GoldTrial.cap P) (len : es.length = GoldTrial.cap P + 1) :
    readChecked hash fuel source stream = some root := by
  obtain ⟨_,_,mem⟩ := batch.pick
  have prep : prepare .plain source = some (P, GoldTrial.cap P) := by
    simp [prepare,mem.parsed,guard,mem.supported,mem.small]
  have start := scan_complete (prior:=none) (seen:=[]) batch.checked batch.distinct
    (by simp) (Or.inr ⟨rfl,by intro eq; simp [eq] at len⟩)
  rw [len,← batch.framing] at start
  simp [readChecked,prep,guard,many,start]

#print axioms one_eq
#print axioms accepted
#print axioms bounded
#print axioms raw
#print axioms positive
#print axioms complete
end No.GoldCRTReader
