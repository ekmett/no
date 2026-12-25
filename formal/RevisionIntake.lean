import RevisionPrefix

/- Input is consumed in declaration order. A short, extra or malformed
   field can be discovered after earlier cache hits and decimal reads.
   The partial proposal stays private until every check succeeds. -/
namespace No.TapeRevision
open Record RecordLimbs

inductive InputEnd where
  | complete
  | framing
  | short (id : Nat)
  | extra
  | leadingZero (id : Nat)
  | invalid (id : Nat)
  deriving DecidableEq, Repr

structure Intake where
  words : Edits
  reason : InputEnd

namespace Intake

def read (before : Bank) (n : Nat) (compact : Bool) :
    List Nat → List String → Edits → Intake
  | [], [], acc => ⟨acc,.complete⟩
  | [], _::_, acc => ⟨acc,.extra⟩
  | i::_, [], acc => ⟨acc,.short i⟩
  | i::ids, t::ts, acc =>
    if compact && !shortest t then ⟨acc,.leadingZero i⟩
    else match decodeToken before n (i,t) with
      | none => ⟨acc,.invalid i⟩
      | some word => read before n compact ids ts (word::acc)

def accepted (r : Intake) : Option Edits :=
  if r.reason = .complete then some r.words else none

def parsed (r : Intake) (before : Bank) :=
  ((r.words.reverse.map origin).filter fun e => (cachedToken before e).isNone).map Prod.fst

-- Reordering the two admission guards leaves the accepted batch
-- unchanged, but reveals which entries were decoded on a failure.
private theorem acceptance (before n compact ids fields acc) :
    (read before n compact ids fields acc).accepted =
      if (!compact || fields.all shortest) && fields.length == ids.length then
        ((ids.zip fields).mapM (decodeToken before n)).map (fun xs => xs.reverse ++ acc)
      else none := by
  induction ids generalizing fields acc with
  | nil => cases fields <;> simp [read,accepted]
  | cons i ids ih =>
    cases fields with
    | nil => simp [read,accepted]
    | cons t ts =>
      rw [read]
      by_cases bad : (compact && !shortest t) = true
      · simp only [Bool.and_eq_true,Bool.not_eq_true'] at bad
        simp [bad,accepted]
      rw [if_neg bad]
      have valid : (!compact || shortest t && ts.all shortest) =
          (!compact || ts.all shortest) := by cases compact <;> simp_all
      cases hit : decodeToken before n (i,t) with
      | none => simp [accepted,List.mapM_cons,hit]
      | some w =>
        simp only [ih,List.all_cons,valid,List.length_cons,List.zip_cons_cons,List.mapM_cons,hit]
        cases (ids.zip ts).mapM (decodeToken before n) <;> simp


-- The untouched suffix determines why scanning stopped. In particular
-- an invalid compact spelling can prevent a decimal read altogether.
def Stops (before : Bank) (n : Nat) (compact : Bool) (ids : List Nat)
    (fields : List String) : InputEnd → Prop
  | .complete => ids = [] ∧ fields = []
  | .framing => False
  | .short i => ids.head? = some i ∧ fields = []
  | .extra => ids = [] ∧ fields ≠ []
  | .leadingZero i => ids.head? = some i ∧ ∃ t,
      fields.head? = some t ∧ (compact && !shortest t) = true
  | .invalid i => ids.head? = some i ∧ ∃ t,
      fields.head? = some t ∧ (compact && !shortest t) ≠ true ∧
      cachedToken before (i,t) = none ∧ decodeToken before n (i,t) = none

theorem cut (before n compact ids fields acc) :
    let r := read before n compact ids fields acc
    ∃ k ys, k ≤ ids.length ∧ k ≤ fields.length ∧
      (∀ e ∈ (ids.zip fields).take k, (compact && !shortest e.2) ≠ true) ∧
      ((ids.zip fields).take k).mapM (decodeToken before n) = some ys ∧
      r.words = ys.reverse ++ acc ∧ Stops before n compact (ids.drop k) (fields.drop k) r.reason := by
  induction ids generalizing fields acc with
  | nil =>
    cases fields <;> refine ⟨0,[],?_⟩ <;> simp [read,Stops]
  | cons i ids ih =>
    cases fields with
    | nil => exact ⟨0,[],Nat.zero_le _,Nat.zero_le _,by simp,rfl,rfl,rfl,rfl⟩
    | cons t ts =>
      rw [read]
      by_cases bad : (compact && !shortest t) = true
      · rw [if_pos bad]
        exact ⟨0,[],Nat.zero_le _,Nat.zero_le _,by simp,rfl,rfl,rfl,t,rfl,bad⟩
      rw [if_neg bad]
      cases got : decodeToken before n (i,t) with
      | none =>
        have miss : cachedToken before (i,t) = none := by
          unfold decodeToken at got
          split at got
          · assumption
          · contradiction
        exact ⟨0,[],Nat.zero_le _,Nat.zero_le _,by simp,rfl,rfl,rfl,t,rfl,bad,miss,got⟩
      | some word =>
        obtain ⟨k,ys,idLen,fieldLen,spelling,decoded,values,halt⟩ := ih ts (word::acc)
        refine ⟨k+1,word::ys,Nat.succ_le_succ idLen,Nat.succ_le_succ fieldLen,
          List.forall_mem_cons.mpr ⟨bad,spelling⟩,?_,?_,halt⟩
        · simp [List.mapM_cons,got,decoded]
        · simpa using values

private theorem accepted_tokens (p : Plan) (before n compact ds fields) :
    (read before n compact (supplied (Boundary.mask p.slots ds)) fields []).accepted =
      (do guard (!compact || fields.all shortest)
          cachedBatch p n before ds fields) := by
  let ids := supplied (Boundary.mask p.slots ds)
  have expand : cachedBatch p n before ds fields =
      (do guard (fields.length = ids.length)
          return (← (ids.zip fields).mapM (decodeToken before n)).reverse) := rfl
  rw [acceptance,expand]
  clear expand
  unfold ids
  generalize supplied (Boundary.mask p.slots ds) = names
  cases (!compact || fields.all shortest) <;> by_cases size : fields.length = names.length
    <;> simp [guard,size]
    <;> cases (names.zip fields).mapM (decodeToken before n) <;> rfl

end Intake

def Memory.intake (m : Memory) (p : Plan) (text : String) :=
  let compact := RecordText.compact text
  let n := p.width/16
  match RecordText.tokens compact text with
  | none => Intake.mk [] .framing
  | some fields => Intake.read (m.read n) n compact (inputIds p text) fields []

-- Only a complete prefix enters a gate. An error still exposes the
-- successful decimal reads, without replacing the committed bank.
def Intake.traverse (r : Intake) (m : Memory) (p : Plan) (text : String) :=
  let n := p.width/16
  let base := m.base n
  match r.accepted with
  | none => Trace.mk #[] none
  | some xs =>
    walk p n base p.slots.toArray (RecordText.compact text) p.gates ∅ (base.initial p xs) #[]

theorem Memory.intake_eq (m p text) :
    (Memory.intake m p text).traverse m p text = Memory.attempt m p text := by
  unfold Memory.intake Memory.attempt Reader.attempt fromLine
  dsimp only
  cases fields : RecordText.tokens (RecordText.compact text) text with
  | none => rfl
  | some tokens =>
    simp only [Intake.traverse,inputIds,Intake.accepted_tokens,runTokens,runGates,
      Option.bind_some,Option.bind_eq_bind,Memory.base,guard]
    cases (!RecordText.compact text || tokens.all shortest) with
    | false => rfl
    | true =>
      generalize ds : (if RecordText.compact text then Boundary.definitions .opening p else []) = defs
      cases cachedBatch p (p.width/16) (m.read (p.width/16)) defs tokens <;> rfl

variable {p : Plan} {h : Snapshot} {m : Memory} {text source : String} {tokens : List String}

-- Every successful cache hit or numeric decode binds the next original
-- supplied ID. The first unconsumed ID and token determine the stop.
theorem Retained.intake (saved : Retained p h m)
    (lexed : RecordText.tokens (RecordText.compact text) text = some tokens) :
    let r := m.intake p text
    let mode := RecordText.compact text
    let ids := inputIds p text
    let n := p.width/16
    let before := m.read n
    ∃ k, k ≤ ids.length ∧ k ≤ tokens.length ∧
      r.words.reverse.map origin = (ids.zip tokens).take k ∧
      r.parsed before =
        (((ids.zip tokens).take k).filter fun e => (cachedToken before e).isNone).map Prod.fst ∧
      (∀ e ∈ (ids.zip tokens).take k, (mode && !shortest e.2) ≠ true) ∧
      m.inputPrefix p mode tokens k = some ((m.base n).initial p r.words) ∧
      Intake.Stops before n mode (ids.drop k) (tokens.drop k) r.reason := by
  intro r mode ids n before
  have scanned : r = Intake.read before n mode ids tokens [] := by
    unfold r Memory.intake
    simp only [lexed]
    rfl
  obtain ⟨k,ys,keys,fields,spelling,read,values,reason⟩ :=
    Intake.cut before n mode ids tokens []
  rw [scanned,values,List.append_nil,List.reverse_reverse]
  have labels : ys.map origin = (ids.zip tokens).take k := by
    apply saved.valid.decoded_labels
    rw [← saved.reader]
    exact read
  refine ⟨k,keys,fields,labels,?_,spelling,?_,reason⟩
  · rw [Intake.parsed,values,List.append_nil,List.reverse_reverse,labels]
  · unfold Memory.inputPrefix suppliedPrefix
    dsimp only
    unfold before n ids inputIds at read
    unfold mode
    rw [read]
    rfl

theorem Retained.intake_bounds (saved : Retained p h m)
    (count : p.slots.length ≤ 4096) (size : p.width/16 ≤ 32) (text : String) :
    BoundedPrefix p m ((m.base (p.width/16)).initial p (m.intake p text).words) := by
  cases lexed : RecordText.tokens (RecordText.compact text) text with
  | none =>
    apply saved.input_bounds (compact := false) (fields := []) (k := 0) count size
    simp only [Memory.intake,lexed]
    rfl
  | some tokens =>
    obtain ⟨_,_,_,_,_,_,start,_⟩ := saved.intake lexed
    exact saved.input_bounds count size start

theorem Memory.intake_rejected (failed : (m.intake p text).reason ≠ .complete)
    (verify : Verify) : (m.attempt p text).events = #[] ∧ (m.attempt p text).output = none ∧
      finishStorage p m (m.attempt p text).output verify = m := by
  rw [← Memory.intake_eq]
  simp [Intake.traverse,Intake.accepted,failed,finishStorage]

theorem Retained.intake_complete (saved : Retained p h m)
    (complete : (m.intake p text).reason = .complete) :
    parsedIds p h text = some ((m.intake p text).parsed (m.read (p.width/16))) := by
  cases lexed : RecordText.tokens (RecordText.compact text) text with
  | none => simp [Memory.intake,lexed] at complete
  | some fields =>
    obtain ⟨k,ids,words,_,reads,_,_,stop⟩ := saved.intake lexed
    rw [complete,Intake.Stops] at stop
    obtain ⟨left,right⟩ := stop
    have full := List.drop_eq_nil_iff.mp left
    have ended := List.drop_eq_nil_iff.mp right
    have all : ((inputIds p text).zip fields).length ≤ k := by simp; omega
    rw [parsedIds,TapeRevision.parses,lexed,reads,List.take_of_length_le all,saved.reader]
    simp only [guard,Option.bind_eq_bind,Option.bind_some,if_pos (show fields.length =
      (inputIds p text).length by omega)]
    rfl

#print axioms Intake.cut
#print axioms Memory.intake_eq
#print axioms Retained.intake
#print axioms Retained.intake_bounds
#print axioms Memory.intake_rejected
#print axioms Retained.intake_complete
end No.TapeRevision
