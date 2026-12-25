import RevisionOffsets
import RevisionParsed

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

structure Intake (α : Type) where
  state : α
  reason : InputEnd

namespace Intake

def keep (word : Nat × Word) (_ : Option Word) (xs : Edits) := word :: xs

private theorem one_token (before : Bank) (n i t) :
    decodeAt (before i) n (i,t) = decodeToken before n (i,t) := rfl

-- Give the consumer exactly the word that supplied the cache decision.
-- Neither a miss nor a spelling-only edit needs another address lookup.
def read (push : Nat × Word → Option Word → α → α) (before : Bank) (n : Nat) (compact : Bool) :
    List Nat → List String → α → Intake α
  | [], [], acc => ⟨acc,.complete⟩
  | [], _::_, acc => ⟨acc,.extra⟩
  | i::_, [], acc => ⟨acc,.short i⟩
  | i::ids, t::ts, acc =>
    if compact && !shortest t then ⟨acc,.leadingZero i⟩
    else
      let prior := before i
      match decodeAt prior n (i,t) with
      | none => ⟨acc,.invalid i⟩
      | some word => read push before n compact ids ts (push word prior acc)

def accepted (r : Intake α) : Option α :=
  if r.reason = .complete then some r.state else none

def parsed (r : Intake Edits) (before : Bank) :=
  ((r.state.reverse.map origin).filter fun e => (cachedToken before e).isNone).map Prod.fst

def map (f : α → β) (r : Intake α) : Intake β := ⟨f r.state,r.reason⟩

-- The same streaming parser can retain either the full edit list for
-- the specification or just the sparse proposal for execution.
theorem read_map (push : Nat × Word → Option Word → α → α) (project : β → α)
    (record : Nat × Word → Option Word → β → β) (before : Bank)
    (step : ∀ e xs, push e (before e.1) (project xs) = project (record e (before e.1) xs))
    (n compact ids fields acc) :
    read push before n compact ids fields (project acc) =
      (read record before n compact ids fields acc).map project := by
  induction ids generalizing acc fields with
  | nil => cases fields <;> rfl
  | cons i ids ih =>
    cases fields with
    | nil => rfl
    | cons t ts =>
      rw [read,read]
      split
      · rfl
      simp only [one_token]
      cases decoded : decodeToken before n (i,t) with
      | none => rfl
      | some w =>
        have eq := step w acc
        rw [decodeToken_id decoded] at eq
        exact (congrArg (read push before n compact ids ts) eq).trans (ih _ _)

-- Reordering the two admission guards leaves the accepted batch
-- unchanged, but reveals which entries were decoded on a failure.
private theorem acceptance (before n compact ids fields acc) :
    (read Intake.keep before n compact ids fields acc).accepted =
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
      simp only [one_token,keep]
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
    let r := read Intake.keep before n compact ids fields acc
    ∃ k ys, k ≤ ids.length ∧ k ≤ fields.length ∧
      (∀ e ∈ (ids.zip fields).take k, (compact && !shortest e.2) ≠ true) ∧
      ((ids.zip fields).take k).mapM (decodeToken before n) = some ys ∧
      r.state = ys.reverse ++ acc ∧ Stops before n compact (ids.drop k) (fields.drop k) r.reason := by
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
      simp only [one_token,keep]
      cases got : decodeToken before n (i,t) with
      | none =>
        have miss : cachedToken before (i,t) = none := by
          unfold decodeToken decodeAt at got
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
    (read Intake.keep before n compact (supplied (Boundary.mask p.slots ds)) fields []).accepted =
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

def Memory.base (m : Memory) (n : Nat) : Reader := ⟨!m.1.isEmpty,m.read n⟩

-- A fresh word appends immediately. A new spelling with unchanged
-- digits queues just its declaration and text. A hit leaves no entry.
def Overlay.offer (count : Nat) (e : Nat × Word) (old : Option Word) (s : Overlay) :=
  if old.map Word.digits = some e.2.digits then
    if e.2.token != "" && old.any (fun w => w.token != e.2.token) then
      {s with deferred := origin e :: s.deferred}
    else s
  else {s with index := s.index.put count e.1 e.2}

theorem Reader.offer_eq (r : Reader) (p : Plan) (e xs) :
    Overlay.offer p.slots.length e (r.read e.1) (r.initial p xs) = r.initial p (e::xs) := by
  obtain ⟨i,w⟩ := e
  cases previous : r.read i with
  | none =>
    simp [Overlay.offer,initial,spelling,edits,changed,contents,previous,Index.build]
  | some old =>
    by_cases same : old.digits = w.digits
    · by_cases edit : (w.token != "" && old.token != w.token) = true <;>
        simp [Overlay.offer,initial,spelling,edits,changed,contents,previous,same,edit]
    · simp [Overlay.offer,initial,spelling,edits,changed,contents,previous,same,Index.build]

def Memory.scan (m : Memory) (p : Plan) (text : String)
    (push : Nat × Word → Option Word → α → α) (start : α) :=
  let mode := RecordText.compact text
  let n := p.width/16
  match RecordText.tokens mode text with
  | none => Intake.mk start .framing
  | some fields => Intake.read push (m.read n) n mode (inputIds p text) fields start

-- Only the specification keeps every supplied word.
def Memory.recorded (m : Memory) (p : Plan) (text : String) :=
  m.scan p text Intake.keep []

def Memory.intake (m : Memory) (p : Plan) (text : String) :=
  let r := m.base (p.width/16)
  m.scan p text (Overlay.offer p.slots.length) (r.initial p [])

theorem Memory.intake_eq (m : Memory) (p text) :
    m.intake p text = (m.recorded p text).map ((m.base (p.width/16)).initial p) := by
  simp only [intake,recorded,scan]
  split
  · rfl
  · exact Intake.read_map _ _ Intake.keep (m.read (p.width/16))
      (Reader.offer_eq (m.base (p.width/16)) p) _ _ _ _ _

def Intake.traverse (r : Intake Overlay) (m : Memory) (p : Plan) (text : String) :=
  let n := p.width/16
  match r.accepted with
  | none => Trace.mk #[] none
  | some stage =>
    walk p n (m.base n) p.slots.toArray (RecordText.compact text) p.gates ∅ stage #[]

def Memory.attempt (m : Memory) (p : Plan) (text : String) :=
  (m.intake p text).traverse m p text

private theorem Intake.accepted_map (r : Intake α) (f : α → β) :
    (r.map f).accepted = r.accepted.map f := by
  simp only [accepted,map]
  split <;> rfl

-- Use the full input list to identify the initial sparse slots,
-- independently of how many gates the traversal reaches.
theorem Memory.from_gates (m : Memory) (p : Plan) (text : String) (gates : List Gate) :
    let n := p.width/16
    let base := m.base n
    (fromLine (runGates p base gates) text).getD ⟨#[],none⟩ =
      match (m.intake p text).accepted with
      | none => Trace.mk #[] none
      | some start => walk p n base p.slots.toArray (RecordText.compact text) gates ∅ start #[] := by
  rw [intake_eq,Intake.accepted_map]
  unfold Memory.recorded Memory.scan fromLine
  dsimp only
  cases fields : RecordText.tokens (RecordText.compact text) text with
  | none => rfl
  | some tokens =>
    simp only [inputIds,Intake.accepted_tokens,runGates,
      Option.bind_some,Option.bind_eq_bind,Memory.base,guard]
    cases (!RecordText.compact text || tokens.all shortest) with
    | false => rfl
    | true =>
      generalize ds : (if RecordText.compact text then Boundary.definitions .opening p else []) = defs
      cases cachedBatch p (p.width/16) (m.read (p.width/16)) defs tokens <;> rfl

theorem Memory.ordinary (m : Memory) (p : Plan) :
    m.attempt p = (m.base (p.width/16)).attempt p := by
  funext text
  exact (m.from_gates p text p.gates).symm

theorem Memory.intake_rejected {m : Memory} {p : Plan} {text : String}
    (failed : (m.intake p text).reason ≠ .complete) (verify : Verify) :
    (m.attempt p text).events = #[] ∧ (m.attempt p text).output = none ∧
    finishStorage p m (m.attempt p text).output verify = m := by
  simp [Memory.attempt,Intake.traverse,Intake.accepted,failed,finishStorage]

#print axioms Intake.cut
#print axioms Reader.offer_eq
#print axioms Memory.intake_eq
#print axioms Memory.ordinary
#print axioms Memory.intake_rejected
end No.TapeRevision
