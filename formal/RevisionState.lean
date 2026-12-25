import RevisionArena
import PlanText

/- A session stores one checked declaration bank after a success.
   A failed parse or verification retains that exact bank. -/
namespace No.TapeRevision
open Record RecordLimbs

structure Complete (p : Plan) (n : Nat) (xs : Edits) : Prop where
  valid : Valid p.slots.length xs
  sized : Uniform n xs
  coverage : ∀ i, i ∈ xs.map Prod.fst ↔ p.slots[i]? = some none
  checked : ∀ e ∈ xs, Checked n e.2

structure Layout (p : Plan) (n : Nat) : Prop where
  width : p.width = 16*n
  bound : n ≤ 32
  scope : ∀ g ∈ p.gates, ∀ i ∈ g.reads, i < p.slots.length
  literal : ∀ (i k : Nat), p.slots[i]? = some (some k) → ∃ ds, digits n k = some ds ∧ Fits n ds

structure Session (p : Plan) (n : Nat) (h : Snapshot) : Prop where
  stored : ∀ prior, h = some prior → Complete p n prior
  accepted : ∀ b, history p h = some b → Accept p.gates (view p n (contents b))

def step (p : Plan) (n : Nat) (h : Snapshot) (input : Option Edits)
    (verify : Encoding.Bytes → Values → Bool) : Snapshot :=
  match input with
  | none => h
  | some xs => advance p n h xs verify

variable {p : Plan} {n : Nat} {h : Snapshot} {xs : Edits}

theorem layout_of_plan {text} (ok : TextRecord.decodePlan text = some p) :
    Layout p (p.width / 16) := by
  obtain ⟨k,width,_,bound,_⟩ := TextRecord.decoded_layout ok
  refine ⟨by omega,by omega,TextRecord.decoded_scope ok,?_⟩
  intro i z literal
  have range := TextRecord.decoded_literal ok _ (List.mem_of_getElem? literal)
  have fits : z < base^(p.width/16) := by
    rw [width,Nat.pow_mul] at range
    rw [show p.width/16 = k by omega]
    exact range
  obtain ⟨ds,hit⟩ := Option.isSome_iff_exists.mp (digits_some.mpr fits)
  exact ⟨ds,hit,(digits_iff.mp hit).1⟩

theorem empty (p n) : Session p n none := by
  constructor <;> simp [history]

theorem Session.prepares (prior : Session p n h) (valid : Valid p.slots.length xs)
    (sized : Uniform n xs) (privateIds : ∀ i ∈ xs.map Prod.fst, p.slots[i]? = some none) :
    Prepared p n h xs := by
  refine ⟨valid,sized,?_⟩
  intro before old
  have ok := prior.stored before old
  exact ⟨ok.valid,ok.sized,fun i member => (ok.coverage i).mpr (privateIds i member)⟩

theorem Session.prepared (prior : Session p n h) (input : Complete p n xs) :
    Prepared p n h xs :=
  prior.prepares input.valid input.sized (fun i => (input.coverage i).mp)

private theorem lookup_entry {i w} (found : xs.lookup i = some w) : (i,w) ∈ xs := by
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
  simp [eq]

private theorem at_slot {i w} (fresh : (xs.map Prod.fst).Nodup) (mem : (i,w) ∈ xs) :
    xs.lookup i = some w := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem mem
  apply List.lookup_eq_some_iff.mpr
  refine ⟨left,right,rfl,?_⟩
  rw [List.map_append,List.nodup_append] at fresh
  intro pair before
  exact bne_iff_ne.mpr (Ne.symm (fresh.2.2 _ (List.mem_map_of_mem before) i (by simp)))

theorem Complete.private_word (input : Complete p n xs)
    {i : Nat} (slot : p.slots[i]? = some none) :
    ∃ w, xs.lookup i = some w ∧ Checked n w := by
  obtain ⟨⟨j,w⟩,mem,eq⟩ := List.mem_map.mp ((input.coverage i).mpr slot)
  change j = i at eq
  subst j
  exact ⟨w,at_slot input.valid.unique mem,input.checked _ mem⟩

-- Read directly from the growing slot index. A public constant never
-- takes a private address. Only the first definition of a destination
-- may supply it, even when later gates also mention that destination.
def readAt (slots : Array (Option Nat)) (n : Nat) (t : Index Word) (i : Nat) :=
  match slots[i]? with
  | some (some k) => digits n k
  | some none => contents t.read i
  | none => none

theorem Prepared.resident (ok : Prepared p n h xs) (checked : ∀ e ∈ xs, Checked n e.2)
    (layout : Layout p n) {i : Nat} (bound : i < p.slots.length)
    (present : p.slots[i]? = some none → i ∈ xs.map Prod.fst) :
    ∃ w, readAt p.slots.toArray n (Index.build p.slots.length xs) i = some w ∧
      word p n (physical n (packed p h) (proposal p h xs)) i = some w ∧ Fits n w := by
  simp only [readAt,List.getElem?_toArray,word]
  rw [List.getElem?_eq_getElem bound]
  cases slot : p.slots[i] with
  | some k =>
    obtain ⟨w,got,ok⟩ := layout.literal i k ((List.getElem?_eq_getElem bound).trans
      (congrArg some slot))
    exact ⟨w,got,got,ok⟩
  | none =>
    have privateSlot : p.slots[i]? = some none := by rw [List.getElem?_eq_getElem bound,slot]
    obtain ⟨⟨j,w⟩,mem,eq⟩ := List.mem_map.mp (present privateSlot)
    change j = i at eq
    subst j
    have entry := at_slot ok.valid.unique mem
    refine ⟨w.digits,?_,?_,(checked _ mem).1⟩
    · rw [contents,Index.read_build ok.valid.fits ok.valid.inside ok.valid.unique,entry]
      rfl
    · rw [ok.data]
      change (requested _ xs i).map Word.digits = _
      simp only [requested,entry]
      split
      · next eq => exact eq.1
      · rfl

-- Every supplied or reconstructed private word has a lexical and
-- numeric check. Reusing an old token never changes its digits.
theorem Session.ready (prior : Session p n h) (layout : Layout p n)
    (input : Complete p n xs) :
    Ready p n (physical n (packed p h) (proposal p h xs)) := by
  refine ⟨layout.width,layout.bound,layout.scope,?_⟩
  intro i live
  obtain ⟨w,_,read⟩ := (prior.prepared input).resident input.checked layout live
    (input.coverage i).mpr
  exact ⟨w,read⟩

-- Matching a retained nonempty spelling at this declaration suffices
-- to skip the decimal conversion. Generated entries have no spelling.
theorem Session.retained (prior : Session p n h) {i w}
    (read : (packed p h).read i = some w) : Checked n w := by
  cases h with
  | none => simp [packed,Index.build,Index.read] at read
  | some ys =>
    have saved := prior.stored ys rfl
    have fromOld := Index.read_build saved.valid.fits saved.valid.inside saved.valid.unique i
    exact saved.checked _ (lookup_entry (fromOld.symm.trans read))

private theorem Session.checked (prior : Session p n h) (input : Complete p n xs) {i w}
    (hit : requested (packed p h).read xs i = some w) : Checked n w := by
  rw [requested] at hit
  split at hit
  · exact prior.retained hit
  · next w' found =>
    split at hit
    · exact prior.retained hit
    · cases hit; exact input.checked _ (lookup_entry found)

theorem Session.installed (prior : Session p n h) (input : Complete p n xs) :
    Complete p n (written p h xs) := by
  have keys : ∀ old, h = some old →
      (written p h xs).map Prod.fst = old.map Prod.fst := by
    rintro _ rfl
    simp [written,refreshed,List.map_map,Function.comp_def]
  cases h with
  | none => exact input
  | some ys =>
    have base := prior.stored ys rfl
    have same := keys ys rfl
    have valid : Valid p.slots.length (written p (some ys) xs) := by
      refine ⟨base.valid.fits,?_,?_⟩ <;> rw [same]
      · exact base.valid.inside
      · exact base.valid.unique
    have checked : ∀ e ∈ written p (some ys) xs, Checked n e.2 := by
      rintro ⟨i,w⟩ mem
      apply prior.checked input
      rw [← (prior.prepared input).installed.2.1]
      rw [Index.read_build valid.fits valid.inside valid.unique]
      exact at_slot valid.unique mem
    exact ⟨valid,fun e mem => (checked e mem).1.1,by rw [same]; exact base.coverage,checked⟩

abbrev Verify := Encoding.Bytes → Values → Bool

theorem Session.step {batch} (prior : Session p n h) (layout : Layout p n)
    (valid : ∀ xs, batch = some xs → Complete p n xs) (verify : Verify) :
    Session p n (TapeRevision.step p n h batch verify) := by
  cases batch with
  | none => exact prior
  | some xs =>
    have input := valid xs rfl
    have ok := prior.prepared input
    have ready := prior.ready layout input
    rw [TapeRevision.step,(ok.atomic prior.accepted ready verify).1]
    split
    · next success =>
      refine ⟨?_,?_⟩
      · rintro _ eq
        cases eq
        exact prior.installed input
      intro b hit
      rw [history,Option.map_some] at hit
      have read := Option.some.inj hit
      rw [← read,ok.installed.2.1]
      have yes := (Bool.and_eq_true_iff.mp success).1
      rw [ok.data] at ready
      simp only [check,ready.prepare,reads] at yes
      exact fun g mem => (test_iff ..).mp (List.all_eq_true.mp yes g mem)
    · exact prior

def run (p : Plan) (n : Nat) (parse : String → Option Edits) (h : Snapshot)
    (trials : List (String × Verify)) :=
  trials.foldl (fun old t => step p n old (parse t.1) t.2) h

theorem Session.stream (prior : Session p n h) (layout : Layout p n)
    (parse : String → Option Edits) (valid : ∀ text xs, parse text = some xs → Complete p n xs)
    (trials : List (String × Verify)) : Session p n (run p n parse h trials) := by
  induction trials generalizing h with
  | nil => exact prior
  | cons t ts ih => exact ih (prior.step layout (valid _) t.2)

#print axioms layout_of_plan
#print axioms Session.prepared
#print axioms Prepared.resident
#print axioms Session.ready
#print axioms Session.retained
#print axioms Session.installed
#print axioms Session.step
#print axioms Session.stream
end No.TapeRevision
