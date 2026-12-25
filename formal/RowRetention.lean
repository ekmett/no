import WordRows

/- The MorePins case of Answers::advance. Classification and observing
   the new inputs have already completed. Old bound arguments are
   unchanged, so the local filter scans those arguments and then fixes
   the new columns. Charge the result even if local filtering failed. -/
namespace No.WordPool.Retention
open Separator FlatRows

structure Block where
  count : Nat
  data : List Word

abbrev Key := Nat × Option Word

structure Entry where
  key : Key
  block : Block
  setup : Nat
  frozen : Nat
  columns : List Nat
  pin : Nat → Option Word
  privateRows : Bool
  recent : Bool

structure Check where
  spent : Nat
  saved : Option Block

def probe (e : Entry) :=
  if e.frozen ≤ e.setup then
    attempt e.columns.length e.block.count e.block.data (edits e.columns e.pin) (e.setup-e.frozen)
  else .error e.setup

-- A failed scan exposes only the unspent allowance. The input may
-- already have been compacted in place, so it cannot be kept either.
def review (full : Bool) (e : Entry) : Check :=
  if full && !e.recent then ⟨0,none⟩
  else if e.block.count = 0 then ⟨0,some e.block⟩
  else if !e.privateRows then ⟨0,none⟩
  else
    let result := probe e
    ⟨e.setup - balance result,result.toOption.map fun r => ⟨r.count,r.data⟩⟩

-- Filtering can change the candidate order. The first request for
-- multiple survivors must try order certification or run a fresh search.
inductive Lookup
  | search
  | ordered (block : Block)
  | certify (block : Block)

def lookup : Option Block → Lookup
  | none => .search
  | some b => if b.count > 1 then .certify b else .ordered b

def Eligible (full : Bool) (e : Entry) :=
  (full = false ∨ e.recent = true) ∧ e.block.count ≠ 0 ∧ e.privateRows = true

variable {e : Entry} {full : Bool}

theorem balance_probe (e : Entry) : balance (probe e) ≤ e.setup := by
  rw [probe]
  split
  · exact Nat.le_trans (balance_le ..) (Nat.sub_le ..)
  · exact Nat.le_refl _

theorem eligible (ok : Eligible full e) :
    review full e = ⟨e.setup - balance (probe e),
      (probe e).toOption.map fun r => ⟨r.count,r.data⟩⟩ := by
  obtain ⟨weak,live,unique⟩ := ok
  rcases weak with h|h <;> simp [review,h,live,unique]

theorem partial_drop (ok : Eligible full e) {left} (failed : probe e = .error left) :
    review full e = ⟨e.setup-left,none⟩ ∧ left ≤ e.setup ∧
    lookup (review full e).saved = .search := by
  have cap := balance_probe e
  rw [failed] at cap
  rw [eligible ok,failed]
  exact ⟨rfl,cap,rfl⟩

theorem available (ok : Eligible full e) {out} (done : probe e = .ok out) :
    let b : Block := ⟨out.count,out.data⟩
    review full e = ⟨e.setup-out.left,some b⟩ ∧
      lookup (review full e).saved = if out.count > 1 then .certify b else .ordered b := by
  rw [eligible ok,done]
  exact ⟨rfl,rfl⟩

theorem threshold (ok : Eligible full e) {raw : List (List Word)} {tail}
    (width : ∀ row ∈ raw, row.length = e.columns.length) (count : e.block.count = raw.length)
    (source : e.block.data = raw.flatten ++ tail) :
    let changes := edits e.columns e.pin
    let need := e.frozen + work e.columns.length raw changes
    let kept := reduced raw changes
    (if need ≤ e.setup then review full e = ⟨need,some ⟨kept.length,kept.flatten⟩⟩
      else (review full e).saved = none) := by
  have complete := fix_ok width (valid e.columns e.pin) tail (e.setup-e.frozen)
  rw [fix] at complete
  rw [eligible ok,probe,count,source]
  dsimp only
  split
  · next enough =>
    have initial : e.frozen ≤ e.setup := by omega
    have paid : work e.columns.length raw (edits e.columns e.pin) ≤ e.setup-e.frozen := by omega
    rw [if_pos initial]
    rw [publish,if_pos paid] at complete
    cases trial : attempt e.columns.length raw.length (raw.flatten ++ tail)
        (edits e.columns e.pin) (e.setup-e.frozen) <;> rw [trial] at complete
    · contradiction
    · cases complete
      simp only [balance,Except.toOption,Option.map_some]
      congr 1
      omega
  · next short =>
    split
    · rw [publish,if_neg (by omega)] at complete
      rw [complete]
      rfl
    · rfl

abbrev Saved := List (Key × Block)

private def save (k : Key) (payload : Option Block) (later : Saved) :=
  match payload with
  | none => later
  | some b => (k,b)::later

-- The budget here is the enclosing allowance left after observing
-- the bindings and classifying the pieces. A failed global debit does
-- not consume its requested amount. The enclosing solve aborts and
-- clears its cache before any further lookups can occur.
def advance (full : Bool) : List Entry → Nat → Except Nat (Saved × Nat)
  | [],budget => .ok ([],budget)
  | e::es,budget =>
    let check := review full e
    if budget < check.spent then .error budget else do
      let (later,left) ← advance full es (budget-check.spent)
      return (save e.key check.saved later,left)

def entries : Except Nat (Saved × Nat) → Saved
  | .error _ => []
  | .ok (table,_) => table

def retained (full : Bool) : List Entry → Saved
  | [] => []
  | e::es => save e.key (review full e).saved (retained full es)

def total (full : Bool) (es : List Entry) := (es.map fun e => (review full e).spent).sum

variable {es : List Entry} {budget : Nat}

theorem paid (ok : total full es ≤ budget) :
    advance full es budget = .ok (retained full es,budget-total full es) := by
  induction es generalizing budget with
  | nil => rfl
  | cons e es ih =>
    have cost : total full (e::es) = (review full e).spent + total full es := by simp [total]
    rw [cost] at ok ⊢
    rw [advance,if_neg (by omega),ih (by omega),retained,← Nat.sub_sub]
    rfl

theorem insufficient (short : budget < total full es) :
    ∃ before e rest left, es = before ++ e::rest ∧ budget = total full before + left ∧
      left < (review full e).spent ∧ advance full es budget = .error left := by
  induction es generalizing budget with
  | nil => simp [total] at short
  | cons e es ih =>
    rw [advance]
    split
    · next broke =>
      exact ⟨[],e,es,budget,rfl,by simp [total],broke,rfl⟩
    · next enough =>
      have cost : total full (e::es) = (review full e).spent + total full es := by simp [total]
      rw [cost] at short
      obtain ⟨earlier,f,rest,left,splitHere,previous,failed,call⟩ :=
        ih (budget:=budget-(review full e).spent) (by omega)
      refine ⟨e::earlier,f,rest,left,by rw [splitHere];rfl,?_,failed,by rw [call];rfl⟩
      have same : total full (e::earlier) = (review full e).spent + total full earlier := by
        simp [total]
      rw [same];omega

theorem abort (short : budget < total full es) : entries (advance full es budget) = [] := by
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := insufficient short
  rw [bad];rfl

theorem threshold_perm {other : List Entry} (same : es.Perm other) :
    total full es = total full other := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢;omega
  | swap => simp [total];omega
  | trans _ _ a b => exact a.trans b

private theorem absent (full : Bool) {k : Key} (missing : k ∉ es.map Entry.key) :
    (retained full es).lookup k = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at missing
    rw [retained]; unfold save
    split
    · exact ih missing.2
    · rw [List.lookup_cons,beq_eq_false_iff_ne.mpr missing.1];exact ih missing.2

theorem request (ok : total full es ≤ budget)
    (unique : (es.map Entry.key).Nodup) (hit : e ∈ es) :
    (entries (advance full es budget)).lookup e.key = (review full e).saved := by
  rw [paid ok,entries]
  clear ok
  induction es with
  | nil => contradiction
  | cons f es ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rw [retained]; unfold save
    rcases List.mem_cons.mp hit with rfl|later
    · split
      · next no => rw [absent _ fresh,no]
      · next b yes => rw [List.lookup_cons_self,yes]
    · have ne : e.key ≠ f.key := by
        intro same
        exact fresh (same ▸ List.mem_map_of_mem later)
      split
      · exact ih rest later
      · rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne];exact ih rest later

-- A local miss never publishes a partial prefix. It still reduces
-- the budget for every later entry and for a possible fresh search.
theorem fallback {left} (ok : Eligible full e) (failed : probe e = .error left)
    (paid : e.setup-left ≤ budget) :
    advance full (e::es) budget = advance full es (budget-(e.setup-left)) ∧
    lookup (review full e).saved = .search := by
  obtain ⟨drop,_,cold⟩ := partial_drop ok failed
  refine ⟨?_,cold⟩
  rw [advance,drop,if_neg (by dsimp;omega)]
  dsimp only
  cases advance full es (budget-(e.setup-left)) <;> rfl

theorem missed {left} (ok : Eligible full e) (failed : probe e = .error left)
    (unique : (es.map Entry.key).Nodup) (hit : e ∈ es) :
    lookup ((entries (advance full es budget)).lookup e.key) = .search := by
  by_cases enough : total full es ≤ budget
  · rw [request enough unique hit]
    exact (partial_drop ok failed).2.2
  · rw [abort (Nat.lt_of_not_ge enough)]
    rfl

#print axioms partial_drop
#print axioms available
#print axioms threshold
#print axioms paid
#print axioms insufficient
#print axioms abort
#print axioms threshold_perm
#print axioms request
#print axioms fallback
#print axioms missed
end No.WordPool.Retention
