import CorrectionCheck

/- Repair a chronological overlay against one checked current endpoint.
   A stale equation can be omitted. A malformed key stream cannot supply
   evidence, even when its offending lines would be discarded. -/
namespace No.CorrectionRepair
open ResidualSweep SparseSweep Record Boundary FusedSweep CorrectionCheck
open SlotSweep (Colors)

inductive Fault where
  | duplicate (gate : Nat)
  | conflict (gate : Nat)
  | descending (previous current : Nat)
  | foreign (gate : Nat)
  | missingInput
  deriving DecidableEq

structure Result (F : Type) where
  kept : List (Note F)
  stale : List (Note F)

variable {F : Type}

-- Report the first adjacent order violation before any line is pruned.
def order [DecidableEq F] : List (Note F) → Except Fault Unit
  | [] | [_] => .ok ()
  | (i,m)::(j,n)::rest =>
    if i < j then order ((j,n)::rest)
    else if i = j then
      if m.x = n.x ∧ m.y = n.y ∧ m.bias = n.bias
      then .error (.duplicate i) else .error (.conflict i)
    else .error (.descending i j)

theorem duplicate [DecidableEq F] (i) (m : Line F) (tail) :
    order ((i,m)::(i,m)::tail) = .error (.duplicate i) := by simp [order]

theorem conflict [DecidableEq F] (i) {m n : Line F} (distinct : m ≠ n) (tail) :
    order ((i,m)::(i,n)::tail) = .error (.conflict i) := by
  cases m; cases n
  simp [order] at *
  grind

theorem descending [DecidableEq F] {i j} (lt : j < i) (m n : Line F) (tail) :
    order ((i,m)::(j,n)::tail) = .error (.descending i j) := by
  rw [order,if_neg (by omega),if_neg (by omega)]

private theorem ordered [DecidableEq F] {entries : List (Note F)}
    (sorted : (entries.map Prod.fst).Pairwise (· < ·)) :
    order entries = .ok () := by
  induction entries with
  | nil => rfl
  | cons a entries ih =>
    cases entries with
    | nil => rfl
    | cons b entries =>
      obtain ⟨i,m⟩ := a
      obtain ⟨j,n⟩ := b
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
      rw [order,if_pos (head _ List.mem_cons_self)]
      exact ih tail

private theorem in_order [DecidableEq F] {entries : List (Note F)}
    (ok : order entries = .ok ()) : (entries.map Prod.fst).Pairwise (· < ·) := by
  induction entries with
  | nil => exact .nil
  | cons a entries ih =>
    cases entries with
    | nil => simp
    | cons b entries =>
      obtain ⟨i,m⟩ := a
      obtain ⟨j,n⟩ := b
      rw [order] at ok
      split at ok
      · rename_i earlier
        have rest := ih ok
        exact List.pairwise_cons.mpr ⟨fun k hk =>
          (List.mem_cons.mp hk).elim (fun same => same.symm ▸ earlier)
            (fun next => Nat.lt_trans earlier ((List.pairwise_cons.mp rest).1 _ next)),rest⟩
      · split at ok <;> try contradiction
        split at ok <;> contradiction

abbrev Row := Nat × Event
abbrev Run (F : Type) := List (Note F) → Except Fault (Result F)

def admit (m : Note F) (good : Bool) (out : Result F) :=
  if good then { out with kept := m :: out.kept } else { out with stale := m :: out.stale }

def finish : Run F
  | [] => .ok ⟨[],[]⟩
  | m::_ => .error (.foreign m.1)

def productKeys (rows : List Row) :=
  rows.filterMap fun a => a.2.product.map (fun _ => a.1)

private theorem subset_keys (rows : List Row) :
    (productKeys rows).Sublist (rows.map Prod.fst) := by
  induction rows with
  | nil => exact .slnil
  | cons a rows ih =>
    rw [productKeys,List.filterMap_cons,List.map_cons]
    cases a.2.product
    · exact ih.cons _
    · exact ih.cons₂ _

section
variable [Add F] [Mul F] [DecidableEq F]

def visit (a : Row) (v : Nat → F) (next : Run F) : Run F
  | [] => .ok ⟨[],[]⟩
  | m::ms =>
    if a.1 < m.1 then next (m::ms)
    else if a.1 == m.1 && a.2.product.isSome then
      (next ms).map (admit m (matchesLine v a m))
    else .error (.foreign m.1)

private def walk (v : Nat → F) (rows : List Row) : Run F :=
  rows.foldr (fun a => visit a v) finish

private theorem no_entries (v : Nat → F) (rows) :
    walk v rows [] = .ok ⟨[],[]⟩ := by cases rows <;> rfl

private theorem allowable {v : Nat → F} (rows : List Row)
    (sorted : (rows.map Prod.fst).Pairwise (· < ·)) (input : List (Note F)) :
    (∃ result, walk v rows input = .ok result) ↔
      (input.map Prod.fst).Sublist (productKeys rows) := by
  induction rows generalizing input with
  | nil => cases input <;> simp [walk,finish,productKeys]
  | cons a rows ih =>
    obtain ⟨head,later⟩ := List.pairwise_cons.mp sorted
    have bound (k) (mem : k ∈ productKeys rows) : a.1 < k :=
      head _ ((subset_keys rows).subset mem)
    cases input with
    | nil => simp [no_entries]
    | cons m ms =>
      change (∃ r, visit a v (walk v rows) (m::ms) = .ok r) ↔ _
      rw [visit,List.map_cons]
      have keys : productKeys (a::rows) =
          if a.2.product.isSome then a.1 :: productKeys rows else productKeys rows := by
        unfold productKeys
        rw [List.filterMap_cons]
        cases a.2.product <;> rfl
      rw [keys]
      by_cases future : a.1 < m.1
      · rw [if_pos future,ih later,List.map_cons]
        split
        · rw [List.sublist_cons_iff]
          simp [Nat.ne_of_gt future]
        · rfl
      rw [if_neg future]
      have absent : ¬(m.1 :: ms.map Prod.fst).Sublist (productKeys rows) :=
        fun sub => future (bound _ (sub.subset List.mem_cons_self))
      by_cases same : a.1 = m.1
      · by_cases found : a.2.product.isSome = true
        · simp only [same,found,↓reduceIte,beq_self_eq_true,Bool.true_and,List.cons_sublist_cons]
          rw [← ih later]
          cases walk v rows ms <;> simp [Except.map]
        · simp [same,found,absent]
      · simp [same]
        split <;> simp [absent,List.sublist_cons_iff,Ne.symm same]

private theorem absent {v : Nat → F} {rows input reason}
    (chrono : (List.map Prod.fst rows).Pairwise (· < ·))
    (upto : (List.map Prod.fst input).Pairwise (· < ·))
    (bad : walk v rows input = .error reason) :
    ∃ k ∈ input.map Prod.fst, reason = .foreign k ∧ k ∉ productKeys rows := by
  induction rows generalizing input with
  | nil =>
    cases input with
    | nil => contradiction
    | cons m ms => cases bad; exact ⟨m.1,List.mem_cons_self,rfl,by simp [productKeys]⟩
  | cons a rows ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp chrono
    have apart (k) (ne : a.1 ≠ k) (miss : k ∉ productKeys rows) : k ∉ productKeys (a::rows) := by
      rw [productKeys,List.filterMap_cons]
      cases a.2.product
      · exact miss
      · exact fun h => (List.mem_cons.mp h).elim (Ne.symm ne) miss
    cases input with
    | nil => rw [no_entries] at bad; contradiction
    | cons m ms =>
      obtain ⟨prior,rest⟩ := List.pairwise_cons.mp upto
      change visit a v (walk v rows) (m::ms) = _ at bad
      rw [visit] at bad
      split at bad
      · rename_i lt
        obtain ⟨k,mem,eq,missing⟩ := ih tail upto bad
        have bound : a.1 < k := (List.mem_cons.mp mem).elim (fun same => same.symm ▸ lt)
          (fun h => Nat.lt_trans lt (prior _ h))
        exact ⟨k,mem,eq,apart k (Nat.ne_of_lt bound) missing⟩
      next late =>
        split at bad
        · rename_i matched
          have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp matched).1
          cases hit : walk v rows ms with
          | ok result => rw [hit] at bad; contradiction
          | error cause =>
            rw [hit] at bad
            cases bad
            obtain ⟨k,mem,eq,missing⟩ := ih tail rest hit
            exact ⟨k,List.mem_cons_of_mem _ mem,eq,apart k (by rw [same]; exact Nat.ne_of_lt (prior _ mem)) missing⟩
        next mismatch =>
          cases bad
          refine ⟨m.1,List.mem_cons_self,rfl,?_⟩
          have miss : m.1 ∉ productKeys rows := fun hit => late (first _ ((subset_keys _).subset hit))
          by_cases ne : a.1 = m.1
          · have no : a.2.product = none := by
              cases h : a.2.product with
              | none => rfl
              | some d => simp [h,ne] at mismatch
            rw [productKeys,List.filterMap_cons,no]
            exact miss
          · exact apart _ ne miss

-- Specification only. The forward scan never searches the suffix for
-- each candidate. It can decide at the unique matching gate.
def predicts (v : Nat → F) (rows : List Row) (m : Note F) :=
  rows.any (fun a => matchesLine v a m)

def partition (v : Nat → F) (rows : List Row) (input : List (Note F)) : Result F :=
  ⟨input.filter (predicts v rows),input.filter (fun m => !predicts v rows m)⟩

private theorem later {a : Row} {input : List (Note F)}
    (v : Nat → F) (rows) (ahead : ∀ m ∈ input, a.1 < m.1) :
    partition v (a::rows) input = partition v rows input ∧
    step v (partition v rows input).kept a = (partition v rows input).kept := by
  have no (m) (h : m ∈ input) : matchesLine v a m = false := by
    simp [matchesLine,Nat.ne_of_lt (ahead m h)]
  have eq (m) (h : m ∈ input) :
      predicts v (a::rows) m = predicts v rows m := by simp [predicts,no _ h]
  constructor
  · unfold partition
    rw [List.filter_congr eq,List.filter_congr (fun m h => congrArg Bool.not (eq m h))]
  · have sub : (partition v rows input).kept.Sublist input := List.filter_sublist
    cases h : (partition v rows input).kept with
    | nil => rfl
    | cons m ms =>
      rw [h] at sub
      simp [step,no m (sub.subset List.mem_cons_self)]

private theorem classify {v : Nat → F} {rows input result}
    (orderedRows : (List.map Prod.fst rows).Pairwise (· < ·))
    (ok : walk v rows input = .ok result) :
    result = partition v rows input ∧ rows.foldl (step v) result.kept = [] := by
  induction rows generalizing input result with
  | nil =>
    cases input with
    | nil => cases ok; exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons a rows ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp orderedRows
    have declared := (allowable _ orderedRows input).mp ⟨_,ok⟩
    have sorted := orderedRows.sublist (declared.trans (subset_keys _))
    cases input with
    | nil =>
      rw [no_entries] at ok
      cases ok
      suffices ∀ rs : List Row, rs.foldl (step v) [] = [] from ⟨rfl,this _⟩
      intro rs
      induction rs with
      | nil => rfl
      | cons _ _ rest => exact rest
    | cons m ms =>
      change visit a v (walk v rows) (m::ms) = _ at ok
      rw [visit] at ok
      have post (x) (h : x ∈ ms) : m.1 < x.1 :=
        (List.pairwise_cons.mp sorted).1 _ (List.mem_map_of_mem h)
      split at ok
      · rename_i early
        obtain ⟨rfl,done⟩ := ih tail ok
        have ahead := later (a:=a) (input:=m::ms) v rows
          (List.forall_mem_cons.mpr ⟨early,fun x h => Nat.lt_trans early (post x h)⟩)
        rw [ahead.1,List.foldl_cons,ahead.2]
        exact ⟨rfl,done⟩
      split at ok <;> try contradiction
      next hit =>
        have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).1
        have ahead := later (a:=a) (input:=ms) v rows (by rw [same]; exact post)
        have unique : predicts v (a::rows) m = matchesLine v a m := by
          have no : predicts v rows m = false := by
            rw [predicts,List.any_eq_false]
            intro b h
            have less := head b.1 (List.mem_map_of_mem h)
            simp [matchesLine,show b.1 ≠ m.1 by omega]
          rw [predicts,List.any_cons]
          change (_ || predicts v rows m) = _
          rw [no,Bool.or_false]
        cases part : walk v rows ms with
        | error => rw [part] at ok; contradiction
        | ok out =>
          rw [part] at ok
          cases ok
          obtain ⟨rfl,done⟩ := ih tail part
          have keep := congrArg Result.kept ahead.1
          have drop := congrArg Result.stale ahead.1
          unfold partition at keep drop
          dsimp only at keep drop
          constructor
          · unfold partition
            rw [List.filter_cons,List.filter_cons,unique,keep,drop]
            cases matchesLine v a m <;> rfl
          · rw [List.foldl_cons]
            cases good : matchesLine v a m with
            | true => simpa [admit,step,good] using done
            | false => simp [admit,ahead.2,done]

private theorem supported {v : Nat → F} {rows input}
    (done : List.foldl (step v) input rows = []) : ∀ m ∈ input, predicts v rows m = true := by
  induction rows generalizing input with
  | nil => simp at done; simp [done]
  | cons a rows ih =>
    rw [List.foldl_cons] at done
    have next := ih done
    intro m h
    rw [predicts,List.any_cons,Bool.or_eq_true_iff]
    cases input with
    | nil => contradiction
    | cons x xs =>
      rw [step] at next
      split at next
      · rename_i hit
        exact (List.mem_cons.mp h).elim (fun eq => .inl (eq.symm ▸ hit)) (fun later => .inr (next _ later))
      · exact .inr (next m h)

def repair [OfNat F 0] (p : Plan) (c : Colors) (cast : Nat → F)
    (buffer : List Nat) (input : List (Note F)) : Except Fault (Result F) :=
  match order input with
  | .error cause => .error cause
  | .ok _ =>
    match CurrentSweep.fold p c cast buffer .x visit finish with
    | none => .error .missingInput
    | some run => run input

theorem malformed [OfNat F 0] {input : List (Note F)} {reason}
    (bad : order input = .error reason) (p c cast buffer) :
    repair p c cast buffer input = .error reason := by rw [repair,bad]

end

def schedule (p : Plan) :=
  (CurrentSweep.indices p.gates).zip (timeline p.slots.toArray .x p.gates ∅ [])

private theorem sorted (p : Plan) : ((schedule p).map Prod.fst).Pairwise (· < ·) := by
  obtain ⟨length,increasing,_⟩ := CurrentSweep.positions p.slots.toArray .x p.gates ∅ [] 0
  rw [schedule,List.map_fst_zip (Nat.le_of_eq length)]
  exact increasing

variable [Lean.Grind.Field F] [DecidableEq F]

-- Inspect a matched product while its operands are still in their
-- current slots. CurrentSweep supplies the exact observed values.
private theorem live {p c scratch data xs q} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (input : List (Note F)) :
    repair p c e.cast (tapeInputs p data xs) input =
      match order input with
      | .error cause => .error cause
      | .ok _ => walk (e.cast ∘ values xs) (schedule p) input := by
  have same := CurrentSweep.fold_eq e safe exactOk ok .x visit finish (by
    intro i t rule w agree
    funext next entries
    cases entries with
    | nil => rfl
    | cons m ms =>
      cases cut : t.product with
      | none => simp [visit,cut]
      | some d =>
        obtain ⟨_,x,y,z,_⟩ := rule.cut _ cut
        simp [visit,matchesLine,cut,Predicts,agree _ x,agree _ y,agree _ z])
  rw [repair,same]
  cases order input <;> rfl

-- Eligibility is structural. No values, stale or otherwise, can excuse
-- a duplicate, a conflicting overlay or an unrecognized gate.
theorem admitted {p c scratch data xs q} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (input : List (Note F)) :
    (∃ result, repair p c e.cast (tapeInputs p data xs) input = .ok result) ↔
      (input.map Prod.fst).Sublist (productKeys (schedule p)) := by
  rw [live e safe exactOk ok]
  constructor
  · rintro ⟨output,done⟩
    cases test : order input with
    | error => rw [test] at done; contradiction
    | ok =>
      rw [test] at done
      exact (allowable _ (sorted p) _).mp ⟨_,done⟩
  · intro sub
    rw [ordered ((sorted p).sublist (sub.trans (subset_keys _)))]
    exact (allowable _ (sorted p) _).mpr sub

-- A well-ordered stream fails only at a key outside the current
-- product schedule. Failure carries the offending ID and no subset.
theorem foreign_key {p c scratch data xs q input fault} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs) (chronological : order input = .ok ())
    (bad : repair p c e.cast (tapeInputs p data xs) input = .error fault) :
    ∃ k ∈ input.map Prod.fst, fault = .foreign k ∧ k ∉ productKeys (schedule p) := by
  rw [live e safe exactOk ok,chronological] at bad
  exact absent (sorted p) (in_order chronological) bad

theorem repaired {p c scratch data xs q input result} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs)
    (done : repair p c e.cast (tapeInputs p data xs) input = .ok result) :
    result = partition (e.cast ∘ values xs) (schedule p) input ∧
      checkLines p c e.cast (tapeInputs p data xs) result.kept = true := by
  rw [live e safe exactOk ok] at done
  split at done <;> try contradiction
  obtain ⟨eq,passed⟩ := classify (sorted p) done
  exact ⟨eq,(check_eq e safe exactOk ok _).mpr passed⟩

-- Greatest under deletion, with no reordering or change to any slope.
-- This is stronger than a bound on the number of lines kept.
theorem greatest {p c scratch data xs q input result} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs)
    (done : repair p c e.cast (tapeInputs p data xs) input = .ok result) :
    result.kept.Sublist input ∧
    ∀ used, used.Sublist input →
      (checkLines p c e.cast (tapeInputs p data xs) used = true ↔ used.Sublist result.kept) := by
  obtain ⟨eq,passed⟩ := repaired e safe exactOk ok done
  refine ⟨by rw [eq]; exact List.filter_sublist,?_⟩
  intro used sub
  refine ⟨?_,fun h => discard e safe exactOk ok passed h⟩
  intro accepted
  have good := supported ((check_eq e safe exactOk ok used).mp accepted)
  have same := List.filter_eq_self.mpr good
  rw [eq,partition]
  exact same ▸ sub.filter _

theorem reuse {p c scratch data xs q input result} (e : Air.Encoding F q)
    (safe : SlotSweep.check p c = true) (exactOk : ExactSweep.validate p scratch = true)
    (ok : ExactSweep.replayExact p scratch data = some xs)
    (done : repair p c e.cast (tapeInputs p data xs) input = .ok result)
    (mode : Mode) (j : Extraction.Slot) {ws ts}
    (pairs : pair mode (timeline p.slots.toArray j p.gates ∅ []) ws = some ts) :
    let v := e.cast ∘ values xs
    let out := SparseSweep.reverse c mode p.slots.length v ((CurrentSweep.indices p.gates).zip ts)
      result.kept.reverse
    out.2 = [] ∧ out.1.data = Array.replicate c.peak 0 ∧ out.1.bias = direct mode p j v ws :=
  CorrectionCheck.reuse e safe exactOk ok (repaired e safe exactOk ok done).2 mode j pairs

#print axioms duplicate
#print axioms conflict
#print axioms descending
#print axioms malformed
#print axioms foreign_key
#print axioms admitted
#print axioms repaired
#print axioms greatest
#print axioms reuse
end No.CorrectionRepair
