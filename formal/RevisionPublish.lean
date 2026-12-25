import RevisionStorage
import RevisionWrites

/- Publication targets the retained slot of each changed declaration.
   The sparse slot used to find its replacement may be entirely different. -/
namespace No.TapeRevision
open Record RecordLimbs

private def copyAt (n : Nat) (dst : Nat → Nat) (sparse : Index Word)
    (data : Storage) (i : Nat) : Update :=
  let w := data.atSlot n (sparse.slot i)
  ⟨dst i,w.token,some w.digits⟩

-- Specification against the complete input. The physical walk below
-- carries only changed digits and delayed spellings.
def transfer (p : Plan) (n : Nat) (h : Snapshot) (xs : Edits) (i : Nat) : Update :=
  let staged := proposal p h xs
  let dst := (packed p h).slot
  if staged.slot i = 65535 then
    ⟨dst i,((xs.lookup i).map Word.token).getD "",none⟩
  else copyAt n dst staged (store staged) i

def changes (p : Plan) (n : Nat) (h : Snapshot) (xs : Edits) :=
  (numericIds p h xs ++ spellingIds p h xs).map (transfer p n h xs)

variable {p : Plan} {n i j : Nat} {old xs : Edits} {h : Snapshot} {w z : Word}

private theorem target (p n h xs i) :
    (transfer p n h xs i).slot = (packed p h).slot i := by
  unfold transfer
  dsimp only
  split <;> rfl

private theorem staged (h : Snapshot) (input : Complete p n xs)
    (hit : (proposal p h xs).read i = some w) :
    (store (proposal p h xs)).atSlot n ((proposal p h xs).slot i) = w := by
  rw [numeric,edits] at hit ⊢
  let ys := xs.filter (changed (packed p h).read)
  have sub : (ys.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map _
  have valid : Valid p.slots.length ys := ⟨input.valid.fits,
    fun _ mem => input.valid.inside _ (sub.subset mem), input.valid.unique.sublist sub⟩
  have sized : Uniform n ys := fun _ mem => input.sized _ (List.mem_filter.mp mem).1
  exact (valid.stored sized hit).2

private theorem numeric_transfer (prior : Session p n h) (input : Complete p n xs)
    (moved : i ∈ numericIds p h xs) :
    ∃ v, (packed p (some (written p h xs))).read i = some v ∧
      transfer p n h xs i = ⟨(packed p h).slot i,v.token,some v.digits⟩ := by
  obtain ⟨v,get,diff⟩ := (numericIds_iff h input).mp moved
  have read : (proposal p h xs).read i = some v := by
    rw [numeric,input.valid.lookup,get]
    simp [Option.filter, changed,diff]
  have present := bne_iff_ne.mp (List.mem_filter.mp moved).2
  have after : (packed p (some (written p h xs))).read = requested (packed p h).read xs :=
    (prior.prepared input).installed.2.1
  refine ⟨v,?_,?_⟩
  · simp [after,requested,get,diff]
  · simp only [transfer,if_neg present,copyAt,staged h input read]

private theorem spelling_slot (h : Snapshot) (input : Complete p n xs)
    (spelled : i ∈ spellingIds p h xs) : (proposal p h xs).slot i = 65535 := by
  obtain ⟨v,get,_,u,before,same,_⟩ := (spellingIds_iff h input).mp spelled
  apply (input.valid.proposal_slot h i).mp
  simp [numeric,input.valid.lookup,get,changed,contents,before,same,Option.filter]

private theorem token_transfer (prior : Session p n h) (input : Complete p n xs)
    (spelled : i ∈ spellingIds p h xs) :
    ∃ u v, (packed p h).read i = some u ∧
      (packed p (some (written p h xs))).read i = some v ∧ u.digits = v.digits ∧
      transfer p n h xs i = ⟨(packed p h).slot i,v.token,none⟩ := by
  obtain ⟨v,get,spelling,u,before,same,diff⟩ := (spellingIds_iff h input).mp spelled
  have after : (packed p (some (written p h xs))).read = requested (packed p h).read xs :=
    (prior.prepared input).installed.2.1
  refine ⟨u,v,before,?_,same,?_⟩
  · rw [after]
    simp only [requested,get]
    split
    · next eq =>
      exact False.elim (spelling ((empty_token _).mp eq.2))
    · rfl
  · simp only [transfer,if_pos (spelling_slot h input spelled),get,Option.map_some,Option.getD_some]


private theorem effect (prior : Session p n h) (input : Complete p n xs)
    (read : (packed p h).read i = some w)
    (writtenAt : (packed p (some (written p h xs))).read i = some z)
    (hit : i ∈ numericIds p h xs ++ spellingIds p h xs) :
    let e := transfer p n h xs i
    e.effect w = z ∧ ∀ ds ∈ e.digits, ds = z.digits := by
  rcases List.mem_append.mp hit with moved | spelled
  · obtain ⟨v,after,move⟩ := numeric_transfer prior input moved
    cases Option.some.inj (writtenAt.symm.trans after)
    simp [Update.effect, move]
  · obtain ⟨u,v,before,after,same,move⟩ := token_transfer prior input spelled
    cases Option.some.inj (read.symm.trans before)
    cases Option.some.inj (writtenAt.symm.trans after)
    simp [Update.effect,move,same]

private theorem same_word (prior : Session p n h) (input : Complete p n xs)
    (read : (packed p h).read i = some w)
    (none : i ∉ numericIds p h xs ++ spellingIds p h xs) :
    (packed p (some (written p h xs))).read i = some w := by
  simp only [List.mem_append,numericIds_iff_changed prior input,
    spellingIds_iff_changed prior input,not_or] at none
  have digits := Classical.byContradiction none.1
  have spelling := Classical.byContradiction fun diff => none.2 ⟨digits,diff⟩
  cases value : (packed p (some (written p h xs))).read i with
  | none => simp [contents,read,value] at digits
  | some v =>
    cases v; cases w
    simp [contents,read,value] at digits spelling
    simp [digits,spelling]

private theorem address (prior : Session p n (some old)) (input : Complete p n xs)
    (mem : i ∈ numericIds p (some old) xs ++ spellingIds p (some old) xs)
    (get : (packed p (some old)).read j = some w)
    (same : (transfer p n (some old) xs i).slot = (packed p (some old)).slot j) :
    i = j := by
  obtain ⟨v,_,atI,_⟩ := writable prior input mem
  rw [target] at same
  exact (prior.stored old rfl).valid.distinct atI get same

theorem in_range (prior : Session p n (some old)) (input : Complete p n xs) :
    ∀ e ∈ changes p n (some old) xs,
      Update.valid n (packed p (some old)).entries.size e := by
  intro e hit
  obtain ⟨id,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨before,after,left,right,fit⟩ := writable prior input mem
  have ok := prior.stored old rfl
  refine ⟨by rw [target]; exact (ok.valid.stored ok.sized left).1,?_⟩
  intro ds h
  exact ((effect prior input left right mem).2 ds h).symm ▸ fit

theorem disjoint (prior : Session p n (some old)) (input : Complete p n xs) :
    ((changes p n (some old) xs).map Update.slot).Nodup := by
  rw [changes,List.map_map,List.Nodup,List.pairwise_map]
  apply (writes_nodup _ input).imp_of_mem
  intro i j a b diff same
  obtain ⟨w,_,hit,_⟩ := writable prior input b
  exact diff (address prior input a hit (same.trans (target ..)))

theorem observed_at (prior : Session p n (some old)) (input : Complete p n xs)
    (get : (packed p (some old)).read i = some w) :
    let t := packed p (some old)
    let final := scatter n (store t) (changes p n (some old) xs)
    (packed p (some (written p (some old) xs))).read i = some (final.atSlot n (t.slot i)) := by
  intro t final
  have before := prior.stored old rfl
  obtain ⟨slot,stored⟩ := before.valid.stored before.sized get
  have size : (store t).Aligned n t.entries.size := aligned p.slots.length before.sized
  have valid := in_range prior input
  by_cases mem : i ∈ numericIds p (some old) xs ++ spellingIds p (some old) xs
  · obtain ⟨x,y,left,right,_⟩ := writable prior input mem
    have hit : transfer p n (some old) xs i ∈ changes p n (some old) xs :=
      List.mem_map_of_mem mem
    have set := written_at size valid (disjoint prior input) hit
    rw [target,show (store t).atSlot n (t.slot i) = w from stored,
        (effect prior input get right mem).1] at set
    rw [right]
    exact congrArg some set.symm
  · have untouched : t.slot i ∉ (changes p n (some old) xs).map Update.slot := by
      intro hit
      obtain ⟨e,move,eq⟩ := List.mem_map.mp hit
      obtain ⟨j,present,rfl⟩ := List.mem_map.mp move
      exact mem ((address prior input present get eq) ▸ present)
    have still := frame size valid slot untouched
    exact (same_word prior input get mem).trans (congrArg some (still.trans stored).symm)


-- No spare entries are left unspecified. Reachability of every live
-- slot lifts the per-source read law to equality of the entire arena.
theorem scatter_eq (prior : Session p n (some old)) (input : Complete p n xs) :
    let t := packed p (some old)
    let post := packed p (some (written p (some old) xs))
    post.slots = t.slots ∧ scatter n (store t) (changes p n (some old) xs) = store post := by
  intro t post
  have before := prior.stored old rfl
  have after := prior.installed input
  have same : post.slots = t.slots := (prior.prepared input).installed.1
  have size : post.entries.size = t.entries.size :=
    (Index.remap (width:=p.slots.length) old (fun i w =>
      (publish p.slots.length t.read (pending t.read xs) i).getD w)).2
  have alignedPost : (store post).Aligned n t.entries.size :=
    size ▸ aligned p.slots.length after.sized
  refine ⟨same,Storage.eq_of_slots (scatter_aligned (aligned p.slots.length before.sized))
    alignedPost ?_⟩
  intro k live
  obtain ⟨i,w,hit,slot⟩ := before.valid.dense live
  have atSlot : post.slot i = k := by rw [Index.slot,same]; exact slot
  have equal := (after.valid.stored after.sized (observed_at prior input hit)).2
  change (store post).atSlot n (post.slot i) = _ at equal
  rw [atSlot,show (packed p (some old)).slot i = k from slot] at equal
  exact equal.symm

theorem touches_iff (prior : Session p n (some old)) (input : Complete p n xs)
    (hit : (packed p (some old)).read i = some w) :
    touches (changes p n (some old) xs) ((packed p (some old)).slot i) ↔
      contents (packed p (some old)).read i ≠
        contents (packed p (some (written p (some old) xs))).read i := by
  rw [← numericIds_iff_changed prior input]
  constructor
  · rintro ⟨e,mem,same,num⟩
    obtain ⟨j,changed,rfl⟩ := List.mem_map.mp mem
    obtain rfl := address prior input changed hit same
    rcases List.mem_append.mp changed with numeric | spelled
    · exact numeric
    · obtain ⟨_,_,_,_,_,token⟩ := token_transfer prior input spelled
      rw [token] at num
      contradiction
  · intro changed
    obtain ⟨_,_,moved⟩ := numeric_transfer prior input changed
    refine ⟨_,List.mem_map_of_mem (List.mem_append_left _ changed),target ..,?_⟩
    rw [moved]; rfl

-- Copy replacements in declaration order. Then apply the saved
-- spelling changes in their original input order, without building
-- a second slot table or looking up an unchanged word.
def updates (p : Plan) (n : Nat) (m : Memory) (s : Overlay) :=
  (replacements p s.index).map (copyAt n m.slot s.index (store s.index)) ++
    s.deferred.reverse.map fun e => Update.mk (m.slot e.1) e.2 none

theorem updates_eq (h : Snapshot) (input : Complete p n xs) :
    updates p n (image (packed p h)) (overlay p h xs) = changes p n h xs := by
  rw [updates,changes,List.map_append,← deferred_ids p h xs,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i moved
    have present : (proposal p h xs).slot i ≠ 65535 :=
      bne_iff_ne.mp (List.mem_filter.mp moved).2
    simp only [transfer,if_neg present]
    rfl
  · apply List.map_congr_left
    intro e member
    have spelled : e.1 ∈ spellingIds p h xs := by
      rw [← deferred_ids]
      exact List.mem_map_of_mem member
    have absent := spelling_slot h input spelled
    obtain ⟨⟨i,w⟩,seen,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
    have read := at_slot input.valid.unique (List.mem_filter.mp seen).1
    change (proposal p h xs).slot i = 65535 at absent
    simp only [Function.comp_apply,origin,transfer,if_pos absent,read]
    rfl

def installOverlay (p : Plan) (n : Nat) (m : Memory) (s : Overlay) :=
  if m.1.isEmpty then image s.index
  else (m.1,scatter n m.2 (updates p n m s))

private theorem no_private (input : Complete p n xs)
    (blank : none ∉ p.slots) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons e es =>
    exact False.elim (blank (List.mem_of_getElem? ((input.coverage e.1).mp List.mem_cons_self)))

theorem install_eq (prior : Session p n h) (input : Complete p n xs) :
    installOverlay p n (image (packed p h)) (overlay p h xs) = image (packed p (some (written p h xs))) := by
  unfold installOverlay
  cases h with
  | none =>
    have whole : proposal p none xs = packed p (some xs) := by
      rw [numeric,edits,List.filter_eq_self.mpr]
      · rfl
      · intro e _
        simp [changed,contents,packed,Index.build,Index.read]
    rw [if_pos (show (image (packed p none)).1.isEmpty = true from rfl)]
    exact congrArg image whole
  | some old =>
    split
    · next blank =>
      have noVars : none ∉ p.slots := by
        have iff := prior.has_slots
        change (packed p (some old)).slots.isEmpty = true at blank
        simp [blank,history] at iff
        exact iff
      obtain rfl := no_private input noVars
      obtain rfl := no_private (prior.stored old rfl) noVars
      rfl
    · obtain ⟨slots,copied⟩ := scatter_eq prior input
      rw [updates_eq _ input]
      simp only [image,copied,slots]

def finishStorage (p : Plan) (m : Memory) (output : Option Overlay) (verify : Verify) :=
  match output with
  | none => m
  | some s =>
    let n := p.width/16
    let data := m.staged (image s.index) n
    if verify (body p n data) (view p n data)
    then installOverlay p n m s
    else m

theorem Session.finish_storage {source : String} (prior : Session p (p.width/16) h)
    (plan : TextRecord.decodePlan source = some p) (text : String) (verify : Verify) :
    finishStorage p (image (packed p h)) (attempt p h text).output verify =
      image (packed p (TapeRevision.step p (p.width/16) h (editsFor p text) verify)) := by
  rw [prior.attempt_eq plan]
  cases read : editsFor p text with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,Option.filter,prior.check_eq (prior.conditions plan read).1,
      TapeRevision.step,advance]
    split
    · next accepted =>
      simp only [finishStorage,staged_eq,accepted,Bool.true_and,
        show (overlay p h xs).index = proposal p h xs from rfl]
      split
      · rw [install_eq prior (edits_complete plan read)]
      · rfl
    · next failed => simp [finishStorage,failed]

-- State the maximal intervals in terms of before and after only.
-- Runs follow retained addresses, even when compact allocation and
-- declaration order disagree. A spelling-only write contributes no limb.
def changedSlot (p : Plan) (old post : Edits) (k : Nat) :=
  let before := packed p (some old)
  let after := packed p (some post)
  ∃ i, before.slot i = k ∧ contents before.read i ≠ contents after.read i

theorem write_intervals {a b} (pos : 0 < n)
    (prior : Session p n (some old)) (input : Complete p n xs) :
    Maximal (writesLimb n (updates p n (image (packed p (some old)))
        (overlay p (some old) xs))) a b ↔
      ∃ l r, a = l*n ∧ b = r*n ∧
        Maximal (changedSlot p old (written p (some old) xs)) l r := by
  have exactSet : touches (changes p n (some old) xs) =
      changedSlot p old (written p (some old) xs) := by
    funext k
    apply propext
    constructor
    · rintro ⟨e,mem,rfl,num⟩
      obtain ⟨i,live,rfl⟩ := List.mem_map.mp mem
      obtain ⟨w,_,present,_⟩ := writable prior input live
      rw [target]
      exact ⟨i,rfl,(touches_iff prior input present).mp
        ⟨_,List.mem_map_of_mem live,target ..,num⟩⟩
    · rintro ⟨i,rfl,changed⟩
      have live := (numericIds_iff_changed prior input i).mpr changed
      obtain ⟨_,_,present,_⟩ := writable prior input (List.mem_append_left _ live)
      exact (touches_iff prior input present).mpr changed
  rw [updates_eq _ input,intervals pos,exactSet]

#print axioms write_intervals
#print axioms in_range
#print axioms disjoint
#print axioms observed_at
#print axioms scatter_eq
#print axioms touches_iff
#print axioms updates_eq
#print axioms install_eq
#print axioms Session.finish_storage
end No.TapeRevision
