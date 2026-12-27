import LFRelativeSelect
import LFExactSearch

/- Pending choices need not store a proof. Their invariant partitions
   the original columns between selected rows and the remaining board.
   When a search finishes negatively, no pending board has a cover. -/
namespace No.LFRelative.ExactCover
set_option autoImplicit false

variable {n k : Nat} {r : Row} {rows : List Row} {b : Board}

private theorem viewed (n k : Nat) (rows : List Row) :
    options n k rows = (FreshFrontier.collect [] (candidates n k rows)).map Prod.snd := by
  have empty (x : List Nat) : x ∈ (∅ : Std.HashSet (List Nat)) ↔ x ∈ ([] : List (List Nat)) := by simp
  rw [options,(FreshFrontier.collectWith_eq empty _).1]

private theorem candidate {keys : List Nat} : (keys,r) ∈ candidates n k rows ↔
    r ∈ rows ∧ k ∈ r.cols n ∧ keys = r.cols n := by
  simp [candidates,List.mem_filterMap]
  grind

private theorem member (hit : r ∈ options n k rows) : r ∈ rows := by
  rw [viewed] at hit
  obtain ⟨⟨keys,x⟩,mem,rfl⟩ := List.mem_map.mp hit
  exact (candidate.mp (FreshFrontier.sub _ _ mem)).1

-- Every suppressed row has an earlier representative removing
-- exactly its columns. The actual ordinal need not be the same.
private theorem covers_pivot (inRow : r ∈ rows) (contains : k ∈ r.cols n) :
    ∃ q ∈ options n k rows, q.cols n = r.cols n := by
  rw [viewed]
  have seen : r.cols n ∈ (FreshFrontier.collect [] (candidates n k rows)).map Prod.fst :=
    FreshFrontier.mem_iff.mpr ⟨List.mem_map.mpr ⟨(r.cols n,r),
      candidate.mpr ⟨inRow,contains,rfl⟩,rfl⟩,by simp⟩
  obtain ⟨⟨keys,q⟩,mem,eq⟩ := List.mem_map.mp seen
  have same := (candidate.mp (FreshFrontier.sub _ _ mem)).2.2
  exact ⟨q,List.mem_map.mpr ⟨_,mem,rfl⟩,same.symm.trans eq⟩

private theorem partition {cols keys : List Nat} (nd : cols.Nodup)
    (once : keys.Nodup) (sub : keys ⊆ cols) :
    (keys ++ cols.filter (fun j => decide (j ∉ keys))).Perm cols := by
  have keep : (cols.filter (fun j => decide (j ∉ keys))).Nodup :=
    List.filter_sublist.nodup nd
  rw [List.perm_iff_count]
  intro i
  rw [List.count_append,once.count,keep.count,nd.count]
  by_cases mem : i ∈ keys
  · simp [mem,sub mem]
  · simp [mem]

-- In an exact cover every selected row is individually usable.
private theorem usable {cols : List Nat} {xs : List Row} (nd : cols.Nodup)
    (perm : (xs.flatMap (Row.cols n)).Perm cols) (hit : r ∈ xs) :
    (r.cols n).Nodup ∧ r.cols n ⊆ cols := by
  have good := perm.symm.nodup nd
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem hit
  simp only [List.flatMap_append,List.flatMap_cons] at good perm
  refine ⟨(List.nodup_append.mp (List.nodup_append.mp good).2.1).1,?_⟩
  exact fun _ h => perm.subset
    (List.mem_append_right _ (List.mem_append_left _ h))

-- Selection can reorder rows. Track an actual completing multiset
-- which passes the terminal test in every order, including the rows
-- already picked. A replay may distinguish equal-column alternatives.
private def Feasible (n : Nat) (b : Board) (test : Option Replay) :=
  ∃ xs, Covers n b.cols b.rows xs ∧
    ∀ ys, ys.Perm (xs ++ b.picked) → test.all (fun r => r.accept ys)

private def alternatives (test : Option Replay) (n k : Nat) (rows : List Row) :=
  if test.isSome then (candidates n k rows).map Prod.snd else options n k rows

variable {test : Option Replay}

private theorem available (hit : r ∈ alternatives test n k rows) : r ∈ rows := by
  cases test with
  | none => exact member hit
  | some =>
    obtain ⟨⟨_,_⟩,mem,rfl⟩ := List.mem_map.mp hit
    exact (candidate.mp mem).1

private structure Good (n : Nat) (cols : List Nat) (all : List Row) (b : Board) : Prop where
  distinct : b.cols.Nodup
  choices : ∀ r ∈ b.rows, r ∈ all ∧ (r.cols n).Nodup ∧ r.cols n ⊆ b.cols
  marked : b.picked ⊆ all
  exactOnce : (b.picked.flatMap (Row.cols n) ++ b.cols).Perm cols

variable {cols : List Nat} {all : List Row}

private theorem Good.take (h : Good n cols all b) (mem : r ∈ b.rows) :
    Good n cols all (b.take n r) := by
  obtain ⟨legal,noDup,inside⟩ := h.choices r mem
  simp only [Board.take,remove_eq]
  constructor
  · exact List.filter_sublist.nodup h.distinct
  · intro q hit
    obtain ⟨atQ,clear⟩ := List.mem_filter.mp hit
    obtain ⟨old,fresh,fits⟩ := h.choices q atQ
    exact ⟨old,fresh,fun i hi => List.mem_filter.mpr
      ⟨fits hi,decide_eq_true (of_decide_eq_true clear i hi)⟩⟩
  · rintro q hq
    rcases List.mem_cons.mp hq with rfl|old
    · exact legal
    · exact h.marked old
  · rw [List.flatMap_cons]
    have step := partition h.distinct noDup inside
    exact ((List.perm_append_comm (l₁:=r.cols n)
      (l₂:=b.picked.flatMap (Row.cols n))).append_right _).trans (by
        rw [List.append_assoc]
        exact (step.append_left _).trans h.exactOnce)

private theorem init_good (n : Nat) (ps : Ports) :
    Good n (List.range (n+ps.length)) (matrix ps) (initial n ps) := by
  refine ⟨List.nodup_range,fun _ hit => (clean_mem n).mp hit,?_,List.Perm.refl _⟩
  exact List.nil_subset _

-- A solution must use the chosen column. After moving the row that
-- supplies it to the front, all remaining rows survive the deletion.
private theorem choose (h : Good n cols all b) (yes : Feasible n b test) (hk : k ∈ b.cols) :
    ∃ q ∈ alternatives test n k b.rows, Feasible n (b.take n q) test := by
  obtain ⟨xs,⟨subset,perm⟩,passes⟩ := yes
  obtain ⟨r,mem,has⟩ := List.mem_flatMap.mp (perm.mem_iff.mpr hk)
  have pick : ∃ q ∈ alternatives test n k b.rows,
      q.cols n = r.cols n ∧ (test.isSome → q = r) := by
    cases test with
    | some _ =>
      exact ⟨r,List.mem_map.mpr ⟨_,candidate.mpr ⟨subset mem,has,rfl⟩,rfl⟩,rfl,fun _ => rfl⟩
    | none =>
      obtain ⟨q,hit,same⟩ := covers_pivot (subset mem) has
      exact ⟨q,hit,same,by simp⟩
  obtain ⟨q,hit,same,retained⟩ := pick
  obtain ⟨_,once,sub⟩ := h.choices r (subset mem)
  obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
  have first : (r.cols n ++ (before ++ after).flatMap (Row.cols n)).Perm b.cols := by
    simp only [List.flatMap_append,List.flatMap_cons] at perm ⊢
    rw [← List.append_assoc] at perm ⊢
    exact (List.perm_append_comm.append_right _).trans perm
  refine ⟨q,hit,before ++ after,?_,?_⟩
  · simp only [Covers,Board.take,remove_eq,same]
    constructor
    · intro x hx
      have part : x ∈ before ++ r::after := by
        rcases List.mem_append.mp hx with l|z
        · exact List.mem_append_left _ l
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ z)
      refine List.mem_filter.mpr ⟨subset part,decide_eq_true ?_⟩
      intro j hj clash
      have disjoint := (List.nodup_append.mp (first.symm.nodup h.distinct)).2.2
      exact disjoint _ clash _ (List.mem_flatMap.mpr ⟨x,hx,hj⟩) rfl
    · exact (List.perm_append_left_iff _).mp
        (first.trans (partition h.distinct once sub).symm)
  intro ys order
  cases test with
  | none => rfl
  | some replay =>
    cases retained rfl
    apply passes
    change ys.Perm (before ++ after ++ r::b.picked) at order
    rw [List.append_assoc] at order ⊢
    exact order.trans (List.Perm.append_left before List.perm_middle)

private theorem init_possible {ps : Ports} {xs : List Row}
    (full : Covers n (List.range (n+ps.length)) (matrix ps) xs)
    (passes : ∀ ys, ys.Perm xs → test.all (fun r => r.accept ys)) :
    Feasible n (initial n ps) test := by
  obtain ⟨part,perm⟩ := full
  refine ⟨xs,⟨fun _ h => (clean_mem n).mpr ⟨part h,usable List.nodup_range perm h⟩,perm⟩,?_⟩
  simpa [initial] using passes

private def Ready (n : Nat) (cols : List Nat) (all : List Row) : Task → Prop
  | .split s => Good n cols all s
  | .choose s xs => Good n cols all s ∧ xs ⊆ s.rows

private def Possible (n : Nat) (test : Option Replay) : Task → Prop
  | .split s => Feasible n s test
  | .choose s xs => ∃ r ∈ xs, Feasible n (s.take n r) test

private theorem advance_ok (test : Option Replay) {t : Task} (h : Ready n cols all t) :
    match advance n t test with
    | .done xs => Covers n cols all xs
    | .next ts => (∀ j ∈ ts, Ready n cols all j) ∧
        (Possible n test t → ∃ j ∈ ts, Possible n test j) := by
  cases t with
  | split b =>
    change Good n cols all b at h
    by_cases eq : b.cols = []
    · rw [advance,if_pos (by simp [eq])]
      by_cases checked : test.all (fun r => r.accept b.picked)
      · rw [if_pos checked]
        exact ⟨h.marked,by simpa only [eq,List.append_nil] using h.exactOnce⟩
      · rw [if_neg checked]
        refine ⟨by simp,?_⟩
        rintro ⟨xs,cover,allOk⟩
        have empty := cover.2
        rw [eq] at empty
        cases xs with
        | cons => simp [Row.cols] at empty
        | nil => exact False.elim (checked (allOk b.picked (.refl _)))
    · rw [advance,if_neg (by simp [eq])]
      simp only [List.mem_singleton,forall_eq,exists_eq_left,Ready,Possible]
      exact ⟨⟨h,fun _ hit => available (test:=test) (k:=pivot n b.cols b.rows) (n:=n) hit⟩,fun yes => choose h yes (pivot_mem n eq _)⟩
  | choose b xs =>
    obtain ⟨good,subset⟩ := (show Good n cols all b ∧ xs ⊆ b.rows from h)
    cases xs with
    | nil => simp [advance,Possible]
    | cons r rs =>
      have next := good.take (subset List.mem_cons_self)
      have tail : rs ⊆ b.rows := fun _ h => subset (List.mem_cons_of_mem _ h)
      cases rs <;> simp [advance,Possible,Ready,next,good,tail]

private theorem walk_ok {steps fuel ts out left} (test : Option Replay)
    (ready : ∀ t ∈ ts, Ready n cols all t)
    (hit : walk n steps fuel ts test = some (out,left)) :
    left ≤ fuel ∧ match out with
      | some xs => Covers n cols all xs
      | none => ∀ t ∈ ts, ¬ Possible n test t := by
  induction steps generalizing fuel ts with
  | zero =>
    cases ts with
    | nil => cases hit; simp
    | cons => contradiction
  | succ steps ih =>
    cases ts with
    | nil => cases hit; simp
    | cons t ts =>
      simp only [walk] at hit
      split at hit <;> try contradiction
      obtain ⟨first,later⟩ := List.forall_mem_cons.mp ready
      have valid := advance_ok test first
      cases eq : advance n t test with
      | done xs =>
        rw [eq] at valid hit
        cases hit
        exact ⟨Nat.sub_le ..,valid⟩
      | next new =>
        rw [eq] at valid hit
        obtain ⟨safe,keep⟩ := valid
        obtain ⟨bound,result⟩ := ih (List.forall_mem_append.mpr ⟨safe,later⟩) hit
        refine ⟨Nat.le_trans bound (Nat.sub_le ..),?_⟩
        cases out with
        | some => exact result
        | none =>
          obtain ⟨no,tail⟩ := List.forall_mem_append.mp result
          refine List.forall_mem_cons.mpr ⟨fun possible => ?_,tail⟩
          obtain ⟨j,mem,yes⟩ := keep possible
          exact no j mem yes

private theorem start_ok {ps : Ports} {steps fuel out left}
    (hit : walk n steps fuel [.split (initial n ps)] test = some (out,left)) :
    left ≤ fuel ∧ match out with
      | some xs => Covers n (List.range (n+ps.length)) (matrix ps) xs
      | none => ∀ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs →
          ¬∀ ys, ys.Perm xs → test.all (fun r => r.accept ys) := by
  have init : ∀ t ∈ [Task.split (initial n ps)],
      Ready n (List.range (n+ps.length)) (matrix ps) t :=
    List.forall_mem_singleton.mpr (init_good n ps)
  obtain ⟨bound,result⟩ := walk_ok test init hit
  refine ⟨bound,?_⟩
  cases out with
  | some => exact result
  | none => exact fun _ yes passes => result _ List.mem_cons_self (init_possible yes passes)

theorem branch_ok {ps : Ports} {fuel out left}
    (hit : tryBranch n ps fuel = some (out,left)) :
    left ≤ fuel ∧ match out with
      | some xs => Covers n (List.range (n+ps.length)) (matrix ps) xs
      | none => ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs := by
  obtain ⟨bound,result⟩ := start_ok (test:=none) (steps:=fuel) hit
  refine ⟨bound,?_⟩
  cases out with
  | some => exact result
  | none => rintro ⟨xs,yes⟩; exact result xs yes (by simp)

-- If every cover is accepted, no extra scheduling or replay
-- hypothesis is needed to exclude a completed negative answer.
theorem replay_ok {ps : Ports} {steps fuel out left} (r : Replay)
    (accept : ∀ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs → r.accept xs)
    (hit : walk n steps fuel [.split (initial n ps)] (some r) = some (out,left)) :
    left ≤ fuel ∧ match out with
      | some xs => Covers n (List.range (n+ps.length)) (matrix ps) xs
      | none => ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs := by
  obtain ⟨bound,result⟩ := start_ok hit
  refine ⟨bound,?_⟩
  cases out with
  | some => exact result
  | none =>
    rintro ⟨xs,yes⟩
    apply result xs yes
    intro ys perm
    exact accept ys ⟨fun _ m => yes.1 (perm.subset m),
      (perm.flatMap_right (Row.cols n)).trans yes.2⟩

theorem initial_includes {ps : Ports} {xs : List Row}
    (full : Covers n (List.range (n+ps.length)) (matrix ps) xs) :
    xs ⊆ (initial n ps).rows := by
  exact fun _ h => (clean_mem n).mpr ⟨full.1 h,usable List.nodup_range full.2 h⟩

-- Additional row filters may use facts about the source problem.
-- The caller must show that *every* complete cover survives.
theorem replay_subset {ps : Ports} {steps fuel out left} (r : Replay)
    (rows : List Row) (sub : rows ⊆ (initial n ps).rows)
    (keep : ∀ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs → xs ⊆ rows)
    (accept : ∀ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs → r.accept xs)
    (hit : walk n steps fuel [.split {initial n ps with rows}] (some r) = some (out,left)) :
    left ≤ fuel ∧ match out with
      | some xs => Covers n (List.range (n+ps.length)) (matrix ps) xs
      | none => ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs := by
  have old := init_good n ps
  have ready : ∀ t ∈ [Task.split {initial n ps with rows}],
      Ready n (List.range (n+ps.length)) (matrix ps) t :=
    List.forall_mem_singleton.mpr
      ⟨old.distinct,fun q h => old.choices q (sub h),old.marked,old.exactOnce⟩
  obtain ⟨bound,result⟩ := walk_ok (some r) ready hit
  refine ⟨bound,?_⟩
  cases out with
  | some => exact result
  | none =>
    rintro ⟨xs,yes⟩
    apply result _ List.mem_cons_self
    refine ⟨xs,⟨keep xs yes,yes.2⟩,?_⟩
    intro ys perm
    change ys.Perm (xs ++ []) at perm
    rw [List.append_nil] at perm
    exact accept ys ⟨fun _ m => yes.1 (perm.subset m),
      (perm.flatMap_right (Row.cols n)).trans yes.2⟩

#print axioms replay_ok

variable {layout : Select.Layout} {base fuel : Nat} {p : Select.Pick}

def Correct (branch : BranchSearch) : Prop :=
  ∀ {n ps fuel out left}, inside n ps = true →
    branch n ps fuel = some (out,left) →
    left ≤ fuel ∧ match out with
      | some xs => Covers n (List.range (n+ps.length)) (matrix ps) xs
      | none => ¬ ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs

theorem correct : Correct tryBranch := by
  intro n ps fuel out left _ hit
  cases out <;> exact branch_ok hit

variable {branch : BranchSearch} (contract : Correct branch)
include contract in
private theorem found_at (hit : searchWith branch n layout base fuel = .found p) :
    ∃ (i : Nat) (ps : Ports) (rs : List (List Nat)), p.branch = base+i ∧ layout[i]? = some ps ∧
      Select.selected ps p.choices = some rs ∧ rs.flatten.Perm (List.range n) := by
  induction layout generalizing base fuel with
  | nil => contradiction
  | cons ps bs ih =>
    simp only [searchWith] at hit
    split at hit <;> try contradiction
    rename_i guard
    split at hit <;> try contradiction
    · rename_i xs left done
      cases hit
      have range : ∀ r ∈ ps, ∀ xs ∈ r, ∀ i ∈ xs, i < n := by
        simpa [inside,List.all_eq_true] using (Bool.and_eq_true_iff.mp guard).2
      obtain ⟨rs,chosen,used⟩ := recover_ok range (contract (Bool.and_eq_true_iff.mp guard).2 done).2
      exact ⟨0,ps,rs,rfl,rfl,chosen,used⟩
    · obtain ⟨i,ps,rs,index,slot,pick,used⟩ := ih hit
      exact ⟨i+1,ps,rs,by omega,slot,pick,used⟩

include contract in
private theorem missed (hit : searchWith branch n layout base fuel = .absent) :
    ¬ ∃ p, Select.Valid n layout p := by
  induction layout generalizing base fuel with
  | nil => simp [Select.Valid]
  | cons ps bs ih =>
    simp only [searchWith] at hit
    split at hit <;> try contradiction
    rename_i guard
    split at hit <;> try contradiction
    rename_i left done
    rintro ⟨⟨_|i,js⟩,ports,rs,atPort,choice,used⟩
    · cases atPort
      exact (contract (Bool.and_eq_true_iff.mp guard).2 done).2 (cover_of_valid choice used)
    · exact ih hit ⟨⟨i,js⟩,ports,rs,atPort,choice,used⟩

include contract in
theorem soundWith (hit : searchWith branch n layout 0 fuel = .found p) : Select.Valid n layout p := by
  obtain ⟨i,ps,rs,idx,slot,picked,used⟩ := found_at contract (base:=0) hit
  exact ⟨ps,rs,by rwa [idx,Nat.zero_add],picked,used⟩

include contract in
theorem absentWith (hit : searchWith branch n layout 0 fuel = .absent) :
    ¬ ∃ p, Select.Valid n layout p := missed contract (base:=0) hit

theorem sound (hit : solve n layout fuel = .found p) : Select.Valid n layout p :=
  soundWith correct hit

theorem absent (hit : solve n layout fuel = .absent) :
    ¬ ∃ p, Select.Valid n layout p := absentWith correct hit

theorem complete (finished : solve n layout fuel ≠ .exhausted) :
    (∃ p, solve n layout fuel = .found p) ↔ ∃ p, Select.Valid n layout p := by
  constructor
  · rintro ⟨p,hit⟩; exact ⟨p,sound hit⟩
  · intro yes
    cases hit : solve n layout fuel with
    | absent => exact False.elim (absent hit yes)
    | exhausted => contradiction
    | found p => exact ⟨p,rfl⟩

#print axioms branch_ok
#print axioms correct
#print axioms soundWith
#print axioms absentWith
#print axioms sound
#print axioms absent
#print axioms complete
-- Every address in an emitted branch is a genuine linear position.
-- The range guard therefore cannot fail on a compiled layout.
theorem inside_of_build {b : Select.Tape} (ok : Select.build n layout = some b)
    {ps : Ports} (source : ps ∈ layout) : inside n ps = true := by
  simp only [inside,List.all_eq_true,decide_eq_true_eq]
  intro port hp reads hr x hx
  have mem : reads ∈ layout.flatten.flatten :=
    List.mem_flatten.mpr ⟨port,List.mem_flatten.mpr ⟨ps,source,hp⟩,hr⟩
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  apply Select.below ok (reads,Select.first layout+i) _ x hx
  rw [Select.events,List.mk_mem_zipIdx_iff_le_and_getElem?_sub,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right ..,hit⟩

-- Completed searches follow the very same pending tasks under an
-- increased allowance. The entire increase is returned unspent.
theorem walk_more {steps ts out left} (extra : Nat)
    (hit : walk n steps fuel ts = some (out,left)) :
    walk n (steps+extra) (fuel+extra) ts = some (out,left+extra) := by
  induction steps generalizing fuel ts with
  | zero =>
    cases ts with
    | nil => cases hit; rw [walk]
    | cons => contradiction
  | succ steps ih =>
    cases ts with
    | nil => cases hit; rw [walk]
    | cons t ts =>
      simp only [walk] at hit
      split at hit <;> try contradiction
      rename_i enough
      rw [Nat.succ_add,walk]
      simp only [if_pos (Nat.le_trans enough (Nat.le_add_right fuel extra)),Nat.sub_add_comm enough]
      cases eq : advance n t with
      | done xs => rw [eq] at hit; cases hit; rfl
      | next tasks => rw [eq] at hit; exact ih hit

theorem branch_more {ps : Ports} {out left} (extra : Nat)
    (hit : tryBranch n ps fuel = some (out,left)) :
    tryBranch n ps (fuel+extra) = some (out,left+extra) :=
  walk_more (steps:=fuel) extra hit

private theorem search_more (extra : Nat) (done : search n layout base fuel ≠ .exhausted) :
    search n layout base (fuel+extra) = search n layout base fuel := by
  induction layout generalizing fuel base with
  | nil => rfl
  | cons ps bs ih =>
    simp only [search,searchWith] at done ⊢
    split at done <;> try contradiction
    rename_i pass
    obtain ⟨fits,active⟩ := Bool.and_eq_true_iff.mp pass
    have paid : setup n ps ≤ fuel := of_decide_eq_true fits
    have more := Nat.le_trans paid (Nat.le_add_right fuel extra)
    rw [if_pos pass,if_pos (Bool.and_eq_true_iff.mpr ⟨decide_eq_true more,active⟩),
      Nat.sub_add_comm paid]
    split at done <;> try contradiction
    · rename_i xs left hit
      rw [branch_more extra hit]
    · rename_i left hit
      rw [branch_more extra hit]
      exact ih done

theorem monotone {larger : Nat} (le : fuel ≤ larger)
    (done : solve n layout fuel ≠ .exhausted) :
    solve n layout larger = solve n layout fuel := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
  exact search_more extra done

-- No returned tuple bypasses the terminal check, including when all
-- ports have empty read sets. Each successful replay pays its own cost.
theorem replayed {n steps fuel left : Nat} {ts : List Task} {xs : List Row} {r : Replay}
    (hit : walk n steps fuel ts (some r) = some (some xs,left)) :
    r.accept xs ∧ left + r.cost ≤ fuel := by
  induction steps generalizing ts fuel with
  | zero => cases ts <;> simp [walk] at hit
  | succ steps ih =>
    cases ts with
    | nil => simp [walk] at hit
    | cons t ts =>
      simp only [walk] at hit
      split at hit
      · rename_i room
        cases action : advance n t (some r) with
        | next todo =>
          rw [action] at hit
          have rest := ih hit
          exact ⟨rest.1, by omega⟩
        | done found =>
          rw [action] at hit
          cases Option.some.inj hit
          cases t with
          | choose b rows =>
            cases rows <;> simp [advance] at action
            split at action <;> contradiction
          | split b =>
            by_cases empty : b.cols.isEmpty
            · simp [advance,empty] at action
              split at action <;> try contradiction
              cases action
              simp [Replay.charge,empty] at room ⊢
              exact ⟨by assumption,by omega⟩
            · simp [advance,empty] at action
      · contradiction

-- The port column occurs once in an exact cover. Sorting the chosen
-- rows by port therefore removes every scheduling difference, while
-- retaining the alternative ordinal even when two rows read alike.
private theorem one_port {xs : List Row} (unique : (xs.flatMap (Row.cols n)).Nodup)
    {a b : Row} (left : a ∈ xs) (right : b ∈ xs) (eq : a.port = b.port) : a = b := by
  induction xs with
  | nil => contradiction
  | cons r xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at unique
    have apart (s : Row) (mem : s ∈ xs) (same : r.port = s.port) : False :=
      unique.2.2 _ (List.mem_cons_self (a:=n+r.port))
        _ (List.mem_flatMap.mpr ⟨s,mem,show n+s.port ∈ s.cols n from List.mem_cons_self⟩)
        (by rw [same])
    rcases List.mem_cons.mp left with rfl|inL <;> rcases List.mem_cons.mp right with rfl|inR
    · rfl
    · exact False.elim (apart _ inR eq)
    · exact False.elim (apart _ inL eq.symm)
    exact ih unique.2.1 inL inR

theorem Covers.recover_perm {ps : Ports} {xs ys : List Row}
    (yes : Covers n (List.range (n+ps.length)) (matrix ps) xs) (perm : ys.Perm xs) :
    recover ys = recover xs := by
  let order := fun a b : Row => decide (a.port ≤ b.port)
  have sorted (zs : List Row) :
      (zs.mergeSort order).Pairwise (fun a b => a.port ≤ b.port) :=
    (List.sorted_mergeSort (le:=order) (by simp [order]; intros; omega)
      (by simp [order]; intros; omega) zs).imp (by simp [order])
  have same : ys.mergeSort order = xs.mergeSort order := by
    apply List.Perm.eq_of_sorted _ (sorted ys) (sorted xs)
      ((List.mergeSort_perm ..).trans (perm.trans (List.mergeSort_perm ..).symm))
    intro a b left right ab ba
    exact one_port (yes.2.symm.nodup List.nodup_range)
      (perm.subset (List.mem_mergeSort.mp left)) (List.mem_mergeSort.mp right)
      (Nat.le_antisymm ab ba)
  exact congrArg (List.map Row.choice) same

theorem replay_found {ps : Ports} {steps left : Nat} {xs : List Row} {r : Replay}
    (hit : walk n steps fuel [.split (initial n ps)] (some r) = some (some xs,left)) :
    Covers n (List.range (n+ps.length)) (matrix ps) xs ∧
    r.accept xs ∧ left + r.cost ≤ fuel :=
  ⟨(start_ok hit).2,replayed hit⟩

-- A bounded walk either exhausts its resources, finds a genuinely
-- accepted cover, or excludes every accepting recovered tuple.
theorem replay_complete {ps : Ports} {steps charge : Nat} (accept : List Nat → Bool)
    (finished : walk n steps fuel [.split (initial n ps)]
      (some ⟨charge,fun rows => accept (recover rows)⟩) ≠ none) :
    (∃ xs left, walk n steps fuel [.split (initial n ps)]
      (some ⟨charge,fun rows => accept (recover rows)⟩) = some (some xs,left)) ↔
    ∃ xs, Covers n (List.range (n+ps.length)) (matrix ps) xs ∧ accept (recover xs) := by
  constructor
  · rintro ⟨xs,left,hit⟩
    have ok := replay_found hit
    exact ⟨xs,ok.1,ok.2.1⟩
  · rintro ⟨xs,yes,checked⟩
    obtain ⟨⟨out,left⟩,hit⟩ := Option.ne_none_iff_exists'.mp finished
    cases out with
    | some ys => exact ⟨ys,left,hit⟩
    | none =>
      apply False.elim
      apply (start_ok hit).2 xs yes
      intro ys perm
      change accept (recover ys) = true
      rwa [yes.recover_perm perm]

#print axioms Covers.recover_perm
#print axioms replay_found
#print axioms replay_complete
#print axioms replayed
#print axioms inside_of_build
#print axioms walk_more
#print axioms branch_more
#print axioms monotone
end No.LFRelative.ExactCover
