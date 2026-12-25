import RankedRuns

/- Difference of two unions of closed integer intervals. Normalize
   each input once. Every subsequent step consumes an interval from
   at least one stream, including when a blocker splits its input. -/
namespace No.RankedRuns

private def initial (s b : Span) : List Span :=
  if s.low < b.low then [⟨s.low,b.low-1⟩] else []

private def sweep (rs bs rev : List Span) : List Span :=
  match rs,bs with
  | [],_ => rev.reverse
  | _,[] => rev.reverseAux rs
  | s::ss,b::bb =>
    if s.high < b.low then sweep ss (b::bb) (s::rev)
    else if b.high < s.low then sweep (s::ss) bb rev
    else
      let done := initial s b ++ rev
      if b.high < s.high then sweep (⟨b.high+1,s.high⟩::ss) bb done
      else sweep ss (b::bb) done
termination_by rs.length + bs.length
decreasing_by all_goals simp <;> omega

private theorem tail {s rs} (ok : Normal (s::rs)) : Normal rs :=
  ⟨(List.forall_mem_cons.mp ok.1).2,(List.pairwise_cons.mp ok.2).2⟩

private theorem past {s rs} (ok : Normal (s::rs)) {x} (mem : x ∈ values rs) :
    s.high+1 < x := by
  obtain ⟨t,known,inside⟩ := (mem_values rs x).mp mem
  exact Int.lt_of_lt_of_le ((List.pairwise_cons.mp ok.2).1 t known) inside.1

private theorem prepend {s rs} (good : s.low ≤ s.high) (ok : Normal rs)
    (gap : ∀ x ∈ values rs, s.high+1 < x) : Normal (s::rs) := by
  refine ⟨List.forall_mem_cons.mpr ⟨good,ok.1⟩,List.pairwise_cons.mpr ⟨?_,ok.2⟩⟩
  intro t mem
  exact gap _ ((mem_values ..).mpr ⟨t,mem,Int.le_refl _,ok.1 t mem⟩)

private theorem before {s b : Span} {rs} (ok : Normal rs)
    (gap : ∀ x ∈ values rs, b.low < x) : Normal (initial s b ++ rs) := by
  unfold initial
  split
  · exact prepend (by dsimp; omega) ok (by simpa using gap)
  · exact ok

private theorem first_part (s b : Span) (rs x) :
    x ∈ values (initial s b ++ rs) ↔ s.low ≤ x ∧ x < b.low ∨ x ∈ values rs := by
  rw [values,List.flatMap_append,List.mem_append]
  apply or_congr _ Iff.rfl
  unfold initial
  split <;> simp [Span.mem,Span.has] <;> omega

private theorem cons_mem (s : Span) (rs x) :
    x ∈ values (s::rs) ↔ s.low ≤ x ∧ x ≤ s.high ∨ x ∈ values rs := by
  simp [values,Span.mem,Span.has]

private theorem publish (s b rev out) :
    (initial s b ++ rev).reverse ++ out = rev.reverse ++ (initial s b ++ out) := by
  unfold initial
  split <;> simp

private theorem correct (rs bs rev : List Span) (good : Normal rs) (clean : Normal bs) :
    ∃ out, sweep rs bs rev = rev.reverse ++ out ∧ Normal out ∧
      ∀ x, x ∈ values out ↔ x ∈ values rs ∧ x ∉ values bs := by
  induction rs,bs,rev using sweep.induct with
  | case1 bs rev =>
    exact ⟨[],by simp [sweep],by simp [Normal],by simp [values]⟩
  | case2 rs rev nonempty =>
    exact ⟨rs,by cases rs <;> simp_all [sweep],good,by simp [values]⟩
  | case3 rev s ss b bb early ih =>
    obtain ⟨out,ran,normal,mem⟩ := ih (tail good) clean
    refine ⟨s::out,?_,prepend (good.1 _ List.mem_cons_self) normal ?_,?_⟩
    · rw [sweep,if_pos early,ran]
      simp
    · exact fun x h => past good ((mem x).mp h).1
    · intro x
      have hb := clean.1 _ List.mem_cons_self
      have later : x ∈ values bb → b.high+1 < x := past clean
      rw [cons_mem,mem,cons_mem,cons_mem]
      grind
  | case4 rev s ss b bb _ early ih =>
    obtain ⟨out,ran,normal,mem⟩ := ih good (tail clean)
    refine ⟨out,?_,normal,?_⟩
    · rw [sweep,if_neg (by assumption),if_pos early,ran]
    · intro x
      have hs := good.1 _ List.mem_cons_self
      have later : x ∈ values ss → s.high+1 < x := past good
      rw [mem,cons_mem,cons_mem]
      grind
  | case5 rev s ss b bb left right done split ih =>
    have next : Normal (⟨b.high+1,s.high⟩::ss) :=
      prepend split (tail good) (fun _ => past good)
    obtain ⟨out,ran,normal,mem⟩ := ih next (tail clean)
    refine ⟨initial s b ++ out,?_,before normal ?_,?_⟩
    · rw [sweep,if_neg left,if_neg right]
      exact (by simpa only [done,publish,if_pos split] using ran)
    · intro x h
      have hb := clean.1 _ List.mem_cons_self
      have later : x ∈ values ss → s.high+1 < x := past good
      have hit := (mem x).mp h
      rw [cons_mem] at hit
      dsimp at hit
      grind
    · intro x
      have hb := clean.1 _ List.mem_cons_self
      have later : x ∈ values ss → s.high+1 < x := past good
      have later' : x ∈ values bb → b.high+1 < x := past clean
      rw [first_part,mem,cons_mem,cons_mem,cons_mem]
      dsimp
      grind
  | case6 rev s ss b bb left right done split ih =>
    obtain ⟨out,ran,normal,mem⟩ := ih (tail good) clean
    refine ⟨initial s b ++ out,?_,before normal ?_,?_⟩
    · rw [sweep,if_neg left,if_neg right]
      exact (by simpa only [done,publish,if_neg split] using ran)
    · intro x h
      have := past good ((mem x).mp h).1
      omega
    · intro x
      have later' : x ∈ values bb → b.high+1 < x := past clean
      rw [first_part,mem,cons_mem,cons_mem]
      grind

def difference (rs bs : List Span) := sweep (merge rs) (merge bs) []

theorem difference_normal (rs bs) : Normal (difference rs bs) := by
  obtain ⟨out,eq,good,_⟩ := correct _ _ [] (normal rs) (normal bs)
  unfold difference
  simpa [eq] using good

theorem difference_mem (rs bs x) :
    x ∈ values (difference rs bs) ↔ x ∈ values rs ∧ x ∉ values bs := by
  obtain ⟨out,eq,_,hit⟩ := correct _ _ [] (normal rs) (normal bs)
  simp only [difference,eq,List.reverse_nil,List.nil_append,hit]
  rw [mem,mem,mem_values,mem_values]

-- The ascending list obtained by filtering is a specification. The
-- selector itself never expands either stream to its integer values.
theorem difference_values (rs bs) :
    values (difference rs bs) = (values (merge rs)).filter (fun x => !((values bs).contains x)) := by
  have left := (difference_normal rs bs).sorted
  have right := (sorted rs).filter (fun x => !((values bs).contains x))
  have nd {xs : List Int} (order : xs.Pairwise (· < ·)) : xs.Nodup :=
    order.imp (fun lt => Int.ne_of_lt lt)
  apply List.Perm.eq_of_sorted (fun _ _ _ _ h g => (Int.lt_asymm h g).elim) left right
  apply List.perm_iff_count.mpr
  intro x
  rw [List.Nodup.count (nd left),List.Nodup.count (nd right)]
  have same : x ∈ values (difference rs bs) ↔
      x ∈ (values (merge rs)).filter (fun t => !((values bs).contains t)) := by
    rw [difference_mem,List.mem_filter,mem]
    simp [mem_values]
  split <;> split <;> grind

theorem difference_select (rs bs i) :
    select (difference rs bs) i =
      ((values (merge rs)).filter (fun x => !((values bs).contains x)))[i]? := by
  rw [select_eq,difference_values]

def exclude (rs : List Span) (holes : List Int) :=
  difference rs (holes.map fun x => ⟨x,x⟩)

theorem exclude_normal (rs holes) : Normal (exclude rs holes) := difference_normal ..

theorem exclude_mem (rs holes x) :
    x ∈ values (exclude rs holes) ↔ (∃ s ∈ rs, s.has x) ∧ x ∉ holes := by
  have same : values (holes.map fun y => Span.mk y y) = holes := by
    induction holes with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,values,List.flatMap_cons]
      rw [values] at ih
      simp [ih,Span.values,Span.width,show y+1-y = 1 by omega,show List.range 1 = [0] by rfl]
  rw [exclude,difference_mem,same,mem_values]

-- Overlap, adjacency and blockers that cross more than one run.
#guard Id.run do
  let support := [Span.mk 5 9,⟨-4,2⟩,⟨8,14⟩,⟨20,18⟩]
  let cuts := [Span.mk 12 12,⟨0,0⟩,⟨-1,7⟩,⟨8,8⟩,⟨-10,-5⟩]
  return difference support cuts == [Span.mk (-4) (-2),⟨9,11⟩,⟨13,14⟩] &&
    difference support [⟨-4,14⟩] == [] && difference [] cuts == []

-- Repeated and out-of-range holes have no effect on rank boundaries.
#guard Id.run do
  let h : Nat := 2^240
  let rs := exclude [⟨-h,h⟩] [h,1,0,1,-h,h+1]
  return size rs == 2*h-3 && select rs 0 == some (1-h : Int) &&
    select rs (h-2) == some (-1) && select rs (h-1) == some 2 &&
    rank rs (h-1 : Int) == some (2*h-4) && (select rs (2*h-3)).isNone

#print axioms difference_normal
#print axioms difference_mem
#print axioms difference_values
#print axioms difference_select
#print axioms exclude_mem
end No.RankedRuns
