import QuadraticOrigin

/- Smallest magnitude of a multiplier over surviving integer ranks.
   A monotone piece can straddle zero or jump across a hole. Probe
   both ends of every piece with constant sign and direction. -/
namespace No.QuadraticMinimum
open RankedRuns QuadraticOrigin
open QuadraticProfiles (ranks turn turn_at side observe ranks_iff right)

def endpoints (n : Nat) (starts : List Nat) :=
  if n = 0 then [] else
  (Std.TreeSet.ofList ((n-1) :: (starts ++ starts.map (· - 1)))).toList

def positions (f : Form) (runs : List Span) :=
  endpoints (size runs) (ranks runs f.raw false)

def samples (f : Form) (runs : List Span) := (positions f runs).filterMap (select runs)

def minimum (f : Form) (runs : List Span) :=
  ((samples f runs).map fun x => (f.read x).natAbs).min?

variable {n i : Nat} {starts : List Nat}

private theorem endpoint (live : 0 < n) :
    i ∈ endpoints n starts ↔ i = n-1 ∨ i ∈ starts ∨ ∃ j ∈ starts, j-1 = i := by
  simp [endpoints,Nat.ne_of_gt live,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList]

-- Runs may start before a profile change (for instance at the turn).
-- A missing interior cut is all that is needed to walk to either end.
theorem bracket {α : Type} (view : Nat → α) (inside : i < n) (first : 0 ∈ starts)
    (same : ∀ j, j+1 < n → j+1 ∉ starts → view j = view (j+1)) :
    ∃ a ∈ endpoints n starts, ∃ b ∈ endpoints n starts,
      a ≤ i ∧ i ≤ b ∧ b < n ∧ view a = view b := by
  have live : 0 < n := by omega
  have before : ∃ a ∈ starts, a ≤ i ∧ view a = view i := by
    induction i with
    | zero => exact ⟨0,first,Nat.le_refl _,rfl⟩
    | succ i ih =>
      by_cases hit : i+1 ∈ starts
      · exact ⟨_,hit,Nat.le_refl _,rfl⟩
      obtain ⟨a,mem,le,eq⟩ := ih (by omega)
      exact ⟨a,mem,by omega,eq.trans (same i inside hit)⟩
  obtain ⟨a,mem,le,eq⟩ := before
  refine ⟨a,(endpoint live).mpr (.inr (.inl mem)),?_⟩
  have after (j d : Nat) (last : j+d+1 = n) :
      ∃ b ∈ endpoints n starts, j ≤ b ∧ b < n ∧ view j = view b := by
    induction d generalizing j with
    | zero => exact ⟨j,(endpoint live).mpr (.inl (by omega)),Nat.le_refl _,by omega,rfl⟩
    | succ d ih =>
      by_cases hit : j+1 ∈ starts
      · exact ⟨j,(endpoint live).mpr (.inr (.inr ⟨j+1,hit,rfl⟩)),Nat.le_refl _,by omega,rfl⟩
      obtain ⟨b,test,h,ok,agree⟩ := ih (j+1) (by omega)
      exact ⟨b,test,by omega,ok,(same j (by omega) hit).trans agree⟩
  obtain ⟨b,test,h,ok,agree⟩ := after i (n-i-1) (by omega)
  exact ⟨b,test,le,h,ok,eq.trans agree⟩

theorem magnitude {a x b : Int} (lo : min a b ≤ x) (hi : x ≤ max a b)
    (same : a < 0 ↔ b < 0) : a.natAbs ≤ x.natAbs ∨ b.natAbs ≤ x.natAbs := by
  omega

variable {runs : List Span} {f : Form} {m : Nat}

theorem order (f : Form) (runs : List Span) : (positions f runs).Pairwise (· < ·) := by
  unfold positions endpoints
  split
  · exact .nil
  exact Std.TreeSet.ordered_toList.imp fun lt => Nat.compare_eq_lt.mp lt

theorem positions_iff (normal : Normal runs) (f : Form) (i : Nat) :
    let cuts := ranks runs f.raw false
    i ∈ positions f runs ↔ i < size runs ∧
      (i+1 = size runs ∨ i ∈ cuts ∨ i+1 ∈ cuts) := by
  dsimp only [positions]
  by_cases live : 0 < size runs
  · have bound {j} (h : j ∈ ranks runs f.raw false) : j < size runs :=
      ((ranks_iff normal _ _ _).mp h).1
    rw [endpoint live]
    constructor
    · rintro (rfl|start|⟨j,start,rfl⟩)
      · exact ⟨by omega,.inl (by omega)⟩
      · exact ⟨bound start,.inr (.inl start)⟩
      · have := bound start
        cases j with
        | zero => exact ⟨live,.inr (.inl start)⟩
        | succ j => exact ⟨by omega,.inr (.inr start)⟩
    · rintro ⟨_,last|start|next⟩
      · exact .inl (by omega)
      · exact .inr (.inl start)
      · exact .inr (.inr ⟨_,next,rfl⟩)
  · simp [endpoints,show size runs = 0 by omega]

theorem legal {x : Int} (hit : x ∈ samples f runs) : x ∈ values runs := by
  obtain ⟨_,_,sel⟩ := List.mem_filterMap.mp hit
  rw [select_eq] at sel
  exact List.mem_of_getElem? sel

theorem sampled (f : Form) (normal : Normal runs) {x : Int} (inside : x ∈ values runs) :
    ∃ y ∈ samples f runs, (f.read y).natAbs ≤ (f.read x).natAbs := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inside
  have rank : i < size runs := by rwa [← length]
  let sign := RunProfiles.atRank runs (observe f.raw false)
  let view := fun j => (decide (turn runs f.raw ≤ j), sign j)
  have first : 0 ∈ ranks runs f.raw false :=
    (ranks_iff normal _ _ _).mpr ⟨by omega,.inl rfl⟩
  have same (j : Nat) (next : j+1 < size runs) (absent : j+1 ∉ ranks runs f.raw false) :
      view j = view (j+1) := by
    have miss : j+1 ≠ turn runs f.raw ∧ sign j = sign (j+1) := by
      refine ⟨fun hit => absent ((ranks_iff normal _ _ _).mpr ⟨next,.inr (.inl hit)⟩),?_⟩
      exact Classical.byContradiction fun diff =>
        absent ((ranks_iff normal _ _ _).mpr ⟨next,.inr (.inr diff)⟩)
    exact Prod.ext (decide_eq_decide.mpr (by omega)) miss.2
  obtain ⟨a,start,b,stop,l,r,live,eq⟩ := bracket view rank first same
  have hb : b < (values runs).length := by rwa [length]
  have ha : a < (values runs).length := by omega
  have branch : right f.raw (values runs)[a] = right f.raw (values runs)[b] := by
    rw [Bool.eq_iff_iff,turn_at normal _ ha,turn_at normal _ hb]
    exact decide_eq_decide.mp (congrArg Prod.fst eq)
  have signs : (f.read (values runs)[a] < 0 ↔ f.read (values runs)[b] < 0) := by
    have z : sign a = sign b := congrArg Prod.snd eq
    simpa [sign,RunProfiles.atRank,select_eq,ha,hb,observe,CellProfiles.shape,raw_eval] using z
  obtain ⟨lo,hi⟩ := side (RunEnvelope.sorted_at normal h l) (RunEnvelope.sorted_at normal hb r) branch
  simp only [raw_eval] at lo hi
  rcases magnitude lo hi signs with left|last
  · exact ⟨_,List.mem_filterMap.mpr ⟨a,start,by rw [select_eq,List.getElem?_eq_getElem ha]⟩,left⟩
  · exact ⟨_,List.mem_filterMap.mpr ⟨b,stop,by rw [select_eq,List.getElem?_eq_getElem hb]⟩,last⟩

theorem minimum_ok (normal : Normal runs) (hit : minimum f runs = some m)
    {x : Int} (mem : x ∈ values runs) : m ≤ (f.read x).natAbs := by
  obtain ⟨y,test,le⟩ := sampled f normal mem
  exact Nat.le_trans ((List.min?_eq_some_iff.mp hit).2 _ (List.mem_map_of_mem test)) le

theorem attained (hit : minimum f runs = some m) :
    ∃ x ∈ values runs, (f.read x).natAbs = m := by
  obtain ⟨x,test,eq⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp hit).1
  exact ⟨x,legal test,eq⟩

-- The exhaustive list occurs only on the specification side.
theorem minimum_eq (normal : Normal runs) (f : Form) :
    minimum f runs = ((values runs).map fun x => (f.read x).natAbs).min? := by
  cases hit : minimum f runs with
  | none =>
    rw [eq_comm,List.min?_eq_none_iff,List.map_eq_nil_iff,List.eq_nil_iff_forall_not_mem]
    intro x mem
    have empty := List.map_eq_nil_iff.mp (List.min?_eq_none_iff.mp hit)
    obtain ⟨_,seen,_⟩ := sampled f normal mem
    simp [empty] at seen
  | some m =>
    rw [eq_comm,List.min?_eq_some_iff]
    refine ⟨List.mem_map.mpr (attained hit),?_⟩
    intro y mem
    obtain ⟨_,legal,rfl⟩ := List.mem_map.mp mem
    exact minimum_ok normal hit legal

theorem empty_iff (normal : Normal runs) (f : Form) :
    minimum f runs = none ↔ size runs = 0 := by
  rw [minimum_eq normal,List.min?_eq_none_iff,List.map_eq_nil_iff,← length,
    List.length_eq_zero_iff]

theorem zero_iff (normal : Normal runs) (f : Form) :
    minimum f runs = some 0 ↔ ∃ x ∈ values runs, f.read x = 0 := by
  rw [minimum_eq normal,List.min?_eq_some_iff]
  simp [List.mem_map]

def zeroPositions (f : Form) (rs : List Span) :=
  (positions f rs).filter fun i => (select rs i).any fun x => f.read x == 0

theorem zeroPositions_iff {i} : i ∈ zeroPositions f runs ↔
    i ∈ positions f runs ∧ ∃ x, select runs i = some x ∧ f.read x = 0 := by
  rw [zeroPositions,List.mem_filter]
  cases select runs i <;> simp

theorem zeroPositions_order (f : Form) (rs : List Span) :
    (zeroPositions f rs).Pairwise (· < ·) := (order f rs).filter _

private theorem count {xs ys : List Nat} (unique : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have present := sub List.mem_cons_self
    have pos := List.length_pos_of_mem present
    have h := ih (ys:=ys.erase i) rest (by
      intro j mem
      exact (List.mem_erase_of_ne (fun (eq : j = i) => fresh (eq ▸ mem))).mpr
        (sub (List.mem_cons_of_mem _ mem)))
    rw [List.length_erase_of_mem present] at h
    rw [List.length_cons]
    omega

private theorem flat (normal : Normal runs) (p : SpanRows.Poly)
    (a : p.y = 0) (b : p.x = 0) {j} (cut : j ∈ ranks runs p false) : j = 0 := by
  obtain ⟨live,h|h|change⟩ := (ranks_iff normal _ _ _).mp cut
  · exact h
  · simpa [QuadraticProfiles.turn,a] using h
  · have now : j < (values runs).length := by rwa [length]
    have prev : j-1 < (values runs).length := by omega
    simp [RunProfiles.atRank,select_eq,now,prev,observe,SpanCheck.eval,QuadraticBounds.term,a,b] at change

-- Even a constant-zero form posts at most the first and last ranks.
theorem zeroPositions_length (normal : Normal runs) (f : Form) :
    (zeroPositions f runs).length ≤ 2 := by
  have nd : (zeroPositions f runs).Nodup := (zeroPositions_order ..).imp Nat.ne_of_lt
  by_cases active : f.raw.y ≠ 0 ∨ f.raw.x ≠ 0
  · let xs := QuadraticBounds.roots f.raw.y f.raw.x f.raw.bias 0
    have sub : zeroPositions f runs ⊆ xs.filterMap (rank runs) := by
      intro i hit
      obtain ⟨_,x,read,zero⟩ := zeroPositions_iff.mp hit
      refine List.mem_filterMap.mpr ⟨x,?_,(normal.rank_iff x i).mpr read⟩
      rw [←raw_eval] at zero
      exact (QuadraticBounds.roots_iff active _ _ _).mpr
        (by simpa [SpanCheck.eval,Int.add_comm] using zero)
    exact Nat.le_trans (count nd sub) (Nat.le_trans (List.length_filterMap_le ..)
      (QuadraticBounds.roots_length ..))
  · apply Nat.le_trans (count (ys := [0,size runs-1]) nd ?_) (Nat.le_refl 2)
    intro i hit
    have first {j} (h : j ∈ ranks runs f.raw false) := flat normal f.raw (by omega) (by omega) h
    obtain ⟨_,last|cut|next⟩ := (positions_iff normal f _).mp (zeroPositions_iff.mp hit).1
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by omega))
    · simp [first cut]
    · have := first next
      omega

private theorem separated (f : Form) (active : f.raw.y ≠ 0 ∨ f.raw.x ≠ 0)
    {a b : Int} (lt : a < b) (half : right f.raw a = right f.raw b) :
    f.read a ≠ f.read b := by
  intro eq
  have sec := QuadraticProfiles.secant f.raw a b
  rw [raw_eval,raw_eval,eq,Int.sub_self,Int.mul_zero] at sec
  have opposite := (Int.mul_eq_zero.mp sec.symm).resolve_left (by omega)
  have vanish : QuadraticProfiles.derivative f.raw a = 0 := by
    by_cases flat : f.raw.y = 0
    · simp [QuadraticProfiles.derivative,flat] at opposite ⊢
      omega
    by_cases pos : 0 < f.raw.y <;> simp [right,flat,pos] at half <;> omega
  unfold QuadraticProfiles.derivative at opposite vanish
  have diff : 2*f.raw.y*(b-a) = 0 := by rw [Int.mul_sub]; omega
  have flat := (Int.mul_eq_zero.mp diff).resolve_right (by omega)
  rw [flat,Int.zero_mul] at vanish
  omega

private theorem uncut (normal : Normal runs) {i : Nat} {a b : Int}
    (lo : select runs i = some a) (hi : select runs (i+1) = some b)
    (miss : i+1 ∉ ranks runs f.raw false) :
    right f.raw a = right f.raw b ∧ (f.read a < 0 ↔ f.read b < 0) := by
  have step : i+1 < size runs := by
    rw [← length]
    rw [select_eq] at hi
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have steady : i+1 ≠ QuadraticProfiles.turn runs f.raw :=
    fun eq => miss ((ranks_iff normal _ _ _).mpr ⟨step,.inr (.inl eq)⟩)
  have same : RunProfiles.atRank runs (observe f.raw false) i =
      RunProfiles.atRank runs (observe f.raw false) (i+1) :=
    Classical.byContradiction fun neq => miss ((ranks_iff normal _ _ _).mpr ⟨step,.inr (.inr neq)⟩)
  constructor
  · rw [select_eq] at lo hi
    obtain ⟨ha,rfl⟩ := List.getElem?_eq_some_iff.mp lo
    obtain ⟨hb,rfl⟩ := List.getElem?_eq_some_iff.mp hi
    rw [Bool.eq_iff_iff,turn_at normal _ ha,turn_at normal _ hb]
    omega
  · simpa [RunProfiles.atRank,lo,hi,observe,CellProfiles.shape,raw_eval] using same

-- A zero strictly inside one piece would be between two nonnegative
-- neighbors. One would also have to vanish, contradicting strictness.
theorem zeroPositions_exact (normal : Normal runs) (active : f.raw.y ≠ 0 ∨ f.raw.x ≠ 0) (i) :
    i ∈ zeroPositions f runs ↔ ∃ x, select runs i = some x ∧ f.read x = 0 := by
  rw [zeroPositions_iff]
  refine ⟨And.right,fun found => ⟨?_,found⟩⟩
  obtain ⟨x,read,zero⟩ := found
  rw [select_eq] at read
  obtain ⟨live,eq⟩ := List.getElem?_eq_some_iff.mp read
  apply (positions_iff normal f i).mpr
  have legal : i < size runs := by rwa [←length]
  refine ⟨legal,?_⟩
  cases i with
  | zero => exact .inr (.inl ((ranks_iff normal _ _ _).mpr ⟨legal,.inl rfl⟩))
  | succ i =>
    apply Classical.byContradiction
    intro nope
    obtain ⟨last,left,right⟩ := show i+1+1 ≠ size runs ∧ i+1 ∉ ranks runs f.raw false ∧
        i+1+1 ∉ ranks runs f.raw false by simpa only [not_or] using nope
    have u : i < (values runs).length := by omega
    have v : i+1+1 < (values runs).length := by rw [length]; omega
    have source : select runs (i+1) = some x := (select_eq ..).trans read
    have start : select runs i = some (values runs)[i] := by rw [select_eq,List.getElem?_eq_getElem u]
    have stop : select runs (i+1+1) = some (values runs)[i+1+1] := by
      rw [select_eq,List.getElem?_eq_getElem v]
    obtain ⟨same,sign⟩ := uncut normal start source left
    obtain ⟨also,sgn⟩ := uncut normal source stop right
    have lt := List.pairwise_iff_getElem.mp normal.sorted
    have a : (values runs)[i] < x := eq ▸ lt i _ u live (Nat.lt_succ_self _)
    have b : x < (values runs)[i+1+1] := eq ▸ lt _ _ live v (Nat.lt_succ_self _)
    have ne := separated f active a same
    have notEqual := separated f active b also
    have lo := (side (Int.le_of_lt a) (Int.le_of_lt b) (same.trans also)).1
    simp only [raw_eval] at lo
    omega

-- Two separated roots, a repeated root, and a whole zero interval.
#guard zeroPositions ⟨⟨0,1,-4⟩,0,0⟩ [⟨-5,-1⟩,⟨1,3⟩] == [3,6]
#guard zeroPositions ⟨⟨0,1,0⟩,0,0⟩ [⟨-3,3⟩] == [3]
#guard zeroPositions ⟨⟨0,0,0⟩,0,0⟩ [⟨-3,3⟩] == [0,6]

#print axioms zeroPositions_length
#print axioms zeroPositions_exact

-- Before a sign flip, before a turn over a hole, and at the final rank.
#guard minimum ⟨⟨0,1,-8⟩,0,0⟩ [⟨-10,-1⟩] == some 1
#guard minimum ⟨⟨0,1,0⟩,0,1⟩ [⟨-8,-1⟩,⟨2,8⟩] == some 2
#guard minimum ⟨⟨-1,0,0⟩,2^270,1⟩ [⟨0,2^270⟩] == some 1

#print axioms order
#print axioms positions_iff
#print axioms minimum_eq
#print axioms minimum_ok
#print axioms attained
#print axioms empty_iff
#print axioms zero_iff

end No.QuadraticMinimum
