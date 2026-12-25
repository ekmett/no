import DistinctSupport

/- Numeric columns for the permutation projection in src/solver/cover.rs.
   Zero is the header. A row retains the original wire and its value. -/
namespace No.DynamicReplay.Cover
open Tally

abbrev Row := Nat × Nat

structure Valid (g : Group) : Prop where
  size : 1 ≤ g.size ∧ g.size ≤ 64
  arity : g.free.length + g.occupied.length = g.size
  wires : g.free.Nodup
  pins : g.occupied.Nodup
  inside : g.occupied ⊆ List.range' 1 g.size

structure Store where
  wires : List Nat
  groups : List Group

structure Ready (s : Store) : Prop where
  once : s.wires.Nodup
  active : ∀ i, i ∈ s.wires ↔ ∃ g ∈ s.groups, i ∈ g.free
  valid : ∀ g ∈ s.groups, Valid g

def Solves (gs : List Group) (v : Values) :=
  ∀ g ∈ gs, (g.occupied ++ g.free.map v).Perm (List.range' 1 g.size)

variable {s : Store} {g : Group} {gs : List Group} {v : Values} {rs : List Row}

private theorem perm_iff {xs ys : List Nat} (one : ys.Nodup) (sub : xs ⊆ ys) :
    xs.Perm ys ↔ ∀ x ∈ ys, xs.count x = 1 := by
  rw [List.perm_iff_count]
  constructor
  · intro eq x h
    rw [eq,one.count,if_pos h]
  · intro count x
    rw [one.count]
    split
    · exact count _ (by assumption)
    · exact List.count_eq_zero.mpr fun h => by have := sub h; contradiction

theorem Valid.partition (ok : Valid g) :
    (g.occupied ++ g.pending).Perm (List.range' 1 g.size) := by
  have sub : g.pending ⊆ List.range' 1 g.size := List.filter_sublist.subset
  apply (perm_iff (List.nodup_range' 1) (List.append_subset.mpr ⟨ok.inside,sub⟩)).mpr
  intro x mem
  have one : g.pending.Nodup := List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
  rw [List.count_append,ok.pins.count,one.count]
  by_cases h : x ∈ g.occupied <;> simp [Group.pending,h,mem]

theorem Valid.width (ok : Valid g) : g.pending.length = g.free.length := by
  have size := ok.partition.length_eq
  simp at size
  have := ok.arity
  omega

theorem Valid.solved (ok : Valid g) (v : Values) :
    (g.occupied ++ g.free.map v).Perm (List.range' 1 g.size) ↔
      (g.free.map v).Perm g.pending := by
  exact ⟨fun p => (List.perm_append_left_iff _).mp (p.trans ok.partition.symm),
    fun p => (p.append_left g.occupied).trans ok.partition⟩

-- Rank is the position in increasing order, independent of how a
-- caller listed the wires. The same calculation indexes missing values.
def rank (xs : List Nat) (x : Nat) := xs.countP (· < x)

private theorem increasing {xs : List Nat} {x y : Nat} (hit : x ∈ xs) (lt : x < y) :
    rank xs x < rank xs y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    have mono : rank xs x ≤ rank xs y := List.countP_mono_left (by
      intro i _; simp; omega)
    simp only [rank,List.countP_cons,decide_eq_true_eq] at *
    rcases List.mem_cons.mp hit with rfl|mem
    · simp [lt]; omega
    · specialize ih mem
      split <;> split <;> omega

theorem ranked {xs : List Nat} {x : Nat} (hit : x ∈ xs) : rank xs x < xs.length :=
  Nat.lt_of_lt_of_le (increasing hit (Nat.lt_succ_self _)) List.countP_le_length

theorem same_rank {xs : List Nat} {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) :
    rank xs x = rank xs y ↔ x = y := by
  constructor
  · intro eq
    rcases Nat.lt_trichotomy x y with h|h|h
    · exact (Nat.ne_of_lt (increasing hx h) eq).elim
    · exact h
    · exact (Nat.ne_of_lt (increasing hy h) eq.symm).elim
  · rintro rfl; rfl

private theorem position {xs : List Nat} (one : xs.Nodup) {j} (bound : j < xs.length) :
    ∃ x ∈ xs, rank xs x = j := by
  have ok : Distinct.Complete (fun _ => List.range xs.length) xs (rank xs) := by
    refine ⟨List.pairwise_map.mpr (one.imp_of_mem ?_),fun _ h => List.mem_range.mpr (ranked h)⟩
    exact fun l r ne same => ne ((same_rank l r).mp same)
  have full := (ok.hall (pool:=List.range xs.length) (fun _ _ _ h => h)).2 (by simp)
  exact List.mem_map.mp (full (List.mem_range.mpr bound))

def missing (g : Group) := (Tally.start 64 g).pending

def allowed (gs : List Group) (i : Nat) :=
  gs.foldr (fun g bits => if i ∈ g.free then bits &&& missing g else bits)
    (BitVec.allOnes 64)

def Legal (gs : List Group) (r : Row) :=
  ∀ g ∈ gs, r.1 ∈ g.free → r.2 ∈ g.pending

def Store.rows (s : Store) :=
  s.wires.flatMap fun i => (Distinct.values (allowed s.groups i)).map (i,·)

theorem missing_bit {x : Nat} (g : Group) (bound : x ∈ Distinct.slots) :
    has (missing g) x ↔ x ∈ g.pending := by
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp bound
  simpa [missing,hits] using
    ((start_ok 64 (fun _ => []) g) x (by omega) (by omega)).2

theorem eligible {i x : Nat} (bound : x ∈ Distinct.slots) :
    has (allowed gs i) x ↔ Legal gs (i,x) := by
  induction gs with
  | nil =>
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp bound
    simp only [allowed,List.foldr_nil,has,BitVec.getLsbD_allOnes]
    simp [Legal,show x-1 < 64 by omega]
  | cons g gs ih =>
    have bit := missing_bit g bound
    rw [allowed,List.foldr_cons]
    by_cases member : i ∈ g.free
    · rw [if_pos member,has,BitVec.getLsbD_and,Bool.and_eq_true]
      exact (and_comm.trans (and_congr bit ih)).trans (by simp [Legal,member])
    · simpa only [allowed,if_neg member,Legal,List.forall_mem_cons,member,false_implies,true_and]
        using ih

private theorem in_slots (ok : Valid g) : g.pending ⊆ Distinct.slots := by
  intro x mem
  have bounds := List.mem_range'_1.mp (List.mem_filter.mp mem).1
  have := ok.size
  exact List.mem_range'_1.mpr (by omega)

theorem mem_rows (ok : Ready s) (r : Row) :
    r ∈ s.rows ↔ r.1 ∈ s.wires ∧ Legal s.groups r := by
  obtain ⟨i,x⟩ := r
  simp only [Store.rows,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    Distinct.values,List.mem_filter]
  constructor
  · rintro ⟨_,wire,_,⟨bound,bit⟩,rfl,rfl⟩
    exact ⟨wire,(eligible bound).mp bit⟩
  · rintro ⟨wire,legal⟩
    obtain ⟨g,member,occurs⟩ := (ok.active i).mp wire
    have bound := in_slots (ok.valid g member) (legal _ member occurs)
    exact ⟨_,wire,x,⟨bound,(eligible bound).mpr legal⟩,rfl,rfl⟩

-- Rust computes the position inside a group by counting just the
-- missing bits below the chosen value, including across pin holes.
private theorem lower (k : Nat) :
    (1#64 <<< k) - 1#64 = ~~~(BitVec.allOnes 64 <<< k) := by
  rw [BitVec.not_eq_neg_add,BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.allOnes 64 = -1#64 by decide,BitVec.neg_mul,BitVec.neg_neg]

theorem rank_bits (bits : BitVec 64) (x : Nat) :
    (Distinct.values (bits &&& ((1#64 <<< (x-1)) - 1#64))).length =
      rank (Distinct.values bits) x := by
  rw [rank,Distinct.values,← List.countP_eq_length_filter,
    Distinct.values,List.countP_filter,lower]
  apply List.countP_congr
  intro y mem
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp mem
  simp only [has,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes]
  simp [show y-1 < 64 by omega]
  grind

theorem compressed (ok : Valid g) (x : Nat) :
    (Distinct.values (missing g &&& ((1#64 <<< (x-1)) - 1#64))).length = rank g.pending x := by
  have masks : (Distinct.values (missing g)).Perm g.pending := by
    have once : (Distinct.values (missing g)).Nodup :=
      List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
    have one : g.pending.Nodup :=
      List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
    rw [List.perm_iff_count]
    intro y
    rw [once.count,one.count]
    have same : y ∈ Distinct.values (missing g) ↔ y ∈ g.pending := by
      rw [Distinct.values,List.mem_filter]
      exact ⟨fun h => (missing_bit g h.1).mp h.2,
        fun h => ⟨in_slots ok h,(missing_bit g (in_slots ok h)).mpr h⟩⟩
    simp only [same]
  rw [rank_bits,rank,rank,masks.countP_eq]

def Once (rs : List Row) (base width : Nat) (cols : Row → List Nat) :=
  ∀ j < width, rs.countP (fun r => (cols r).contains (base+j)) = 1

def block (base : Nat) (xs : List Nat) (take : Row → Bool) (key : Row → Nat)
    (tail : Row → List Nat) (r : Row) :=
  if take r then (base + rank xs (key r)) :: tail r else tail r

-- A block has one numeric column for each possible key. Its rows
-- consume exactly those columns iff their keys permute the block.
private theorem block_iff {xs : List Nat} (one : xs.Nodup)
    {base n : Nat} {take : Row → Bool} {key : Row → Nat} {tail : Row → List Nat}
    (valid : ∀ r ∈ rs, take r → key r ∈ xs)
    (after : ∀ r ∈ rs, ∀ c ∈ tail r, base + xs.length ≤ c) :
    Once rs base (xs.length + n) (block base xs take key tail) ↔
      ((rs.filter take).map key).Perm xs ∧ Once rs (base + xs.length) n tail := by
  have sub : (rs.filter take).map key ⊆ xs := by
    intro k h
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    exact valid r (List.mem_filter.mp mem).1 (List.mem_filter.mp mem).2
  have first (x : Nat) (mem : x ∈ xs) :
      rs.countP (fun r => (block base xs take key tail r).contains (base + rank xs x)) =
      ((rs.filter take).map key).count x := by
    rw [List.count_eq_countP,List.countP_map,List.countP_filter]
    apply List.countP_congr
    intro r hr
    have outside : base + rank xs x ∉ tail r := by
      intro found
      have := after r hr _ found
      have := ranked mem
      omega
    by_cases chosen : take r
    · simp [block,chosen,outside,same_rank mem (valid r hr chosen),eq_comm (a:=x)]
    · simp [block,chosen,outside]
  have later (j : Nat) :
      rs.countP (fun r => (block base xs take key tail r).contains (base + (xs.length+j))) =
      rs.countP (fun r => (tail r).contains (base + xs.length + j)) := by
    apply List.countP_congr
    intro r hr
    by_cases chosen : take r
    · have ne : xs.length+j ≠ rank xs (key r) := by
        have := ranked (valid r hr chosen)
        omega
      simp [block,chosen,Nat.add_assoc,ne]
    · simp [block,chosen,Nat.add_assoc]
  rw [perm_iff one sub]
  constructor
  · intro all
    exact ⟨fun x mem => (first x mem).symm.trans (all _ (by have := ranked mem; omega)),
      fun j bound => (later j).symm.trans (all _ (by omega))⟩
  · rintro ⟨head,rest⟩ j bound
    by_cases low : j < xs.length
    · obtain ⟨x,mem,rfl⟩ := position one low
      exact (first x mem).trans (head x mem)
    · obtain ⟨k,rfl⟩ : ∃ k, j = xs.length+k := ⟨j-xs.length,by omega⟩
      exact (later k).trans (rest k (by omega))

def member (g : Group) (r : Row) := g.free.contains r.1

def groupWidth (gs : List Group) := (gs.map (fun g => g.free.length)).sum

def links (base : Nat) : List Group → Row → List Nat
  | [] => fun _ => []
  | g :: gs => block base g.pending (member g) Prod.snd (links (base + g.free.length) gs)

def Store.width (s : Store) := s.wires.length + groupWidth s.groups

def Store.columns (s : Store) :=
  block 1 s.wires (fun _ => true) Prod.fst (links (1+s.wires.length) s.groups)

def Exact (s : Store) (rs : List Row) :=
  rs ⊆ s.rows ∧ Once rs 1 s.width s.columns

private theorem later (gs : List Group) (base : Nat) (r : Row) :
    ∀ c ∈ links base gs r, base ≤ c := by
  induction gs generalizing base with
  | nil => simp [links]
  | cons g gs ih =>
    intro c mem
    have rest := ih (base + g.free.length) c
    simp only [links,block] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|h
      · omega
      · exact Nat.le_trans (Nat.le_add_right ..) (rest h)
    · exact Nat.le_trans (Nat.le_add_right ..) (rest mem)

private theorem links_iff (valid : ∀ g ∈ gs, Valid g) (legal : ∀ r ∈ rs, Legal gs r)
    (base : Nat) :
    Once rs base (groupWidth gs) (links base gs) ↔
      ∀ g ∈ gs, ((rs.filter (member g)).map Prod.snd).Perm g.pending := by
  induction gs generalizing base with
  | nil => simp [Once,groupWidth]
  | cons g gs ih =>
    have shape := valid g List.mem_cons_self
    have pin : g.pending.Nodup :=
      List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
    have keys : ∀ r ∈ rs, member g r → r.2 ∈ g.pending := by
      intro r hr yes
      exact legal r hr g List.mem_cons_self (List.contains_iff_mem.mp yes)
    have tail := ih (fun _ h => valid _ (List.mem_cons_of_mem _ h))
      (fun r hr q h => legal r hr q (List.mem_cons_of_mem _ h)) (base+g.free.length)
    rw [show groupWidth (g::gs) = g.free.length + groupWidth gs by simp [groupWidth],
      links,←shape.width,block_iff pin keys]
    · rw [shape.width,tail,List.forall_mem_cons]
    · exact fun r _ => later gs _ r

theorem exact_iff (ok : Ready s) :
    Exact s rs ↔ rs ⊆ s.rows ∧ (rs.map Prod.fst).Perm s.wires ∧
      ∀ g ∈ s.groups, ((rs.filter (member g)).map Prod.snd).Perm g.pending := by
  apply and_congr_right
  intro selected
  have legal := fun r h => (mem_rows ok r).mp (selected h)
  unfold Store.width Store.columns
  rw [block_iff (take:=fun _ => true) (key:=Prod.fst) ok.once
      (fun r h _ => (legal r h).1) (fun r _ => later s.groups _ r),
    links_iff ok.valid (fun r h => (legal r h).2)]
  rw [show rs.filter (fun _ => true) = rs from List.filter_eq_self.mpr (fun _ _ => rfl)]

private theorem bounded {r : Row} (valid : ∀ g ∈ gs, Valid g) (legal : Legal gs r)
    (base : Nat) : (links base gs r).Nodup ∧
      ∀ c ∈ links base gs r, c < base + groupWidth gs := by
  induction gs generalizing base with
  | nil => simp [links]
  | cons g gs ih =>
    let next := base + g.free.length
    have rest := ih (fun _ h => valid _ (List.mem_cons_of_mem _ h))
      (fun q h => legal q (List.mem_cons_of_mem _ h)) next
    rw [show groupWidth (g::gs) = g.free.length + groupWidth gs by simp [groupWidth],
      ←Nat.add_assoc,links,block]
    split
    · rename_i hit
      have key := legal g List.mem_cons_self (List.contains_iff_mem.mp hit)
      have limit := ranked key
      rw [(valid g List.mem_cons_self).width] at limit
      rw [List.nodup_cons,List.forall_mem_cons]
      refine ⟨⟨fun h => ?_,rest.1⟩,by omega,rest.2⟩
      have := later gs (base+g.free.length) r _ h
      omega
    · exact rest

theorem layout (ok : Ready s) {r : Row} (row : r ∈ s.rows) :
    (s.columns r).Nodup ∧ ∀ c ∈ s.columns r, 1 ≤ c ∧ c ≤ s.width := by
  obtain ⟨wire,legal⟩ := (mem_rows ok r).mp row
  have limit := ranked wire
  obtain ⟨distinct,upper⟩ := bounded ok.valid legal (1+s.wires.length)
  have lower := later s.groups (1+s.wires.length) r
  rw [Store.columns,block,if_pos rfl,List.nodup_cons,List.forall_mem_cons,Store.width]
  refine ⟨⟨fun h => ?_,distinct⟩,by omega,fun c h => ?_⟩
  · have := lower _ h
    omega
  · have := lower c h
    have := upper c h
    omega

-- Read each original wire once. A repeated occurrence in a different
-- group uses the same row, even if the input orders of the groups differ.
def Store.project (s : Store) (v : Values) := s.wires.map (fun i => (i,v i))

private theorem observe (ok : Ready s) (mem : g ∈ s.groups) (v : Values) :
    (((s.project v).filter (member g)).map Prod.snd).Perm (g.free.map v) := by
  have same : (s.wires.filter (fun i => g.free.contains i)).Perm g.free := by
    have one : (s.wires.filter (fun i => g.free.contains i)).Nodup :=
      ok.once.sublist List.filter_sublist
    rw [List.perm_iff_count]
    intro i
    rw [one.count,(ok.valid g mem).wires.count]
    have sub : i ∈ g.free → i ∈ s.wires := fun h => (ok.active i).mpr ⟨g,mem,h⟩
    simp [List.mem_filter,and_iff_right_of_imp sub]
  simpa [Store.project,List.filter_map,List.map_map,Function.comp_def,member] using same.map v

theorem project_iff (ok : Ready s) (v : Values) :
    Exact s (s.project v) ↔ Solves s.groups v := by
  rw [exact_iff ok]
  constructor
  · rintro ⟨_,_,groups⟩ g mem
    exact ((ok.valid g mem).solved v).mpr ((observe ok mem v).symm.trans (groups g mem))
  · intro solution
    have placed := fun g mem => ((ok.valid g mem).solved v).mp (solution g mem)
    refine ⟨?_,by simp [Store.project,List.map_map,Function.comp_def],?_⟩
    · intro r h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      apply (mem_rows ok _).mpr
      exact ⟨hi,fun g mem cell => (placed g mem).subset (List.mem_map_of_mem cell)⟩
    · exact fun g mem => (observe ok mem v).trans (placed g mem)

def replay (rs : List Row) (v : Values) : Values :=
  fun i => (rs.lookup i).getD (v i)

private theorem writes (one : (rs.map Prod.fst).Nodup) (v : Values) {r : Row}
    (mem : r ∈ rs) : replay rs v r.1 = r.2 := by
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    obtain ⟨i,x⟩ := a
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp one
    rcases List.mem_cons.mp mem with rfl|h
    · simp [replay]
    · have ne : r.1 ≠ i := fun eq => fresh (List.mem_map.mpr ⟨r,h,eq⟩)
      simpa [replay,List.lookup_cons,beq_eq_false_iff_ne.mpr ne] using ih rest h

theorem replay_ok (ok : Ready s) (hit : Exact s rs) (v : Values) :
    Solves s.groups (replay rs v) ∧
    rs.Perm (s.project (replay rs v)) ∧ ∀ i ∉ s.wires, replay rs v i = v i := by
  have cols := ((exact_iff ok).mp hit).2.1
  have one := cols.nodup_iff.mpr ok.once
  have reordered : rs.Perm (s.project (replay rs v)) := by
    have same := cols.map (fun i => (i,replay rs v i))
    rw [List.map_map,show rs.map ((fun i => (i,replay rs v i)) ∘ Prod.fst) = rs from
      (List.map_congr_left (g:=id) (fun _ h => by simp [writes one v h])).trans (List.map_id _)] at same
    exact same
  refine ⟨(project_iff ok _).mp ⟨fun _ h => hit.1 (reordered.symm.subset h),?_⟩,reordered,?_⟩
  · intro j h
    exact (reordered.countP_eq _).symm.trans (hit.2 j h)
  · intro i outside
    have none : rs.lookup i = none := by
      apply List.lookup_eq_none_iff.mpr
      intro r mem
      exact bne_iff_ne.mpr fun h => outside (cols.subset (h ▸ List.mem_map_of_mem mem))
    simp [replay,none]

-- For a negative answer any additional goals may share wires.
-- Refusal requires absence of a cover, not just a stopped traversal.
theorem reject (ok : Ready s) (absent : ¬∃ rs, Exact s rs) (rest : Values → Prop) :
    ¬∃ v, Solves s.groups v ∧ rest v := by
  rintro ⟨v,valid,_⟩
  exact absent ⟨_,(project_iff ok v).mpr valid⟩

-- A positive proposal composes with a solution to independent goals.
theorem combine (ok : Ready s) (hit : Exact s rs) {rest : Values → Prop}
    (independent : ∀ x y, (∀ i ∉ s.wires, y i = x i) → rest x → rest y)
    (prior : rest v) : Solves s.groups (replay rs v) ∧ rest (replay rs v) := by
  obtain ⟨solved,_,outside⟩ := replay_ok ok hit v
  exact ⟨solved,independent _ _ outside prior⟩

-- Check the actual returned (wire,value) pairs without relying on
-- solver path order. The independent comparison uses this predicate.
def Store.accept (s : Store) (rs : List Row) :=
  let candidates := s.rows
  rs.all candidates.contains &&
    (List.range s.width).all fun j => rs.countP (fun r => (s.columns r).contains (1+j)) == 1

theorem accept_iff (s : Store) (rs : List Row) : s.accept rs ↔ Exact s rs := by
  simp [Store.accept,Exact,Once,List.subset_def]

#print axioms Valid.partition
#print axioms mem_rows
#print axioms compressed
#print axioms layout
#print axioms exact_iff
#print axioms project_iff
#print axioms replay_ok
#print axioms reject
#print axioms combine
#print axioms accept_iff
end No.DynamicReplay.Cover
