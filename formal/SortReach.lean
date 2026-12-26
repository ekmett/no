import Grouped

/- Reflexive reachability of public sort indices. We expand each reachable
   source once and charge one visit per occurrence in its adjacency list. -/
namespace No.SortReach
set_option autoImplicit false

abbrev Arc := Nat × Nat

inductive Reaches (arcs : List Arc) (start : Nat) : Nat → Prop
  | refl : Reaches arcs start start
  | step {i j} : Reaches arcs start i → (i,j) ∈ arcs → Reaches arcs start j

structure Closure (arcs : List Arc) (start : Nat) where
  seen : Std.HashSet Nat
  visits : Nat
  exact : ∀ j, j ∈ seen ↔ Reaches arcs start j
  work : visits ≤ arcs.length

private structure State where
  seen : Std.HashSet Nat
  todo : List Nat
  left : Nat

private def push (s : State) (a : Arc) : State :=
  let (known,seen) := s.seen.containsThenInsert a.2
  ⟨seen, if known then s.todo else a.2 :: s.todo, s.left - 1⟩

private def drive (adj : Nat → List Arc) : Nat → State → State
  | 0,s => s
  | fuel+1,s =>
    match s.todo with
    | [] => s
    | x::xs => drive adj fuel ((adj x).foldl push {s with todo := xs})

-- The list of expanded vertices exists only in the proof. Marking a
-- destination before pushing it keeps the pending and expanded parts disjoint.
private structure Partition (done : List Nat) (s : State) : Prop where
  unique : s.todo.Nodup
  apart : ∀ j ∈ s.todo, j ∉ done
  mem : ∀ j, j ∈ s.seen ↔ j ∈ s.todo ∨ j ∈ done

variable {done : List Nat} {s : State} {arcs : List Arc} {start : Nat}

private theorem Partition.push (h : Partition done s) (a : Arc) :
    Partition done (SortReach.push s a) := by
  simp only [SortReach.push,Std.HashSet.containsThenInsert_fst,
    Std.HashSet.containsThenInsert_snd]
  split <;> rename_i old <;> simp only [Std.HashSet.contains_iff_mem,h.mem] at old
  · refine ⟨h.unique,h.apart,fun j => ?_⟩
    rw [Std.HashSet.mem_insert,beq_iff_eq,h.mem]
    exact or_iff_right_of_imp (fun eq => eq ▸ old)
  · refine ⟨List.nodup_cons.mpr ⟨fun hit => old (.inl hit),h.unique⟩,?_,fun j => ?_⟩
    · intro j hit
      rcases List.mem_cons.mp hit with rfl|prior
      · exact fun mem => old (.inr mem)
      · exact h.apart j prior
    · simp only [Std.HashSet.mem_insert,beq_iff_eq,h.mem,List.mem_cons,or_assoc,
        eq_comm (a:=a.2)]

private theorem scan (h : Partition done s) (row : List Arc) :
    let t := row.foldl push s
    Partition done t ∧ t.left = s.left - row.length ∧
    t.todo.length ≤ s.todo.length + row.length ∧
    ∀ j, j ∈ t.seen ↔ j ∈ s.seen ∨ j ∈ row.map Prod.snd := by
  induction row generalizing s with
  | nil => simpa using h
  | cons a row ih =>
    obtain ⟨part,cost,size,mem⟩ := ih (h.push a)
    rw [List.foldl_cons]
    refine ⟨part,?_,?_,fun j => ?_⟩
    · rw [cost,List.length_cons]
      simp [push,Nat.sub_sub,Nat.add_comm]
    · have one : (push s a).todo.length ≤ s.todo.length + 1 := by
        simp only [push]
        split <;> simp
      rw [List.length_cons]
      omega
    · rw [mem]
      simp only [push,Std.HashSet.containsThenInsert_snd,Std.HashSet.mem_insert,
        beq_iff_eq,List.map_cons,List.mem_cons,eq_comm (a:=a.2),or_assoc,or_left_comm]

private def remaining (arcs : List Arc) (done : List Nat) :=
  (arcs.filter fun a => !done.contains a.1).length

private theorem debit {x : Nat} (fresh : x ∉ done) (arcs : List Arc) :
    remaining arcs done = remaining arcs (x::done) +
      (arcs.filter fun a => a.1 == x).length := by
  induction arcs with
  | nil => rfl
  | cons a arcs ih =>
    unfold remaining at ih ⊢
    by_cases eq : a.1 = x
    · simp [eq,fresh] at ih ⊢
      omega
    · simp [List.filter_cons,eq] at ih ⊢
      split
      · exact ih
      · simp only [List.length_cons]; omega

private structure Valid (arcs : List Arc) (start : Nat) (done : List Nat) (s : State) : Prop
    extends Partition done s where
  seed : start ∈ s.seen
  sound : ∀ j ∈ s.seen, Reaches arcs start j
  closed : ∀ i ∈ done, ∀ j, (i,j) ∈ arcs → j ∈ s.seen
  credit : s.left = remaining arcs done

private theorem Valid.advance {x : Nat} {xs : List Nat}
    (h : Valid arcs start done s) (head : s.todo = x::xs) (row : List Arc)
    (eq : row = arcs.filter fun a => a.1 == x) :
    let t := row.foldl push {s with todo := xs}
    Valid arcs start (x::done) t ∧ t.todo.length + t.left < s.todo.length + s.left := by
  obtain ⟨miss,nd⟩ := List.nodup_cons.mp (head ▸ h.unique : (x::xs).Nodup)
  have hx : x ∈ s.todo := head ▸ List.mem_cons_self
  have split : Partition (x::done) {s with todo := xs} := by
    refine ⟨nd,fun j hj => ?_,fun j => ?_⟩
    · intro mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact miss hj
      · exact h.apart _ (head ▸ List.mem_cons_of_mem _ hj) old
    · simp only [h.mem,head,List.mem_cons,or_assoc,or_left_comm]
  obtain ⟨part,cost,size,mem⟩ := scan split row
  have debitRow : s.left = remaining arcs (x::done) + row.length := by
    rw [h.credit,eq]; exact debit (h.apart x hx) arcs
  have edge : ∀ j, j ∈ row.map Prod.snd ↔ (x,j) ∈ arcs := by
    intro j
    simp [eq,List.mem_map,List.mem_filter]
  dsimp only at cost size mem ⊢
  refine ⟨⟨part,(mem _).mpr (.inl h.seed),?_,?_,by omega⟩,?_⟩
  · intro j hit
    rcases (mem j).mp hit with old|new
    · exact h.sound j old
    · exact .step (h.sound x ((h.mem x).mpr (.inl hx))) ((edge j).mp new)
  · intro i hi j arc
    apply (mem j).mpr
    rcases List.mem_cons.mp hi with rfl|old
    · exact .inr ((edge j).mpr arc)
    · exact .inl (h.closed _ old j arc)
  · rw [head,List.length_cons]
    omega

private theorem Valid.finish (h : Valid arcs start done s) (empty : s.todo = []) :
    ∀ j, j ∈ s.seen ↔ Reaches arcs start j := by
  intro j
  refine ⟨h.sound j,fun path => ?_⟩
  induction path with
  | refl => exact h.seed
  | step _ edge ih =>
    exact h.closed _ (((h.mem _).mp ih).resolve_left (by simp [empty])) _ edge

-- Each pop spends one unit of vertex fuel. Each new pending entry
-- replaces at least one unit of arc credit, even for parallel edges.
private theorem complete (adj : Nat → List Arc)
    (row : ∀ i, adj i = arcs.filter fun a => a.1 == i)
    (fuel : Nat) (h : Valid arcs start done s) (fit : s.todo.length + s.left ≤ fuel) :
    ∀ j, j ∈ (drive adj fuel s).seen ↔ Reaches arcs start j := by
  induction fuel generalizing done s with
  | zero =>
    rw [drive]
    exact h.finish (List.length_eq_zero_iff.mp (by omega))
  | succ n ih =>
    rw [drive]
    cases head : s.todo with
    | nil => exact h.finish head
    | cons x xs =>
      obtain ⟨next,lt⟩ := h.advance head (adj x) (row x)
      exact ih next (by omega)

private def initial (start limit : Nat) : State :=
  ⟨({} : Std.HashSet Nat).insert start,[start],limit⟩

private theorem initial_valid (arcs : List Arc) (start : Nat) :
    Valid arcs start [] (initial start arcs.length) := by
  refine ⟨⟨by simp [initial],by simp,?_⟩,by simp [initial],?_,by simp,?_⟩
  · simp [initial,Std.HashSet.mem_insert,eq_comm (a:=start)]
  · intro j hj
    have eq : start = j := by simpa [initial,Std.HashSet.mem_insert] using hj
    exact eq ▸ Reaches.refl
  · simp [initial,remaining,List.filter_eq_self.mpr]

def close (arcs : List Arc) (start : Nat) : Closure arcs start :=
  let table := arcs.groupByKey Prod.fst
  let adj := fun i => table[i]?.getD []
  let limit := arcs.length
  let out := drive adj (limit+1) (initial start limit)
  ⟨out.seen,limit - out.left,
    complete adj (Grouped.lookup Prod.fst arcs) (limit+1)
      (initial_valid arcs start) (by simp [initial,limit,Nat.add_comm]),Nat.sub_le _ _⟩

#print axioms close
end No.SortReach
