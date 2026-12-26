import PathShortening

/- A word must work for every pair. Run it on the tuple of distinct
   input constructors. A repeated tuple permits removing a loop for
   all samples at once. The compiler never constructs this graph. -/
namespace No.ObservationHorizon
open UnitFlow (Edge)
open PathTape (Path)
set_option autoImplicit false

section Finite
variable {α : Type} [BEq α] [LawfulBEq α] {pool : List α} {s t : α}

private theorem index (member : s ∈ pool) : pool[pool.idxOf s]? = some s := by
  induction pool with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl|here
    · simp
    by_cases eq : x = s
    · simp [eq]
    simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,ih here]

private theorem unique (left : s ∈ pool) (right : t ∈ pool)
    (same : pool.idxOf s = pool.idxOf t) : s = t := by
  have a := index left
  rw [same,index right] at a
  exact (Option.some.inj a).symm

-- Number a closed finite set of states and reuse the positive path
-- bound. A sublist of actions may have different length and syntax.
theorem shorten (step : α → Nat → α) (start : s ∈ pool)
    {xs : List Nat} (ne : xs ≠ [])
    (closed : ∀ q ∈ pool, ∀ a ∈ xs, step q a ∈ pool) :
    ∃ ys, ys.Sublist xs ∧ ys ≠ [] ∧ ys.length ≤ pool.length ∧ ys.head? = xs.head? ∧
      ys.foldl step s = xs.foldl step s := by
  let edge (q : α) (a : Nat) := Edge.mk a (pool.idxOf q) (pool.idxOf (step q a))
  let rows := pool.flatMap fun q => xs.map (edge q)
  have bounds (e) (hit : e ∈ rows) : e.dst < pool.length := by
    obtain ⟨q,atQ,row⟩ := List.mem_flatMap.mp hit
    obtain ⟨a,atA,rfl⟩ := List.mem_map.mp row
    exact List.idxOf_lt_length_iff.mpr (closed q atQ a atA)
  have encode (ys : List Nat) (use : ys ⊆ xs) (q : α) (mem : q ∈ pool) :
      ys.foldl step q ∈ pool ∧ Path rows (pool.idxOf q) ys (pool.idxOf (ys.foldl step q)) := by
    induction ys generalizing q with
    | nil => exact ⟨mem,.nil⟩
    | cons a ys ih =>
      obtain ⟨atA,later⟩ := List.cons_subset.mp use
      obtain ⟨last,path⟩ := ih later _ (closed q mem a atA)
      have here : edge q a ∈ rows :=
        List.mem_flatMap.mpr ⟨q,mem,List.mem_map_of_mem atA⟩
      exact ⟨last,.cons here path⟩
  have read {i j ys} (path : Path rows i ys j) (q : α) (mem : q ∈ pool)
      (atQ : pool.idxOf q = i) :
      ys.foldl step q ∈ pool ∧ pool.idxOf (ys.foldl step q) = j := by
    induction path generalizing q with
    | nil => exact ⟨mem,atQ⟩
    | cons hit _ ih =>
      obtain ⟨z,atZ,row⟩ := List.mem_flatMap.mp hit
      obtain ⟨a,atA,rfl⟩ := List.mem_map.mp row
      obtain rfl := unique mem atZ atQ
      exact ih _ (closed q mem a atA) rfl
  obtain ⟨last,path⟩ := encode xs (List.Subset.refl _) s start
  obtain ⟨ys,keep,cut,positive,short,first⟩ := path.shorten ne bounds
  obtain ⟨member,same⟩ := read cut s start rfl
  exact ⟨ys,keep,positive,short,first,unique member last same⟩
end Finite

#print axioms shorten

-- The cardinality of the full tuple space is used only in the proof.
private def tuples (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => (List.range n).flatMap fun x => (tuples n d).map (x :: ·)

private theorem cardinal (n d : Nat) : (tuples n d).length = n^d := by
  induction d with
  | zero => simp [tuples]
  | succ d ih =>
    simp [tuples,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih,
      Nat.pow_succ,Nat.mul_comm]

private theorem vertex {n d} {xs : List Nat} :
    xs ∈ tuples n d ↔ xs.length = d ∧ ∀ i ∈ xs, i < n := by
  induction d generalizing xs with
  | zero => simp [tuples]; grind
  | succ d ih =>
    cases xs with
    | nil => simp [tuples]
    | cons x xs => simp [tuples,ih]; grind

private def productStep (step : Nat → Nat → Nat) (xs : List Nat) (a : Nat) :=
  xs.map fun x => step x a

private theorem product_run (step : Nat → Nat → Nat) (ss actions : List Nat) :
    actions.foldl (productStep step) ss = ss.map (actions.foldl step ·) := by
  induction actions generalizing ss with
  | nil => simp
  | cons a actions ih => simp [productStep,ih,Function.comp_def]

-- The source tree may repeat a start, possibly with inconsistent goals.
-- Retain all goals. Only the number of distinct start indices contributes
-- to the upper bound.
abbrev Samples := List (Nat × Nat)
def inputs (n : Nat) (obs : Samples) :=
  let seen := Std.HashSet.ofList (obs.map Prod.fst)
  (List.range n).filter seen.contains

def horizon (n : Nat) (obs : Samples) := n ^ (inputs n obs).length

variable {n : Nat} {obs : Samples} {actions : List Nat}

theorem mem_inputs {i : Nat} : i ∈ inputs n obs ↔ i < n ∧ i ∈ obs.map Prod.fst := by
  simp [inputs,Std.HashSet.contains_ofList]

private theorem input {p : Nat × Nat} (hit : p ∈ obs) (bound : p.1 < n) :
    p.1 ∈ inputs n obs :=
  mem_inputs.mpr ⟨bound,List.mem_map_of_mem hit⟩

theorem lower (ne : obs ≠ []) (valid : ∀ p ∈ obs, p.1 < n) : n ≤ horizon n obs := by
  obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ ne
  have bound := valid _ hit
  have mem := input hit bound
  simpa [horizon] using Nat.pow_le_pow_right (by omega : 0 < n)
    (List.length_pos_of_mem mem : 1 ≤ (inputs n obs).length)

theorem positive (ne : obs ≠ []) (valid : ∀ p ∈ obs, p.1 < n) : 0 < horizon n obs := by
  obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ ne
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt (valid p hit)) (lower ne valid)

#print axioms lower
#print axioms positive

private theorem shorter {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨here,later⟩ := List.cons_subset.mp sub
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have small : xs ⊆ ys.erase x := fun z hit =>
      (List.mem_erase_of_ne (by rintro rfl; contradiction : z ≠ x)).mpr (later hit)
    have step := ih tail small
    rw [List.length_erase_of_mem here] at step
    have := List.length_pos_of_mem here
    simp only [List.length_cons]
    omega

private theorem input_le (n : Nat) {obs larger : Samples} (sub : obs ⊆ larger) :
    (inputs n obs).length ≤ larger.length := by
  rw [← List.length_map (f := Prod.fst)]
  refine shorter (List.Nodup.sublist List.filter_sublist List.nodup_range) ?_
  intro x hit
  have seen := (mem_inputs.mp hit).2
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp seen
  exact List.mem_map_of_mem (sub mem)

theorem length_le (n : Nat) (obs : Samples) : (inputs n obs).length ≤ obs.length :=
  input_le n (List.Subset.refl _)

theorem distinct_le (n : Nat) (obs : Samples) : (inputs n obs).length ≤ obs.eraseDups.length :=
  input_le n (fun _ h => Permutation.mem_eraseDups.mpr h)

#print axioms length_le
#print axioms distinct_le

-- Saturate at the first rejected size. Every multiplication has
-- operands at most cap+1 after the initial check on the state count.
private def capped (cap n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => min (cap+1) (capped cap n d * n)

private theorem capped_eq (cap n d : Nat) : capped cap n d = min (cap+1) (n^d) := by
  induction d with
  | zero => simp [capped]
  | succ d ih =>
    rw [capped,ih,Nat.pow_succ]
    by_cases high : n^d ≤ cap + 1
    · rw [Nat.min_eq_right high]
    have pos : 0 < n := by
      by_cases no : 0 < n
      · exact no
      have z : n = 0 := by omega
      cases d <;> simp [z] at high
    rw [Nat.min_eq_left (by omega : cap+1 ≤ n^d)]
    have := Nat.mul_le_mul_left (cap+1) pos
    have := Nat.mul_le_mul_left (n^d) pos
    omega

def bounded (cap n : Nat) (obs : Samples) : Option Nat := do
  guard (n ≤ cap)
  let H := capped cap n (inputs n obs).length
  guard (H ≤ cap)
  return H

theorem bounded_iff {cap H : Nat} :
    bounded cap n obs = some H ↔ n ≤ cap ∧ horizon n obs ≤ cap ∧ H = horizon n obs := by
  simp [bounded,horizon,capped_eq,guard,Option.bind_eq_some_iff]
  omega

theorem single {x y : Nat} (bound : x < n) : horizon n [(x,y)] = n := by
  have lo := List.length_pos_of_mem (input (obs:=[(x,y)]) List.mem_cons_self bound)
  have hi := length_le n [(x,y)]
  simp only [List.length_cons,List.length_nil] at hi
  rw [horizon,show (inputs n [(x,y)]).length = 1 by omega,Nat.pow_one]

-- Reordered samples and repeated input positions leave the state space
-- unchanged. Distinct requested outputs are still checked separately.
#guard bounded 4096 2 [(0,0),(1,1),(0,0)] == some 4
#guard bounded 4096 2 [(0,0),(0,1)] == some 2
#guard bounded 4096 5 [(0,0),(2,2)] == some 25
#guard bounded 4096 64 [(0,0),(1,1)] == some 4096
#guard (bounded 4096 65 [(0,0),(1,1)]).isNone
#guard (bounded 4096 (2^32) [(0,0)]).isNone

#print axioms bounded_iff
#print axioms single

theorem simultaneous (step : Nat → Nat → Nat)
    (closed : ∀ i, i < n → ∀ a ∈ actions, step i a < n)
    (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (exactResult : ∀ p ∈ obs, actions.foldl step p.1 = p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ horizon n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, ys.foldl step p.1 = p.2 := by
  let init := inputs n obs
  let pool := tuples n init.length
  have start : init ∈ pool :=
    vertex.mpr ⟨rfl, fun _ h => List.mem_range.mp (List.mem_filter.mp h).1⟩
  have stable : ∀ q ∈ pool, ∀ a ∈ actions, productStep step q a ∈ pool := by
    intro q member a ha
    obtain ⟨size,inside⟩ := vertex.mp member
    refine vertex.mpr ⟨by simpa [productStep] using size,?_⟩
    intro x hx
    obtain ⟨j,atJ,rfl⟩ := List.mem_map.mp hx
    exact closed j (inside _ atJ) a ha
  obtain ⟨ys,sub,ne,len,first,agree⟩ := shorten _ start positive stable
  rw [product_run,product_run] at agree
  have same := List.map_inj_left.mp agree
  rw [show pool.length = horizon n obs from cardinal ..] at len
  refine ⟨ys,sub,ne,len,first,?_⟩
  intro p hit
  have mem : p.1 ∈ init := input hit (valid _ hit)
  exact (same _ mem).trans (exactResult _ hit)

#print axioms simultaneous

-- Only actual labels in the supplied word need be available on all
-- inputs. The fallback value of the lookup is unreachable there.
private def next (rows : List Edge) (i a : Nat) :=
  ((rows.find? fun e => e.src == i && e.label == a).map Edge.dst).getD i

variable {rows : List Edge} {i j : Nat}

def Deterministic (rows : List Edge) :=
  ∀ ⦃e f : Edge⦄, e ∈ rows → f ∈ rows → e.src = f.src → e.label = f.label → e.dst = f.dst

private theorem follows (det : Deterministic rows) {e : Edge} (hit : e ∈ rows) :
    next rows e.src e.label = e.dst := by
  unfold next
  cases find : rows.find? (fun u => u.src == e.src && u.label == e.label) with
  | none => exact False.elim (List.find?_eq_none.mp find e hit (by simp))
  | some u =>
    have good := List.find?_some find
    obtain ⟨src,label⟩ := Bool.and_eq_true_iff.mp good
    exact det (List.mem_of_find?_eq_some find) hit (beq_iff_eq.mp src) (beq_iff_eq.mp label)

private theorem run_eq (det : Deterministic rows) (path : Path rows i actions j) :
    actions.foldl (next rows) i = j := by
  induction path with
  | nil => rfl
  | cons edge _ ih => rwa [List.foldl_cons,follows det edge]

theorem unique_path {k : Nat} (det : Deterministic rows)
    (left : Path rows i actions j) (right : Path rows i actions k) : j = k :=
  (run_eq det left).symm.trans (run_eq det right)

theorem consistent (det : Deterministic rows)
    (paths : ∀ p ∈ obs, Path rows p.1 actions p.2)
    {u v : Nat} (left : (i,u) ∈ obs) (right : (i,v) ∈ obs) : u = v :=
  unique_path det (paths _ left) (paths _ right)

def Covers (rows : List Edge) (n : Nat) (actions : List Nat) :=
  ∀ s, s < n → ∀ a ∈ actions, ∃ e ∈ rows, e.src = s ∧ e.label = a

private theorem path_of_run (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (cover : Covers rows n actions) (start : i < n) :
    Path rows i actions (actions.foldl (next rows) i) := by
  induction actions generalizing i with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨e,member,rfl,rfl⟩ := cover i start a List.mem_cons_self
    rw [List.foldl_cons,follows det member]
    exact .cons member (ih (fun q h b hb => cover q h b (List.mem_cons_of_mem _ hb)) (bounded e member))

theorem joint (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (cover : Covers rows n actions) (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (paths : ∀ p ∈ obs, Path rows p.1 actions p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ horizon n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, Path rows p.1 ys p.2 := by
  have closed : ∀ s, s < n → ∀ a ∈ actions, next rows s a < n := by
    intro s hs a ha
    obtain ⟨e,member,rfl,rfl⟩ := cover s hs a ha
    rw [follows det member]
    exact bounded e member
  obtain ⟨ys,sub,ne,len,first,same⟩ :=
    simultaneous (next rows) closed valid positive (fun p hp => run_eq det (paths p hp))
  refine ⟨ys,sub,ne,len,first,?_⟩
  intro p hp
  rw [← same p hp]
  exact path_of_run det bounded (fun i hi a ha => cover i hi a (sub.subset ha)) (valid _ hp)

#print axioms consistent
#print axioms joint
end No.ObservationHorizon
