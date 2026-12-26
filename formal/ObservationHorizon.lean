import FreshFrontier
import PathShortening

/- A word must work for every pair. Run it on the tuple of distinct
   input constructors. A repeated tuple permits removing a loop for
   all samples at once. The compiler never constructs this graph. -/
namespace No.ObservationHorizon
open UnitFlow (Edge)
open FreshFrontier (shorter)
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

-- Retain only edges between states in the supplied set. The set need
-- contain just the prefixes of this successful computation. An action
-- that would merge incompatible coordinates can leave the set.
theorem shortenAlong (step : α → Nat → α) (start : s ∈ pool)
    {xs : List Nat} (ne : xs ≠ [])
    (valid : ∀ u v : List Nat, xs = u ++ v → u.foldl step s ∈ pool) :
    ∃ ys, ys.Sublist xs ∧ ys ≠ [] ∧ ys.length ≤ pool.length ∧ ys.head? = xs.head? ∧
      ys.foldl step s = xs.foldl step s := by
  let edge (q : α) (a : Nat) := Edge.mk a (pool.idxOf q) (pool.idxOf (step q a))
  let rows := (pool.flatMap fun q => xs.map (edge q)).filter
    (fun e => decide (e.dst < pool.length))
  have bounds (e) (hit : e ∈ rows) : e.dst < pool.length :=
    of_decide_eq_true (List.mem_filter.mp hit).2
  have encode (ys : List Nat) (use : ys ⊆ xs) (q : α) (mem : q ∈ pool)
      (inside : ∀ u v : List Nat, ys = u ++ v → u.foldl step q ∈ pool) :
      ys.foldl step q ∈ pool ∧ Path rows (pool.idxOf q) ys (pool.idxOf (ys.foldl step q)) := by
    induction ys generalizing q with
    | nil => exact ⟨mem,.nil⟩
    | cons a ys ih =>
      obtain ⟨atA,later⟩ := List.cons_subset.mp use
      have next : step q a ∈ pool := inside [a] ys rfl
      obtain ⟨last,path⟩ := ih later _ next (fun u v eq => inside (a::u) v (by simp [eq]))
      have here : edge q a ∈ rows := List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨q,mem,List.mem_map_of_mem atA⟩,
          decide_eq_true (List.idxOf_lt_length_iff.mpr next)⟩
      exact ⟨last,.cons here path⟩
  have read {i j ys} (path : Path rows i ys j) (q : α) (mem : q ∈ pool)
      (atQ : pool.idxOf q = i) :
      ys.foldl step q ∈ pool ∧ pool.idxOf (ys.foldl step q) = j := by
    induction path generalizing q with
    | nil => exact ⟨mem,atQ⟩
    | cons hit _ ih =>
      obtain ⟨z,atZ,row⟩ := List.mem_flatMap.mp (List.mem_filter.mp hit).1
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp row
      obtain rfl := unique mem atZ atQ
      exact ih (step q a) (List.idxOf_lt_length_iff.mp (bounds _ hit)) rfl
  obtain ⟨last,path⟩ := encode xs (List.Subset.refl _) s start valid
  obtain ⟨ys,keep,cut,positive,short,first⟩ := path.shorten ne bounds
  obtain ⟨member,same⟩ := read cut s start rfl
  exact ⟨ys,keep,positive,short,first,unique member last same⟩

-- Number a closed finite set of states and reuse the positive path
-- bound. A sublist of actions may have different length and syntax.
theorem shorten (step : α → Nat → α) (start : s ∈ pool)
    {xs : List Nat} (ne : xs ≠ [])
    (closed : ∀ q ∈ pool, ∀ a ∈ xs, step q a ∈ pool) :
    ∃ ys, ys.Sublist xs ∧ ys ≠ [] ∧ ys.length ≤ pool.length ∧ ys.head? = xs.head? ∧
      ys.foldl step s = xs.foldl step s := by
  apply shortenAlong step start ne
  intro u v eq
  have sub : u ⊆ xs := eq.symm ▸ List.subset_append_left _ _
  clear eq ne
  induction u generalizing s with
  | nil => exact start
  | cons a u ih =>
    obtain ⟨here,tail⟩ := List.cons_subset.mp sub
    exact ih (closed s start a here) tail
end Finite

#print axioms shortenAlong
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

def productStep (step : Nat → Nat → Nat) (xs : List Nat) (a : Nat) :=
  xs.map fun x => step x a

theorem product_run (step : Nat → Nat → Nat) (ss actions : List Nat) :
    actions.foldl (productStep step) ss = ss.map (actions.foldl step ·) := by
  induction actions generalizing ss with
  | nil => simp
  | cons a actions ih => simp [productStep,ih,Function.comp_def]

-- The source tree may repeat a start, possibly with inconsistent goals.
-- Retain all goals. The original horizon counts all tuples over the
-- distinct start indices.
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

private theorem clip (c x y : Nat) : min c (min c x * y) = min c (x*y) := by
  cases y with
  | zero => simp
  | succ y =>
    by_cases small : x ≤ c
    · rw [Nat.min_eq_right small]
    rw [Nat.min_eq_left (by omega : c ≤ x)]
    rw [Nat.min_eq_left (Nat.le_mul_of_pos_right c (Nat.succ_pos y)),
      Nat.min_eq_left (Nat.le_trans (by omega : c ≤ x)
        (Nat.le_mul_of_pos_right x (Nat.succ_pos y)))]

-- Saturate at the first rejected size. Every multiplication has
-- operands at most cap+1 after the initial check on the state count.
private def capped (cap n : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => min (cap+1) (capped cap n d * n)

private theorem capped_eq (cap n d : Nat) : capped cap n d = min (cap+1) (n^d) := by
  induction d with
  | zero => simp [capped]
  | succ d ih => rw [capped,ih,Nat.pow_succ,clip]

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

-- Each distinct final image has a representative coordinate. Those
-- representatives remain separate along a successful path. The minimum
-- keeps the count bounded by the input arity even on conflicting goals.
def falling : Nat → Nat → Nat
  | _, 0 => 1
  | n, k+1 => n * falling (n-1) k

def outputs (obs : Samples) := Std.HashSet.ofList (obs.map Prod.snd)

def tight (n : Nat) (obs : Samples) :=
  let d := (inputs n obs).length
  let k := min d (outputs obs).size
  n^(d-k) * falling n k

private theorem falling_pos {k} (ok : k ≤ n) : 0 < falling n k := by
  induction k generalizing n with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling]
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem falling_le (n k : Nat) : falling n k ≤ n^k := by
  induction k generalizing n with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,Nat.pow_succ,Nat.mul_comm _ n]
    exact Nat.mul_le_mul_left n (Nat.le_trans (ih _) (Nat.pow_le_pow_left (Nat.sub_le n 1) k))

theorem tight_le (n : Nat) (obs : Samples) : tight n obs ≤ horizon n obs := by
  let d := (inputs n obs).length
  let k := min d (outputs obs).size
  have hk : k ≤ d := Nat.min_le_left ..
  change n^(d-k) * falling n k ≤ n^d
  apply Nat.le_trans (Nat.mul_le_mul_left _ (falling_le n k))
  exact Nat.le_of_eq (by rw [← Nat.pow_add,Nat.sub_add_cancel hk])

theorem tight_lower (ne : obs ≠ []) (valid : ∀ p ∈ obs, p.1 < n) : n ≤ tight n obs := by
  let d := (inputs n obs).length
  let k := min d (outputs obs).size
  have dn : d ≤ n := by
    unfold d inputs
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)
  have hk : k ≤ d := Nat.min_le_left ..
  change n ≤ n^(d-k) * falling n k
  by_cases z : k = 0
  · rw [z,Nat.sub_zero,falling,Nat.mul_one]
    exact lower ne valid
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero z
  rw [hj,falling]
  exact Nat.le_trans (Nat.le_mul_of_pos_right n (falling_pos (by omega : j ≤ n-1)))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

theorem tight_single {x y : Nat} (bound : x < n) : tight n [(x,y)] = n :=
  Nat.le_antisymm (Nat.le_trans (tight_le ..) (Nat.le_of_eq (single bound)))
    (tight_lower (by simp) (by simpa using bound))

private def cappedFall (cap : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | n, k+1 => min (cap+1) (n * cappedFall cap (n-1) k)

private theorem cappedFall_eq (cap n k : Nat) :
    cappedFall cap n k = min (cap+1) (falling n k) := by
  induction k generalizing n with
  | zero => simp [falling,cappedFall]
  | succ k ih => rw [cappedFall,ih,falling,Nat.mul_comm n,clip,Nat.mul_comm _ n]

-- Saturate each factor and the final product. A caller summing
-- several carrier sizes can share the same overflow sentinel.
def cappedTerm (cap n p k : Nat) :=
  min (cap+1) (capped cap n p * cappedFall cap n k)

theorem cappedTerm_eq (cap n p k : Nat) :
    cappedTerm cap n p k = min (cap+1) (n^p * falling n k) := by
  rw [cappedTerm,capped_eq,cappedFall_eq,clip,Nat.mul_comm (n^p),clip,Nat.mul_comm]

#print axioms cappedTerm_eq

def boundedTight (cap n : Nat) (obs : Samples) : Option Nat := do
  guard (n ≤ cap)
  let d := (inputs n obs).length
  let k := min d (outputs obs).size
  let H := cappedTerm cap n (d-k) k
  guard (H ≤ cap)
  return H

theorem boundedTight_iff {cap H : Nat} :
    boundedTight cap n obs = some H ↔ n ≤ cap ∧ tight n obs ≤ cap ∧ H = tight n obs := by
  simp [boundedTight,tight,cappedTerm_eq,guard,Option.bind_eq_some_iff]
  omega

#guard boundedTight 4096 4 [(0,1),(1,2),(2,3),(3,0)] == some 24
#guard boundedTight 4096 4 [(0,1),(1,2),(2,3),(3,1)] == some 96
#guard boundedTight 4096 4 [(0,1),(1,2),(2,3),(0,1)] == some 24
#guard boundedTight 4096 4 [(0,1),(0,2)] == some 4
#guard boundedTight 4096 64 [(1,2),(2,3)] == some 4032
#guard (boundedTight 4096 65 [(1,2),(2,3)]).isNone

#print axioms falling_le
#print axioms tight_le
#print axioms tight_lower
#print axioms tight_single
#print axioms boundedTight_iff

-- These lists witness a finite bound in the proof. Only the capped
-- arithmetic above is used to choose an executable plan.
private def injectiveTuples (pool : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => pool.flatMap fun x => (injectiveTuples (pool.erase x) k).map (x::·)

private theorem countTuples (pool : List Nat) (k : Nat) :
    (injectiveTuples pool k).length = falling pool.length k := by
  induction k generalizing pool with
  | zero => rfl
  | succ k ih =>
    rw [injectiveTuples,List.length_flatMap,falling]
    let size := falling (pool.length-1) k
    have same : (pool.map fun x => ((injectiveTuples (pool.erase x) k).map (x::·)).length) =
        pool.map (fun _ => size) := by
      apply List.map_congr_left
      intro x hit
      dsimp only [size]
      rw [List.length_map,ih,List.length_erase_of_mem hit]
    rw [same,List.map_const',List.sum_replicate_nat]

private theorem includeTuple (pool xs : List Nat) (k : Nat)
    (len : xs.length = k) (nd : xs.Nodup) (sub : xs ⊆ pool) :
    xs ∈ injectiveTuples pool k := by
  subst k
  induction xs generalizing pool with
  | nil => simp [injectiveTuples]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨here,later⟩ := List.cons_subset.mp sub
    rw [List.length_cons,injectiveTuples]
    refine List.mem_flatMap.mpr ⟨x,here,List.mem_map.mpr ⟨xs,ih _ tail ?_,rfl⟩⟩
    exact fun z h => (List.mem_erase_of_ne (by rintro rfl; contradiction : z ≠ x)).mpr (later h)

def pool (n p k : Nat) :=
  (tuples n p).flatMap fun xs => (injectiveTuples (List.range n) k).map (xs ++ ·)

theorem pool_size (n p k : Nat) :
    (pool n p k).length = n^p * falling n k := by
  simp [pool,List.length_flatMap,List.map_const',List.sum_replicate_nat,countTuples,cardinal]

-- Keep one representative per requested image. The set belongs only
-- to this initial partition, never to a state in the search frontier.
private def place (f : Nat → Nat) (x : Nat) (p : List Nat × List Nat × Std.HashSet Nat) :=
  let y := f x
  if p.2.2.contains y then (x::p.1,p.2) else (p.1,x::p.2.1,p.2.2.insert y)

def separate (f : Nat → Nat) (ss : List Nat) : List Nat × List Nat :=
  let p := ss.foldr (place f) ([],[],∅)
  (p.1,p.2.1)

private theorem placed (f : Nat → Nat) (ss : List Nat) :
    let (rest,reps,seen) := ss.foldr (place f) ([],[],∅)
    (rest ++ reps).Perm ss ∧ (reps.map f).Nodup ∧
      (∀ y, y ∈ reps.map f ↔ y ∈ ss.map f) ∧ (∀ y, y ∈ seen ↔ y ∈ reps.map f) := by
  induction ss with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons]
    generalize hx : List.foldr (place f) ([],[],∅) xs = p at *
    obtain ⟨rest,reps,seen⟩ := p
    obtain ⟨perm,nd,image,keys⟩ := ih
    simp only [place,← Std.HashSet.mem_iff_contains,keys]
    split
    · rename_i old
      refine ⟨.cons x perm,nd,?_,keys⟩
      intro y
      simp only [List.map_cons,List.mem_cons]
      rw [← image]
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ old) id⟩
    · rename_i fresh
      refine ⟨List.perm_middle.trans (.cons x perm),List.nodup_cons.mpr ⟨fresh,nd⟩,?_,?_⟩
      · simp [image]
      · intro y
        simp [keys,eq_comm (a:=f x)]

theorem separate_ok {f : Nat → Nat} {ss rest reps : List Nat}
    (eq : separate f ss = (rest,reps)) :
    (rest ++ reps).Perm ss ∧ (reps.map f).Nodup ∧
      ∀ y, y ∈ reps.map f ↔ y ∈ ss.map f := by
  have h := placed f ss
  unfold separate at eq
  generalize hx : List.foldr (place f) ([],[],∅) ss = p at *
  obtain ⟨a,b,c⟩ := p
  cases eq
  exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem representative_count {f : Nat → Nat} {reps : List Nat}
    (valid : ∀ p ∈ obs, p.1 < n) (exactResult : ∀ p ∈ obs, f p.1 = p.2)
    (nd : (reps.map f).Nodup) (image : ∀ y, y ∈ reps.map f ↔ y ∈ (inputs n obs).map f) :
    reps.length = (outputs obs).size := by
  have same (y : Nat) : y ∈ reps.map f ↔ y ∈ (outputs obs).toList := by
    rw [image,outputs,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨x,atX,rfl⟩ := List.mem_map.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (mem_inputs.mp atX).2
      rw [exactResult p hp]
      exact List.mem_map_of_mem hp
    · intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨p.1,input hp (valid _ hp),exactResult p hp⟩
  rw [← List.length_map (f:=f),← Std.HashSet.length_toList]
  exact Nat.le_antisymm (shorter nd fun y h => (same y).mp h)
    (shorter (Std.HashSet.distinct_toList.imp beq_eq_false_iff_ne.mp) fun y h => (same y).mpr h)

-- Distinct final images cannot share an intermediate state. Applying
-- the deterministic suffix to that state would give the same output.
private theorem distinct_prefix (f : Nat → Nat → Nat) (reps u v : List Nat)
    (nd : (reps.map ((u++v).foldl f ·)).Nodup) : (reps.map (u.foldl f ·)).Nodup := by
  apply List.Pairwise.of_map (v.foldl f ·) (S:=(· ≠ ·))
    (fun x y ne (eq : x = y) => ne (by rw [eq]))
  simpa only [List.map_map,Function.comp_def,List.foldl_append] using nd

-- The executable search checks this predicate directly. The list
-- witnessing its cardinality stays in the proof.
def Admissible (n p k : Nat) (xs : List Nat) : Prop :=
  xs.length = p+k ∧ (∀ x ∈ xs, x < n) ∧ (xs.drop p).Nodup

theorem Admissible.member {p k : Nat} {xs : List Nat} (h : Admissible n p k xs) :
    xs ∈ pool n p k := by
  obtain ⟨len,small,nd⟩ := h
  refine List.mem_flatMap.mpr ⟨xs.take p,vertex.mpr ⟨by simp [len],?_⟩,
    List.mem_map.mpr ⟨xs.drop p,includeTuple _ _ k (by simp [len]) nd ?_,List.take_append_drop ..⟩⟩
  · exact fun x hx => small x (List.mem_of_mem_take hx)
  · exact fun x hx => List.mem_range.mpr (small x (List.mem_of_mem_drop hx))

theorem dimensions {rest reps : List Nat} {f : Nat → Nat}
    (valid : ∀ p ∈ obs, p.1 < n) (exactResult : ∀ p ∈ obs, f p.1 = p.2)
    (parts : separate f (inputs n obs) = (rest,reps)) :
    let d := (inputs n obs).length
    let k := min d (outputs obs).size
    d-k = rest.length ∧ k = reps.length := by
  obtain ⟨perm,nd,image⟩ := separate_ok parts
  have count := representative_count valid exactResult nd image
  simp only [← count,← perm.length_eq,List.length_append,
    Nat.min_eq_right (Nat.le_add_left ..),Nat.add_sub_cancel,and_self]

#print axioms dimensions

theorem pool_tight {rest reps : List Nat} {f : Nat → Nat}
    (valid : ∀ p ∈ obs, p.1 < n) (exactResult : ∀ p ∈ obs, f p.1 = p.2)
    (parts : separate f (inputs n obs) = (rest,reps)) :
    (pool n rest.length reps.length).length = tight n obs := by
  obtain ⟨p,k⟩ := dimensions valid exactResult parts
  simp only [tight]
  rw [p,k,pool_size]

-- Only coordinates reached on this prefix have to be in range.
private theorem prefixAlong {u v rest reps : List Nat} {step : Nat → Nat → Nat}
    (bounded : ∀ x ∈ rest ++ reps, u.foldl step x < n)
    (nd : (reps.map ((u++v).foldl step ·)).Nodup) :
    Admissible n rest.length reps.length (u.foldl (productStep step) (rest++reps)) := by
  rw [product_run]
  refine ⟨by simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact bounded i hi
  · rw [List.map_append,List.drop_left' (List.length_map _)]
    exact distinct_prefix step reps u v nd

private theorem fold_bound {u : List Nat} {step : Nat → Nat → Nat}
    (closed : ∀ i, i < n → ∀ a ∈ u, step i a < n) :
    ∀ i, i < n → u.foldl step i < n := by
  induction u with
  | nil => exact fun _ hi => hi
  | cons a u ih =>
    intro i hi
    exact ih (fun j hj x hx => closed j hj x (List.mem_cons_of_mem _ hx)) _
      (closed i hi a List.mem_cons_self)

theorem prefix_ok {u v rest reps : List Nat} {step : Nat → Nat → Nat}
    (closed : ∀ i, i < n → ∀ a ∈ u, step i a < n)
    (small : ∀ x ∈ rest ++ reps, x < n)
    (nd : (reps.map ((u++v).foldl step ·)).Nodup) :
    Admissible n rest.length reps.length (u.foldl (productStep step) (rest++reps)) :=
  prefixAlong (fun i hi => fold_bound closed i (small i hi)) nd

-- A pool may be smaller than the space of all in-range tuples.
-- Only simultaneous prefixes of this single word have to fit.
private theorem simultaneousAlong (step : Nat → Nat → Nat) {vertices : List (List Nat)}
    (prefixes : ∀ u v : List Nat, actions = u ++ v → ∀ p ∈ obs, u.foldl step p.1 < n)
    (fits : ∀ u v : List Nat, actions = u ++ v → ∀ xs : List Nat,
      (∀ x ∈ xs, ∃ p ∈ obs, u.foldl step p.1 = x) →
      let d := (inputs n obs).length
      let k := min d (outputs obs).size
      Admissible n (d-k) k xs → xs ∈ vertices)
    (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (exactResult : ∀ p ∈ obs, actions.foldl step p.1 = p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ vertices.length ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, ys.foldl step p.1 = p.2 := by
  generalize layout : separate (actions.foldl step ·) (inputs n obs) = parts
  obtain ⟨rest,reps⟩ := parts
  obtain ⟨perm,nd,_⟩ := separate_ok layout
  obtain ⟨p,k⟩ := dimensions valid exactResult layout
  have inside (u v : List Nat) (eq : actions = u ++ v) :
      u.foldl (productStep step) (rest++reps) ∈ vertices := by
    apply fits u v eq
    · rw [product_run]
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (mem_inputs.mp (perm.subset hi)).2
      exact ⟨q,hq,rfl⟩
    · rw [p,k]
      refine prefixAlong (v:=v) ?_ (by rwa [← eq])
      intro i h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (mem_inputs.mp (perm.subset h)).2
      exact prefixes u v eq q hq
  have start : rest++reps ∈ vertices := inside [] actions rfl
  obtain ⟨ys,sub,ne,len,first,same⟩ := shortenAlong _ start positive inside
  rw [product_run,product_run] at same
  refine ⟨ys,sub,ne,len,first,?_⟩
  intro p hit
  have member := perm.symm.subset (input hit (valid _ hit))
  exact (List.map_inj_left.mp same _ member).trans (exactResult _ hit)

theorem simultaneous_tight (step : Nat → Nat → Nat)
    (closed : ∀ i, i < n → ∀ a ∈ actions, step i a < n)
    (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (exactResult : ∀ p ∈ obs, actions.foldl step p.1 = p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ tight n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, ys.foldl step p.1 = p.2 := by
  unfold tight
  rw [← pool_size]
  refine simultaneousAlong step ?_ (fun _ _ _ _ _ ok => ok.member) valid positive exactResult
  intro u v eq p hp
  have sub : u ⊆ actions := eq.symm ▸ List.subset_append_left _ _
  exact fold_bound (fun i hi a ha => closed i hi a (sub ha)) _ (valid _ hp)

theorem simultaneous (step : Nat → Nat → Nat)
    (closed : ∀ i, i < n → ∀ a ∈ actions, step i a < n)
    (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (exactResult : ∀ p ∈ obs, actions.foldl step p.1 = p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ horizon n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, ys.foldl step p.1 = p.2 := by
  obtain ⟨ys,sub,ne,len,first,all⟩ := simultaneous_tight step closed valid positive exactResult
  exact ⟨ys,sub,ne,Nat.le_trans len (tight_le ..),first,all⟩

#print axioms separate_ok
#print axioms Admissible.member
#print axioms pool_tight
#print axioms prefix_ok
#print axioms simultaneous_tight
#print axioms simultaneous

-- Only actual labels in the supplied word need be available on all
-- inputs. The fallback value of the lookup is unreachable there.
def next (rows : List Edge) (i a : Nat) :=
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

theorem run_eq (det : Deterministic rows) (path : Path rows i actions j) :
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

theorem path_of_run (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (cover : Covers rows n actions) (start : i < n) :
    Path rows i actions (actions.foldl (next rows) i) := by
  induction actions generalizing i with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨e,member,rfl,rfl⟩ := cover i start a List.mem_cons_self
    rw [List.foldl_cons,follows det member]
    exact .cons member (ih (fun q h b hb => cover q h b (List.mem_cons_of_mem _ hb)) (bounded e member))

-- A missing edge cannot act as an identity. The out-of-range value
-- n is absorbing even if the input includes a row whose source is n.
-- This step is used only in the proof, never in the tuple count.
private def guarded (rows : List Edge) (n i a : Nat) :=
  if i < n ∧ ∃ e ∈ rows, e.src = i ∧ e.label = a then next rows i a else n

private theorem guarded_run (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (start : i < n) (path : Path rows i actions j) :
    actions.foldl (guarded rows n) i = j ∧ j < n := by
  induction path with
  | nil => exact ⟨rfl,start⟩
  | @cons e _ _ hit _ ih =>
    rw [List.foldl_cons,guarded,if_pos ⟨start,e,hit,rfl,rfl⟩,follows det hit]
    exact ih (bounded e hit)

private theorem guarded_path (det : Deterministic rows)
    (ok : actions.foldl (guarded rows n) i < n) :
    i < n ∧ Path rows i actions (actions.foldl (guarded rows n) i) := by
  induction actions generalizing i with
  | nil => exact ⟨ok,.nil⟩
  | cons a xs ih =>
    rw [List.foldl_cons] at ok ⊢
    obtain ⟨small,path⟩ := ih ok
    unfold guarded at small path ⊢
    split at small
    · rename_i hit
      obtain ⟨start,e,mem,rfl,rfl⟩ := hit
      rw [if_pos ⟨start,e,mem,rfl,rfl⟩,follows det mem] at path ⊢
      exact ⟨start,.cons mem path⟩
    · exact False.elim (Nat.lt_irrefl _ small)

theorem joint_partial_pool {vertices : List (List Nat)} (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (valid : ∀ p ∈ obs, p.1 < n)
    (fits : ∀ u v : List Nat, actions = u ++ v → ∀ xs : List Nat,
      (∀ x ∈ xs, ∃ p ∈ obs, Path rows p.1 u x) →
      let d := (inputs n obs).length
      let k := min d (outputs obs).size
      Admissible n (d-k) k xs → xs ∈ vertices)
    (positive : actions ≠ []) (paths : ∀ p ∈ obs, Path rows p.1 actions p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ vertices.length ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, Path rows p.1 ys p.2 := by
  have run (p) (hp : p ∈ obs) := guarded_run det bounded (valid p hp) (paths p hp)
  have inside (u v : List Nat) (eq : actions = u ++ v) (p) (hp : p ∈ obs) :
      u.foldl (guarded rows n) p.1 < n := by
    have ok : actions.foldl (guarded rows n) p.1 < n := by rw [(run p hp).1]; exact (run p hp).2
    rw [eq,List.foldl_append] at ok
    exact (guarded_path det ok).1
  have fit (u v : List Nat) (eq : actions = u ++ v) (xs : List Nat)
      (coords : ∀ x ∈ xs, ∃ p ∈ obs, u.foldl (guarded rows n) p.1 = x) :=
    fits u v eq xs (by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := coords x hx
      exact ⟨p,hp,(guarded_path det (inside u v eq p hp)).2⟩)
  obtain ⟨ys,sub,ne,len,first,same⟩ :=
    simultaneousAlong _ inside fit valid positive (fun p hp => (run p hp).1)
  refine ⟨ys,sub,ne,len,first,?_⟩
  intro p hp
  have small : ys.foldl (guarded rows n) p.1 < n := by rw [same p hp]; exact (run p hp).2
  exact same p hp ▸ (guarded_path det small).2

theorem joint_partial_tight (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (paths : ∀ p ∈ obs, Path rows p.1 actions p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ tight n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, Path rows p.1 ys p.2 := by
  unfold tight
  rw [← pool_size]
  exact joint_partial_pool det bounded valid (fun _ _ _ _ _ ok => ok.member) positive paths

theorem joint_tight (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (cover : Covers rows n actions) (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (paths : ∀ p ∈ obs, Path rows p.1 actions p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ tight n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, Path rows p.1 ys p.2 := by
  have closed : ∀ s, s < n → ∀ a ∈ actions, next rows s a < n := by
    intro s hs a ha
    obtain ⟨e,member,rfl,rfl⟩ := cover s hs a ha
    rw [follows det member]
    exact bounded e member
  obtain ⟨ys,sub,ne,len,first,same⟩ :=
    simultaneous_tight (next rows) closed valid positive (fun p hp => run_eq det (paths p hp))
  refine ⟨ys,sub,ne,len,first,?_⟩
  intro p hp
  rw [← same p hp]
  exact path_of_run det bounded (fun i hi a ha => cover i hi a (sub.subset ha)) (valid _ hp)

theorem joint (det : Deterministic rows) (bounded : ∀ e ∈ rows, e.dst < n)
    (cover : Covers rows n actions) (valid : ∀ p ∈ obs, p.1 < n)
    (positive : actions ≠ []) (paths : ∀ p ∈ obs, Path rows p.1 actions p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ horizon n obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, Path rows p.1 ys p.2 := by
  obtain ⟨ys,sub,ne,len,first,all⟩ := joint_tight det bounded cover valid positive paths
  exact ⟨ys,sub,ne,Nat.le_trans len (tight_le ..),first,all⟩

#print axioms consistent
#print axioms joint_partial_pool
#print axioms joint_partial_tight
#print axioms joint_tight
#print axioms joint

end No.ObservationHorizon
