import MerkleBatch
import FrameView
import FreshDraw

/- A fixed disclosure schedule for salted Merkle trees. This ideal experiment
   assigns a fresh digest to each distinct occupied leaf key before answering
   outside queries. All other leaf lookups share a background oracle. The
   leaf, node and transcript domains must be disjoint. There is no claim
   about a concrete hash or about changing the disclosures after sampling. -/
namespace No.SaltedBatch
open Merkle Encoding Distance
noncomputable section
set_option exponentiation.threshold 520

abbrev Word := Fin (2^256)

-- The purpose distinguishes, for example, data, helper and mask trees.
-- A new commitment needs a fresh tree identity.
structure Tag where
  stage : Nat
  purpose : Nat
  deriving DecidableEq

abbrev Site := Tag × Nat
abbrev Rows := Site → Bytes
abbrev Salts := Site → Word
abbrev Parents := Tag → Word → Word → Word

-- Typed framing includes the full row and an absolute index. In particular
-- an external leaf query names just one tree and one position.
structure Key where
  site : Site
  salt : Word
  row : Bytes

structure Schedule where
  trees : List Tag
  unique : trees.Nodup
  height : Tag → Nat
  skip : Tag → Nat
  ids : Tag → List Nat
  bounded : ∀ t ∈ trees, Batch.InRange (height t) (ids t)

-- These draws are separate from the row experiment and all unopened
-- salts. Fixing them pointwise also allows arbitrary independent mixtures.
structure Coins where
  opened : Salts
  labels : Site → Word
  background : Key → Word
  node : Parents

namespace Schedule
variable (s : Schedule) (c : Coins) (w v : Rows) (u : Salts)

def live (a : Site) := a.1 ∈ s.trees ∧ a.2 < 2^s.height a.1
def shown (a : Site) := a.2 ∈ s.ids a.1

instance (a : Site) : Decidable (s.live a) := by unfold live; infer_instance
instance (a : Site) : Decidable (s.shown a) := by unfold shown; infer_instance

def Covers := ∀ a, s.live a → s.shown a → w a = v a

def salt (a : Site) := if s.shown a then c.opened a else u a

def real (k : Key) :=
  if s.live k.site ∧ k.salt = s.salt c u k.site ∧ k.row = w k.site
  then c.labels k.site else c.background k

def ideal (k : Key) :=
  if s.live k.site ∧ s.shown k.site ∧ k.salt = c.opened k.site ∧ k.row = v k.site
  then c.labels k.site else c.background k

private abbrev Cell := Word × Bytes

private def cells (t : Tag) (i : Nat) : Cell := (s.salt c u (t,i),w (t,i))

private def honest (t : Tag) : Batch.Digests Cell Word :=
  ⟨fun (i,r,x) => s.real c w u ⟨(t,i),r,x⟩,c.node t⟩

-- Unopened subtrees are computed from leaf labels, without any witness.
private def labels (t : Tag) : Batch.Digests Cell Word :=
  ⟨fun p => c.labels (t,p.1),c.node t⟩

private def visible (t : Tag) (i : Nat) : Cell := (c.opened (t,i),v (t,i))

private theorem segment_eq {t : Tag} (ht : t ∈ s.trees) {start n : Nat}
    (bound : start + 2^n ≤ 2^s.height t) :
    root (s.honest c w u t) (Batch.segment (s.cells c w u t) start n) =
      root (labels c t) (Batch.segment (visible c v t) start n) := by
  induction n generalizing start with
  | zero =>
    have active : s.live (t,start) := ⟨ht,bound⟩
    simp [Batch.segment,root,honest,cells,labels,real,active]
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    simp only [Batch.segment,root,ih (start:=start) (by omega),
      ih (start:=start+2^n) (by omega)]
    rfl

-- Commitment roots can be initialized before *any* of the arithmetic
-- and mask choices. The labels alone fix them. No opened salt is needed.
def roots (digest : Site → Word) (parent : Parents) :=
  let fixed : Coins := ⟨fun _ => 0,digest,fun _ => 0,parent⟩
  s.trees.map fun t => root (labels fixed t)
    (Batch.segment (visible fixed (fun _ => []) t) 0 (s.height t))

def commit := s.trees.map fun t =>
  root (s.honest c w u t) (Batch.segment (s.cells c w u t) 0 (s.height t))

theorem commit_eq : s.commit c w u = s.roots c.labels c.node := by
  apply List.map_congr_left
  intro t ht
  rw [s.segment_eq c w (fun _ => []) u ht (by simp)]
  let fixed : Coins := ⟨fun _ => 0,c.labels,fun _ => 0,c.node⟩
  suffices ∀ start n,
      root (labels c t) (Batch.segment (visible c (fun _ => []) t) start n) =
      root (labels fixed t) (Batch.segment (visible fixed (fun _ => []) t) start n) from this _ _
  intro start n
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Batch.segment,root,ih]
    rfl

private theorem packet_eq {t : Tag} (ht : t ∈ s.trees) (same : s.Covers w v) :
    Batch.produce (s.honest c w u t) (s.cells c w u t) (s.height t) (s.skip t) (s.ids t) =
      Batch.produce (labels c t) (visible c v t) (s.height t) (s.skip t) (s.ids t) := by
  have good := s.bounded t ht
  rw [Batch.packet _ _ _ _ good,Batch.packet _ _ _ _ good,
    s.segment_eq c w v u ht (by simp)]
  congr 2
  · apply List.map_congr_left
    intro i hi
    have shown : s.shown (t,i) := Batch.mem_ordered.mp hi
    have inside : s.live (t,i) := ⟨ht,good i shown⟩
    exact Prod.ext (if_pos shown) (same _ inside shown)
  · apply List.map_congr_left
    intro p hp
    have bounded : Batch.InRange (s.height t) (Batch.ordered (s.ids t)) :=
      fun i h => good i (Batch.mem_ordered.mp h)
    obtain ⟨lo,lt⟩ := Batch.route_range bounded 0 p hp
    rw [Nat.zero_add] at lo lt
    apply s.segment_eq c w v u ht
    rw [Nat.shiftLeft_eq,← Nat.succ_mul]
    have h := Nat.mul_le_mul_right (2^p.1) lt
    rwa [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lo)] at h

private def bytes (p : Batch.Packet Cell Word) : Word × Bytes :=
  (p.commitment,Batch.encode (fun (salt,row) => little 32 salt.val ++ row)
    (fun digest => little 32 digest.val) p)

abbrev View := List (Option (Word × Bytes))

def packets : View := s.trees.map fun t =>
  (Batch.produce (s.honest c w u t) (s.cells c w u t) (s.height t) (s.skip t) (s.ids t)).map bytes

def simulate : View := s.trees.map fun t =>
  (Batch.produce (labels c t) (visible c v t) (s.height t) (s.skip t) (s.ids t)).map bytes

theorem packets_eq (same : s.Covers w v) :
    s.packets c w u = s.simulate c v := by
  apply List.map_congr_left
  intro t ht
  rw [s.packet_eq c w v u ht same]

-- The opened positions are fixed, but the observer can choose each
-- subsequent leaf query after seeing all replies to earlier queries.
inductive Reads (A : Type) : Nat → Type where
  | done {n} (x : A) : Reads A n
  | ask {n} (k : Key) (next : Word → Reads A n) : Reads A (n+1)

variable {A : Type} {n : Nat} {salts : List Salts}

def Reads.run (oracle : Key → Word) : {n : Nat} → Reads A n → A
  | _, .done x => x
  | _, .ask k next => (next (oracle k)).run oracle

-- This is required after fixing the public schedule, the opened salts,
-- the entire row input, all independent labels and the background oracle.
def Fresh (salts : List Salts) :=
  ∀ a, s.live a → ¬s.shown a → FreshDraw.Fresh salts (fun u => u a) (2^256)

private theorem one (same : s.Covers w v) (fresh : s.Fresh salts) (k : Key) :
    2^256 * count salts (fun u => s.real c w u k ≠ s.ideal c v k) ≤ salts.length := by
  by_cases active : s.live k.site
  · by_cases seen : s.shown k.site
    · rw [count_zero (by simp [real,ideal,salt,seen,same _ active seen]),Nat.mul_zero]
      exact Nat.zero_le _
    · apply Nat.le_trans _ (fresh _ active seen k.salt)
      apply Nat.mul_le_mul_left
      apply mono
      intro u _ ne
      apply Classical.byContradiction
      intro bad
      exact ne (by simp [real,ideal,salt,seen,Ne.symm bad])
  · rw [count_zero (by simp [real,ideal,active]),Nat.mul_zero]
    exact Nat.zero_le _

-- Follow the simulated branch until the first differing reply. No
-- uniformity is claimed conditional on previous failed salt guesses.
theorem coupled (same : s.Covers w v) (fresh : s.Fresh salts) (q : Reads A n) :
    2^256 * count salts (fun u => q.run (s.real c w u) ≠ q.run (s.ideal c v)) ≤
      n * salts.length := by
  induction q with
  | done x =>
    rw [count_zero (by simp [Reads.run]),Nat.mul_zero]
    exact Nat.zero_le _
  | @ask n k next ih =>
    have bound := s.one c w v same fresh k
    have tail := ih (s.ideal c v k)
    rw [Nat.succ_mul n salts.length,Nat.add_comm (n*salts.length)]
    apply Nat.le_trans _ (Nat.add_le_add bound tail)
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (union salts)
    apply mono
    intro u _ bad
    by_cases eq : s.real c w u k = s.ideal c v k
    · exact Or.inr (by simpa only [Reads.run,eq] using bad)
    · exact Or.inl eq

-- Grant the entire independent parent oracle. Only the leaf queries
-- can differ between these two experiments.
abbrev Observer (V A : Type) (n : Nat) := Parents → V → View → Reads A n

variable {V : Type}

def actual (see : Observer V A n) (z : V) :=
  (see c.node z (s.packets c w u)).run (s.real c w u)

def simulator (see : Observer V A n) (z : V) :=
  (see c.node z (s.simulate c v)).run (s.ideal c v)

theorem observe (same : s.Covers w v) (fresh : s.Fresh salts)
    (see : Observer V A n) (z : V) :
    2^256 * count salts (fun u => s.actual c w u see z ≠ s.simulator c v see z) ≤
      n * salts.length := by
  simp only [actual,simulator,s.packets_eq c w v _ same]
  exact s.coupled c w v same fresh _

-- Fixing every salt to the value actually used at that site leaves
-- the batch and all replies unchanged.
theorem actual_salt (see : Observer V A n) (z : V) :
    s.actual c w u see z =
      s.actual {c with opened := s.salt c u} w (s.salt c u) see z := by
  have eq : s.salt {c with opened := s.salt c u} (s.salt c u) = s.salt c u := by
    funext i; simp [salt]
  unfold actual packets honest cells real
  rw [eq]

-- Product with the hidden salts. The simulator needs no hidden salts.
open Classical
variable {X : Type}
private theorem events (xs : List X) (real : X → Salts → A) (sim : X → A)
    (near : ∀ x ∈ xs, 2^256 * count salts (fun u => real x u ≠ sim x) ≤ n * salts.length)
    (P : A → Prop) :
    2^256 * count (xs.flatMap fun x => salts.map (real x)) P ≤
      2^256 * (salts.length * count xs (P ∘ sim)) + n * (salts.length * xs.length) := by
  induction xs with
  | nil => simp [count,total]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp near
    have prior := ih tail
    have one : 2^256 * count (salts.map (real x)) P ≤
        2^256 * (salts.length * if P (sim x) then 1 else 0) + n * salts.length := by
      rw [Proximity.count_map]
      split
      · rw [Nat.mul_one]
        have := complement salts (fun u => P (real x u))
        exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right ..)
      · rename_i no
        rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add]
        apply Nat.le_trans _ head
        apply Nat.mul_le_mul_left
        exact mono fun u _ yes eq => no (eq ▸ yes)
    rw [List.flatMap_cons,Proximity.count_append,cons,List.length_cons,
      Nat.mul_succ salts.length,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    simp only [Function.comp_apply] at *
    omega

private theorem combine {D B l r a b m x n k : Nat} (scale : B = D*D)
    (step : D * x ≤ D * (m * a) + n * (m * l))
    (near : B * (r * a) ≤ B * (l * b) + k * l * r) :
    B * (r * x) ≤ B * (m * l * b) + (k + D*n) * (m*l) * r := by
  have one := Nat.mul_le_mul_left (D*r) step
  have two := Nat.mul_le_mul_left m near
  subst B
  rw [Nat.mul_add] at one two
  rw [Nat.add_mul,Nat.add_mul,← Nat.add_assoc]
  have rest := Nat.add_le_add two (Nat.le_refl (D * r * (n * (m * l))))
  simp only [Nat.mul_comm,Nat.mul_left_comm] at one rest
  have joint := Nat.le_trans one rest
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using joint

theorem lift {xs : List X} {ys : List V} {k q : Nat}
    (view : X → V) (real : X → Salts → A) (sim : V → A)
    (near : LateMask.Close k q (xs.map view) ys)
    (bound : ∀ x ∈ xs, 2^256 * count salts (fun u => real x u ≠ sim (view x)) ≤ n * salts.length) :
    LateMask.Close 1 (k*q + 2^256*n) (xs.flatMap fun x => salts.map (real x)) (ys.map sim) := by
  intro P
  have step := events xs real (sim ∘ view) bound P
  have base := near (P ∘ sim)
  simp only [List.length_map,Proximity.count_map] at base
  have len : (xs.flatMap fun x => salts.map (real x)).length = salts.length * xs.length := by
    simp [List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  rw [List.length_map,len,Proximity.count_map,Nat.one_mul]
  exact combine (by decide) step base

-- Apply after a fixed-schedule row-view simulation such as GoldView.
-- Only the selected rows must be available from the view. Fold trees
-- computed from the full mixed vectors can be part of the observer.
def population (draws : List Coins) (salts : List Salts) (xs : List X)
    (view : X → V) (rows : X → Rows) (see : Observer V A n) :=
  (FrameView.withMask draws Prod.mk xs).flatMap fun (coins,x) =>
    salts.map fun hidden => s.actual coins (rows x) hidden see (view x)

def simulation (draws : List Coins) (ys : List V) (read : V → Rows)
    (see : Observer V A n) :=
  (FrameView.withMask draws Prod.mk ys).map fun (coins,y) => s.simulator coins (read y) see y

/-- The original error k*q/2^512 increases by at most n/2^256 in
    the ideal experiment. A single query budget covers every tree.
    The simulator takes only the public view and independent draws. -/
theorem close {xs : List X} {ys : List V} {k q : Nat}
    (draws : List Coins) (view : X → V) (rows : X → Rows) (read : V → Rows)
    (see : Observer V A n) (near : LateMask.Close k q (xs.map view) ys)
    (same : ∀ x ∈ xs, s.Covers (rows x) (read (view x))) (fresh : s.Fresh salts) :
    LateMask.Close 1 (k*q + 2^256*n)
      (s.population draws salts xs view rows see) (s.simulation draws ys read see) := by
  have prior := FrameView.product near draws Prod.mk
  let expose := fun p : Coins × X => (p.1,view p.2)
  have replace : FrameView.withMask draws Prod.mk (xs.map view) =
      (FrameView.withMask draws Prod.mk xs).map expose := by
    simp [FrameView.withMask,expose,List.map_flatMap,Function.comp_def]
  rw [replace] at prior
  apply lift expose (fun p u => s.actual p.1 (rows p.2) u see (view p.2))
    (fun p => s.simulator p.1 (read p.2) see p.2) prior
  intro p hp
  obtain ⟨coins,_,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact s.observe coins _ _ (same x hx) fresh see (view x)

-- Finite independent salt choices. Index by public tree identity and
-- absolute row, rather than allocating again for duplicate requests.
private theorem draw_count {T : Type} (alphabet : List T) (zero target : T)
    (k j : Nat) (hj : j < k+1) :
    count (Sampling.draws alphabet (k+1)) (fun xs => xs[j]?.getD zero = target) =
      count alphabet (· = target) * alphabet.length^k := by
  induction j generalizing k with
  | zero =>
    rw [Sampling.draws,← Sampling.total]
    generalize Sampling.draws alphabet k = tails
    induction alphabet with
    | nil => simp [count,total]
    | cons x xs rest =>
      rw [List.flatMap_cons,Proximity.count_append,Proximity.count_map,Distance.cons,
        Nat.add_mul,rest]
      simp only [List.getElem?_cons_zero,Option.getD_some]
      by_cases e : x = target
      · rw [← filter_count, List.filter_eq_self.mpr (by simp [e]),if_pos e,Nat.one_mul]
      · rw [count_zero (by simp [e]),if_neg e,Nat.zero_mul]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Sampling.draws,Nat.pow_succ,← Nat.mul_assoc,← ih k (by omega)]
      generalize Sampling.draws alphabet (k+1) = tails
      clear ih
      induction alphabet with
      | nil => simp [count,total]
      | cons x xs rest =>
        rw [List.flatMap_cons,Proximity.count_append,Proximity.count_map,rest]
        simp only [List.getElem?_cons_succ,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem marginal {d k j : Nat} (zero target : Fin d) (lt : j < k) :
    d * count (Sampling.draws (List.finRange d) k) (fun xs => xs[j]?.getD zero = target) ≤ d^k := by
  have once : (List.finRange d).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simp [Fin.ext_iff,Nat.ne_of_lt ij]
  have single := Distance.unique (P:=fun x => x = target) once (by grind)
  cases k with
  | zero => omega
  | succ k =>
    rw [draw_count _ _ _ k _ lt,List.length_finRange,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right (d^k) single)

def sites := s.trees.flatMap fun t => (List.range (2^s.height t)).map (t,·)

noncomputable def independent : List Salts :=
  (Sampling.draws (List.finRange (2^256)) s.sites.length).map fun xs a =>
    xs[s.sites.idxOf a]?.getD 0

theorem independent_size : s.independent.length = (2^256)^s.sites.length := by
  rw [independent,List.length_map,Sampling.total,List.length_finRange]

theorem independent_fresh : s.Fresh s.independent := by
  intro a live _ target
  have mem : a ∈ s.sites := List.mem_flatMap.mpr ⟨a.1,live.1,
    List.mem_map.mpr ⟨a.2,List.mem_range.mpr live.2,rfl⟩⟩
  have hj := List.idxOf_lt_length_iff.mpr mem
  rw [independent_size,independent,Proximity.count_map]
  exact marginal 0 target hj

-- Independent leaf digests and salts, one draw per site in each table.
-- This is lazy sampling: first fill the distinct honest leaf addresses,
-- then answer every other leaf address from the independent background.
-- The laws hold pointwise in that background and the parent oracle.
noncomputable def draws (background : Key → Word) (node : Parents) :=
  s.independent.flatMap fun opened =>
    s.independent.map fun labels => Coins.mk opened labels background node

theorem fixed {xs : List X} {ys : List V} {k q : Nat}
    (background : Key → Word) (node : Parents)
    (view : X → V) (rows : X → Rows) (read : V → Rows) (see : Observer V A n)
    (near : LateMask.Close k q (xs.map view) ys)
    (same : ∀ x ∈ xs, s.Covers (rows x) (read (view x))) :
    LateMask.Close 1 (k*q + 2^256*n)
      (s.population (s.draws background node) s.independent xs view rows see)
      (s.simulation (s.draws background node) ys read see) :=
  s.close _ view rows read see near same s.independent_fresh

end Schedule

#print axioms Schedule.commit_eq
#print axioms Schedule.packets_eq
#print axioms Schedule.observe
#print axioms Schedule.fixed
#print axioms Schedule.close
#print axioms Schedule.independent_fresh
end
end No.SaltedBatch
