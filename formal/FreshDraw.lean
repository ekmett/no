import Candidates
import Permutation

/- Ideal finite experiments. Each occurrence of a tape has equal mass.
   A history restricts the list of remaining tapes. Nothing here derives
   a conditional law from a hash function or fixes a commitment opening. -/
namespace No.FreshDraw
open Classical Distance
variable {Ω α : Type}

/-- An accounting tree for the event `fail`. A split reveals information
    and can change the next experiment on each branch. A fresh step pays
    for its exceptions and continues on the surviving tapes. A repeated
    response needs no fresh step if its exceptions were already covered.
    Every terminal branch must rule out failure on its remaining tapes. -/
inductive Account (fail : Ω → Prop) (step : List Ω → (Ω → Prop) → Nat → Prop) :
    List Ω → Nat → Prop where
  | stop {s k} (safe : ∀ ω ∈ s, ¬fail ω) : Account fail step s k
  | split {s l r k} (partition : s.Perm (l ++ r))
      (left : Account fail step l k) (right : Account fail step r k) :
      Account fail step s k
  | fresh {s event cost k} (draw : step s event cost)
      (next : Account fail step (s.filter fun ω => decide (¬event ω)) k) :
      Account fail step s (cost+k)

private theorem remove_event (s : List Ω) (fail event : Ω → Prop) :
    count s fail ≤ count s event + count (s.filter fun ω => decide (¬event ω)) fail := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons ω s ih =>
    by_cases e : event ω <;> by_cases f : fail ω <;>
      simp [Distance.cons,e,f] at * <;> omega

/-- A common denominator allows different stage costs. The local rate
    must hold *conditionally*, for each history allowed by `step`. -/
theorem Account.bound {fail : Ω → Prop} {step s k} {den unit : Nat}
    (tree : Account fail step s k)
    (rate : ∀ s event cost, step s event cost →
      den * count s event ≤ cost * unit * s.length) :
    den * count s fail ≤ k * unit * s.length := by
  induction tree with
  | stop safe => simp [count_zero safe]
  | @split s l r k partition _ _ left right =>
    have eq : count s fail = count (l ++ r) fail := by
      rw [← filter_count,← filter_count]
      exact (partition.filter _).length_eq
    rw [eq,Proximity.count_append,partition.length_eq,List.length_append,
      Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add left right
  | @fresh s event cost k draw _ next =>
    apply Nat.le_trans (Nat.mul_le_mul_left den (remove_event s fail event))
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (rate s event cost draw)
      (Nat.le_trans next (Nat.mul_le_mul_left _ (List.length_filter_le _ _)))

-- Reuse can skip the charge only if the earlier history already rules
-- out this event. Merely reusing the same bytes does not establish that.
theorem Account.reuse {fail : Ω → Prop} {step s k} {event : Ω → Prop}
    (prior : ∀ ω ∈ s, ¬event ω)
    (next : Account fail step (s.filter fun ω => decide (¬event ω)) k) :
    Account fail step s k := by
  rw [List.filter_eq_self.mpr (fun ω h => decide_eq_true (prior ω h))] at next
  exact next

/-- Charge at most cost/N for one local bound n/d. This also permits
    separately justified charges for binding or authentication failures. -/
def Charge (N : Nat) (s : List Ω) (event : Ω → Prop) (cost : Nat) :=
  ∃ n d : Nat, 0 < d ∧ N*n ≤ cost*d ∧ d * count s event ≤ n * s.length

/-- Different branches can spend their remaining budget on different
    stages. Each path must respect the same prior total K. -/
theorem Account.mixed {fail : Ω → Prop} {N K : Nat} {s : List Ω}
    (tree : Account fail (Charge N) s K) :
    N * count s fail ≤ K * s.length := by
  rw [← Nat.mul_one K]
  apply tree.bound
  rintro s event cost ⟨n,d,pos,scale,localRate⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left N localRate)
  rw [Nat.mul_one,← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm d cost]
  exact Nat.mul_le_mul_right _ scale

/-- Maximum single-answer mass at the current history. -/
def Fresh (s : List Ω) (read : Ω → α) (den : Nat) :=
  ∀ a, den * count s (fun ω => read ω = a) ≤ s.length

private theorem cover {s : List Ω} {read : Ω → α} {den : Nat}
    (law : Fresh s read den) (as : List α) :
    den * count s (fun ω => read ω ∈ as) ≤ as.length * s.length := by
  induction as with
  | nil => rw [count_zero (by simp),Nat.mul_zero]; exact Nat.zero_le _
  | cons a as ih =>
    simp only [List.mem_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (as.length * _)]
    apply Nat.le_trans (Nat.mul_le_mul_left den (Distance.union s))
    rw [Nat.mul_add]
    exact Nat.add_le_add (law a) ih

/-- Turn a distinct-value count into a bound on tapes, retaining
    multiplicity even when many tapes produce the same answer. -/
theorem rare {s : List Ω} {read : Ω → α} {den limit : Nat} {bad : α → Prop}
    (law : Fresh s read den)
    (few : ∀ xs : List α, xs.Nodup → (∀ a ∈ xs, bad a) → xs.length ≤ limit) :
    den * count s (fun ω => bad (read ω)) ≤ limit * s.length := by
  let as := ((s.map read).filter fun a => decide (bad a)).eraseDups
  have mem (a : α) : a ∈ as ↔ a ∈ s.map read ∧ bad a := by
    simp [as,Permutation.mem_eraseDups]
  have small := few as (Permutation.nodup_eraseDups _) (fun a h => ((mem a).mp h).2)
  apply Nat.le_trans _ (Nat.mul_le_mul_right s.length small)
  apply Nat.le_trans _ (cover law as)
  exact Nat.mul_le_mul_left den (mono fun ω h b =>
    (mem _).mpr ⟨List.mem_map.mpr ⟨ω,h,rfl⟩,b⟩)

open CandidateMask Record SampledTrace

abbrev Word := Fin (2^128)
def candidate (x : Word) := PrimeCheck.modulus (key x.val)

theorem fresh_modulus {s : List Ω} {word : Ω → Word}
    (law : Fresh s (fun ω => (unpack (word ω)).1) (2^124)) :
    Fresh s (fun ω => candidate (word ω)) (2^124) := by
  intro q
  by_cases hit : ∃ ω ∈ s, candidate (word ω) = q
  · obtain ⟨ω,_,rfl⟩ := hit
    apply Nat.le_trans _ (law (unpack (word ω)).1)
    exact Nat.mul_le_mul_left _ (mono fun _ _ eq => (same_iff _ _).mp eq)
  · rw [count_zero (fun ω h eq => hit ⟨ω,h,eq⟩),Nat.mul_zero]
    exact Nat.zero_le _

-- The fixed record can vary across histories, but not within a draw.
-- Count even a certifiable candidate that the actual witness would miss.
inductive Trial (D : Nat) : List Ω → (Ω → Prop) → Nat → Prop where
  | candidateDraw {s : List Ω} {p : Plan} {inputs xs} (word : Ω → Word)
      (ready : prepare p inputs = some xs) (bad : check p inputs = false)
      (cap : (Bridge.bits p.width p.gates - 1) / 253 ≤ D)
      (law : Fresh s (fun ω => (unpack (word ω)).1) (2^124)) :
      Trial D s (fun ω => Candidates.Certified (candidate (word ω)) ∧
        FrequentAt p.gates (values xs) (candidate (word ω))) 1

theorem trial_rate {D cost : Nat} {s : List Ω} {event}
    (draw : Trial D s event cost) :
    2^124 * count s event ≤ cost * D * s.length := by
  cases draw with
  | @candidateDraw p inputs xs word ready bad cap law =>
    rw [Nat.one_mul]
    apply rare (bad:=fun q => Candidates.Certified q ∧ FrequentAt p.gates (values xs) q)
      (fresh_modulus law)
    intro qs unique hits
    obtain ⟨sep,large⟩ := Candidates.bounds unique (fun q h => (hits q h).1)
    exact Nat.le_trans (rejected ready bad sep large (fun q h => (hits q h).2)) cap

/-- At most Q fresh candidate queries on any branch. This includes
    unsuccessful draws and does not condition on finding a prime. -/
theorem candidates {fail : Ω → Prop} {D Q : Nat} {s : List Ω}
    (tree : Account fail (Trial D) s Q) :
    2^124 * count s fail ≤ Q * D * s.length :=
  tree.bound fun _ _ _ => trial_rate

open Air Bridge Extraction
variable {F : Type} [Lean.Grind.Field F] {s : List Ω}

/-- The linked table and domain are fixed before the outside draw.
    In the nonfrequent branch only a few eligible points can be heavy. -/
theorem outside {gs : List Gate} {v f : Values} {q n den : Nat}
    {padding : List (Row F)} {rs pairs : List F} {w t : F → Row F} {read : Ω → F}
    (ordinary : ¬FrequentAt gs v q) (e : Encoding F q) (odd : (2:F) ≠ 0)
    (link : Linked gs v f q) (checks : ∀ g ∈ gs, side v g)
    (order : rs.map w = gs.filterMap (lower (e.cast ∘ f)) ++ padding)
    (off : ∀ r ∈ padding, r.add = 0 ∧ r.mul = 0)
    (roots : Roots n rs) (arity : pairs.length = 2*n) (dom : Domain n (Combined.domain pairs))
    (law : Fresh s read den) :
    den * count s (fun ω => (read ω)^n ≠ 1 ∧
      (∀ x ∈ Combined.domain pairs, x ≠ read ω) ∧
      Heavy n pairs t (read ω) (expected n rs w (read ω))) ≤ (n-1) * s.length := by
  apply rare (bad:=fun u => u^n ≠ 1 ∧ (∀ x ∈ Combined.domain pairs, x ≠ u) ∧
    Heavy n pairs t u (expected n rs w u)) law
  intro us sep heavy
  apply Nat.le_of_not_gt
  intro many
  exact ordinary ⟨F, inferInstance, e,f,padding,n,rs,pairs,us,w,t,odd,link,checks,
    order,off,roots,arity,dom,sep,by omega,
    fun u h => ⟨(heavy u h).1,(heavy u h).2.1⟩,fun u h => (heavy u h).2.2⟩

theorem weight {read : Ω → F} {xs : List F} {q d r : Nat}
    (u v : Batch.Col F) (rest : List (Batch.Col F))
    (sep : xs.Nodup) (room : d+3*r < xs.length) (law : Fresh s read q) :
    q * count s (fun ω => Batch.helpful xs d r u v rest (read ω)) ≤ (r+1) * s.length :=
  rare (bad:=Batch.helpful xs d r u v rest) law fun _ => Batch.helpful_count sep room

theorem fold {read : Ω → F} {xs : List F} {q d r : Nat} (v : F → F)
    (odd : (2:F) ≠ 0) (nz : ∀ x ∈ xs, x ≠ 0)
    (sep : (Sampling.square xs).Nodup) (room : d+3*r < xs.length) (law : Fresh s read q) :
    q * count s (fun ω => Proximity.Lucky xs v d r (read ω)) ≤ (r+1) * s.length :=
  rare (bad:=Proximity.Lucky xs v d r) law fun _ => Proximity.lucky_count odd nz sep room

-- Each ordered query sequence has mass at most 1/m^512. Subsequent
-- coalescing or stricter checks may discard more sequences.
set_option exponentiation.threshold 520 in
omit [Lean.Grind.Field F] in
theorem paths_le {pairs : List F} {read : Ω → List F}
    (ok : F → Bool) (pos : 0 < pairs.length)
    (few : 2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length ≤
      pairs.length^512)
    (law : Fresh s read (pairs.length^512)) :
    2^134 * count s (fun ω => read ω ∈ Sampling.draws pairs 512 ∧
      (read ω).all ok = true) ≤ s.length := by
  let passing := (Sampling.draws pairs 512).filter (fun v => v.all ok)
  have mass := cover law passing
  simp only [passing,List.mem_filter] at mass
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=512) pos)
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ mass)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ few

set_option exponentiation.threshold 520 in
theorem paths {n : Nat} {pairs : List F} {t : F → Row F} {u : F} {claim : Slot → F}
    {ws : List (Batch.Col F × F)} {folds : Sampling.Transcript F} {read : Ω → List F}
    (light : ¬Heavy n pairs t u claim) (pos : 0 < pairs.length)
    (columns : ws.map Prod.fst = components n u t claim)
    (rate : Sampling.bound folds = 2*n-1)
    (weights : Batch.regular (Combined.domain pairs) (2*n-1) (lost n) (quotient n t) ws)
    (clean : Proximity.Clean pairs folds (pairs.length/6))
    (ok : F → Bool) (checked : ∀ x ∈ pairs,
      ok x = true → Combined.Checked folds (Batch.sum (quotient n t) ws) x)
    (law : Fresh s read (pairs.length^512)) :
    2^134 * count s (fun ω => read ω ∈ Sampling.draws pairs 512 ∧
      (read ω).all ok = true) ≤ s.length := by
  exact paths_le ok pos
    (Nat.le_of_not_gt fun many => light ⟨ws,folds,ok,columns,rate,weights,clean,checked,many⟩) law

#print axioms outside
#print axioms weight
#print axioms fold
#print axioms paths_le
#print axioms paths
#print axioms Account.bound
#print axioms Account.reuse
#print axioms Account.mixed
#print axioms rare
#print axioms fresh_modulus
#print axioms trial_rate
#print axioms candidates
end No.FreshDraw
