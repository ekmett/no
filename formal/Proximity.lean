import Agreement
import Sampling

/- A small-radius many-round estimate for the idealized FRI transcript.
   Representatives name opposite pairs, and the next layer is indexed by
   their squares. The query paths share a single uniformly drawn start. -/
namespace No.Proximity
open No.Distance No.Polynomial No.Agreement No.Sampling
open Classical

variable {F : Type} [Lean.Grind.Field F]

def mix (f : F → F) (x c : F) := Fri.pair c x (f x) (f (-x))
def differs (p v : F → F) (x : F) := p x ≠ v x ∨ p (-x) ≠ v (-x)

-- Defined independently of the next commitment. For a non-exceptional
-- challenge, either the true fold is far or there is a close parent
-- polynomial whose disagreement cannot be masked by this challenge.
def Lucky (xs : List F) (v : F → F) (d r : Nat) (c : F) :=
  FoldFit xs v d r c ∧
  ¬ ∃ p, Degree (2*d+1) p ∧ count xs (differs p v) ≤ r ∧
    ∀ x ∈ xs, mix p x c = mix v x c → ¬ differs p v x

theorem lucky_count {xs cs : List F} {v : F → F} {d r : Nat}
    (odd : (2:F) ≠ 0) (nz : ∀ x ∈ xs, x ≠ 0)
    (sep : (square xs).Nodup) (room : d+3*r < xs.length)
    (distinct : cs.Nodup) (lucky : ∀ c ∈ cs, Lucky xs v d r c) :
    cs.length ≤ r+1 := by
  by_cases close : PairFit xs v (2*d+1) r
  · obtain ⟨p, small, near⟩ := close
    let miss := fun x c => differs p v x ∧ mix p x c = mix v x c
    have rows : ∀ x ∈ xs, count cs (miss x) ≤ if differs p v x then 1 else 0 := by
      intro x hx
      split
      · apply unique distinct
        intro a _ b _ ha hb
        have ne := nz x hx
        unfold miss differs mix Fri.pair at ha hb
        grind
      · rename_i same
        have zero : count cs (miss x) = 0 :=
          count_zero fun _ _ h => same h.1
        omega
    have cols : ∀ c ∈ cs, 1 ≤ count xs (fun x => miss x c) := by
      intro c hc
      have someBad : ∃ x ∈ xs, miss x c := by
        apply Classical.byContradiction
        intro no
        apply (lucky c hc).2
        exact ⟨p, small, near, fun x hx eq d => no ⟨x,hx,d,eq⟩⟩
      obtain ⟨x, hx, hit⟩ := someBad
      rw [← filter_count]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, @decide_eq_true _ (Classical.propDecidable _) hit⟩)
    have lower : cs.length ≤ Distance.total cs (fun c => count xs (fun x => miss x c)) := by
      clear distinct lucky rows
      induction cs with
      | nil => exact Nat.zero_le _
      | cons c cs ih =>
        have first := cols c (by simp)
        have rest := ih (fun b hb => cols b (by simp [hb]))
        rw [List.length_cons, Distance.total]
        omega
    rw [← exchange xs cs miss] at lower
    have upper : Distance.total xs (fun x => count cs (miss x)) ≤ count xs (differs p v) := by
      clear sep room nz near cols lower lucky
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x xs ih =>
        rw [Distance.total, Distance.cons]
        exact Nat.add_le_add (rows x (by simp)) (ih fun y hy => rows y (by simp [hy]))
    exact Nat.le_succ_of_le (Nat.le_trans (Nat.le_trans lower upper) near)
  · exact fold_gap odd nz sep room distinct close (fun c hc => (lucky c hc).1)

theorem count_map {A B : Type} (xs : List A) (f : A → B) (P : B → Prop) :
    count (xs.map f) P = count xs (fun x => P (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, Distance.cons, Distance.cons, ih]

theorem count_append {A : Type} (xs ys : List A) (P : A → Prop) :
    count (xs ++ ys) P = count xs P + count ys P := by
  induction xs with
  | nil => simp [count, Distance.total]
  | cons x xs ih =>
    rw [List.cons_append, Distance.cons, Distance.cons, ih, Nat.add_assoc]

private theorem accepts_sign (t : Transcript F) (x : F) :
    accepts t (-x) ↔ accepts t x := by
  cases t with
  | constant => rfl
  | step v c t =>
    simp only [accepts, show -x * -x = x*x by grind,
      show - -x = x by grind]
    have same : Fri.pair c (-x) (v (-x)) (v x) = Fri.pair c x (v x) (v (-x)) := by
      unfold Fri.pair
      by_cases h : x = 0 <;> by_cases h2 : (2:F) = 0 <;> grind
    rw [same]

-- 'xs' contains one representative from each opposite pair, in coset
-- order. Their squares enumerate the entire next layer in order.
inductive Clean : List F → Transcript F → Nat → Prop where
  | last : Clean xs (.constant c) r
  | step {xs ys : List F} {v : F → F} {c : F} {t : Transcript F} {r : Nat} :
      (∀ x ∈ xs, x ≠ 0) → (square xs).Nodup →
      square xs = ys ++ ys.map (fun y => -y) →
      bound t + 3*r < xs.length → ¬ Lucky xs v (bound t) r c →
      Clean ys t (r/2) → Clean xs (.step v c t) r

theorem path_agreement {xs : List F} {t : Transcript F} {r : Nat}
    (odd : (2:F) ≠ 0) (clean : Clean xs t r)
    (few : count xs (fun x => ¬ accepts t x) ≤ r) :
    ∃ p, Degree (bound t) p ∧
      ∀ x ∈ xs, accepts t x → ¬ differs p (values t) x := by
  induction clean with
  | @last _ c _ =>
    exact ⟨_, .constant c, fun _ _ _ => by simp [differs, values]⟩
  | @step xs ys v c t r nz sep layout room regular _ ih =>
    have child : count ys (fun y => ¬ accepts t y) ≤ r/2 := by
      have le : count (square xs) (fun y => ¬ accepts t y) ≤ r := by
        rw [square, count_map]
        exact Nat.le_trans (mono (Q:=fun x => ¬accepts (.step v c t) x) (fun _ _ no yes => no yes.2)) few
      rw [layout, count_append, count_map] at le
      simp only [accepts_sign] at le
      omega
    obtain ⟨p, hp, childOK⟩ := ih child
    have matchChild : ∀ x ∈ xs, accepts (.step v c t) x → mix v x c = p (x*x) := by
      intro x hx pass
      have y : x*x ∈ square xs := List.mem_map.mpr ⟨x,hx,rfl⟩
      rw [layout, List.mem_append] at y
      apply Eq.trans pass.1
      symm
      rcases y with pos | neg
      · exact not_not.mp fun bad => childOK _ pos pass.2 (.inl bad)
      · obtain ⟨a, ha, eq⟩ := List.mem_map.mp neg
        have ok : accepts t a := (accepts_sign t a).mp (eq.symm ▸ pass.2)
        rw [← eq]
        exact not_not.mp fun bad => childOK a ha ok (.inr bad)
    have near : FoldFit xs v (bound t) r c :=
      ⟨p,hp,Nat.le_trans (mono (fun x hx bad pass => bad (matchChild x hx pass))) few⟩
    have witness := Classical.byContradiction (fun missing => regular ⟨near, missing⟩)
    obtain ⟨f, hf, close, preserve⟩ := witness
    obtain ⟨g, hg, folded⟩ := Fri.honest_fold odd hf c
    have equal := common sep room few close close (hg.sub hp) (by
      intro x hx pass good _
      have pos : f x = v x := not_not.mp fun bad => good (.inl bad)
      have neg : f (-x) = v (-x) := not_not.mp fun bad => good (.inr bad)
      rw [← folded x (nz x hx), pos, neg, ← matchChild x hx (not_not.mp pass), mix]
      grind)
    refine ⟨f, hf, ?_⟩
    intro x hx pass
    apply preserve x hx
    rw [matchChild x hx pass, mix, folded x (nz x hx)]
    have := equal (x*x)
    grind

theorem robust_miss {xs : List F} {t : Transcript F} {r : Nat}
    (odd : (2:F) ≠ 0) (clean : Clean xs t r)
    (far : ¬ PairFit xs (values t) (bound t) r)
    (ok : F → Bool) (check : ∀ x ∈ xs, ok x = true → accepts t x) (k : Nat) :
    ((draws xs k).filter (fun v => v.all ok)).length ≤ (xs.length-(r+1))^k := by
  apply misses_at_least
  apply Nat.le_of_not_gt
  intro few
  have bad : count xs (fun x => ¬accepts t x) ≤ r := by
    have h := mono (xs:=xs) (P:=fun x => ¬accepts t x) (Q:=fun x => (!ok x) = true)
      (fun x hx no => by cases eq : ok x with
                        | false => simp [eq]
                        | true => exact False.elim (no (check x hx eq)))
    rw [← filter_count xs (fun x => (!ok x) = true)] at h
    have eq : (fun x => @decide ((!ok x) = true) (Classical.propDecidable _)) = fun x => !ok x := by
      funext x
      exact Bool.eq_iff_iff.mpr (by simp)
    rw [eq] at h
    omega
  obtain ⟨p, hp, agrees⟩ := path_agreement odd clean bad
  exact far ⟨p,hp,Nat.le_trans (mono (fun x hx err pass => agrees x hx pass err)) bad⟩

-- At rate 1/2 each round has m = 2(d+1) starting pairs. The initial
-- radius floor(m/6) halves along with the domain. The budget for unlucky
-- challenges sums the per-round cardinality bounds, not probabilities.
def exceptionalBudget (m : Nat) : Transcript F → Nat
  | .constant _ => 0
  | .step _ _ t => m/6+1 + exceptionalBudget (m/2) t

omit [Lean.Grind.Field F] in
theorem total_exceptional {t : Transcript F} {m : Nat} (rate : m = bound t + 1) :
    exceptionalBudget m t ≤ m := by
  induction t generalizing m with
  | constant => exact Nat.zero_le _
  | step v b t ih =>
    rw [bound] at rate
    have tail := ih (m:=m/2) (by omega)
    rw [exceptionalBudget]
    omega

theorem room_at_half_rate {d m : Nat} (rate : m = 2*(d+1)) :
    d+3*(m/6) < m := by omega

theorem half_radius {xs ys : List F}
    (domain : square xs = ys ++ ys.map (fun y => -y)) :
    xs.length/6/2 = ys.length/6 := by
  have len := congrArg List.length domain
  simp [square] at len
  omega

-- Convert a failure count to the integer 512-query bound.
set_option exponentiation.threshold 520 in
set_option maxRecDepth 4096 in
theorem numeric512 {α : Type} {xs : List α} (ok : α → Bool)
    (miss : ((draws xs 512).filter (fun v => v.all ok)).length ≤
      (xs.length-(xs.length/6+1))^512) :
    2^134 * ((draws xs 512).filter (fun v => v.all ok)).length ≤ xs.length^512 := by
  have sized : 6*(xs.length-(xs.length/6+1)) ≤ 5*xs.length := by omega
  have high := Nat.pow_le_pow_left sized 512
  rw [Nat.mul_pow, Nat.mul_pow] at high
  have numeric : 2^134 * 5^512 ≤ (6:Nat)^512 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (6:Nat)^512)
  calc
    _ = 2^134 * (6^512 * ((draws xs 512).filter (fun v => v.all ok)).length) := by
      rw [Nat.mul_left_comm]
    _ ≤ 2^134 * (5^512 * xs.length^512) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ miss) high)
    _ = 2^134 * 5^512 * xs.length^512 := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ numeric

-- 512 independent root draws. Compare integer counts by cross
-- multiplication so the numeric guarantee requires no real arithmetic.
set_option exponentiation.threshold 520 in
set_option maxRecDepth 4096 in
theorem draws512 {xs : List F} {t : Transcript F}
    (odd : (2:F) ≠ 0) (clean : Clean xs t (xs.length/6))
    (far : ¬ PairFit xs (values t) (bound t) (xs.length/6))
    (ok : F → Bool) (check : ∀ x ∈ xs, ok x = true → accepts t x) :
    2^134 * ((draws xs 512).filter (fun v => v.all ok)).length ≤ xs.length^512 := by
  have miss := robust_miss odd clean far ok check 512
  exact numeric512 ok miss

#print axioms total_exceptional
#print axioms draws512
#print axioms path_agreement
#print axioms robust_miss
#print axioms lucky_count
end No.Proximity
