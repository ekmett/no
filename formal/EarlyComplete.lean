import EarlyAgreement
import EarlyGeometry
import CausalFri
import MaskedMix

/- Honest early tables for the exact mixed composition. The table on
   the coset need only agree there with the interpolated columns.
   The strategy commits each layer before its fold challenge. -/
namespace No.EarlyComplete
open Polynomial Composition Batch EarlyAgreement
open Extraction (Domain Roots)
variable {F I J : Type} [Lean.Grind.Field F]
  {n : Nat} {rs xs pairs : List F} {g : F} {R : J → Residual F I}
  {a t : I → Col F} {localOnly : J → Bool} {is : List I} {js : List J}
  {ws : List (Col F × F)} {M : Col F}

private theorem both {v : Col F} (pos : 2 ≤ n) (fit : Fits xs (n-1) v) :
    ∀ w ∈ tests n v, Fits xs (2*n-1) w := by
  obtain ⟨p,deg,eq⟩ := fit
  intro w hw
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨p,deg.weaken (by omega),eq⟩
  · exact ⟨_,((power n).mul deg).weaken (by omega),fun x hx => by rw [eq x hx]⟩

-- A rotated equation has numerator degree ≤ 2n−1 and a quotient of
-- degree ≤ n−1. The extra factor Xⁿ is safe only on those quotients.
theorem column_fits (roots : Roots n rs) (dom : Domain n xs)
    (perm : (xs.map (g*·)).Perm xs) (bound : BoundFor n R localOnly)
    (deg : ∀ i, Degree (n-1) (a i)) (valid : Valid n g R a)
    (same : ∀ i x, x ∈ xs → a i x = t i x)
    (w : Col F) (hw : w ∈ columnsFor n g R t localOnly is js) :
    Fits xs (2*n-1) w := by
  rw [columnsFor,List.mem_append] at hw
  rcases hw with trace | equations
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp trace
    exact both dom.size ⟨a i,deg i,same i⟩ _ mem
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp equations
  have fit {d : Nat} (ok : RowBound n d (R j)) :
      Fits xs (d-n) (quotient n g R t j) := by
    have numerator : Degree d (eval R g a j) :=
      ok a (fun i x => a i (g*x)) deg (fun i => rotate (deg i) g)
    obtain ⟨p,hp,eq⟩ := HonestFri.divide numerator roots
      (fun x hx => valid x (roots.roots x hx) j) dom
    refine ⟨p,hp,fun x hx => ?_⟩
    have next := perm.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [eq x hx]
    unfold quotient eval
    dsimp only
    rw [show (fun i => a i x) = (fun i => t i x) from funext fun i => same i x hx,
      show (fun i => a i (g*x)) = (fun i => t i (g*x)) from funext fun i => same i _ next]
  have limit := bound j
  dsimp only at mem
  split at limit
  · rename_i here
    rw [if_pos here,List.mem_singleton] at mem
    subst w
    simpa only [show 3*n-1-n = 2*n-1 by omega] using fit limit.2
  · rename_i here
    rw [if_neg here] at mem
    apply both dom.size _ _ mem
    simpa only [show 2*n-1-n = n-1 by omega] using fit limit

theorem composition (roots : Roots n rs) (dom : Domain n xs)
    (perm : (xs.map (g*·)).Perm xs) (bound : BoundFor n R localOnly)
    (deg : ∀ i, Degree (n-1) (a i)) (valid : Valid n g R a)
    (same : ∀ i x, x ∈ xs → a i x = t i x)
    (cols : ws.map Prod.fst = columnsFor n g R t localOnly is js) :
    Fits xs (2*n-1) (Batch.sum (fun _ => 0) ws) := by
  apply HonestFri.mix_degree ⟨_,const _ 0,fun _ _ => rfl⟩
  rw [cols]
  exact column_fits roots dom perm bound deg valid same

theorem masked_composition (roots : Roots n rs) (dom : Domain n xs)
    (perm : (xs.map (g*·)).Perm xs) (bound : BoundFor n R localOnly)
    (deg : ∀ i, Degree (n-1) (a i)) (valid : Valid n g R a)
    (same : ∀ i x, x ∈ xs → a i x = t i x)
    (cols : ws.map Prod.fst = columnsFor n g R t localOnly is js) (mask : Degree (2*n-1) M) :
    Fits xs (2*n-1) (Batch.sum M ws) := by
  rw [MaskedMix.sum_eq]
  exact Fits.add ⟨M,mask,fun _ _ => rfl⟩ (composition roots dom perm bound deg valid same cols)

omit [Lean.Grind.Field F] in
private theorem rate (t : Sampling.Transcript F) :
    Sampling.bound t + 1 = 2^(HonestFri.betas t).length := by
  induction t with
  | constant => rfl
  | step v c t ih =>
    rw [Sampling.bound,HonestFri.betas,List.length_cons,Nat.pow_succ,← ih]; omega

-- A fixed strategy sees one challenge at a time. The arity check
-- rules out both a missing draw and a trailing challenge.
def follow : {d : Nat} → {p : Col F} → CausalFri.Strategy F d p →
    List F → Option (Sampling.Transcript F)
  | _,_,.last c,[] => some (.constant c)
  | _,_,.step v _ _ more,b::bs => (follow (more b) bs).map (.step v b)
  | _,_,_,_ => none

theorem followed {d : Nat} {p : Col F} (plan : CausalFri.Strategy F d p)
    (bs : List F) (len : bs.length = d) :
    ∃ t, follow plan bs = some t ∧ HonestFri.betas t = bs ∧ Sampling.values t = p ∧
      ∀ x, x ≠ 0 → Sampling.accepts t x := by
  induction plan generalizing bs with
  | last c =>
    obtain rfl := List.eq_nil_of_length_eq_zero len
    exact ⟨.constant c,rfl,rfl,rfl,fun _ _ => trivial⟩
  | step v next fold more ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨t,run,beta,values,all⟩ := ih b bs (Nat.succ.inj len)
      refine ⟨.step v b t,by rw [follow,run]; rfl,by rw [HonestFri.betas,beta],rfl,?_⟩
      intro x nz
      exact ⟨by rw [values]; exact fold b x nz,all (x*x) (by grind)⟩

-- The same initial polynomial supports every branch. The transcript
-- statement separately checks both signs and all fold equations.
def Ready (d : Nat) (pairs : List F) (v : Col F) :=
  ∃ p, Degree (2^d-1) p ∧ (∀ x ∈ Combined.domain pairs, p x = v x) ∧
    ∃ plan : CausalFri.Strategy F d p,
    ∀ bs : List F, bs.length = d → ∃ t, follow plan bs = some t ∧ HonestFri.betas t = bs ∧
      Sampling.values t = p ∧ Sampling.bound t = 2^d-1 ∧
      ∀ x ∈ pairs, Combined.Checked t v x

theorem of_fits {d : Nat} {v : Col F} (odd : (2:F) ≠ 0) (size : 2^d = 2*n)
    (dom : Domain n (Combined.domain pairs))
    (fit : Fits (Combined.domain pairs) (2*n-1) v) : Ready d pairs v := by
  obtain ⟨p,hp,agree⟩ := fit
  rw [← size] at hp
  obtain ⟨plan⟩ := CausalFri.strategy odd hp
  refine ⟨p,hp,agree,plan,?_⟩
  intro bs len
  obtain ⟨t,run,beta,e,all⟩ := followed plan bs len
  refine ⟨t,run,beta,e,?_,?_⟩
  · have hr := rate t
    rw [beta,len] at hr
    omega
  intro x hx
  have pos : x ∈ Combined.domain pairs := List.mem_append_left _ hx
  have neg : -x ∈ Combined.domain pairs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [Combined.Checked,e]
  exact ⟨all x (dom.nonzero _ pos),agree x pos,agree _ neg⟩

theorem ready {d : Nat} (odd : (2:F) ≠ 0) (size : 2^d = 2*n)
    (roots : Roots n rs) (dom : Domain n (Combined.domain pairs))
    (perm : ((Combined.domain pairs).map (g*·)).Perm (Combined.domain pairs))
    (bound : BoundFor n R localOnly) (deg : ∀ i, Degree (n-1) (a i))
    (valid : Valid n g R a) (same : ∀ i x, x ∈ Combined.domain pairs → a i x = t i x)
    (cols : ws.map Prod.fst = columnsFor n g R t localOnly is js) (mask : Degree (2*n-1) M) :
    Ready d pairs (Batch.sum M ws) :=
  of_fits odd size dom (masked_composition roots dom perm bound deg valid same cols mask)

-- Use the very same coset and permutation as the sampled reduction.
-- The prover may commit evaluations with any off-coset extension.
theorem gold (e : Air.Encoding F Goldilocks.p) (P : Nat) (fit : EarlyGeometry.depth P ≤ 30)
    (bound : BoundFor (2^EarlyGeometry.depth P) R localOnly)
    (deg : ∀ i, Degree (2^EarlyGeometry.depth P-1) (a i))
    (valid : Valid (2^EarlyGeometry.depth P) (EarlyGeometry.g e P) R a)
    (same : ∀ i x, x ∈ Combined.domain (EarlyGeometry.pairs e P) → a i x = t i x)
    (cols : ws.map Prod.fst = columnsFor (2^EarlyGeometry.depth P)
      (EarlyGeometry.g e P) R t localOnly is js)
    (mask : Degree (2*2^EarlyGeometry.depth P-1) M) :
    Ready (EarlyGeometry.depth P+1) (EarlyGeometry.pairs e P) (Batch.sum M ws) :=
  ready (EarlyGeometry.odd e) Nat.pow_succ' (EarlyGeometry.roots e P fit)
    (EarlyGeometry.domain e P fit) (EarlyGeometry.perm e P fit) bound deg valid same cols mask

#print axioms column_fits
#print axioms composition
#print axioms masked_composition
#print axioms followed
#print axioms of_fits
#print axioms ready
#print axioms gold
end No.EarlyComplete
