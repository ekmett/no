import EarlyAgreement
import SingleRun

/- One ideal sampled check after fixing the table and all public
   equations. N bounds the reciprocal point mass of a fresh challenge.
   It is independent of the characteristic of the arithmetic field. -/
namespace No.EarlyRun
open Classical FreshDraw Batch SingleRun EarlyAgreement
open Extraction (Domain lost)
variable {F I J Ω : Type} [Lean.Grind.Field F]
  {N n d : Nat} {pairs : List F} {g : F} {R : J → Residual F I} {t : I → Col F}
  {M : Col F} {localOnly : J → Bool} {is : List I} {js : List J} {out : Ω → Bool} {s : List Ω}

-- Fix M before drawing any weights. One fresh weight for every
-- plain or shifted column is followed by committed FRI layers, then
-- the 512 ordered queries. A stricter verifier may refuse additional
-- tapes.
def Run (N n d : Nat) (pairs : List F) (g : F) (R : J → Residual F I)
    (t : I → Col F) (localOnly : J → Bool) (M : Col F) (is : List I) (js : List J)
    (s : List Ω) (out : Ω → Bool) :=
  (∀ i, i ∈ is) ∧ (∀ j, j ∈ js) ∧
  ∃ pathOK : Ω → Bool, (∀ ω ∈ s, out ω = true → pathOK ω = true) ∧
    Weights N (fun h ws => Folds N
      (Queries pairs (Batch.sum M ws) pathOK) d pairs h)
      (columnsFor n g R t localOnly is js) s

-- Numerator at denominator N * 2^134.
def cost (N n m : Nat) := m*((lost n+1)*2^134) + (2*n*2^134+N)

def weightsCount (localOnly : J → Bool) (is : List I) (js : List J) :=
  2*is.length + js.length + (js.filter fun j => !(localOnly j)).length

theorem width :
    (columnsFor n g R t localOnly is js).length =
      weightsCount localOnly is js := by
  unfold weightsCount
  have left : (is.flatMap fun i => tests n (t i)).length = 2*is.length := by
    induction is with
    | nil => rfl
    | cons _ _ ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp [tests]; omega
  rw [columnsFor,List.length_append,left,Nat.add_assoc]
  congr 1
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,List.filter_cons]
    cases localOnly j <;> simp [tests] <;> omega

set_option exponentiation.threshold 520 in
theorem light (pos : 0 < N) (arity : pairs.length = 2*n) (radix : pairs.length = 2^d)
    (odd : (2:F) ≠ 0) (dom : Domain n (Combined.domain pairs))
    (game : Run N n d pairs g R t localOnly M is js s out)
    (thin : ¬ HeavyFor n pairs g R t localOnly) :
    N * 2^134 * Distance.count s (fun ω => out ω = true) ≤
      cost N n (weightsCount localOnly is js) * s.length := by
  rw [← width (n:=n) (g:=g) (R:=R) (t:=t)]
  obtain ⟨allI,allJ,pathOK,sub,play⟩ := game
  let b : Prices := ⟨N*2^134,0,0,2^134,N,Nat.mul_pos pos (Nat.two_pow_pos _),Nat.le_refl _⟩
  have scale : b.N ≤ b.field*N := Nat.le_of_eq (Nat.mul_comm _ _)
  have space := Extraction.room n dom.size
  rw [← dom.length] at space
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Distance.mono sub))
  apply Account.mixed (N:=b.N)
  change Covered b pathOK s (cost N n (columnsFor n g R t localOnly is js).length)
  unfold cost
  rw [← arity]
  apply weights M dom.distinct space pos scale play
  intro h ws next cols reg
  apply folds radix odd pos scale next
  intro tapes f paths rate clean
  rw [arity] at rate
  let ok := passes f (Batch.sum M ws)
  obtain ⟨read,law,hits⟩ := paths
  have few : 2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length ≤
      pairs.length^512 := Nat.le_of_not_gt fun many =>
    thin ⟨M,is,js,ws,f,ok,allI,allJ,cols,rate,reg,clean,fun _ _ hit => of_decide_eq_true hit,many⟩
  have mass := paths_le ok (by rw [radix]; exact Nat.two_pow_pos _) few law
  rw [← Nat.add_zero N]
  apply Account.fresh (event:=fun ω => read ω ∈ Sampling.draws pairs 512 ∧
    (read ω).all ok = true)
  · exact ⟨1,2^134,Nat.two_pow_pos _,by simp [b],by simpa using mass⟩
  apply Account.stop
  intro ω mem success
  obtain ⟨inside,miss⟩ := List.mem_filter.mp mem
  have refused := @of_decide_eq_true _ (@instDecidableNot _ (Classical.propDecidable _)) miss
  exact refused ⟨(hits ω inside).1,(hits ω inside).2.symm.trans success⟩

theorem heavy (pos : 0 < N) (arity : pairs.length = 2*n) (radix : pairs.length = 2^d)
    (odd : (2:F) ≠ 0) (dom : Domain n (Combined.domain pairs))
    (game : Run N n d pairs g R t localOnly M is js s out)
    (many : cost N n (weightsCount localOnly is js) * s.length <
      N * 2^134 * Distance.count s (fun ω => out ω = true)) :
    HeavyFor n pairs g R t localOnly :=
  Classical.byContradiction fun thin => Nat.not_lt_of_ge (light pos arity radix odd dom game thin) many

-- The early slot map and its authenticated columns may be shared by
-- any number of later tables, even if their equations or values differ.
theorem fixed {E : Type} (slot : E → I) (early : E → Col F)
    (same : ∀ i x, x ∈ Combined.domain pairs → t (slot i) x = early i x)
    (pos : 0 < N) (arity : pairs.length = 2*n) (radix : pairs.length = 2^d)
    (odd : (2:F) ≠ 0) (dom : Domain n (Combined.domain pairs))
    (perm : ((Combined.domain pairs).map (g*·)).Perm (Combined.domain pairs))
    (bound : BoundFor n R localOnly) (game : Run N n d pairs g R t localOnly M is js s out)
    (many : cost N n (weightsCount localOnly is js) * s.length <
      N * 2^134 * Distance.count s (fun ω => out ω = true)) :
    ∃ a, Valid n g R a ∧ ∀ i, a (slot i) = decode n (Combined.domain pairs) (early i) :=
  EarlyAgreement.fixed slot early same arity odd dom perm bound <|
    heavy pos arity radix odd dom game many

#print axioms width
#print axioms light
#print axioms heavy
#print axioms fixed
end No.EarlyRun
