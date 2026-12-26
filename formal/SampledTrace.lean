import Extraction
import Triangle

/- Deterministic counting theorem, from prepared records to sampled paths.
   It assumes a fixed integer opening, a valid prime-field encoding and
   authenticated oracle responses. The commitment, transcript and the
   correspondence with the executable verifier are separate obligations. -/
namespace No.SampledTrace
open Air Extraction Bridge Record
variable {F : Type} [Lean.Grind.Field F]

-- More than a 2^-134 fraction of query sequences pass after fixing the
-- oracle layers. The prover may choose a new transcript and composition
-- for each outside challenge. Coefficient and fold exceptions are explicit.
def Heavy (n : Nat) (pairs : List F) (t : F → Row F) (u : F) (claim : Slot → F) :=
  ∃ (ws : List (Batch.Col F × F)) (folds : Sampling.Transcript F) (ok : F → Bool),
    ws.map Prod.fst = components n u t claim ∧
    Sampling.bound folds = 2*n-1 ∧
    Batch.regular (Combined.domain pairs) (2*n-1) (lost n) (quotient n t) ws ∧
    Proximity.Clean pairs folds (pairs.length/6) ∧
    (∀ x ∈ pairs, ok x = true → Combined.Checked folds (Batch.sum (quotient n t) ws) x) ∧
    pairs.length^512 < 2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length

set_option exponentiation.threshold 520 in
theorem heavy_joint {n : Nat} {pairs : List F} {t : F → Row F} {u : F} {claim : Slot → F}
    (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0) (heavy : Heavy n pairs t u claim) :
    Good n (Combined.domain pairs) t claim u := by
  obtain ⟨ws, folds, ok, columns, rate, weights, clean, checked, many⟩ := heavy
  apply Classical.byContradiction
  intro far
  exact Nat.not_lt_of_ge (query_or_near arity rate columns odd clean weights ok checked far) many

-- A characteristic admits a fixed evaluation table with at least n
-- distinct eligible outside challenges having too many passing paths.
def Frequent (F : Type) [Lean.Grind.Field F] (gs : List Gate) (v : Values) (q : Nat) :=
  ∃ (e : Encoding F q) (f : Values) (padding : List (Row F))
    (n : Nat) (rs pairs us : List F) (prescribed t : F → Row F),
    (2:F) ≠ 0 ∧
    Linked gs v f q ∧ (∀ g ∈ gs, side v g) ∧
    rs.map prescribed = gs.filterMap (lower (e.cast ∘ f)) ++ padding ∧
    (∀ r ∈ padding, r.add = 0 ∧ r.mul = 0) ∧
    Roots n rs ∧ pairs.length = 2*n ∧ Domain n (Combined.domain pairs) ∧
    us.Nodup ∧ n ≤ us.length ∧
    (∀ u ∈ us, u^n ≠ 1 ∧ ∀ x ∈ Combined.domain pairs, x ≠ u) ∧
    ∀ u ∈ us, Heavy n pairs t u (expected n rs prescribed u)

-- This part needs only the prescribed rows and observed opening values.
-- The origin of the trace and any integer side checks are separate.
theorem valid_of_heavy {n : Nat} {rs pairs us : List F} {w t : F → Row F}
    (odd : (2:F) ≠ 0) (roots : Roots n rs) (arity : pairs.length = 2*n)
    (dom : Domain n (Combined.domain pairs)) (sep : us.Nodup) (many : n ≤ us.length)
    (away : ∀ u ∈ us, u^n ≠ 1 ∧ ∀ x ∈ Combined.domain pairs, x ≠ u)
    (heavy : ∀ u ∈ us, Heavy n pairs t u (expected n rs w u)) :
    Valid (rs.map w) := by
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  apply Classical.byContradiction
  intro wrong
  have few := outside_count (t:=t) (v:=w) dom roots ⟨x,hx,wrong⟩ sep away
    (fun u hu => heavy_joint arity odd (heavy u hu))
  exact Nat.not_lt_of_ge many few

theorem frequent_pass {gs : List Gate} {v : Values} {q : Nat}
    (h : Frequent F gs v q) : ∃ f, Pass gs v f q := by
  obtain ⟨e,f,tail,n,rs,pairs,us,w,t,odd,link,checks,order,off,
    roots,arity,dom,sep,many,away,heavy⟩ := h
  refine ⟨f,(trace_iff e link tail off).mpr ⟨checks,?_⟩⟩
  rw [← order]
  exact valid_of_heavy odd roots arity dom sep many away heavy

def FrequentAt (gs : List Gate) (v : Values) (q : Nat) :=
  ∃ (K : Type) (field : Lean.Grind.Field K), @Frequent K field gs v q

theorem rejected {p : Plan} {inputs xs qs}
    (prepared : prepare p inputs = some xs) (bad : check p inputs = false)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, FrequentAt p.gates (values xs) q) :
    qs.length ≤ (bits p.width p.gates - 1) / 253 := by
  obtain ⟨bound, rangeOK⟩ := prepare_iff.mp prepared
  apply accepted_count (range_ok rangeOK) _ sep large
  · intro q hq
    obtain ⟨K,field,frequent⟩ := passes q hq
    exact @frequent_pass K field _ _ _ frequent
  · intro ok
    have yes := (check_iff (p:=p) (inputs:=inputs)).mpr ⟨xs,bound,rangeOK,ok⟩
    rw [bad] at yes
    contradiction

open Lowering

theorem invalid {p : Program} {inputs xs qs}
    (resolved : Resolved p) (bad : ¬ Satisfies p inputs)
    (prepared : prepare (compile p) inputs = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, FrequentAt (compile p).gates (values xs) q) :
    qs.length ≤ (bits p.width (compile p).gates - 1) / 253 := by
  have rejectedPlan : check (compile p) inputs = false := by
    cases h : check (compile p) inputs with
    | false => rfl
    | true => exact False.elim (bad ((compile_iff resolved _).mp h))
  exact rejected prepared rejectedPlan sep large passes

theorem triangle {a b h x y s : Nat} {xs qs}
    (wrong : ¬ ((a = 7 ∧ b = 24) ∨ (a = 15 ∧ b = 20)))
    (prepared : prepare (compile (Triangle.program 256)) [a,b,h,x,y,s] = some xs)
    (sep : List.Pairwise Nat.Coprime qs) (large : ∀ q ∈ qs, 2^253 ≤ q)
    (passes : ∀ q ∈ qs, FrequentAt (compile (Triangle.program 256)).gates (values xs) q) :
    qs.length ≤ 2 := by
  have bad : ¬ Satisfies (Triangle.program 256) [a,b,h,x,y,s] :=
    fun sat => wrong (Triangle.only_two ((Triangle.witness_iff (by decide : 16 ≤ 256)
      _ _ _ _ _ _).mp sat).1)
  exact invalid (Triangle.resolved 256) bad prepared sep large passes

#print axioms valid_of_heavy
#print axioms frequent_pass
#print axioms rejected
#print axioms invalid
#print axioms triangle
end No.SampledTrace
