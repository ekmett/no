import GoldRetry

/- First-issuance coverage of a sampled proof. The log records the
   actual challenges and ordered query points. Fold geometry and
   verdicts on the ordered sequence are derived separately. -/
namespace No.GoldIssued
open LinkedRetry Batch
variable {F : Type} [Lean.Grind.Field F] {p : Parameters}

def folds (h : History p) (i : Side) : F → F → Sampling.Transcript F → Prop
  | _, _, .constant _ => True
  | g, z, .step v c f =>
    Seen h (.fold i (Coset.points (2*(Sampling.bound f+1)) g z) v (Sampling.bound f)) c ∧
    folds h i (g*g) (z*z) f

structure Calls (h : History p) (i : Side) (pairs : List F) (g z : F)
    (mask : Col F) (ws : List (Col F × F)) (f : Sampling.Transcript F) (seq : List F) : Prop where
  weights : Weighted h i (Combined.domain pairs) mask ws
  betas : folds h i g z f
  queries : Seen h (.paths i pairs f (sum mask ws)) seq

variable {h : History p} {i : Side} {g z : F} {f : Sampling.Transcript F}

private theorem folded (logs : folds h i g z f) (odd : (2:F) ≠ 0)
    (cert : g^(Sampling.bound f + 1) = -1) (nz : z ≠ 0) :
    Folded h i (Coset.points (Sampling.bound f+1) g z) f := by
  induction f generalizing g z with
  | constant => exact .last
  | step v c f ih =>
    rw [Sampling.bound, show 2*Sampling.bound f+1+1 = 2*(Sampling.bound f+1) by omega] at cert ⊢
    have next := Coset.squared_certificate cert
    apply Folded.step (ys:=Coset.points (Sampling.bound f+1) (g*g) (z*z))
    · intro x hx
      apply Coset.nonzero cert odd nz
      rw [Coset.opposite _ cert]
      exact List.mem_append_left _ hx
    · rw [Coset.square_half]
      obtain ⟨k,hk⟩ := Coset.arity f
      rw [hk] at next ⊢
      exact Coset.distinct next odd (by grind)
    · exact Coset.fold_order z cert
    · exact logs.1
    · exact ih logs.2 next (by grind)

theorem checked {mask : Col F} {ws : List (Col F × F)} {cols : List (Col F)} {seq : List F}
    {n : Nat} (odd : (2:F) ≠ 0) (nz : z ≠ 0) (cert : g^(2*n) = -1)
    (pos : 2 ≤ n) (rows : p.rows i = n) (layout : ws.map Prod.fst = cols)
    (rate : Sampling.bound f = 2*n-1)
    (supported : seq ∈ Sampling.draws (Coset.points (2*n) g z) 512)
    (paths : ∀ x ∈ seq, Combined.Checked f (sum mask ws) x)
    (calls : Calls h i (Coset.points (2*n) g z) g z mask ws f seq) :
    Checked h i (Coset.points (2*n) g z) mask cols := by
  have size : Sampling.bound f + 1 = 2*n := by omega
  have layers := folded calls.betas odd (by rwa [size]) nz
  rw [size] at layers
  exact ⟨ws,f,seq,layout,calls.weights,layers,rows.symm ▸ rate,calls.queries,supported,
    List.all_eq_true.mpr fun x hx => @decide_eq_true _ (Classical.propDecidable _) (paths x hx)⟩

#print axioms checked
end No.GoldIssued
