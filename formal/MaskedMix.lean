import HonestFri
import SingleRun

/- Prospective composition with a mask fixed alongside the trace before
   drawing any weights. The quotient receives the first fresh weight.
   The same mixed oracle supplies both signs for every sampled path.
   This file changes neither the native transcript nor its verifier. -/
namespace No.MaskedMix
open Extraction Batch Polynomial FreshDraw
variable {F : Type} [Lean.Grind.Field F] {n : Nat} {pairs xs rs : List F}
  {M : Col F} {u : F} {t : F → Air.Row F} {claim : Slot → F}
  {ws : List (Col F × F)}

def columns (n : Nat) (u : F) (t : F → Air.Row F) (claim : Slot → F) :=
  quotient n t :: components n u t claim

theorem width : (columns n u t claim).length = 16 := rfl

private theorem translate (M v : Col F) (ws : List (Col F × F)) :
    sum (fun x => M x + v x) ws = fun x => M x + sum v ws x := by
  induction ws generalizing v with
  | nil => rfl
  | cons a ws ih =>
    obtain ⟨w,c⟩ := a
    have eq : mix (fun x => M x + v x) w c = fun x => M x + mix v w c x := by
      funext x; unfold mix; grind
    rw [sum,eq,ih,sum]

theorem sum_eq (M : Col F) (ws : List (Col F × F)) :
    sum M ws = fun x => M x + sum (fun _ => 0) ws x := by
  simpa only [show (fun x => M x + 0) = M by funext; grind] using translate M (fun _ => 0) ws

-- The new payload differs from the ordinary honest composition by
-- (c-1) times the quotient. This includes a zero quotient weight.
theorem payload (deg : Air.TraceDegree t n) (roots : Roots n rs)
    (valid : Air.Valid (rs.map t)) (dom : Domain n xs) (outside : ∀ x ∈ xs, x ≠ u)
    (cols : ws.map Prod.fst = columns n u t (HonestFri.claims t u)) :
    Composition.Fits xs (2*n-1) (sum (fun _ => 0) ws) := by
  cases ws with
  | nil => contradiction
  | cons pair ws =>
    obtain ⟨v,c⟩ := pair
    obtain ⟨rfl,rest⟩ := List.cons.inj cols
    let Q := quotient n t
    have eq : mix (fun _ => 0) Q c = fun x => (c-1)*Q x + Q x := by
      funext x; unfold mix; grind
    rw [sum,eq,translate]
    obtain ⟨q,d,h⟩ := HonestFri.quotient_degree deg roots valid dom
    have extra : Composition.Fits xs (2*n-1) (fun x => (c-1)*Q x) :=
      ⟨_,d.scale (c-1),fun x hx => by rw [h x hx]⟩
    exact extra.add (HonestFri.composition deg roots valid dom outside rest)

theorem honest (mask : Degree (2*n-1) M) (deg : Air.TraceDegree t n) (roots : Roots n rs)
    (valid : Air.Valid (rs.map t)) (dom : Domain n xs) (outside : ∀ x ∈ xs, x ≠ u)
    (cols : ws.map Prod.fst = columns n u t (HonestFri.claims t u)) :
    Composition.Fits xs (2*n-1) (sum M ws) := by
  rw [sum_eq]
  exact Composition.Fits.add ⟨M,mask,fun _ _ => rfl⟩ (payload deg roots valid dom outside cols)

-- The mask M is arbitrary on the soundness side. Regularity covers
-- the first draw against M and Q, then the fifteen remaining draws.
def HeavyFor (M : Col F) (n : Nat) (pairs : List F) (cols : List (Col F)) :=
  ∃ (ws : List (Col F × F)) (folds : Sampling.Transcript F) (ok : F → Bool),
    ws.map Prod.fst = cols ∧
    Sampling.bound folds = 2*n-1 ∧
    regular (Combined.domain pairs) (2*n-1) (lost n) M ws ∧
    Proximity.Clean pairs folds (pairs.length/6) ∧
    (∀ x ∈ pairs, ok x = true → Combined.Checked folds (sum M ws) x) ∧
    pairs.length^512 < 2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length

def Heavy (M : Col F) (n : Nat) (pairs : List F) (t : F → Air.Row F) (u : F)
    (claim : Slot → F) :=
  HeavyFor M n pairs (columns n u t claim)

set_option exponentiation.threshold 520 in
theorem joint_for {cols : List (Col F)} (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (heavy : HeavyFor M n pairs cols) :
    Joint (Combined.domain pairs) (2*n-1) (lost n) M cols := by
  obtain ⟨ws,folds,ok,cols,rate,reg,clean,checked,many⟩ := heavy
  apply Classical.byContradiction
  intro far
  apply Nat.not_lt_of_ge _ many
  apply Combined.query_bound odd clean _ _ ok checked
  · rw [rate,arity]
    exact reg
  · rw [rate,arity,cols]
    exact far

theorem joint (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (heavy : Heavy M n pairs t u claim) :
    Joint (Combined.domain pairs) (2*n-1) (lost n) M (columns n u t claim) :=
  joint_for arity odd heavy

-- Forget only the mask approximation. The quotient and every trace
-- component still use the very same exceptional positions.
theorem good (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (heavy : Heavy M n pairs t u claim) :
    Good n (Combined.domain pairs) t claim u := by
  obtain ⟨bad,few,_,fits⟩ := joint arity odd heavy
  exact ⟨bad,few,fits _ List.mem_cons_self,fun _ h => fits _ (List.mem_cons_of_mem _ h)⟩

theorem extracted (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (dom : Domain n (Combined.domain pairs)) (outside : ∀ x ∈ Combined.domain pairs, x ≠ u)
    (heavy : Heavy M n pairs t u claim) :
    ∃ a, Extracted n (Combined.domain pairs) t a claim u :=
  Extraction.extract dom outside (good arity odd heavy)

-- The mask and the trace are fixed across all outside points.
-- Each point may have its own weights and fold transcript.
theorem constraints {us : List F} {v : F → Air.Row F}
    (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (dom : Domain n (Combined.domain pairs)) (roots : Roots n rs)
    (sep : us.Nodup) (many : n ≤ us.length)
    (away : ∀ u ∈ us, u^n ≠ 1 ∧ ∀ x ∈ Combined.domain pairs, x ≠ u)
    (heavy : ∀ u ∈ us, Heavy M n pairs t u (expected n rs v u)) :
    Air.Valid (rs.map v) := by
  intro row h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  apply Classical.byContradiction
  intro wrong
  exact Nat.not_lt_of_ge many (outside_count (t:=t) (v:=v) dom roots ⟨x,hx,wrong⟩ sep away
    (fun u hu => good arity odd (heavy u hu)))

-- Fresh q at each conditional history, in column order. The first
-- coefficient costs the same (lost n + 1)/q as each of the other 15.
open Classical SingleRun in
theorem exceptional {Ω : Type} {s : List Ω} {q : Nat} (pos : 0 < q)
    (M : Col F) (dom : Domain n xs) (read : Ω → List (Col F × F))
    (law : Weights q (fun h vs => ∀ ω ∈ h, read ω = vs) (columns n u t claim) s) :
    q * Distance.count s (fun ω => ¬regular xs (2*n-1) (lost n) M (read ω)) ≤
      16 * (lost n+1) * s.length := by
  let b : Prices := ⟨q,0,0,1,q,pos,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)⟩
  have room := Extraction.room n dom.size
  rw [← dom.length] at room
  let bad := fun ω => ¬regular xs (2*n-1) (lost n) M (read ω)
  have tree : Covered b (fun ω => decide (bad ω)) s
      ((columns n u t claim).length * ((lost n+1)*b.field) + 0) := by
    apply SingleRun.weights M dom.distinct room pos (by simp [b]) law
    intro h vs same _ reg
    apply Account.stop
    intro ω mem hit
    have fail := of_decide_eq_true hit
    unfold bad at fail
    rw [same ω mem] at fail
    exact fail reg
  simpa only [decide_eq_true_eq,bad,b,width,Nat.mul_one,Nat.add_zero] using Account.mixed tree

#print axioms sum_eq
#print axioms payload
#print axioms honest
#print axioms joint
#print axioms good
#print axioms extracted
#print axioms constraints
#print axioms exceptional
end No.MaskedMix
