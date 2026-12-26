import GoldAgenda
import GoldIssued

/- Attach the address of each first-exposure request to the evolving
   linear combination and to the authenticated fold it tests. -/
namespace No.GoldAgenda
open LinkedRetry Batch
variable {F : Type} [Lean.Grind.Field F]

def weights (p : Parameters) (side : Side) (key : Nat → Key) (xs : List F) :
    Col F → List (Col F × F) → List (Draw p)
  | _, [] => []
  | u, (v,c)::ws =>
    .issued (key 0) (.weight side xs u v (ws.map Prod.fst)) c ::
      weights p side (fun i => key (i+1)) xs (mix u v c) ws

def folds (p : Parameters) (side : Side) (key : Nat → Key) :
    F → F → Sampling.Transcript F → List (Draw p)
  | _, _, .constant _ => []
  | g, z, .step v c f =>
    .issued (key 0) (.fold side (Coset.points (2*(Sampling.bound f+1)) g z) v
      (Sampling.bound f)) c ::
      folds p side (fun i => key (i+1)) (g*g) (z*z) f

variable {p : Parameters} {side : Side} {key : Nat → Key} {log : History p}
  {u : Col F} {ws : List (Col F × F)} {xs : List F}
  {g z : F} {t : Sampling.Transcript F}

theorem weighted (recorded : Recorded log (weights p side key xs u ws)) :
    Weighted log side xs u ws := by
  induction ws generalizing key u with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨v,c⟩ := w
    rw [weights] at recorded
    exact ⟨recorded _ (.head _),ih (key:=fun i => key (i+1)) fun _ h => recorded _ (.tail _ h)⟩

theorem folded (recorded : Recorded log (folds p side key g z t)) :
    GoldIssued.folds log side g z t := by
  induction t generalizing key g z with
  | constant => trivial
  | step v c f ih =>
    rw [folds] at recorded
    exact ⟨recorded _ (.head _),ih (key:=fun i => key (i+1)) fun _ h => recorded _ (.tail _ h)⟩

def batch (p : Parameters) (side : Side) (weightKey foldKey : Nat → Key)
    (pathKey : Key) (pairs : List F) (g z : F) (mask : Col F)
    (ws : List (Col F × F)) (t : Sampling.Transcript F) (seq : List F) :=
  weights p side weightKey (Combined.domain pairs) mask ws ++ folds p side foldKey g z t ++
  [.issued pathKey (.paths side pairs t (sum mask ws)) seq]

theorem calls {wk fk : Nat → Key} {pk : Key} {seq : List F}
    (recorded : Recorded log (batch p side wk fk pk xs g z u ws t seq)) :
    GoldIssued.Calls log side xs g z u ws t seq := by
  rw [batch,append,append] at recorded
  exact ⟨weighted recorded.1.1,folded recorded.1.2,recorded.2 _ (.head _)⟩

#print axioms calls
end No.GoldAgenda
