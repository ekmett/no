import SimulationByteLaw
import SimulationSlot

/- One independent nonce, the label and salt tables and the two field
   scans. The shared background for adaptive queries is separate. -/
namespace No.SimulationSlotBytes
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open SingleRelease (Source nonces)
open SaltedBatch (Salts)
open SimulationIndexed (Action)
open SimulationStep (words sites table)
open SimulationFields (need)
open SimulationWords (labels)
open SimulationBytes (finish block trial)
open ProverBytes (tape)
open GoldWriterScan (overhead)
open LateMask (Close)

variable {P : Record.Plan} {A : Type} {c : Source P} {L : Nat}

def body (P : Record.Plan) (L : Nat) := 32*sites P + (32*sites P + need P L)
def size (P : Record.Plan) (L : Nat) := 32 + body P L

theorem allowance (lim : ProtectedSetup.Limits P) : size P 256 ≤ 491813184 := by
  simpa only [size,body,SimulationBytes.size,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
    SimulationBytes.allowance lim 0

def read (act : Salts → Action c A) (bs : Bytes) : A :=
  let width := 32*sites P
  let a := act (labels P ⟨(bs.take width).toArray⟩)
  let rest := bs.drop width
  finish a (labels P ⟨(rest.take width).toArray⟩) (rest.drop width)

-- For a fixed nonce, condition first on the independent labels. The
-- selected alphabet may depend on the resulting roots. The byte length
-- of the trial is the same on every branch, including early refusal.
private theorem split (act : Salts → Action c A) (L : Nat) :
    ((tape (body P L)).map (read act)).Perm
      ((words P).flatMap fun xs => trial c L (act (table P xs))) := by
  let width := 32*sites P
  let rest := fun ls (bs : Bytes) =>
    finish (act ls) (labels P ⟨(bs.take width).toArray⟩) (bs.drop width)
  have tab := SimulationWords.table c.limits
  apply (block (m:=width+need P L) tab rest).trans
  apply GoldView.Script.groups
  intro xs _
  exact block (m:=need P L) tab (finish (act (table P xs)))

theorem conditional (act : Salts → Action c A) (range : L ≤ 512)
    (live : 0 < (DependentMixture.mix (words P) fun xs => (act (table P xs)).law).length) :
    Close 1 (2*overhead L) ((tape (body P L)).map (read act))
      (DependentMixture.mix (words P) fun xs => (act (table P xs)).law) := by
  apply Close.symm
  apply FrameView.permute _ (split act L).symm
  apply Close.symm
  exact SimulationBytes.mix (words P) _ _ live (fun _ => SimulationBytes.live_trial c L _)
    (fun _ => SimulationBytes.trial_length c L _) (fun _ => SimulationBytes.action c L range _)

#print axioms allowance
#print axioms conditional

open SimulationBatch (Slot)
variable (c : Source P) (h : Suite)

def replay (bs : Bytes) : Slot :=
  read (SimulationSlot.run c h (bs.take 32)) (bs.drop 32)

noncomputable def distribution (L : Nat) : List Slot :=
  (tape (size P L)).map (replay c h)

noncomputable def ideal : List Slot :=
  DependentMixture.mix nonces (SimulationSlot.law c h)

theorem live (L : Nat) : 0 < (distribution c h L).length := by
  rw [distribution,List.length_map,ProverBytes.size]
  exact Nat.pow_pos (by decide)

-- Selection refusal or either exhausted scan yields the stopped slot.
-- A completed scan uses the actual selected continuation, including its
-- local table when rendering returns no frame.
theorem outcome (bs : Bytes) :
    let b := bs.take 32
    let width := 32*sites P
    let ls := labels P ⟨((bs.drop 32).take width).toArray⟩
    let rest := (bs.drop 32).drop width
    let p := SimulationIndexed.setup c h b
    let rs := (SimulationStep.reductions (ProtectedOracle.parents p) ls P).map Prod.fst
    replay c h bs = SimulationSlot.stop b ∨
      ∃ sel u, ∃ ok : ProtectedSetup.Chosen P sel u, ∃ t,
        SimulationSlot.run c h b ls = .draw ⟨sel,u,ok⟩ (fun _ => SimulationSlot.stop b)
          (SimulationSlot.send c h b ls ok rs) ∧
        SimulationFields.run c.limits ok (rest.drop width) = some t ∧
        replay c h bs = SimulationSlot.send c h b ls ok rs
          (labels P ⟨(rest.take width).toArray⟩) t := by
  dsimp only [replay,read,SimulationSlot.run,SimulationSlot.start]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i point
  dsimp only [finish]
  split
  · exact .inl rfl
  · rename_i hit
    exact .inr ⟨_,_,ProtectedSetup.accepted _ point,_,rfl,hit,rfl⟩

theorem nonce (bs : Bytes) : (replay c h bs).nonce = bs.take 32 := by
  rcases outcome c h bs with stop | ⟨_,_,_,_,_,_,sent⟩
  · rw [stop]
    rfl
  · rw [sent]
    rfl

#print axioms outcome
#print axioms nonce
#print axioms live

theorem ideal_live : 0 < (ideal c h).length := by
  apply DependentMixture.positive _ (fun b _ => SimulationSlot.live c h b)
  rw [nonces,ProverBytes.size]
  exact Nat.pow_pos (by decide)

-- A fixed byte allowance for every nonce gives each conditional
-- population its intended weight, independent of its alphabet size.
theorem close (range : L ≤ 512) :
    Close 1 (2*overhead L) (distribution c h L) (ideal c h) := by
  have nonceSplit := block (n:=32) (m:=body P L) (read:=id) (decode:=id) (xs:=nonces)
    (.refl _) (fun b => read (SimulationSlot.run c h b))
  apply Close.symm
  apply FrameView.permute _ nonceSplit.symm
  apply Close.symm
  apply SimulationBytes.mix nonces _ _ (ideal_live c h) _ (fun _ => List.length_map ..)
  · exact fun b => conditional (SimulationSlot.run c h b) range (SimulationSlot.live c h b)
  · intro b
    rw [List.length_map,ProverBytes.size]
    exact Nat.pow_pos (by decide)

#print axioms ideal_live
#print axioms close
end No.SimulationSlotBytes
