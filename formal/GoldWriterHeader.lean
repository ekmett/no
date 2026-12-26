import GoldPaddedTape
import SingleRelease

/- Rearrange the independent fixed-length header into physical read
   order. The nonce can be fixed first, and the suffix is retained. -/
namespace No.GoldWriterHeader
open Encoding
open ProtectedCausal (base)
open ProtectedBytes (trees encode)
open SingleRelease (nonces)
noncomputable section
set_option exponentiation.threshold 520

abbrev Keys := {xs // xs ∈ LateMask.raw 3}
abbrev Salts (P : Record.Plan) :=
  {ss // ss ∈ Sampling.draws (List.finRange (2^256)) (trees P).sites.length}

noncomputable def salts (P : Record.Plan) :=
  (Sampling.draws (List.finRange (2^256)) (trees P).sites.length).attach

def size (P : Record.Plan) := 3*64 + 32 + ProtectedBytes.saltBytes P

def join {P : Record.Plan} (b : Bytes) (ks : Keys) (ss : Salts P) (tail : Bytes) :=
  encode 64 ks.val ++ (b ++ (encode 32 ss.val ++ tail))

theorem table (P : Record.Plan) :
    ((salts P).map fun ss => SimulationStep.table P ss.val).Perm (base P).independent := by
  apply List.Perm.of_eq
  rw [salts,List.attach_map_val (f:=SimulationStep.table P)]
  exact SimulationStep.tables P

theorem prior {P : Record.Plan} {b : Bytes} (len : b.length = 32) (ks : Keys) (ss : Salts P)
    {tape bits rest} (hit : GoldPaddedTape.scan ProverBytes.gold (ProtectedBytes.firstCount P)
      tape = some (bits,rest)) :
    GoldPaddedTape.prior P (join b ks ss tape) =
      some (⟨ks.val,⟨b,len⟩,SimulationStep.table P ss.val,bits⟩,rest) := by
  obtain ⟨m,draw⟩ := (GoldPaddedTape.scan_iff (d:=ProverBytes.gold) (by decide)).mp hit
  exact GoldPaddedTape.prior_iff.mpr ⟨LateMask.draw_length ks.property,ss.val,tape,m,
    LateMask.draw_length ss.property,rfl,rfl,draw⟩

private theorem keys :
    (nonces.flatMap fun b => (LateMask.raw 3).attach.map fun ks => encode 64 ks.val ++ b).Perm
      (ProverBytes.tape (3*64 + 32)) := by
  apply List.Perm.trans _ ProtectedBytes.keys_nonce
  have same (b : Bytes) : ((LateMask.raw 3).attach.map fun ks => encode 64 ks.val ++ b) =
      (LateMask.raw 3).map (fun ks => encode 64 ks ++ b) :=
    List.attach_map_val (f:=fun ks => encode 64 ks ++ b)
  simp only [same,nonces]
  exact MaskedView.swap _ _ (fun b ks => encode 64 ks ++ b)

private theorem salt_block (P : Record.Plan) :
    ((salts P).map fun ss => encode 32 ss.val).Perm
      (ProverBytes.tape (ProtectedBytes.saltBytes P)) := by
  rw [salts,List.attach_map_val (f:=encode 32)]
  exact ProtectedBytes.encoded 32 _

theorem tape (P : Record.Plan) (m : Nat) :
    (nonces.flatMap fun b => (LateMask.raw 3).attach.flatMap fun ks =>
      (salts P).flatMap fun ss => (ProverBytes.tape m).map (join b ks ss)).Perm
      (ProverBytes.tape (size P + m)) := by
  have split (a b : Nat) : ProverBytes.tape (a+b) =
      (ProverBytes.tape a).flatMap fun xs => (ProverBytes.tape b).map (xs ++ ·) :=
    FrameView.split_draws ..
  rw [size,Nat.add_assoc (3*64+32),split,split (ProtectedBytes.saltBytes P)]
  apply List.Perm.trans _ (keys.flatMap_right _)
  simp only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  apply GoldView.Script.groups
  intro b _
  apply GoldView.Script.groups
  intro ks _
  apply List.Perm.trans _ ((salt_block P).flatMap_right _)
  simp only [List.flatMap_map,List.append_assoc]
  exact List.Perm.refl _

#print axioms table
#print axioms prior
#print axioms tape
end
end No.GoldWriterHeader
