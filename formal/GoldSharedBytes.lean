import SimulationBytePrivacy
import SimulationByteRun
import GoldSharedPadded

/- Specialize the padded part of the shared oracle experiment to
   the finite simulator tape. The writer, suite population, support
   and horizon are unchanged. -/
namespace No.GoldShared
open Encoding (Bytes)
open NativeCalls (Program Entry)
open SingleRelease (Space Source)
open GoldClaim (Agrees Satisfied verify)
open SimulationVerify (after accepted)
open SimulationBytes (distribution error)
open GoldWriterRelease (streamed)
open GoldPaddedRate (price)
open Distance (count)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type} {src : Source P} {prior : List Bytes}
    {before : Program B} {probe : List Entry × B → RawPrivacy.Observer A}
    {f : RawManifest.Profile before (after src probe)}
    {support : NativeRaw.Support} {horizon : Nat}

theorem Padded.bytes (law : Padded src prior before probe f support horizon)
    (fuel : src.fuel = 256) :
    ∃ s : Space P, s.support = support ∧ s.blocks = horizon ∧
      let worlds := NativeWorld.pool support horizon
      let sim := distribution src s f.N 256 before (after src probe)
      let err := error prior f 256
      ∀ q, Linked q src.text P → Holds q src.text P →
        0 < sim.length ∧ (∀ v ∈ sim, Replayed src probe q v) ∧
        2^512 * worlds.length * count sim (fun v => accepted v = false) ≤
          (2^256 * price worlds.length (2^20+68) + err * worlds.length) * sim.length ∧
        ∀ xs, Record.check P xs = true →
          let issued := streamed src s before (after src probe) xs
          0 < issued.length ∧ LateMask.Close 1 err issued sim := by
  obtain ⟨s,rfl,rfl,base⟩ := law
  refine ⟨s,rfl,rfl,?_⟩
  intro worlds sim err q agree sat
  obtain ⟨live,_,_,writers⟩ := base q agree sat
  have step := (SimulationBytes.demand src f.N 256 before (after src probe) s (by decide)).symm
  have near (xs) (valid : Record.check P xs = true) :
      let issued := streamed src s before (after src probe) xs
      0 < issued.length ∧ LateMask.Close 1 err issued sim := by
    obtain ⟨pos,_,_,bound,_⟩ := writers xs valid
    exact ⟨pos,BatchHybrid.chain live bound step⟩
  refine ⟨SimulationBytes.positive ..,?_,?_,near⟩
  · intro v hit
    obtain ⟨x,_,inside⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
    have vd (h : NativeFri.Suite) : GoldVerifierInput.verdict h src.fuel .padded src.text q =
        GoldCRTReader.verify h src.fuel .padded src.text := funext fun _ => agree.verdict_eq
    rw [Replayed,← fuel]
    simp only [vd,SimulationBytes.replay]
    exact SimulationBytes.verdict src _ _ _ before probe f (NativeWorld.xof x) _ _
  · obtain ⟨xs,valid⟩ := agree.exact.mp sat
    obtain ⟨pos,close⟩ := near xs valid
    apply simulated_rate pos _ close
    obtain ⟨_,_,bound,_,_⟩ := writers xs valid
    obtain ⟨size,_,refusals⟩ := GoldPaddedRate.count_eq src fuel before probe s xs
    rw [size,refusals]
    simpa only [PaddedVerified,agree.verdict_eq,GoldPaddedRate.Verified] using bound

#print axioms Padded.bytes
end
end No.GoldShared
