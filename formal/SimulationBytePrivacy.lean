import SimulationByteLaw

/- A finite-writer comparison on one sufficiently supported suite
   population. Both programs observe refusal as well as success. The
   verifier audit calls the actual reader on the observer's streams. -/
namespace No.SimulationBytes
open Encoding (Bytes)
open NativeCalls (Program Entry)
open SingleRelease (Source Space Allocated Logs)
open GoldWriterRelease (streamed)
open GoldWriterScan (overhead)
open LateMask (Close)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type} (c : Source P) (history : List Bytes)
    {before : Program B} {after : List Entry × B → RawPrivacy.Observer A}
    (f : RawManifest.Profile before after)

-- The real writer has three scans, the simulator two. Each scan's
-- shortage is charged separately from the ideal oracle comparison.
def error (L : Nat) := GoldWriterRelease.cost history f 256 + 2*overhead L

def Bound (s : Space P) :=
  ∀ L, L ≤ 512 → ∀ xs, Record.check P xs = true →
    let issued := streamed c s before after xs
    let sim := distribution c s f.N L before after
    0 < issued.length ∧ 0 < sim.length ∧ Close 1 (error history f L) issued sim

theorem transfer {s : Space P} {a k} (ok : Allocated c s a k) (logs : Logs f s)
    (law : GoldWriterRelease.Bound c history f s) : Bound c history f s := by
  intro L range xs valid
  obtain ⟨pos,live,near⟩ := GoldWriterRelease.production c history f law valid
  have same := approximates c s f ok logs range
  exact ⟨pos,positive ..,BatchHybrid.chain live near same.symm⟩

-- The threshold depends on the source and programs, never on a
-- particular assignment, nonce or random execution.
theorem production :
    ∃ names horizon, ∀ {support : NativeRaw.Support} {blocks : Nat},
      names ⊆ support → horizon ≤ blocks →
      ∃ s : Space P, s.support = support ∧ s.blocks = blocks ∧ Bound c history f s := by
  obtain ⟨_,s,_,all⟩ := GoldWriterExtension.privacy c history f
  refine ⟨s.support,s.blocks,?_⟩
  intro support blocks sub room
  obtain ⟨t,raw,size,_,ok,_,typed,bound⟩ := all sub room
  exact ⟨t,raw,size,transfer c history f ok typed.2.1 bound⟩

open SimulationVerify (ProbeBudget profile accepted emitted rejected)
variable (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A) {Q N : Nat}

theorem audit (prior : NativeIdeal.Budget before Q) (later : ProbeBudget before probe N) :
    let f := profile c before probe prior later
    let err := 5*2^256 + (3*2^254 + 2^256*(N + GoldFinish.perFile c.fuel) +
      2^256*(Q + history.length))
    ∃ names horizon, ∀ {support : NativeRaw.Support} {blocks : Nat},
      names ⊆ support → horizon ≤ blocks →
      ∃ s : Space P, s.support = support ∧ s.blocks = blocks ∧
        let sim := distribution c s f.N 256 before (SimulationVerify.after c probe)
        ∀ xs, Record.check P xs = true →
          let issued := streamed c s before (SimulationVerify.after c probe) xs
          0 < issued.length ∧ 0 < sim.length ∧ Close 1 err issued sim ∧
          2^512 * Distance.count sim rejected ≤ err * sim.length ∧
          Close 1 err (issued.map emitted) (sim.map accepted) := by
  intro f err
  obtain ⟨names,horizon,all⟩ := production c history f
  refine ⟨names,horizon,?_⟩
  intro support blocks sub room
  obtain ⟨s,raw,size,bound⟩ := all sub room
  refine ⟨s,raw,size,?_⟩
  intro sim xs valid issued
  obtain ⟨pos,live,near⟩ := bound 256 (by decide) xs valid
  have same : error history f 256 = err := by
    change (3*2^256 + (3*2^254 + 2^256*(N + GoldFinish.perFile c.fuel) +
      2^256*(Q + history.length))) + 2*2^256 = _
    unfold err
    omega
  rw [same] at near
  exact ⟨pos,live,near,SimulationVerify.events pos
    (fun _ hit => GoldWriterRelease.honest c s before probe xs hit) near⟩

#print axioms transfer
#print axioms production
#print axioms audit
end
end No.SimulationBytes
