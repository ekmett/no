import GoldWriterRelease
import GoldPaddedStream
import GoldWriterOrdinary
import SimulationVerify

/- Compare a finite stream of independent bytes to the public
   simulator. The observer sees both byte-call logs, both return
   values and one optional frame. Internal cursor state is private. -/
namespace No.GoldWriterRelease
open Encoding (Bytes)
open NativeCalls (Entry Program)
open NativeWorld (hashes)
open SingleRelease (Source Space Allocated Observation)
open GoldWriterScan (overhead budget)
open LateMask (Close)
noncomputable section
set_option exponentiation.threshold 520

variable {P : Record.Plan} {A B : Type} (c : Source P)
  (history : List Bytes) {pre : Program B} {post : List Entry × B → RawPrivacy.Observer A}
  (f : RawManifest.Profile pre post)

def cost (L : Nat) := 3*overhead L + (3*2^254 + 2^256*f.N + 2^256*(f.Q + history.length))

def required (P : Record.Plan) (L : Nat) := GoldWriterHeader.size P + budget P L

theorem allowance (P : Record.Plan) :
    required P 256 = GoldPaddedStream.limit P := by
  rw [required,GoldPaddedStream.limit]
  dsimp only
  rw [GoldPaddedTape.salt_count]
  rfl

theorem positive_real (s : Space P) (pre : Program B)
    (post : List Entry × B → RawPrivacy.Observer A) (xs : List Nat) (n : Nat) :
    0 < (real c s pre post xs n).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map,ProverBytes.size]
  exact Nat.pow_pos (by decide)

def Bound (s : Space P) :=
  ∀ xs, Record.check P xs = true →
    0 < (SimulationRelease.ideal f.N pre post c s).length ∧
    ∀ L n, L ≤ 512 → required P L ≤ n →
      0 < (real c s pre post xs n).length ∧
      Close 1 (cost history f L) (real c s pre post xs n)
        (SimulationRelease.ideal f.N pre post c s)

theorem transfer {s : Space P} {a : NativeRaw.Support} {k : Nat}
    {supply : GoldWriterSpace.Supply P}
    (align : Aligned c supply) (ok : Allocated c s a k)
    (same : s.tapes = GoldWriterSpace.population c.limits supply)
    (typed : SingleRelease.Conclusion c s history f) : Bound c history f s := by
  intro xs valid
  obtain ⟨w,orig,_,active,live,close⟩ := SimulationRelease.transfer c s history f typed xs valid
  refine ⟨live,?_⟩
  intro L n range room
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [required,Nat.add_assoc]
  exact ⟨positive_real ..,BatchHybrid.chain active
    (compare align ok same range (Nat.le_add_right ..) valid orig history f) close⟩

def streamed (s : Space P) (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (xs : List Nat) :=
  s.suites.flatMap fun x => (ProverBytes.tape (GoldPaddedStream.limit P)).map fun bytes =>
    let h := hashes x
    let out := GoldPaddedStream.replay (GoldPaddedStream.program h c xs) bytes
    observe before after h (out.map Prod.fst)

theorem streamed_eq (s : Space P) (before : Program B) (after : List Entry × B → RawPrivacy.Observer A)
    (xs : List Nat) :
    streamed c s before after xs = real c s before after xs (required P 256) := by
  simp only [streamed,real,allowance,GoldPaddedStream.exact]
  rfl

theorem production {s : Space P} (privacy : Bound c history f s)
    {xs : List Nat} (valid : Record.check P xs = true) :
    0 < (streamed c s pre post xs).length ∧
    0 < (SimulationRelease.ideal f.N pre post c s).length ∧
    Close 1 (3*2^256 + (3*2^254 + 2^256*f.N + 2^256*(f.Q + history.length)))
      (streamed c s pre post xs) (SimulationRelease.ideal f.N pre post c s) := by
  rw [streamed_eq]
  obtain ⟨live,all⟩ := privacy xs valid
  obtain ⟨pos,law⟩ := all 256 _ (by decide) (Nat.le_refl _)
  exact ⟨pos,live,law⟩

-- This is a pointwise guarantee on every real stream, independently
-- of the probability comparison and the available number of bytes.
theorem verified (s : Space P) (pre : Program B)
    (post : List Entry × B → RawPrivacy.Observer A) (xs : List Nat) (n : Nat)
    {out : Observation B A} (hit : out ∈ real c s pre post xs n) :
    ∃ x ∈ s.suites, let h := hashes x
                    out.1 = pre.run h ∧ out.2.2 = (post out.1 out.2.1).run h ∧
                    ∀ proof, out.2.1 = some proof →
                      GoldCRTReader.verify h c.fuel .padded c.text proof = true := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hit
  obtain ⟨bytes,_,rfl⟩ := List.mem_map.mp h
  refine ⟨x,hx,rfl,rfl,?_⟩
  intro proof yes
  obtain ⟨⟨_,_⟩,read,rfl⟩ := Option.map_eq_some_iff.mp yes
  exact (GoldPaddedWriter.sound (NativeWorld.xof x) read).2.1

theorem complete :
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      SingleRelease.Stable c s pre post ∧ SingleRelease.Conclusion c s history f ∧ Bound c history f s := by
  obtain ⟨L,stable⟩ := SingleRelease.sufficient c f
  obtain ⟨supply,s,ok,same⟩ :=
    GoldWriterSpace.prepare c (f.support ++ PublicSupport.addresses L) (max f.W L)
  have law := SingleRelease.combine c s history f ok
    (fun _ mem => List.mem_append_left _ mem) (Nat.le_max_left ..)
  exact ⟨L,s,ok,stable s ok law.2.1,law,transfer c history f (GoldWriterOrdinary.align c supply) ok same law⟩

-- Specialize to the public stream allowance. The allocation, model and
-- both observer budgets are fixed before the assignment is chosen.
theorem finite (before : Program B) (after : List Entry × B → RawPrivacy.Observer A) :
    let f := RawManifest.plan before after
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      ∀ xs, Record.check P xs = true →
        0 < (streamed c s before after xs).length ∧
        0 < (SimulationRelease.ideal f.N before after c s).length ∧
        Close 1 (cost history f 256)
          (streamed c s before after xs) (SimulationRelease.ideal f.N before after c s) := by
  intro f
  obtain ⟨L,s,ok,_,_,law⟩ := complete c history f
  exact ⟨L,s,ok,fun _ => production c history f law⟩

open SimulationVerify (accepted emitted rejected after ProbeBudget profile)

theorem honest (s : Space P) (before : Program B)
    (probe : List Entry × B → RawPrivacy.Observer A) (xs : List Nat)
    {out : SimulationVerify.View B A} (hit : out ∈ streamed c s before (after c probe) xs) :
    accepted out = emitted out := by
  rw [streamed_eq] at hit
  obtain ⟨x,_,_,same,pass⟩ := verified c s _ _ _ _ hit
  change out.2.2.2.2 = out.2.1.isSome
  rw [same]
  change ((after c probe out.1 out.2.1).value (hashes x)).2 = _
  rw [SimulationVerify.verdict c probe (NativeWorld.xof x)]
  cases eq : out.2.1 with
  | none => rfl
  | some b => exact pass b eq

variable (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A) {Q N : Nat}

theorem audit
    (prior : NativeIdeal.Budget before Q) (later : ProbeBudget before probe N) :
    let f := profile c before probe prior later
    let err := cost history f 256
    ∃ L s, Allocated c s (f.support ++ PublicSupport.addresses L) (max f.W L) ∧
      let sim := SimulationRelease.ideal f.N before (after c probe) c s
      ∀ xs, Record.check P xs = true →
        let issued := streamed c s before (after c probe) xs
        0 < issued.length ∧ 0 < sim.length ∧ Close 1 err issued sim ∧
        2^512 * Distance.count sim rejected ≤ err * sim.length ∧
        Close 1 err (issued.map emitted) (sim.map accepted) := by
  intro f err
  obtain ⟨L,s,ok,_,_,law⟩ := complete c history f
  refine ⟨L,s,ok,?_⟩
  intro sim xs checked issued
  obtain ⟨pos,live,close⟩ := production c history f law checked
  exact ⟨pos,live,close,SimulationVerify.events pos
    (fun _ hit => honest c s before probe xs hit) close⟩

#print axioms allowance
#print axioms transfer
#print axioms streamed_eq
#print axioms production
#print axioms verified
#print axioms complete
#print axioms finite
#print axioms honest
#print axioms audit
end
end No.GoldWriterRelease
