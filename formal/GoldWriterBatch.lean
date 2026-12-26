import GoldBatchRun
import GoldBatchProjection

/- Privacy for sequential padded writes. The caller selects the next
   checked assignment from the actual public transcript. One public
   suite answers the prelude, the writer and the continuing observer. -/
namespace No.GoldWriterBatch
open Encoding (Bytes)
open NativeCalls (Program)
open NativeWorld (Tape hashes)
open NativeFri (Suite)
open SingleRelease (Source Space Allocated)
open GoldWriterSpace (Supply)
open BatchAdaptive (Strategy Observer Event Output Prelude post)
open BatchPolicy (History Policy)
open ProverBytes.Draw (copiesOf)
open LateMask (Close)
noncomputable section
set_option exponentiation.threshold 520

variable {A B : Type} {P : Record.Plan} (c : Source P) (s : Space P)
    (r : Nat) (pre : Program B) (k : Strategy B A)
    (inputs : History B → List Nat) (policy : Policy B P)

def actual :=
  s.suites.flatMap fun x => streamed c pre k inputs (hashes x) r

private def usingSeeds (supply : Supply P) :=
  s.suites.flatMap fun x => original c pre k policy (hashes x) supply r

private def ordered :=
  s.suites.flatMap fun x =>
    (BatchPolicy.rows r (BatchPolicy.actual c s x)).map (BatchPolicy.interact k policy pre x)

private theorem times_pos {X : Type} {xs : List X} (pos : 0 < xs.length) :
    0 < (times r xs).length :=
  BatchHybrid.positive_map fun _ _ => pos

theorem actual_pos : 0 < (actual c s r pre k inputs).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [streamed,List.length_map]
  exact times_pos r (byte_pos P)

private theorem seeds_pos (supply : Supply P) :
    0 < (usingSeeds c s r pre k policy supply).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [original,List.length_map]
  exact times_pos r (population_pos supply)

variable {c s r pre k inputs policy} {extra : NativeRaw.Support} {blocks : Nat}
    {supply : Supply P}

private theorem realigned (ok : Allocated c s extra blocks)
    (same : s.tapes = GoldWriterSpace.population c.limits supply)
    (r : Nat) (pre : Program B) (k : Strategy B A) (policy : Policy B P) :
    ∃ m, 0 < m ∧ (ordered c s r pre k policy).Perm
      (copiesOf m (usingSeeds c s r pre k policy supply)) := by
  obtain ⟨m,pos,law⟩ := projection ok supply r
  let obs := fun z : List Seed × Suite =>
    execute pre k z.2 (z.1.map (field c policy z.2))
  have eq := law.map obs
  simp only [List.map_flatMap,List.map_map,Function.comp_def,copiesOf,
    List.map_flatten,List.map_replicate,obs] at eq
  refine ⟨m,pos,List.Perm.trans ?_ eq⟩
  unfold ordered
  apply GoldView.Script.groups
  intro x _
  rw [← mapped same x r,List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro vs hit
  simpa only [List.map_map,Function.comp_def] using interact c pre k policy x hit

-- The same conditional hybrid used by BatchPolicy.adaptive. All
-- background suites have the same number of real writer positions,
-- so their ordered product admits direct averaging.
private theorem transfer (old : List Bytes)
    (f : BatchManifest.Profile r pre (post k)) (ok : Allocated c s extra blocks)
    (same : s.tapes = GoldWriterSpace.population c.limits supply)
    (policy : Policy B P) :
    Close 1 (r * BatchPolicy.rate r f.Q f.N old.length)
      (usingSeeds c s r pre k policy supply) (BatchPolicy.ideal c s r pre k) := by
  obtain ⟨m,pos,perm⟩ := realigned ok same r pre k policy
  apply ProtectedCounts.diagonal _ pos
  apply LateMask.Close.symm
  apply FrameView.permute _ perm
  apply LateMask.Close.symm
  have each := fun x hx => BatchPolicy.conditional old f ok (x:=x) hx policy
  refine ProtectedCounts.uniform_mix _ _ _ (m:=(times r (slots s supply)).length)
    (fun x hit => ⟨(each x hit).1,(each x hit).2.1⟩) ?_
    (fun x hit => (each x hit).2.2)
  intro x _
  rw [List.length_map,← mapped same,List.length_map]

theorem production (old : List Bytes)
    (f : BatchManifest.Profile r pre (post k)) (ok : Allocated c s extra blocks)
    (same : s.tapes = GoldWriterSpace.population c.limits supply)
    (valid : ∀ past, Record.check P (inputs past) = true) :
    0 < (actual c s r pre k inputs).length ∧
    0 < (BatchPolicy.ideal c s r pre k).length ∧
    Close 1 (r * (3*2^256 + BatchPolicy.rate r f.Q f.N old.length))
      (actual c s r pre k inputs) (BatchPolicy.ideal c s r pre k) := by
  obtain ⟨policy,orig⟩ := BatchPolicy.checked c inputs valid
  refine ⟨actual_pos ..,(BatchPolicy.privacy old f ok policy).2.1,?_⟩
  rw [Nat.mul_add]
  apply BatchHybrid.chain (seeds_pos c s r pre k policy supply) _ (transfer old f ok same policy)
  exact GoldWriterPool.average s.suites _ _
    (N:=(times r (byteTapes P)).length) (M:=(times r (population supply)).length)
    (fun _ _ => List.length_map ..) (fun _ _ => List.length_map ..)
    (fun x _ => fixed c pre k inputs policy (hashes x) supply r valid orig)

def Correct (c : Source P) (h : Suite) : Event → Prop
  | .read e => e.reply = e.query.answer h
  | .release none => True
  | .release (some b) => GoldCRTReader.verify h c.fuel .padded c.text b = true

private theorem success {h : Suite} (law : NativeJoint.Xof h) {xs : List Nat} {t b : Bytes}
    (hit : release c h xs t = some b) : GoldCRTReader.verify h c.fuel .padded c.text b = true := by
  rw [release,GoldPaddedStream.exact,GoldPaddedWriter.prove_eq] at hit
  obtain ⟨⟨_,_⟩,made,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (GoldPaddedWriter.file_ok law made).2.1

private theorem consistent (c : Source P) (inputs : History B → List Nat)
    {h : Suite} (law : NativeJoint.Xof h) (first : Prelude B)
    (p : Observer A) (es : List Event) (ts : List Bytes) :
    ∀ e ∈ (play h first p es (ts.map (raw c inputs h))).1, Correct c h e := by
  induction p generalizing es ts with
  | stop => simp [play]
  | ask q next ih =>
    rw [play]
    exact List.forall_mem_cons.mpr ⟨rfl,ih _ _ _⟩
  | attempt next ih =>
    cases ts with
    | nil => simp [play]
    | cons t ts =>
      rw [List.map_cons,play]
      refine List.forall_mem_cons.mpr ⟨?_,ih _ _ _⟩
      dsimp only [raw]
      cases hit : release c h (inputs (first,es)) t with
      | none => trivial
      | some b => exact success law hit

-- Every returned proof verifies on the very suite that answered all
-- prelude and interleaved calls. Refusals stay in the transcript.
theorem verified {out : Output B A} (hit : out ∈ actual c s r pre k inputs) :
    ∃ x ∈ s.suites, out.1 = pre.run (hashes x) ∧
      ∀ e ∈ out.2.1, Correct c (hashes x) e := by
  obtain ⟨x,mem,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨ts,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨x,mem,rfl,consistent c inputs (NativeWorld.xof x) _ _ _ ts⟩

-- The simulator runs the same online caller with a sequence of
-- optional frames that takes no assignment input.
private theorem replay (h : Suite) (first : Prelude B)
    (p : Observer A) (es : List Event) (fs : List (Option Bytes)) :
    (BatchAdaptive.compile p fs).value h =
      play h first p es (fs.map fun f _ => f) := by
  induction p generalizing es fs with
  | stop => rfl
  | ask q next ih =>
    rw [BatchAdaptive.compile,play]
    change Program.value h (_ >>= _) = _
    rw [Program.value_bind,ih _ (es ++ [.read ⟨q,q.answer h⟩])]
    rfl
  | attempt next ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      rw [BatchAdaptive.compile,List.map_cons,play,Program.value_bind,ih _ (es ++ [.release f])]
      rfl

theorem same_caller (pre : Program B) (k : Strategy B A) (x : Tape)
    (vs : List (BatchPolicy.Writer P)) :
    let h := BatchSuite.install P (hashes x) (BatchPolicy.layers vs)
    BatchPolicy.simulate k pre x vs =
      execute pre k h (vs.map fun v _ => v.simulated) := by
  simp only [BatchPolicy.simulate,execute]
  rw [replay _ (pre.run _) _ [],List.map_map]
  rfl

-- Provision the suite and the simulator independently of the policy.
-- Q counts prelude calls, N bounds interleaved byte requests, and the
-- finite byte allowance contributes three scan terms per attempt.
theorem adaptive (c : Source P) (r : Nat) (pre : Program B) (k : Strategy B A)
    (old : List Bytes) (extra : NativeRaw.Support) (blocks : Nat) :
    let f := BatchManifest.plan r pre (post k)
    ∃ L s, Allocated c s (f.support ++ extra ++ PublicSupport.addresses L)
      (max (max f.W blocks) L) ∧ BatchRelease.Stable c s ∧ BatchRelease.Logs f s ∧
      ∀ inputs : History B → List Nat, (∀ past, Record.check P (inputs past) = true) →
        0 < (actual c s r pre k inputs).length ∧
        0 < (BatchPolicy.ideal c s r pre k).length ∧
        Close 1 (r * (3*2^256 + BatchPolicy.rate r f.Q f.N old.length))
          (actual c s r pre k inputs) (BatchPolicy.ideal c s r pre k) := by
  intro f
  obtain ⟨L,stable⟩ := SingleRelease.threshold c
  obtain ⟨supply,s,ok,same⟩ := GoldWriterSpace.prepare c
    (f.support ++ extra ++ PublicSupport.addresses L) (max (max f.W blocks) L)
  have logs := (BatchRelease.combine old f ok
    (fun _ hit => List.mem_append_left _ (List.mem_append_left _ hit))
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))).1
  refine ⟨L,s,ok,?_,logs,fun _ valid => production old f ok same valid⟩
  intro p other source fuel d e equal
  have width : L ≤ 32*s.blocks := by
    have := Nat.le_trans (Nat.le_max_right ..) ok.widths
    omega
  exact stable p other source fuel d e (PublicSupport.of_width d.xof e.xof width
    (fun g m hit => equal g m (ok.addresses (List.mem_append_right _ hit))))

#print axioms realigned
#print axioms production
#print axioms verified
#print axioms same_caller
#print axioms adaptive
end
end No.GoldWriterBatch
