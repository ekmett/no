import SimulationBatchCoverage
import SimulationSlotBytes

/- Split one finite tape into independent slots and a shared stream of
   background words. The public suite is fixed across the entire run. -/
namespace No.SimulationBatchBytes
set_option autoImplicit false
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program)
open BatchAdaptive (Strategy Output)
open SimulationBatch (Slot run)
open SingleRelease (Source Space)
open NativeWorld (hashes)
open ProverBytes (tape)
open LateMask (Close)
open DependentMixture (mix)

def size (P : Record.Plan) (r n L : Nat) := r * SimulationSlotBytes.size P L + 32*n

variable {P : Record.Plan} {A B : Type} (c : Source P)

def split (h : Suite) (L : Nat) : Nat → Bytes → List Slot × Bytes
  | 0, bs => ([],bs)
  | r+1, bs =>
    let m := SimulationSlotBytes.size P L
    let v := SimulationSlotBytes.replay c h (bs.take m)
    let tail := split h L r (bs.drop m)
    (v::tail.1,tail.2)

def replay (h : Suite) (r n L : Nat) (pre : Program B) (k : Strategy B A) (bs : Bytes) :
    Output B A :=
  let (vs,bg) := split c h L r bs
  run P h n pre k vs (SimulationWords.stream ⟨bg.toArray⟩)

noncomputable def distribution (s : Space P) (r n L : Nat) (pre : Program B) (k : Strategy B A) :=
  s.suites.flatMap fun x => (tape (size P r n L)).map (replay c (hashes x) r n L pre k)

theorem allowance (lim : ProtectedSetup.Limits P) (r n : Nat) :
    size P r n 256 ≤ r*491813184 + 32*n :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (SimulationSlotBytes.allowance lim)) _

theorem positive (s : Space P) (r n L : Nat) (pre : Program B) (k : Strategy B A) :
    0 < (distribution c s r n L pre k).length := by
  apply SaltedBatch.Schedule.positive_flat (NativeWorld.live ..)
  intro _
  rw [List.length_map,ProverBytes.size]
  exact Nat.pow_pos (by decide)

private theorem split_perm (h : Suite) (n L r : Nat)
    (out : List Slot → (Nat → SaltedBatch.Word) → A) :
    ((tape (size P r n L)).map fun b =>
      let data := split c h L r b
      out data.1 (SimulationWords.stream ⟨data.2.toArray⟩)).Perm
    ((BatchHybrid.product ((List.range r).map fun _ => SimulationSlotBytes.distribution c h L)).flatMap
      fun vs => (SimulationBackground.seeds n).map (out vs)) := by
  simp only [List.map_const',List.length_range]
  induction r generalizing out with
  | zero =>
    have perm := (SimulationWords.background n).map (out [])
    rw [List.map_map] at perm
    simpa only [split,size,Nat.zero_mul,Nat.zero_add,List.replicate_zero,
      BatchHybrid.product,List.flatMap_singleton,Function.comp_def] using perm
  | succ r ih =>
    have add : size P (r+1) n L = SimulationSlotBytes.size P L + size P r n L := by
      unfold size
      rw [Nat.succ_mul]
      omega
    rw [add,List.replicate_succ,BatchHybrid.product,List.flatMap_assoc]
    let read := SimulationSlotBytes.replay c h
    let rest := fun v b =>
      let data := split c h L r b
      out (v::data.1) (SimulationWords.stream ⟨data.2.toArray⟩)
    apply (SimulationBytes.block (m := size P r n L) (read := read) (decode := id)
      (xs := SimulationSlotBytes.distribution c h L)
      (n := SimulationSlotBytes.size P L) (by rw [List.map_id]; exact .refl _) rest).trans
    apply GoldView.Script.groups
    intro v _
    rw [List.flatMap_map]
    exact ih (fun vs => out (v::vs))

theorem distribution_close (s : Space P) (r n L : Nat) (pre : Program B)
    (k : Strategy B A) :
    Close 1 0 (distribution c s r n L pre k) (mix s.suites fun x =>
      (BatchHybrid.product ((List.range r).map fun _ =>
        SimulationSlotBytes.distribution c (hashes x) L)).flatMap fun vs =>
          (SimulationBackground.seeds n).map (run P (hashes x) n pre k vs)) := by
  have perm (h : Suite) :
      ((tape (size P r n L)).map (replay c h r n L pre k)).Perm
        ((BatchHybrid.product ((List.range r).map fun _ =>
          SimulationSlotBytes.distribution c h L)).flatMap fun vs =>
            (SimulationBackground.seeds n).map (run P h n pre k vs)) :=
    split_perm c h n L r (run P h n pre k)
  apply ProtectedCounts.uniform_mix (m := (tape (size P r n L)).length)
  · intro x _
    rw [← (perm (hashes x)).length_eq,List.length_map,ProverBytes.size]
    exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩
  · intro x _
    exact List.length_map ..
  · intro x _
    exact FrameView.permute (fun _ => Nat.le_add_right ..) (perm _)

#print axioms allowance
#print axioms positive
#print axioms distribution_close

theorem split_length (h : Suite) (L r : Nat) (bs : Bytes) :
    (split c h L r bs).1.length = r := by
  induction r generalizing bs with
  | zero => rfl
  | succ r ih => rw [split,List.length_cons,ih]

/-- Each slot retains the nonce at its original tape offset. Refusals do
    not shift any following positions. -/
theorem nonce_at (h : Suite) (L r : Nat) (bs : Bytes) {i : Nat} (hi : i < r) :
    let m := SimulationSlotBytes.size P L
    ((split c h L r bs).1[i]'(by rw [split_length]; exact hi)).nonce =
      (bs.drop (i*m)).take 32 := by
  intro m
  induction r generalizing bs i with
  | zero => omega
  | succ r ih =>
    cases i with
    | zero =>
      simp only [split,List.getElem_cons_zero,SimulationSlotBytes.nonce,Nat.zero_mul,
        List.drop_zero,List.take_take]
      have le : 32 ≤ m := Nat.le_add_right ..
      rw [Nat.min_eq_left le]
    | succ i =>
      simp only [split,List.getElem_cons_succ]
      rw [ih _ (Nat.lt_of_succ_lt_succ hi),List.drop_drop,Nat.succ_mul,Nat.add_comm]

theorem background (h : Suite) (L r : Nat) (bs : Bytes) :
    (split c h L r bs).2 = bs.drop (r * SimulationSlotBytes.size P L) := by
  induction r generalizing bs with
  | zero => simp [split]
  | succ r ih =>
    simp only [split,ih,List.drop_drop,Nat.succ_mul,Nat.add_comm]

theorem observed (c : LinkedBatch.Link) {h : Suite} (xof : NativeJoint.Xof h)
    (pre : Program B) (caller : LinkedBatch.Caller B A)
    (r : Nat) (fs : List (Option Bytes)) (size : fs.length = r) :
    LinkedBatch.Simulated c r pre caller
      (SimulationBatch.observe pre (LinkedBatch.strategy c r caller) fs h) := by
  let actions : List (GoldWriterBatch.Act B) := fs.map fun file _ => file
  have pass := LinkedBatch.recorded c xof pre caller actions
  have len : actions.length = r := (List.length_map ..).trans size
  rw [len] at pass
  unfold SimulationBatch.observe
  rw [GoldWriterBatch.replay h (pre.run h) _ []]
  exact ⟨h,xof,rfl,pass.2,fs,size,pass.1⟩

theorem run_observed (c : LinkedBatch.Link) (h : Suite) (law : NativeJoint.Xof h)
    (r : Nat) (pre : Program B) (caller : LinkedBatch.Caller B A)
    (f : BatchManifest.Profile r pre (BatchAdaptive.post (LinkedBatch.strategy c r caller)))
    (vs : List Slot) (len : vs.length = r) (short : BatchManifest.Short (vs.map Slot.frame))
    (draw : Nat → SaltedBatch.Word) :
    LinkedBatch.Simulated c r pre caller
      (run c.P h (f.Q+f.N) pre (LinkedBatch.strategy c r caller) vs draw) := by
  obtain ⟨bg,eq⟩ := SimulationBatch.replay c.P h vs pre _ _ draw law
    (SimulationBatch.join_budget f len short)
  rw [eq]
  exact observed c (BatchSuite.xof _ _ _ law) pre caller r _ ((List.length_map ..).trans len)

private theorem short (h : Suite) (bs file : Bytes)
    (issued : (SimulationSlotBytes.replay c h bs).frame = some file) :
    file.length ≤ 8*2^20 := by
  rcases SimulationSlotBytes.outcome c h bs with stop | ⟨_,_,_,_,_,_,sent⟩
  · rw [stop] at issued
    contradiction
  · rw [sent] at issued
    simp only [SimulationSlot.send,SimulationMasks.prepare_eq,SimulationBranch.disclosure,
      SimulationDrive.emit_eq] at issued
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := ProtectedWeights.revealed _ _ _ _ _ _ issued
    exact (GoldProtocol.canonical parsed).2.1

theorem frames (h : Suite) (L r : Nat) (bs : Bytes) :
    BatchManifest.Short ((split c h L r bs).1.map Slot.frame) := by
  induction r generalizing bs with
  | zero => simp [split,BatchManifest.Short]
  | succ r ih =>
    rw [split,List.map_cons]
    exact List.forall_mem_cons.mpr ⟨short c h _,ih _⟩

theorem simulated (c : LinkedBatch.Link) (s : Space c.P) (r L : Nat)
    (pre : Program B) (caller : LinkedBatch.Caller B A)
    (f : BatchManifest.Profile r pre (BatchAdaptive.post (LinkedBatch.strategy c r caller)))
    {v : LinkedBatch.View B A}
    (hit : v ∈ distribution c.src.val s r (f.Q+f.N) L pre (LinkedBatch.strategy c r caller)) :
    LinkedBatch.Simulated c r pre caller v := by
  obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨bs,_,rfl⟩ := List.mem_map.mp mem
  exact run_observed c _ (NativeWorld.xof x) r pre caller f _
    (split_length _ _ _ _ bs) (frames _ _ _ _ bs) _

theorem sampled (s : Space P) (r n L : Nat) (pre : Program B) (k : Strategy B A)
    {out : Output B A} (hit : out ∈ distribution c s r n L pre k) :
    ∃ x ∈ s.suites, ∃ bs, bs.length = size P r n L ∧
      replay c (hashes x) r n L pre k bs = out := by
  obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨bs,draw,rfl⟩ := List.mem_map.mp mem
  exact ⟨x,hx,bs,LateMask.draw_length draw,rfl⟩

theorem background_length (h : Suite) (r n L : Nat) {bs : Bytes}
    (len : bs.length = size P r n L) :
    (split c h L r bs).2.length = 32*n := by
  rw [background,List.length_drop,len,size,Nat.add_sub_cancel_left]

#print axioms sampled
#print axioms split_length
#print axioms nonce_at
#print axioms background
#print axioms background_length
#print axioms observed
#print axioms run_observed
#print axioms frames
#print axioms simulated
end No.SimulationBatchBytes
