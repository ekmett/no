import SeriesSimulatorRun
import SeriesBytes
import SimulationBatchBytes

/- Read each nonce immediately before the body for its own public plan.
   All slots share one trailing stream of background words. -/
namespace No.SeriesSimulator
set_option autoImplicit false
set_option exponentiation.threshold 520
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program)
open LinkedBatch (Link)
open SingleRelease (nonces)
open BatchAdaptive (Strategy Output)
open SimulationBackground (seeds)
open GoldWriterScan (overhead)
open ProverBytes (tape)
open BatchHybrid (product)
open DependentMixture (mix)
open LateMask (Close)

def size (cs : List Link) (n L : Nat) :=
  (cs.map fun c => SimulationSlotBytes.size c.P L).sum + 32*n

def split : List Link → Suite → Nat → Bytes → List Tagged × Bytes
  | [],_,_,bs => ([],bs)
  | c::cs,h,L,bs =>
    let m := SimulationSlotBytes.size c.P L
    let v := SimulationSlotBytes.replay c.src.val h (bs.take m)
    let tail := split cs h L (bs.drop m)
    ((c.P,v)::tail.1,tail.2)

variable {A B : Type}

theorem allowance (cs : List Link) (n : Nat) :
    size cs n 256 ≤ cs.length * 491813184 + 32*n := by
  apply Nat.add_le_add_right
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ 491813184]
    exact Nat.add_le_add (SimulationSlotBytes.allowance c.src.val.limits) ih

theorem split_length (cs : List Link) (h : Suite) (L : Nat) (bs : Bytes) :
    (split cs h L bs).1.length = cs.length := by
  induction cs generalizing bs with
  | nil => rfl
  | cons c cs ih => rw [split,List.length_cons,ih,List.length_cons]

theorem frames (cs : List Link) (h : Suite) (L : Nat) (bs : Bytes) :
    BatchManifest.Short ((split cs h L bs).1.map (fun v => v.2.frame)) := by
  induction cs generalizing bs with
  | nil => simp [BatchManifest.Short,split]
  | cons c cs ih =>
    rw [split,List.map_cons]
    have one := SimulationBatchBytes.frames c.src.val h L 1 bs
    rw [SimulationBatchBytes.split,List.map_cons] at one
    exact List.forall_mem_cons.mpr ⟨(List.forall_mem_cons.mp one).1,ih _⟩

private theorem bytes_cons (c : Link) (cs : List Link) (n L : Nat) :
    size (c::cs) n L = SimulationSlotBytes.size c.P L + size cs n L := by
  simp only [size,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem background_length (cs : List Link) (h : Suite) (n L : Nat) {bs : Bytes}
    (len : bs.length = size cs n L) : (split cs h L bs).2.length = 32*n := by
  induction cs generalizing bs with
  | nil => simpa only [size,List.map_nil,List.sum_nil,Nat.zero_add,split] using len
  | cons c cs ih =>
    rw [split]
    apply ih
    rw [List.length_drop,len,bytes_cons,Nat.add_sub_cancel_left]

#print axioms allowance
#print axioms split_length
#print axioms frames
#print axioms background_length
def replay (cs : List Link) (h : Suite) (n L : Nat) (pre : Program B)
    (k : Strategy B A) (bs : Bytes) : Output B A :=
  let (vs,bg) := split cs h L bs
  run h n pre k vs (SimulationWords.stream ⟨bg.toArray⟩)

noncomputable def samples (cs : List Link) (bs : List Bytes) (h : Suite)
    (n : Nat) (pre : Program B) (k : Strategy B A) :=
  (product ((cs.zip bs).map fun p =>
    (SimulationSlot.law p.1.src.val h p.2).map (p.1.P,·))).flatMap fun vs =>
      (seeds n).map (run h n pre k vs)

theorem samples_positive (cs : List Link) (bs : List Bytes) (h : Suite)
    (n : Nat) (pre : Program B) (k : Strategy B A) :
    0 < (samples cs bs h n pre k).length := by
  apply SaltedBatch.Schedule.positive_flat
  · apply BatchHybrid.positive
    intro xs hit
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
    rw [List.length_map]
    exact SimulationSlot.live ..
  · intro _
    rw [List.length_map]
    exact SimulationBackground.live _

#print axioms replay
#print axioms samples_positive

noncomputable section
namespace Body
open SaltedBatch (Word)

-- Only the plan and its public source are needed by a slot.
abbrev Job := (P : Record.Plan) × SingleRelease.Source P
def job (c : Link) : Job := ⟨c.P,c.src.val⟩

def finite (h : Suite) (L : Nat) (p : Job × Bytes) :=
  (tape (SimulationSlotBytes.body p.1.1 L)).map fun raw =>
    (p.1.1,SimulationSlotBytes.read (SimulationSlot.run p.1.2 h p.2) raw)

def ideal (h : Suite) (p : Job × Bytes) :=
  (SimulationSlot.law p.1.2 h p.2).map (p.1.1,·)

def collect (n : Nat) (out : List Tagged → (Nat → Word) → A)
    (laws : Job × Bytes → List Tagged) (ps : List (Job × Bytes)) :=
  (product (ps.map laws)).flatMap fun vs => (seeds n).map (out vs)

theorem finite_size (h : Suite) (L : Nat) (p : Job × Bytes) :
    (finite h L p).length = 256 ^ SimulationSlotBytes.body p.1.1 L := by
  rw [finite,List.length_map,ProverBytes.size]

theorem live (h : Suite) (L : Nat) (p : Job × Bytes) :
    0 < (finite h L p).length ∧ 0 < (ideal h p).length := by
  rw [finite_size,ideal,List.length_map]
  exact ⟨Nat.pow_pos (by decide),SimulationSlot.live ..⟩

theorem one (h : Suite) (L : Nat) (range : L ≤ 512) (p : Job × Bytes) :
    Close 1 (2*overhead L) (finite h L p) (ideal h p) := by
  have bound := (SimulationSlotBytes.conditional (SimulationSlot.run p.1.2 h p.2)
    range (SimulationSlot.live ..)).map (p.1.1,·)
  rw [List.map_map] at bound
  exact bound

theorem positive (n : Nat) (out : List Tagged → (Nat → Word) → A)
    (laws : Job × Bytes → List Tagged) (ps : List (Job × Bytes))
    (ok : ∀ p, 0 < (laws p).length) : 0 < (collect n out laws ps).length := by
  apply SaltedBatch.Schedule.positive_flat (BatchHybrid.positive_map fun p _ => ok p)
  intro _
  rw [List.length_map]
  exact SimulationBackground.live n

-- Hold the single background stream fixed as the hybrid changes
-- the conditionally independent slot draws.
theorem vary (h : Suite) (L : Nat) (range : L ≤ 512) (ps : List (Job × Bytes))
    (n : Nat) (out : List Tagged → (Nat → Word) → A) :
    Close 1 (ps.length * (2*overhead L))
      (collect n out (finite h L) ps) (collect n out (ideal h) ps) := by
  let test := fun bg vs => out vs bg
  have flip (f : Job × Bytes → List Tagged) :=
    MaskedView.swap (seeds n) (product (ps.map f)) test
  apply FrameView.permute _ (flip (ideal h))
  apply Close.symm
  apply FrameView.permute _ (flip (finite h L))
  apply Close.symm
  apply GoldWriterPool.average _ _ _ (fun _ _ => List.length_map ..) (fun _ _ => List.length_map ..)
  intro bg _
  apply BatchHybrid.hybrid ps (finite h L) (ideal h) (test bg)
    (q:=2*overhead L) (fun p _ => live h L p)
  intro before p after eq l hl r hr
  exact (one h L range p).map _


private def allSlots (h : Suite) (L : Nat) (j : Job) :=
  nonces.flatMap fun b => finite h L (j,b)

private theorem at_nonce (h : Suite) (L : Nat) (c : Link) :
    ((tape (SimulationSlotBytes.size c.P L)).map (fun raw =>
      (c.P,SimulationSlotBytes.replay c.src.val h raw))).Perm (allSlots h L (job c)) :=
  SimulationBytes.block (n:=32) (m:=SimulationSlotBytes.body c.P L)
    (xs:=nonces) (read:=id) (decode:=id) (.refl _) (fun b raw =>
      (c.P,SimulationSlotBytes.read (SimulationSlot.run c.src.val h b) raw))

private theorem split_perm (cs : List Link) (h : Suite) (n L : Nat)
    (out : List Tagged → (Nat → Word) → A) :
    ((tape (size cs n L)).map fun bs =>
      let (vs,bg) := split cs h L bs
      out vs (SimulationWords.stream ⟨bg.toArray⟩)).Perm
      ((product ((cs.map job).map (allSlots h L))).flatMap (fun vs => (seeds n).map (out vs))) := by
  induction cs generalizing out with
  | nil =>
    have perm := (SimulationWords.background n).map (out [])
    rw [List.map_map] at perm
    simpa only [size,split,List.map_nil,List.sum_nil,Nat.zero_add,product,
      List.flatMap_singleton,Function.comp_def] using perm
  | cons c cs ih =>
    rw [bytes_cons,List.map_cons,List.map_cons,product,List.flatMap_assoc]
    let rest := fun (v : Tagged) raw =>
      let (vs,bg) := split cs h L raw
      out (v::vs) (SimulationWords.stream ⟨bg.toArray⟩)
    apply (SimulationBytes.block (m:=size cs n L) (decode:=id) (xs:=allSlots h L (job c))
      (n:=SimulationSlotBytes.size c.P L)
      (read:=fun raw => (c.P,SimulationSlotBytes.replay c.src.val h raw))
      (by rw [List.map_id]; exact at_nonce h L c) rest).trans
    apply GoldView.Script.groups
    intro v _
    rw [List.flatMap_map]
    exact ih (fun vs => out (v::vs))

-- Choosing all nonces first is a permutation, even if several positions
-- share the same public source or the same sampled nonce.
private theorem grouped (cs : List Link) (h : Suite) (n L : Nat)
    (out : List Tagged → (Nat → Word) → A) :
    ((tape (size cs n L)).map fun bs =>
      let (vs,bg) := split cs h L bs
      out vs (SimulationWords.stream ⟨bg.toArray⟩)).Perm
      ((BatchNonce.draws cs.length).flatMap fun bs =>
        collect n out (finite h L) ((cs.map job).zip bs)) := by
  have order := (Series.nonce_product (cs.map job) nonces (finite h L)).flatMap_right
    (fun vs => (seeds n).map (out vs))
  rw [List.length_map,List.flatMap_assoc] at order
  exact (split_perm cs h n L out).trans order

private theorem fixed (js : List Job) (bs : List Bytes) (h : Suite) (L : Nat)
    (len : bs.length = js.length) :
    (product ((js.zip bs).map (finite h L))).length =
      256 ^ (js.map (fun c => SimulationSlotBytes.body c.1 L)).sum := by
  induction js generalizing bs with
  | nil => simp [product]
  | cons c cs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zip_cons_cons,List.map_cons,product,List.length_flatMap,List.length_map,
        List.map_const',List.sum_replicate_nat,finite_size,ih bs len,List.sum_cons,Nat.pow_add]


private theorem collect_length (js : List Job) (bs : List Bytes) (h : Suite) (n L : Nat)
    (out : List Tagged → (Nat → Word) → A) (len : bs.length = js.length) :
    (collect n out (finite h L) (js.zip bs)).length =
      (256 ^ (js.map (fun c => SimulationSlotBytes.body c.1 L)).sum) * (seeds n).length := by
  simp only [collect,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
    fixed js bs h L len]

end Body
end

open Body (job collect grouped finite collect_length)

theorem hybrid (cs : List Link) (h : Suite) (n L : Nat) (pre : Program B) (k : Strategy B A)
    (range : L ≤ 512) :
    Close 1 (cs.length * (2*overhead L))
      ((tape (size cs n L)).map (replay cs h n L pre k))
      (mix (BatchNonce.draws cs.length) (fun bs => samples cs bs h n pre k)) := by
  let out := run h n pre k
  have full (bs) (mem : bs ∈ BatchNonce.draws cs.length) : bs.length = (cs.map job).length :=
    (BatchNonce.draws_length mem).trans (List.length_map ..).symm
  apply Close.symm
  apply FrameView.permute _ (grouped cs h n L out).symm
  apply Close.symm
  apply ProtectedCounts.uniform_mix _ _ _ _ (fun bs mem => collect_length _ _ _ _ _ _ (full bs mem))
  · intro bs mem
    have eq := Body.vary h L range ((cs.map job).zip bs) n out
    rw [List.length_zip,full bs mem,Nat.min_self,List.length_map] at eq
    have same : collect n out (Body.ideal h) ((cs.map job).zip bs) = samples cs bs h n pre k := by
      simp only [collect,List.zip_map_left,List.map_map]
      rfl
    rw [same] at eq
    exact eq
  · intro bs _
    exact ⟨Body.positive _ _ _ _ fun p => (Body.live h L p).1,samples_positive ..⟩

#print axioms Body.one
#print axioms Body.vary
#print axioms hybrid
end No.SeriesSimulator
