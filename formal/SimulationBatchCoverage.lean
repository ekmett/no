import SimulationBatchProduct
import SimulationCoverage

/- Cover every branch at the requested widths for the finite product.
   Only a coherent run needs the smaller observer query bound. -/
namespace No.SimulationBatch
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program Request)
open NativeFri (Suite)
open NativeLift (Listed Covers)
open NativeRaw (Support)
open BatchAdaptive (Prelude Strategy post)
open BatchManifest (Short)
open SingleRelease (Source Space Allocated)
open SaltedBatch (Key)
open OrdinaryPrivacy (queries)

variable {A B : Type} {support : Support} {r : Nat} {vs : List Slot}
    {pre : Program B} {k : Strategy B A} {h : Suite} {P : Record.Plan}

private theorem mapped (p : Program A) (f : A → B) (known : Covers support p) :
    Covers support (p >>= fun a => .done (f a)) := by
  induction p with
  | done => trivial
  | ask q next ih => exact ⟨known.1,fun b width => ih b (known.2 b width)⟩

-- A history here is a list of arbitrary replies of the right widths.
-- In particular, repeated requests may have inconsistent replies.
theorem post_covered (pre : Program B) (k : Strategy B A)
    {first : Prelude B} (seen : first ∈ RawManifest.histories pre)
    {fs : List (Option Bytes)} (size : fs.length = r) (short : Short fs) :
    Covers (BatchManifest.plan r pre (post k)).support (post k first fs) := by
  have member : post k first fs ∈ BatchManifest.continuations r pre (post k) :=
    List.mem_flatMap.mpr ⟨first,seen,List.mem_map.mpr ⟨fs,size ▸ BatchManifest.visible short,rfl⟩⟩
  exact NativeManifest.extend ((RawManifest.merge _).covered _ member).1
    (fun _ inside => List.mem_append_right _ inside)

private theorem prepend {X : Type} (p : Program A) (f : A → B) (g : B → Program X) :
    Program.bind (p >>= fun x => pure (f x)) g = (p >>= fun x => g (f x)) := by
  induction p with
  | done => rfl
  | ask q next ih => exact congrArg (Program.ask q) (funext ih)

private theorem capture_covered (pre : Program B) (done : Prelude B → Program A)
    (known : Covers support pre)
    (rest : ∀ first ∈ RawManifest.histories pre, Covers support (done first)) :
    Covers support (capture pre >>= done) := by
  induction pre generalizing done with
  | done => exact rest _ List.mem_cons_self
  | ask q next ih =>
    rw [capture]
    refine ⟨known.1,?_⟩
    intro bs width
    dsimp only
    rw [prepend (capture (next bs)) (fun out => (⟨q,bs⟩::out.1,out.2)) done]
    refine ih _ _ (known.2 bs width) ?_
    intro first mem
    apply rest
    rw [RawManifest.histories]
    exact List.mem_flatMap.mpr ⟨bs,width ▸ ProverBytes.all _,List.mem_map.mpr ⟨_,mem,rfl⟩⟩

theorem join_covered (pre : Program B) (k : Strategy B A)
    (size : vs.length = r) (short : Short (vs.map Slot.frame)) :
    Covers (BatchManifest.plan r pre (post k)).support (join pre k vs) := by
  unfold join
  refine capture_covered _ _ (BatchManifest.plan r pre (post k)).before.1 ?_
  intro first seen
  exact mapped _ (fun out => (first,out)) (post_covered pre k seen
    ((List.length_map ..).trans size) short)

theorem join_bound (f : BatchManifest.Profile r pre (post k))
    (size : vs.length = r) (short : Short (vs.map Slot.frame)) (law : NativeJoint.Xof h) :
    ((join pre k vs).run h).1.length ≤ f.Q + f.N := by
  have early := (f.before.2 h law).1
  have late := ((f.after h law _ ((List.length_map ..).trans size) short).2 h law).1
  rw [join_run,List.length_append]
  exact Nat.add_le_add early late

#print axioms post_covered
#print axioms join_covered
#print axioms join_bound

variable {s : Space P}

-- A local release may supply the whole first word. Otherwise the
-- request goes to the independent table for this slot's position.
theorem answer_with_spec {I : Type} (plan : I → Record.Plan) (slot : I → Slot)
    (keys : I → List Key) (q : Request) (r i : Nat) (law : NativeJoint.Xof h)
    (known : Listed support q) {xs : List I}
    (manifest : ∀ v ∈ xs, (ProtectedXof.Manifest.mk (slot v).nonce
      (ProtectedPrefix.height (plan v)) (ProtectedPrefix.gold (plan v)) support (keys v)).Covers) :
    match answerWith plan slot h r i q xs with
    | .inl b => b.length = q.width
    | .inr (key,reply) =>
      key ∈ Position.joint keys r i xs ∧ ∀ w, (reply w).length = q.width := by
  induction xs generalizing i with
  | nil => exact law.size ..
  | cons v vs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp manifest
    rw [answerWith,Position.joint]
    cases hit : RawPrivacy.key (scope h (slot v)) (plan v) q with
    | none =>
      have next := ih (i+1) rest
      cases asked : answerWith plan slot h r (i+1) q vs with
      | inl b => rw [asked] at next; exact next
      | inr pair =>
        obtain ⟨key,reply⟩ := pair
        rw [asked] at next
        exact ⟨List.mem_append_right _ next.1,next.2⟩
    | some key =>
      have width := SimulationCoverage.width (p:=scope h (slot v)) law hit
      have member : key ∈ keys v := SimulationCoverage.asks first known hit
      dsimp only
      cases (slot v).localWord key with
      | none => exact ⟨List.mem_append_left _ (List.mem_map_of_mem member),width⟩
      | some w => exact width w

theorem answer_spec (q : Request) (r i : Nat) (law : NativeJoint.Xof h)
    (known : Listed s.support q)
    (manifest : ∀ v ∈ vs, (s.manifest v.nonce).Covers) :
    match answer P h r i q vs with
    | .inl b => b.length = q.width
    | .inr (key,reply) => key ∈ joint s.keys r i vs ∧ ∀ w, (reply w).length = q.width :=
  answer_with_spec (fun _ => P) id (fun v : Slot => s.keys v.nonce) q r i law known manifest

theorem queries_with {handle : Handler} {keys : List Key}
    (fits : ∀ q, Listed support q → match handle q with
      | .inl b => b.length = q.width
      | .inr (key,reply) => key ∈ keys ∧ ∀ w, (reply w).length = q.width)
    (t : Program A) (known : Covers support t) (n : Nat) :
    queries (translateWith h handle t n) ⊆ keys := by
  induction t generalizing n with
  | done => exact List.nil_subset _
  | ask q next ih =>
    have spec := fits q known.1
    rw [translateWith]
    cases hit : handle q with
    | inl b =>
      rw [hit] at spec
      exact ih b (known.2 b spec) n
    | inr pair =>
      obtain ⟨key,reply⟩ := pair
      rw [hit] at spec
      cases n with
      | zero => exact List.nil_subset _
      | succ n =>
        intro x mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact spec.1
        obtain ⟨w,_,mem⟩ := List.mem_flatMap.mp later
        exact ih _ (known.2 _ (spec.2 w)) n mem

theorem queries_subset (law : NativeJoint.Xof h)
    (manifest : ∀ v ∈ vs, (s.manifest v.nonce).Covers)
    (t : Program A) (known : Covers s.support t) (n : Nat) :
    queries (translate P h vs t n) ⊆ joint s.keys vs.length 0 vs :=
  queries_with (h:=h) (handle:=fun q => answer P h vs.length 0 q vs)
    (fun q asked => answer_spec q vs.length 0 law asked manifest) t known n

theorem covered {c : Source P} {a : Support} {w : Nat}
    (ok : Allocated c s a w)
    (subset : (BatchManifest.plan r pre (post k)).support ⊆ s.support)
    (nonce : ∀ v ∈ vs, v.nonce ∈ SingleRelease.nonces)
    (size : vs.length = r) (short : Short (vs.map Slot.frame))
    (law : NativeJoint.Xof h) (n : Nat) :
    queries (translate P h vs (join pre k vs) n) ⊆ joint s.keys r 0 vs := by
  subst r
  exact queries_subset law
    (fun v hv m key hit => ((ok.table _ (nonce v hv)).2 m key hit).mp)
    _ (NativeManifest.extend (join_covered pre k rfl short) subset) n

#print axioms answer_with_spec
#print axioms answer_spec
#print axioms queries_subset
#print axioms covered

-- Charge actual runs using the caller's profile. Its continuation
-- bound is needed only at the history produced by this same suite.
theorem join_budget (f : BatchManifest.Profile r pre (post k))
    (size : vs.length = r) (short : Short (vs.map Slot.frame)) :
    NativeIdeal.Budget (join pre k vs) (f.Q + f.N) :=
  fun _ law => join_bound f size short law

-- The cache law concerns only the requests of the translated program.
-- Its finite support may be a different list at every position.
theorem backgrounds_close {n : Nat} (q : SaltedBatch.Schedule.Reads A n) {keys : List Key}
    (nd : keys.Nodup) (known : queries q ⊆ keys) :
    LateMask.Close 1 0
      ((SimulationBackground.seeds n).map (SimulationBackground.run q))
      ((SaltedOracle.backgrounds keys).map q.run) := by
  intro event
  have perm := SimulationBackground.exact q _ nd known
  have eq := (perm.filter (fun z => @decide (event z) (Classical.propDecidable _))).length_eq
  rw [Distance.filter_count,Distance.filter_count,ProtectedCounts.count_copies,
    ProtectedCounts.count_copies] at eq
  simp only [List.length_map,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
  exact Nat.le_of_eq (congrArg _ eq)

#print axioms backgrounds_close
#print axioms queries_with

-- Replace the lazy cache by independent per-position backgrounds.
-- The finite support may grow to include every width-correct history
-- without changing the query budget of the adaptive observer.
theorem exact {c : Source P} {a : Support} {w : Nat}
    (f : BatchManifest.Profile r pre (post k))
    (ok : Allocated c s a w)
    (subset : (BatchManifest.plan r pre (post k)).support ⊆ s.support)
    (nonce : ∀ v ∈ vs, v.nonce ∈ SingleRelease.nonces)
    (size : vs.length = r) (short : Short (vs.map Slot.frame))
    (law : NativeJoint.Xof h) :
    LateMask.Close 1 0
      ((SimulationBackground.seeds (f.Q + f.N)).map (run P h (f.Q + f.N) pre k vs))
      ((independently s.keys vs).map fun os =>
        observe pre k (vs.map Slot.frame) (BatchSuite.install P h os)) := by
  let q := translate P h vs (join pre k vs) (f.Q + f.N)
  have uniq : ∀ v ∈ vs, (s.keys v.nonce).Nodup := fun v mem => (ok.table _ (nonce v mem)).1
  have room : 0 + vs.length ≤ r := by omega
  apply FrameView.permute (vs:=(SaltedOracle.backgrounds (joint s.keys r 0 vs)).map q.run)
  · exact backgrounds_close q (joint_nodup _ _ _ _ room uniq)
      (covered ok subset nonce size short law _)
  · have perm := (layers_perm _ _ _ _ room uniq).map
      (fun os => observe pre k (vs.map Slot.frame) (BatchSuite.install P h os))
    simpa only [List.map_map,Function.comp_def,q,
      translate_eq P h vs pre k _ _ law (join_budget f size short),size] using perm

#print axioms join_budget
#print axioms exact
end No.SimulationBatch
