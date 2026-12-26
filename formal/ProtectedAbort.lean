import ProtectedPrivacy

/- Prefix failures after issuing protected leaves. No packet is
   disclosed. The failed attempt may have already constructed its bits
   tree or both native trees as well. -/
namespace No.ProtectedPrivacy
open ProtectedPrefix
open SaltedBatch (Schedule Key Word Parents)
open ProtectedSelection (Protocol Report)
open ProtectedBatch (schedule)
open Distance
noncomputable section
set_option exponentiation.threshold 520

-- At fixed occupied labels, even a secret-dependent population of
-- interrupted rows is allowed. It must precede the independent salt draw.
structure Interrupted where
  rows : Protocol.Labels → List SaltedBatch.Rows
  live : ∀ labels, 0 < (rows labels).length

variable {A : Type} {n : Nat} (observe : Observer A n)
    (background : Key → Word) (node : Parents)
    (l g : Nat) (labels : Protocol.Labels) (m : Nat)

def hidden : SaltedBatch.Schedule where
  trees := ProtectedBatch.tags.take m
  unique := (schedule l g).unique.sublist (List.take_sublist ..)
  height := (schedule l g).height
  skip := (schedule l g).skip
  ids _ := []
  bounded := by simp [Merkle.Batch.InRange]

-- The issued prefix has the same roots as the label tape already used
-- to select the field and the outside point.
theorem prefix_commit (rows : SaltedBatch.Rows) (salts : SaltedBatch.Salts) :
    (hidden l g m).commit ⟨salts,labels,background,node⟩ rows salts =
      ((schedule l g).roots labels node).take m := by
  rw [Schedule.commit_eq]
  unfold Schedule.roots
  rw [← List.map_take]
  rfl

-- Keep the original salt tape, including the unused suffix.
def interrupted (xs : List SaltedBatch.Rows) :=
  xs.flatMap fun rows => (schedule l g).independent.map fun salts =>
    (observe none).run ((hidden l g m).real ⟨salts,labels,background,node⟩ rows salts)

private theorem guess (xs : List SaltedBatch.Rows) :
    let out := interrupted observe background node l g labels m xs
    2^256 * count out (fun x => x ≠ (observe none).run background) ≤ n*out.length := by
  have fresh : (hidden l g m).Fresh (schedule l g).independent := by
    intro site active _
    apply (schedule l g).independent_fresh
    · exact ⟨List.mem_of_mem_take active.1,active.2⟩
    · simp [SaltedBatch.Schedule.shown,schedule]
  unfold interrupted
  dsimp only
  induction xs with
  | nil => simp [count,total]
  | cons row xs ih =>
    rw [List.flatMap_cons,List.length_append,Proximity.count_append,Nat.mul_add,Nat.mul_add n]
    apply Nat.add_le_add _ ih
    let c : SaltedBatch.Coins := ⟨fun _ => 0,labels,background,node⟩
    have covered : (hidden l g m).Covers row row := fun _ _ _ => rfl
    have law := (hidden l g m).coupled c row row covered fresh (observe none)
    rw [Proximity.count_map,List.length_map]
    have zero : (hidden l g m).ideal c row = background := by
      funext k
      simp [Schedule.ideal,Schedule.shown,hidden,c]
    have eq (salts : SaltedBatch.Salts) :
        (hidden l g m).real ⟨salts,labels,background,node⟩ row salts =
          (hidden l g m).real c row salts := by
      funext k
      simp [Schedule.real,Schedule.salt,Schedule.shown,hidden,c]
    rw [zero] at law
    simpa only [eq] using law

-- No proof was released, so even the observer on none runs against the
-- common background in the model. Only hidden-salt guesses are charged.
theorem interrupted_close (xs : List SaltedBatch.Rows) :
    LateMask.Close 1 (2^256*n) (interrupted observe background node l g labels m xs)
      [(observe none).run background] := by
  classical
  intro event
  let a := (observe none).run background
  let out := interrupted observe background node l g labels m xs
  have size : count [a] event = (if event a then 1 else 0) := by
    rw [Distance.cons]
    exact Nat.add_zero _
  change LateMask.B * ([a].length * count out event) ≤
    LateMask.B * (out.length * count [a] event) + 1 * _ * out.length * [a].length
  rw [size,List.length_singleton,Nat.one_mul,Nat.mul_one,Nat.one_mul]
  split
  · rw [Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le.intro (Distance.complement out event)))
      (Nat.le_add_right ..)
  · rename_i no
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add]
    have less : count out event ≤ count out (fun x => x ≠ a) :=
      Distance.mono fun x _ hx eq => no (eq ▸ hx)
    rw [show LateMask.B = 2^256 * 2^256 from Nat.pow_add 2 256 256,
      Nat.mul_assoc,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (Nat.mul_le_mul_left _ less) (guess observe background node l g labels m xs)

variable (abort : Interrupted)

def after : Report A → List A
  | .done _ _ _ result => [result]
  | .noField _ => interrupted observe background node l g labels 1 (abort.rows labels)
  | .noPoint .. | .unsupported .. =>
    interrupted observe background node l g labels 3 (abort.rows labels)

private theorem stopped :
    let out := interrupted observe background node l g labels m (abort.rows labels)
    0 < out.length ∧
      LateMask.Close 1 (Protocol.cost n) out [(observe none).run background] := by
  refine ⟨Schedule.positive_flat (abort.live labels) (fun _ => ?_),?_⟩
  · rw [List.length_map]; exact (schedule l g).live_salts
  · intro event
    apply Nat.le_trans (interrupted_close observe background node l g labels m _ event)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 1 (Nat.le_add_left ..)))) _

private theorem flat_once (xs : List A) : xs.flatMap (fun x => [x]) = xs := by
  induction xs <;> simp_all

variable {P : Record.Plan} {l g : Nat} (net : Protocol P A l g n)
    (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)

def rowsAt := (net.realAt r valid background node labels).flatMap
  (after observe background node l g labels abort)

def answersAt := (net.modelAt background node labels).map (answer observe background)

private theorem branch (pass : Record.check (Compare.compile P) r.inputs = true) :
    0 < (rowsAt observe background node labels abort net r valid).length ∧
    0 < (answersAt observe background node labels net).length ∧
    LateMask.Close 1 (Protocol.cost n) (rowsAt observe background node labels abort net r valid)
      (answersAt observe background node labels net) := by
  have full := net.branch r valid background node pass labels
  have both := full.2.2.map (answer observe background)
  unfold rowsAt answersAt
  refine ⟨?_,by rw [List.length_map]; exact full.2.1,?_⟩
  · apply Schedule.positive_flat full.1
    intro report
    cases report with
    | done => exact Nat.zero_lt_succ _
    | noField => exact (stopped observe background node l g labels 1 abort).1
    | noPoint | unsupported => exact (stopped observe background node l g labels 3 abort).1
  unfold Protocol.realAt Protocol.modelAt Protocol.path at both ⊢
  dsimp only at both ⊢
  split at *
  · have h := stopped observe background node l g labels 1 abort
    rw [List.flatMap_singleton]
    exact h.2
  split at *
  · have h := stopped observe background node l g labels 3 abort
    rw [List.flatMap_singleton]
    exact h.2
  split at *
  · have h := stopped observe background node l g labels 3 abort
    rw [List.flatMap_singleton]
    exact h.2
  simp only [List.flatMap_map,after,flat_once,List.map_map,Function.comp_def,answer] at both ⊢
  rw [List.map_id'] at both
  exact both

open DependentMixture in
private theorem map_mix {I X Y : Type} (indices : List I) (f : I → List X) (g : X → Y) :
    (mix indices f).map g = mix indices (fun i => (f i).map g) := by
  have same : width indices (fun i => (f i).map g) = width indices f := by
    induction indices with
    | nil => rfl
    | cons i is ih => simp only [width,List.foldr_cons,List.length_map] at ih ⊢
  simp only [mix,same,List.map_flatMap,pad,List.map_flatten,List.map_replicate,List.length_map]

variable (p : Prefix) (lim : ProtectedSetup.Limits P)

def realInterrupted := DependentMixture.mix
    (schedule (height P) (gold P)).independent fun labels =>
  rowsAt observe background node labels abort (protocol p P (scriptsWith p lim observe)) r valid

-- No-field and no-point branches charge the hidden-query bound alone.
-- Successful branches charge the usual joint bound. The same independent
-- label population weights all branches, including failures.
theorem jointInterrupted (pass : Record.check (Compare.compile P) r.inputs = true) :
    0 < (realInterrupted observe background node abort r valid p lim).length ∧
    0 < (modelWith p lim observe background node).length ∧
    LateMask.Close 1 (3*2^254 + 2^256*n)
      (realInterrupted observe background node abort r valid p lim)
      (modelWith p lim observe background node) := by
  let net := protocol p P (scriptsWith p lim observe)
  have law := fun i => branch observe background node i abort net r valid pass
  have live := (schedule (height P) (gold P)).live_salts
  unfold realInterrupted modelWith Protocol.model
  rw [map_mix]
  exact ⟨DependentMixture.positive live (fun i _ => (law i).1),
    DependentMixture.positive live (fun i _ => (law i).2.1),
    DependentMixture.combine _ _ _ (fun i _ => ⟨(law i).1,(law i).2.1⟩)
      (fun i _ => (law i).2.2)⟩

end
#print axioms prefix_commit
#print axioms interrupted_close
#print axioms jointInterrupted
end No.ProtectedPrivacy
