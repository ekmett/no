import SimulationStep
import GoldSizes
import GoldAvailable

/- Exact counts of independent symbols consumed by the ideal sampler
   and bounds for the draw-derived disclosure lists. These are not
   estimates for a byte-level rejection sampler or wall-clock times. -/
namespace No.SimulationStep
open ProtectedPrefix
open ProtectedSetup (script Limits Chosen)
open SimulationTape
open NativeProjection (Selection)
open SaltedBatch (Word Parents)
open LinkedComplete (Field)
noncomputable section

-- The early size N and native size L depend only on the source plan.
abbrev N (P : Record.Plan) := 2^gold P
abbrev L (P : Record.Plan) := rows P

def sites (P : Record.Plan) := 8*L P + 12*N P
def nativeCount (P : Record.Plan) := 2*L P + 3 + 3*GoldRequest.spares P
def earlyCount (P : Record.Plan) :=
  let b := GoldRequest.scalarBytes P
  8*(N P - b) + (3*(N P - 231) + 24*(N P - max b 231)) + 6*N P

variable {P : Record.Plan} (lim : Limits P)
  {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

include lim in
theorem entries : (trees P).sites.length = sites P := by
  have pow : 2^height P = L P := by
    have eq := (LinkedComplete.dimensions (GoldRequest.active P+2049) lim.native).1
    change rows P = _ at eq
    rw [height,L,eq,← Nat.pow_succ',Nat.log2_two_pow]
  rw [ProtectedBatch.salt_count,Nat.pow_add,Nat.pow_add 2 (gold P),pow]
  unfold sites N
  omega

include lim in
theorem word_count {xs : List Word} (mem : xs ∈ words P) : xs.length = sites P := by
  rw [← entries lim]
  unfold words at mem
  generalize (trees P).sites.length = n at mem ⊢
  induction n generalizing xs with
  | zero => simp [Sampling.draws] at mem; rw [mem]; rfl
  | succ n ih =>
    obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨ys,h,rfl⟩ := List.mem_map.mp hit
    rw [List.length_cons,ih h]

private theorem lengths :
    let a := script lim ok
    2*a.late.s.n + 3 + 3*a.late.s.reserve.length = nativeCount P ∧
    ProtectedTape.count a = earlyCount P := by
  dsimp only
  have size : (script lim ok).late.s.n = L P := ProtectedSetup.count P sel
  have h : (script lim ok).late.s.reserve.length = GoldRequest.spares P :=
    (ProtectedDraws.Profile.sizes P sel).2
  have n : ProtectedTape.n (script lim ok) = N P := by
    change 2^EarlyGeometry.depth (EarlyMasked.width (GoldRequest.scalarBytes P) 2048) = _
    unfold N gold GoldProtocol.depth EarlyGeometry.depth EarlyMasked.width
    rw [Nat.max_eq_left (show 231 ≤ max (GoldRequest.scalarBytes P) 231 + 2048 by omega)]
    rfl
  rw [size,h,ProtectedTape.count_eq,n]
  refine ⟨rfl,?_⟩
  change 8*(N P - GoldRequest.scalarBytes P) + (3*(N P - 231) +
      24*(N P - max (GoldRequest.scalarBytes P) 231)) + 2*N P*3 = _
  simp only [earlyCount]
  omega

theorem suffix {t : Tape (script lim ok)} (mem : t ∈ population (script lim ok)) :
    t.native.val.length + t.keys.length + t.reserve.length = nativeCount P ∧
    t.early.length = earlyCount P := by
  obtain ⟨native,keys,reserve,early⟩ := tape_lengths _ mem
  rw [native,keys,reserve,early]
  exact lengths lim ok

include lim in
theorem limits :
    2*sites P ≤ 6815744 ∧ nativeCount P ≤ 163843 ∧ earlyCount P ≤ 10747904 := by
  have a : L P ≤ 2^15 := lim.native
  have b : N P ≤ 2^18 := Nat.pow_le_pow_right (by decide) (GoldEnvelope.depth_bounds lim).2
  have c : GoldRequest.active P + GoldRequest.spares P = L P := ProtectedSetup.size_eq _
  simp only [sites,nativeCount,earlyCount]
  omega

-- Initializing the label roots costs one fewer parent call per tree
-- than the number of leaves. This counts only this initial reduction.
include lim in
theorem parents (node : Parents) (labels : Labels) :
    ((reductions node labels P).map Prod.snd).sum + 5 = sites P := by
  rw [← entries lim]
  have size : ∀ ts : List SaltedBatch.Tag,
      (ts.map (fun t => 2^(trees P).height t - 1)).sum + ts.length =
      (ts.flatMap fun t => (List.range (2^(trees P).height t)).map (t,·)).length := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have pos := Nat.two_pow_pos ((trees P).height t)
      rw [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
        List.length_map,List.length_range]
      omega
  simp only [reductions,List.map_map,Function.comp_def,reduce_eq]
  exact size (trees P).trees

-- Charge each missing subtree by its number of leaf reads. It uses one
-- fewer parent call, and distinct missing subtrees never require more
-- leaves than the complement of the opened positions.
open Merkle.Batch in
private theorem path {h : Nat} {ids : List Nat} (range : InRange h ids)
    (unique : ids.Nodup) (k : Nat) :
    ids.length * 2^k + ((route k h ids).map (fun p => 2^p.1)).sum ≤ 2^h * 2^k := by
  induction h generalizing k ids with
  | zero =>
    have le : ids.length ≤ 1 := by
      cases ids with
      | nil => decide
      | cons a xs =>
        cases xs with
        | nil => exact Nat.le_refl _
        | cons b ys =>
          have ha := range a List.mem_cons_self
          have hb := range b (List.mem_cons_of_mem _ List.mem_cons_self)
          have ne := (List.nodup_cons.mp unique).1
          exact (ne (by rw [show a = b by omega]; exact List.mem_cons_self)).elim
    simpa only [route,List.map_nil,List.sum_nil,Nat.add_zero,Nat.pow_zero] using
      Nat.mul_le_mul_right (2^k) le
  | succ h ih =>
    have next : InRange h (up ids) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (mem_ordered.mp hj)
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using range i hi)
    have nd : (up ids).Nodup := (increasing _).imp fun lt => Nat.ne_of_lt lt
    have rest := ih next nd (k+1)
    have here := Nat.mul_le_mul_right (2^k) (FriSize.siblings unique)
    simp only [route,List.map_append,List.map_map,Function.comp_def,List.sum_append_nat,
      List.map_const',List.sum_replicate_nat,Nat.pow_succ]
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm (up ids).length 2,
      ← Nat.mul_assoc] at rest
    rw [Nat.add_mul] at here
    omega

def subtreeCost (node : Parents) (labels : Labels) (t : SaltedBatch.Tag) (h : Nat)
    (ids : List Nat) :=
  ((Merkle.Batch.route 0 h (Merkle.Batch.ordered ids)).map fun (k,i) =>
    (reduce node labels t (i <<< k) k).2 + 1).sum

theorem subtree_bound (node : Parents) (labels : Labels) (t : SaltedBatch.Tag)
    {h : Nat} {ids : List Nat} (valid : Merkle.Batch.InRange h ids) :
    (Merkle.Batch.ordered ids).length + subtreeCost node labels t h ids ≤ 2^h := by
  have cover : Merkle.Batch.InRange h (Merkle.Batch.ordered ids) :=
    fun i hi => valid i (Merkle.Batch.mem_ordered.mp hi)
  have distinct : (Merkle.Batch.ordered ids).Nodup :=
    (Merkle.Batch.increasing _).imp fun lt => Nat.ne_of_lt lt
  have step (k) : 2^k-1+1 = 2^k := Nat.sub_add_cancel (Nat.two_pow_pos _)
  simpa only [subtreeCost,reduce_eq,step,Nat.pow_zero,Nat.mul_one] using path cover distinct 0

-- One salt per ordered address and one label read per leaf visited
-- during sibling reconstruction, summed across all five batches.
include lim in
theorem batch_work (node : Parents) (labels : Labels) (pick : (trees P).Choice) :
    let s := (trees P).select pick
    (s.trees.map fun t => (Merkle.Batch.ordered (s.ids t)).length +
      subtreeCost node labels t (s.height t) (s.ids t)).sum ≤ sites P := by
  intro s
  rw [← entries lim]
  suffices ∀ ts : List SaltedBatch.Tag, ts ⊆ s.trees →
      (ts.map fun t => (Merkle.Batch.ordered (s.ids t)).length +
        subtreeCost node labels t (s.height t) (s.ids t)).sum ≤
      (ts.flatMap fun t => (List.range (2^s.height t)).map (t,·)).length from
    this _ (fun _ mem => mem)
  intro ts
  induction ts with
  | nil => exact fun _ => Nat.le_refl _
  | cons t ts ih =>
    intro sub
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_map,List.length_range]
    exact Nat.add_le_add (subtree_bound node labels t (s.bounded t (sub List.mem_cons_self)))
      (ih fun _ hx => sub (List.mem_cons_of_mem _ hx))

-- The first word tape is consumed even on failure. No field-dependent
-- tape or spare salt vector is needed until the point is accepted.
structure Budget where
  labels : Nat
  salts : Nat
  native : Nat
  early : Nat

def Action.budget : Action P → Budget
  | .stop => ⟨sites P,0,0,0⟩
  | .draw a _ => ⟨sites P,sites P,2*a.late.s.n + 3 + 3*a.late.s.reserve.length,ProtectedTape.count a⟩

theorem full (s : List Word) (t : Tape (script lim ok))
    (word : s ∈ words P) (tape : t ∈ population (script lim ok)) :
    s.length = sites P ∧ t.native.val.length + t.keys.length + t.reserve.length = nativeCount P ∧
    t.early.length = earlyCount P :=
  ⟨word_count lim word,suffix lim ok tape⟩

theorem budget (p : Prefix) (node : Parents) (xs : List Word) :
    let action := prepare p lim node xs
    action = .stop ∨ action.budget = ⟨sites P,sites P,nativeCount P,earlyCount P⟩ := by
  unfold prepare start
  dsimp only
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i _ sel _ u h
  right
  have eq := lengths lim (ProtectedSetup.accepted p h)
  simp only [Action.budget,eq.1,eq.2]

-- Distinct cell payloads needed for all five trees. Repeated addresses
-- remain in the public draw words but occur once in each row batch.
def requested (l g : Nat) (late early : List Nat) :=
  (ProtectedBatch.tags.map fun t =>
    (Merkle.Batch.ordered (ProtectedBatch.requests l g late early t)).length).sum

theorem requests {l g : Nat} (late early : List Nat) (x : late.length = 512)
    (y : early.length = 512) : requested l g late early ≤ 7168 := by
  have signed (k : Nat) (xs : List Nat) (len : xs.length = 512) :
      (Merkle.Batch.ordered (Merkle.Batch.paired k xs)).length ≤ 1024 := by
    apply Nat.le_trans (GoldSizes.ordered_le _)
    rw [GoldSizes.paired_length,len]
    exact Nat.le_refl _
  have turns : (Merkle.Batch.ordered (GoldMerkle.indices g early)).length ≤ 2048 := by
    apply Nat.le_trans (GoldSizes.ordered_le _)
    rw [GoldMerkle.indices,List.length_append,List.length_map,GoldSizes.paired_length,y]
    exact Nat.le_refl _
  have left := signed (l+1) late x
  have right := signed (g+1) early y
  let a := (Merkle.Batch.ordered (GoldMerkle.indices g early)).length
  let b := (Merkle.Batch.ordered (Merkle.Batch.paired (l+1) late)).length
  let c := (Merkle.Batch.ordered (Merkle.Batch.paired (g+1) early)).length
  change a+(b+(b+(a+(c+0)))) ≤ 7168
  unfold a b c
  omega

theorem one_requests (p : Prefix) (node : Parents) (labels : Labels)
    (t : Tape (script lim ok)) :
    let roots := (trees P).roots labels node
    let o := observation p lim ok roots (decode (script lim ok) t)
    let ids := (ProtectedWeights.streams p P sel u).ids roots o
    requested (height P) (gold P) ids.1 ids.2 ≤ 7168 := by
  intro roots o ids
  let d := ProtectedWeights.streams p P sel u
  exact requests _ _ (d.late roots o).count (d.early roots o).count

theorem privacy (p : Prefix) (node : Parents) (background : SaltedBatch.Key → Word)
    (r : Rows.Witness (MaskedSound.layout P)) (valid : RetainedRecord.Valid P)
    (pass : Record.check (Compare.compile P) r.inputs = true) :
    let real := ProtectedPrivacy.real p lim r valid background node
    0 < real.length ∧ 0 < (law p lim node).length ∧
      LateMask.Close 3 (2^254) real (law p lim node) := by
  have eq := model_perm p lim node background
  obtain ⟨left,right,near⟩ := ProtectedPrivacy.joint p lim r valid background node pass
  exact ⟨left,eq.length_eq.symm ▸ right, FrameView.permute near eq.symm⟩

end
#print axioms entries
#print axioms limits
#print axioms parents
#print axioms subtree_bound
#print axioms batch_work
#print axioms full
#print axioms budget
#print axioms one_requests
#print axioms privacy
end No.SimulationStep
