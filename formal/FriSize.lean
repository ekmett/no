import LinkedComplete

/- Count the 32-byte blocks in the native FRI proof, including
   overlapping opposite pairs and the coalesced path at every height. -/
namespace No.FriSize
open Merkle.Batch Encoding HonestFri

private theorem count {xs ys : List Nat} (unique : xs.Nodup)
    (sub : ∀ i ∈ xs, i ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp unique
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp sub
    have lt := ih (ys := ys.erase x) unique fun i hi =>
      (List.mem_erase_of_ne (by intro eq; subst i; contradiction)).mpr (rest i hi)
    rw [List.length_erase_of_mem hit] at lt
    have pos := List.length_pos_of_mem hit
    rw [List.length_cons]
    omega

private theorem distinct (ids : List Nat) : (ordered ids).Nodup :=
  (increasing ids).imp (fun lt => Nat.ne_of_lt lt)

private theorem shorter (ids : List Nat) : (ordered ids).length ≤ ids.length :=
  count (distinct ids) fun _ hit => mem_ordered.mp hit

-- Children and absent siblings are distinct, and all appear among
-- the two children of each distinct requested parent.
theorem siblings {ids : List Nat} (unique : ids.Nodup) :
    ids.length + (missing ids ids).length ≤ 2*(up ids).length := by
  have both : (ids ++ missing ids ids).Nodup := by
    refine List.nodup_append.mpr ⟨unique,?_,?_⟩
    · unfold missing
      apply List.Pairwise.filterMap _ _ unique
      intro i j ne x hx y hy eq
      split at hx <;> try contradiction
      split at hy <;> try contradiction
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      have := congrArg (· ^^^ 1) eq
      simp [Nat.xor_assoc] at this
      contradiction
    · intro i hi j hj eq
      obtain ⟨x,_,h⟩ := List.mem_filterMap.mp hj
      split at h
      · contradiction
      obtain rfl := Option.some.inj h
      subst i
      contradiction
  let children := (up ids).flatMap fun i => [2*i,2*i+1]
  have contains (j : Nat) (hit : j/2 ∈ up ids) : j ∈ children :=
    List.mem_flatMap.mpr ⟨j/2,hit,by simp; omega⟩
  have parent (i : Nat) (hi : i ∈ ids) : i/2 ∈ up ids :=
    mem_ordered.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)
  have sub : ∀ j ∈ ids ++ missing ids ids, j ∈ children := by
    intro j hj
    apply contains
    rcases List.mem_append.mp hj with hit|hit
    · exact parent j hit
    obtain ⟨i,hi,h⟩ := List.mem_filterMap.mp hit
    split at h
    · contradiction
    obtain rfl := Option.some.inj h
    simpa [Nat.xor_div_two] using parent i hi
  simpa [children,List.length_flatMap,List.map_const',Nat.mul_comm] using count both sub

-- A singleton root costs one block. Adding a level costs at most
-- one extra block for every distinct parent on the previous frontier.
def scalarBlocks : Nat → Nat
  | 0 => 1
  | n+1 => scalarBlocks n + min 1024 (2^n)

private theorem path {n ids} (bounded : InRange n ids) (unique : ids.Nodup)
    (limit : ids.length ≤ 1024) (level : Nat) :
    ids.length + (route level n ids).length ≤ scalarBlocks n := by
  induction n generalizing level ids with
  | zero =>
    have le := count (ys := List.range (2^0)) unique fun i hi => List.mem_range.mpr (bounded i hi)
    simpa [route,scalarBlocks] using le
  | succ n ih =>
    have next : InRange n (up ids) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (mem_ordered.mp hj)
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using bounded i hi)
    have nodup : (up ids).Nodup := distinct _
    have small : (up ids).length ≤ 1024 :=
      Nat.le_trans (shorter _) (by simpa using limit)
    have space := count (ys := List.range (2^n)) nodup fun i hi => List.mem_range.mpr (next i hi)
    rw [List.length_range] at space
    have cost := ih next nodup small (level+1)
    have here := siblings unique
    rw [route,List.length_append,List.length_map,scalarBlocks]
    omega

theorem paired_blocks {draws : List Nat} (len : draws.length = 512) (k : Nat) :
    let ids := ordered (paired k draws)
    ids.length ≤ 1024 ∧ ids.length + (route 0 (k+1) ids).length ≤ scalarBlocks (k+1) := by
  have limit := shorter (paired k draws)
  have size : (paired k draws).length = 1024 := by
    simp only [paired,List.length_flatMap,List.length_cons,List.length_nil,
      List.map_const',List.sum_replicate_nat,len]
  rw [size] at limit
  exact ⟨limit,path (fun i hi => paired_range k draws i (mem_ordered.mp hi))
    (distinct _) limit 0⟩

variable {A F : Type}

private theorem cells {emit : A → Bytes} {n} (width : ∀ x, (emit x).length = n) (xs : List A) :
    (xs.flatMap emit).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,width,ih,List.length_cons]; grind

theorem node_width {h : Digests A Bytes} (sized : Sized h) (row : Nat → A)
    (start n : Nat) : (Merkle.root h (segment row start n)).length = 32 := by
  induction n generalizing start with
  | zero => exact sized.leaf _ _
  | succ n ih => exact sized.node _ _ (ih _) (ih _)

private theorem packet_length {emit : A → Bytes} {h : Digests A Bytes} {n : Nat}
    (width : ∀ x, (emit x).length = n) (sized : Sized h)
    (row : Nat → A) (k : Nat) (ids : List Nat) :
    (payload emit (opened h row k ids)).length =
      (ordered ids).length*n + (route 0 k (ordered ids)).length*32 := by
  let digest := fun p : Nat × Nat => atNode h row p.1 p.2
  have block (p) : (digest p).length = 32 := node_width sized row _ _
  simp only [payload,opened,packetFor,List.length_append,cells width,List.length_map,
    ← List.flatMap_def]
  rw [cells block]

private theorem five {emit : F → Bytes} (width : ∀ x, (emit x).length = 32)
    (row : Air.Row F) : (BatchBytes.rowBytes emit row).length = 160 := cells width _

-- Committed layer heights run from r+1 down to 2. The terminal scalar
-- appears separately, without a Merkle path.
def scalarTotal : Nat → Nat
  | 0 => 0
  | r+1 => scalarTotal r + scalarBlocks (r+2)

variable [Lean.Grind.Field F] {h : Hashes F} {emit : F → Bytes} {ids : List Nat}

private theorem scalar_length (sized : ∀ k, Sized (h.scalar k)) (width : ∀ x, (emit x).length = 32)
    (draws : ids.length = 512) (g s : F) (t : Sampling.Transcript F) :
    (batches emit (scalar h ids g s t)).length ≤ scalarTotal (betas t).length * 32 ∧
    (roots h g s t).flatten.length = (betas t).length * 32 := by
  induction t generalizing g s with
  | constant => exact ⟨Nat.le_refl _,rfl⟩
  | step v b t ih =>
    obtain ⟨rest,headers⟩ := ih (g*g) (s*s)
    have len : (commitment h g s (.step v b t)).length = 32 := node_width (sized _) _ _ _
    have bound := (paired_blocks draws ((betas t).length+1)).2
    simp only [betas,List.length_cons,scalarTotal,batches,scalar,roots,List.flatten_cons,
      List.length_append,len,headers,packet_length width (sized _)]
    rw [show scalarBlocks ((betas t).length+2) = scalarBlocks ((betas t).length+1+1) by rfl]
    omega

private theorem later (sized : ∀ k, Sized (h.scalar k)) (width : ∀ x, (emit x).length = 32)
    (draws : ids.length = 512) (g s : F) (t : Sampling.Transcript F) :
    (roots h g s t).tail.flatten.length = ((betas t).length - 1)*32 := by
  cases t with
  | constant => rfl
  | step _ _ t => exact (scalar_length sized width draws (g*g) (s*s) t).2

-- The first root and table commitment are public. In addition to
-- r-1 later roots, five claims and one terminal, budget four extra
-- cells per opened table row over the scalar packet at the same height.
def budget (r : Nat) :=
  (6 + (r-1) + scalarTotal r + scalarBlocks (r+1) + 4*1024)*32

theorem write_size (sized : ∀ k, Sized (h.scalar k)) (trace : Sized h.trace)
    (width : ∀ x, (emit x).length = 32) (draws : ids.length = 512)
    (g s u : F) (a : F → Air.Row F) (t : Sampling.Transcript F) :
    (write emit h ids g s u a t).length ≤ budget (betas t).length := by
  obtain ⟨rows,packet⟩ := paired_blocks draws (betas t).length
  have body := (scalar_length sized width draws g s t).1
  simp only [write,make,List.length_append,five width,later sized width draws,width,
    packet_length (five width) trace,budget]
  omega

theorem budget_mono {r k : Nat} (le : r ≤ k) : budget r ≤ budget k := by
  have grow (j : Nat) : budget j ≤ budget (j+1) := by
    unfold budget
    rw [scalarTotal,scalarBlocks.eq_2 (j+1)]
    have := Nat.two_pow_pos j
    omega
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (grow _)

theorem ceiling {r : Nat} (le : r ≤ 16) : budget r ≤ 1606176 :=
  Nat.le_trans (budget_mono le) (by decide)

-- The unmasked native format permits extension sizes through 2^17.
-- Both linked file readers allow 2 MiB of proof bytes.
theorem write_limit (sized : ∀ k, Sized (h.scalar k)) (trace : Sized h.trace)
    (width : ∀ x, (emit x).length = 32) (draws : ids.length = 512)
    (g s u : F) (a : F → Air.Row F) (t : Sampling.Transcript F)
    (cap : 2^((betas t).length+1) ≤ 2^17) :
    let proof := write emit h ids g s u a t
    proof.length ≤ 1606176 ∧ proof.length ≤ 2*1024*1024 := by
  have le := (Nat.le_log2 (by decide : 2^17 ≠ 0)).mpr cap
  rw [Nat.log2_two_pow] at le
  have total := Nat.le_trans (write_size sized trace width draws g s u a t) (ceiling (by omega))
  exact ⟨total,Nat.le_trans total (by decide)⟩

theorem file_ceiling {r : Nat} (le : r ≤ 15) : budget r ≤ 1311232 :=
  Nat.le_trans (budget_mono le) (by decide)

-- Name the auxiliary loop of Nat.nextPowerOfTwo to induct on its
-- remaining doublings. The library loop itself is private in Lean 4.24.
private def grow (n p : Nat) (pos : 0 < p) : Nat :=
  if p < n then grow n (p*2) (Nat.mul_pos pos (by decide)) else p
termination_by n-p
decreasing_by apply Nat.nextPowerOfTwo_dec <;> assumption

private theorem grow_bounds (n j : Nat) {p : Nat} (pos : 0 < p) (le : n ≤ p * 2^j) :
    n ≤ grow n p pos ∧ grow n p pos ≤ p * 2^j := by
  induction j generalizing p with
  | zero =>
    simp at le
    rw [grow,if_neg (by omega)]
    simp [le]
  | succ j ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc] at le ⊢
    rw [grow]
    split
    · exact ih _ le
    · have := Nat.two_pow_pos j
      have lower := Nat.le_mul_of_pos_right (p*2) this
      omega

theorem padded_to {k : Nat} (pos : 0 < k) (n : Nat) (le : n ≤ 2^k) :
    n ≤ NativeProjection.size n ∧ NativeProjection.size n ≤ 2^k := by
  have eq : n.nextPowerOfTwo = grow n 1 (by decide) := by with_unfolding_all rfl
  obtain ⟨lo,hi⟩ := grow_bounds n k (p := 1) (by decide) (by simpa)
  have low := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ k from pos)
  rw [NativeProjection.size,eq]
  omega

open LinkedComplete NativeProjection

theorem layout {source p} (parsed : TextRecord.decodePlan source = some p)
    (m : ResidualSweep.Mode) :
    used m p ≤ size (used m p) ∧ size (used m p) ≤ 2^14 ∧ LinkedComplete.rounds (used m p) ≤ 15 := by
  obtain ⟨_,_,_,_,_,bound⟩ := TextRecord.decoded_layout parsed
  have full : used .expanded p ≤ 16384 :=
    Nat.le_trans (List.length_filterMap_le Wiring.layout p.gates) bound
  have le : used m p ≤ 16384 := by
    cases m with
    | expanded => exact full
    | residual =>
      exact Nat.le_trans (Residual.active_order (Boundary.partition .affine p)).1.length_le full
  obtain ⟨lo,hi⟩ := padded_to (k:=14) (by decide) _ le
  have min : 2 ≤ size (used m p) := Nat.le_max_left _ _
  refine ⟨lo,hi,?_⟩
  unfold LinkedComplete.rounds depth
  have len : (size (used m p)).log2 < 15 := by
    apply Nat.lt_of_not_ge
    intro excess
    have := (Nat.le_log2 (by omega : size (used m p) ≠ 0)).mp excess
    omega
  omega

#print axioms siblings
#print axioms paired_blocks
#print axioms write_size
#print axioms ceiling
#print axioms write_limit
#print axioms file_ceiling
#print axioms layout
end No.FriSize
