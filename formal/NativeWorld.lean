import NativeRaw

/- A finite ideal XOF experiment for a manifest fixed before sampling.
   This symbolic product is used in proofs only. No verifier enumerates
   the tapes or evaluates this table to implement a hash function. -/
namespace No.NativeWorld
open Classical Encoding FreshDraw NativeJoint NativeRaw
noncomputable section

abbrev Key := Engine × Bytes × Nat
abbrev Block := Fin (2^256)
abbrev Tape := Key → Block

def set (k : Key) (v : Block) (x : Tape) : Tape := fun i => if i = k then v else x i

-- Keep the alphabet abstract in subsequent inductions, so that the
-- kernel need only use its cardinality and distinctness.
private theorem alphabet (n : Nat) : ∃ xs : List (Fin n), xs.length = n ∧ xs.Nodup := by
  refine ⟨List.finRange n,List.length_finRange,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp [Fin.ext_iff,Nat.ne_of_lt lt]

private def values := (alphabet (2^256)).choose
private theorem width : values.length = 2^256 := (alphabet _).choose_spec.1
private theorem distinct : values.Nodup := (alphabet _).choose_spec.2

def product : List Key → List Tape
  | [] => [fun _ => 0]
  | k::ks => values.flatMap fun v => (product ks).map (set k v)

def keys (support : Support) (fuel : Nat) : List Key :=
  (support.flatMap fun (g,m) => (List.range (max fuel 64)).map fun j => (g,m,j)).eraseDups

def pool (support : Support) (fuel : Nat) := product (keys support fuel)

variable {g : Engine} {m : Bytes} {i j k : Nat} {support : Support} {fuel : Nat}
    {x y : Tape} {s : List Tape}

theorem key_iff :
    (g,m,j) ∈ keys support fuel ↔ (g,m) ∈ support ∧ j < max fuel 64 := by
  simp [keys,Permutation.mem_eraseDups]
  constructor
  · rintro ⟨_,_,mem,_,lt,rfl,rfl,rfl⟩; exact ⟨mem,lt⟩
  · rintro ⟨mem,lt⟩; exact ⟨_,_,mem,_,lt,rfl,rfl,rfl⟩

theorem size (support : Support) (fuel : Nat) :
    (pool support fuel).length = (2^256)^(keys support fuel).length := by
  unfold pool
  generalize keys support fuel = ks
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    rw [List.length_cons,Nat.pow_succ']
    simp only [product,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih,List.length_map,width]

theorem live (support : Support) (fuel : Nat) : 0 < (pool support fuel).length := by
  rw [size]
  exact Nat.pow_pos (Nat.two_pow_pos _)

-- Only the declared block coordinates vary. Duplicate manifest
-- entries share a stream and every unallocated block is zero.
theorem zero (mem : x ∈ pool support fuel)
    (outside : (g,m) ∉ support ∨ max fuel 64 ≤ j) : x (g,m,j) = 0 := by
  have absent : (g,m,j) ∉ keys support fuel := by rw [key_iff]; grind
  unfold pool at mem
  generalize keys support fuel = ks at mem absent
  induction ks generalizing x with
  | nil => obtain rfl := List.mem_singleton.mp mem; rfl
  | cons a ks ih =>
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
    simp only [List.mem_cons,not_or] at absent
    exact (if_neg absent.1).trans (ih hz absent.2)

private theorem append {ss : List Tape} {read : Tape → Block} {d : Nat}
    (a : Fresh s read d) (b : Fresh ss read d) : Fresh (s ++ ss) read d := by
  intro t
  rw [List.length_append,Proximity.count_append,Nat.mul_add]
  exact Nat.add_le_add (a t) (b t)

private theorem head_fresh (a : Key) (s : List Tape) (vs : List Block) (nodup : vs.Nodup) :
    Fresh (vs.flatMap fun v => s.map (set a v)) (fun x => x a) vs.length := by
  intro t
  rw [List.length_flatMap]
  simp only [List.length_map,List.map_const',List.sum_replicate_nat]
  apply Nat.mul_le_mul_left
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nodup
    rw [List.flatMap_cons,Proximity.count_append,Proximity.count_map]
    by_cases eq : v = t
    · subst t
      rw [Distance.count_zero (xs:=vs.flatMap fun v => s.map (set a v)) ?_,Nat.add_zero]
      · rw [← Distance.filter_count]
        exact List.length_filter_le ..
      intro x hit same
      obtain ⟨w,hw,hw'⟩ := List.mem_flatMap.mp hit
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw'
      simp only [set,if_true] at same
      exact absent (same ▸ hw)
    · rw [Distance.count_zero (xs:=s) (by simp [set,eq]),Nat.zero_add]
      exact ih rest

private theorem coordinate {ks : List Key} {key : Key} (mem : key ∈ ks)
    (test : Tape → Bool) (blind : ∀ x y, (∀ i, i ≠ key → x i = y i) → test x = test y) :
    Fresh ((product ks).filter test) (fun x => x key) (2^256) := by
  induction ks generalizing test with
  | nil => contradiction
  | cons a ks ih =>
    rw [product,List.filter_flatMap]
    by_cases eq : key = a
    · subst a
      have same (v : Block) : test ∘ set key v = test ∘ set key 0 := by
        funext x
        exact blind _ _ (fun i ne => by simp [set,ne])
      simp only [List.filter_map,same]
      simpa only [width] using head_fresh key ((product ks).filter (test ∘ set key 0)) _ distinct
    · have prior := (List.mem_cons.mp mem).resolve_left eq
      generalize values = vs
      induction vs with
      | nil => intro; simp [Distance.count,Distance.total]
      | cons v vs tail =>
        rw [List.flatMap_cons,List.filter_map]
        apply append _ tail
        have stable : ∀ x y, (∀ i, i ≠ key → x i = y i) →
            (test ∘ set a v) x = (test ∘ set a v) y := by
          intro x y agree
          exact blind _ _ (fun i ne => by simp [set,agree i ne])
        intro t
        rw [Proximity.count_map,List.length_map]
        simpa only [set,if_neg eq] using ih prior _ stable t

def blocks (x : Tape) (g : Engine) (m : Bytes) (k : Nat) : Bytes :=
  (List.range k).flatMap fun i => little 32 (x (g,m,i)).val

theorem length (x : Tape) (g : Engine) (m : Bytes) (k : Nat) :
    (blocks x g m k).length = k*32 := by
  simp [blocks,List.length_flatMap,List.map_const',little_length]

theorem next (x : Tape) (g : Engine) (m : Bytes) (k : Nat) :
    blocks x g m (k+1) = blocks x g m k ++ little 32 (x (g,m,k)).val := by
  simp [blocks,List.range_succ,List.flatMap_append]

private theorem take (x : Tape) (g : Engine) (m : Bytes) (lt : i ≤ j*32) (le : j ≤ k) :
    (blocks x g m k).take i = (blocks x g m j).take i := by
  rw [← Nat.add_sub_of_le le,blocks,List.range_add,List.flatMap_append]
  exact List.take_append_of_le_length ((length x g m j).symm ▸ lt)

-- Length requests share the same coordinates up to the last byte.
private def bytes (x : Tape) (g : Engine) (m : Bytes) (n : Nat) :=
  (blocks x g m ((n+31)/32)).take n

def hashes (x : Tape) : NativeFri.Suite :=
  ⟨bytes x .blake,bytes x .shake⟩

theorem read (x : Tape) (g : Engine) (m : Bytes) (lt : i ≤ j*32) :
    stream (hashes x) g m i = (blocks x g m j).take i := by
  rw [show stream (hashes x) g m i = bytes x g m i by cases g <;> rfl]
  exact (take x g m (j:=(i+31)/32) (by omega) (by omega)).symm

theorem full (x : Tape) (g : Engine) (m : Bytes) (i : Nat) :
    stream (hashes x) g m (i*32) = blocks x g m i := by
  rw [read x g m (Nat.le_refl _)]
  simpa only [length] using List.take_length (l:=blocks x g m i)

theorem xof (x : Tape) : Xof (hashes x) := by
  constructor
  · intro g m i
    rw [read (j:=i) x g m (by omega),List.length_take,length,Nat.min_eq_left (by omega)]
  · intro g m i j le
    rw [read (j:=j) x g m (by omega : j ≤ j*32),
      read (j:=j) x g m (by omega : i ≤ j*32),List.take_take,Nat.min_eq_left le]

theorem word (x : Tape) (g : Engine) (m : Bytes) (j : Nat) :
    chunk (hashes x) g m j = little 32 (x (g,m,j)).val := by
  rw [chunk,← Nat.succ_mul,full,next]
  exact (show j*32 = (blocks x g m j).length from (length ..).symm) ▸
    List.drop_left (l₁:=blocks x g m j)

theorem tail_zero (mem : x ∈ pool support fuel)
    (outside : (g,m) ∉ support ∨ max fuel 64 ≤ j) :
    chunk (hashes x) g m j = List.replicate 32 0 := by
  rw [word,zero mem outside]
  rfl

private theorem agree (same : ∀ a : Key, a ≠ (g,m,j) → x a = y a) :
    Agree (hashes x) (hashes y) g m j := by
  intro alg msg n known
  suffices ∃ k, n ≤ k*32 ∧ ∀ i < k, (alg,msg,i) ≠ (g,m,j) by
    obtain ⟨k,room,diff⟩ := this
    have eq : blocks x alg msg k = blocks y alg msg k := by
      unfold blocks
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i hi
      rw [same _ (diff _ (List.mem_range.mp hi))]
    rw [read x _ _ room,read y _ _ room,eq]
  rcases known with other|lt
  · exact ⟨n,by omega,by simp_all⟩
  · exact ⟨j,lt,by simp; grind⟩

theorem independent (allowed : (g,m) ∈ support) (inside : j < max fuel 64)
    (branch : Blind hashes (pool support fuel) s g m j) :
    Fresh s (fun x => chunk (hashes x) g m j) (2^256) := by
  obtain ⟨test,rfl,stable⟩ := branch
  have law := coordinate (key_iff.mpr ⟨allowed,inside⟩) test (fun x y h => stable x y (agree h))
  intro bs
  by_cases hit : ∃ x, chunk (hashes x) g m j = bs
  · obtain ⟨x,rfl⟩ := hit
    apply Nat.le_trans _ (law (x (g,m,j)))
    apply Nat.mul_le_mul_left
    apply Distance.mono
    intro y _ eq
    simp only [word] at eq
    have val := congrArg decode eq
    rw [roundtrip (y (g,m,j)).isLt,roundtrip (x (g,m,j)).isLt] at val
    exact Fin.ext val
  · rw [Distance.count_zero (fun x _ h => hit ⟨x,h⟩),Nat.mul_zero]; omega

-- Conditioning on a known prefix leaves the next block blind.
-- This step does not require blindness to earlier blocks.
private theorem step (branch : Blind hashes (pool support fuel) s g m 0)
    (bs : Bytes) :
    Blind hashes (pool support fuel)
      (s.filter fun x => @decide (blocks x g m j = bs) (Classical.propDecidable _)) g m j := by
  apply branch.filter (Nat.zero_le _)
  intro x y known
  have same := known g m (j*32) (.inr (Nat.le_refl _))
  rw [full,full] at same
  rw [same]

private theorem filtered {p q : Tape → Bool} (h : ∀ x ∈ s, p x = true → q x = true) :
    (s.filter p).length ≤ (s.filter q).length := by
  have eq : s.filter p = (s.filter q).filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x mem
    cases b : p x <;> simp [h x mem,b]
  rw [eq]
  exact List.length_filter_le ..

theorem joint (allowed : (g,m) ∈ support) (inside : k ≤ max fuel 64)
    (branch : Blind hashes (pool support fuel) s g m 0) :
    Fresh s (fun x => blocks x g m k) ((2^256)^k) := by
  induction k with
  | zero =>
    intro bs
    rw [Nat.pow_zero,Nat.one_mul,← Distance.filter_count]
    exact List.length_filter_le ..
  | succ j ih =>
    intro bs
    have old := ih (by omega) (bs.take (j*32))
    rw [← Distance.filter_count] at old
    let prior := fun x => @decide (blocks x g m j = bs.take (j*32)) (Classical.propDecidable _)
    have new := independent allowed (show j < max fuel 64 by omega)
      (step branch (bs.take (j*32))) (bs.drop (j*32))
    change 2^256 * Distance.count (s.filter prior) _ ≤ (s.filter prior).length at new
    rw [Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans _ old
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ new
    apply Nat.mul_le_mul_left
    rw [← Distance.filter_count,← Distance.filter_count,List.filter_filter]
    have subset : ∀ x ∈ s, (blocks x g m (j+1) = bs) →
        chunk (hashes x) g m j = bs.drop (j*32) ∧ blocks x g m j = bs.take (j*32) := by
      rintro x _ rfl
      rw [next,word]
      have eq := length x g m j
      rw [← eq,List.drop_left,List.take_left]
      exact ⟨rfl,rfl⟩
    apply filtered
    intro x h
    simpa only [prior,Bool.and_eq_true,decide_eq_true_eq] using subset x h

set_option exponentiation.threshold 2048 in
theorem laws (support : Support) (fuel : Nat) :
    Laws hashes (pool support fuel) fuel support := by
  refine ⟨xof,?_,?_⟩
  · intro s g m j mem bound branch
    exact independent mem (by rcases bound with rfl|⟨_,lt,_⟩ <;> omega) branch
  · intro s sc c ps last _ msg mem branch
    have h := joint mem (show 64 ≤ max fuel 64 by omega) branch
    have eq (x : Tape) : (hashes x).b3 msg (512*4) = blocks x .blake msg 64 :=
      full x .blake msg 64
    simp only [eq]
    rw [show (256:Nat)^(512*4) = (2^256)^64 by
      rw [show 512*4 = 32*64 from rfl,Nat.pow_mul]]
    exact h

-- The verifier's rejection budget does not limit observer reads.
-- Reserve enough blocks for both before fixing the experiment.
theorem laws_of_le (support : Support) {fuel horizon : Nat} (le : fuel ≤ horizon) :
    Laws hashes (pool support horizon) fuel support := by
  have raw := laws support horizon
  refine ⟨raw.xof,?_,raw.paths⟩
  intro s g m j allowed bound branch
  apply raw.block allowed _ branch
  exact bound.imp_right fun h => ⟨h.1,Nat.lt_of_lt_of_le h.2.1 le,h.2.2⟩

-- Projection onto an arbitrary byte prefix forgets precisely the
-- suffix. Its fixed length matters when the suffix has trailing zeros.
theorem uniform {horizon n : Nat} (allowed : (g,m) ∈ support) (bound : n ≤ horizon*32)
    (branch : Blind hashes (pool support horizon) s g m 0) :
    Fresh s (fun x => stream (hashes x) g m n) (256^n) := by
  let suffixBytes := fun x => (blocks x g m horizon).drop n
  have size (x : Tape) : (suffixBytes x).length = horizon*32-n := by
    simp only [suffixBytes,List.length_drop,length]
  apply CheckedPaths.forget (read:=fun x => blocks x g m horizon)
    (high:=fun x => decode (suffixBytes x)) (tags:=List.range (256^(horizon*32-n)))
  · rw [List.length_range,← Nat.pow_add,Nat.sub_add_cancel bound,Nat.mul_comm horizon,Nat.pow_mul]
    exact joint allowed (Nat.le_max_left ..) branch
  · intro x _
    apply List.mem_range.mpr
    simpa only [size] using Encoding.decode_lt (suffixBytes x)
  · intro x y front back
    have tail : suffixBytes x = suffixBytes y := by
      have a := Encoding.little_decode (suffixBytes x)
      have b := Encoding.little_decode (suffixBytes y)
      rw [size,back] at a
      rw [size] at b
      exact a.symm.trans b
    rw [read x g m bound,read y g m bound] at front
    calc
      blocks x g m horizon = (blocks x g m horizon).take n ++ suffixBytes x :=
        (List.take_append_drop n _).symm
      _ = (blocks y g m horizon).take n ++ suffixBytes y := by rw [front,tail]
      _ = blocks y g m horizon := List.take_append_drop n _

#print axioms size
#print axioms live
#print axioms tail_zero
#print axioms independent
#print axioms joint
#print axioms laws
#print axioms laws_of_le
#print axioms uniform
end
end No.NativeWorld
