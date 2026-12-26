import FrameView
import GoldSampler
import FieldDraw
import CoverPermutation

/- Exact stopping prefixes for independent byte tapes. The natural
   number m records the word that produced the kth accepted field
   element. The prover imposes no such retry limit. -/
namespace No.ProverBytes
open Encoding Sampling
noncomputable section
open Classical
variable {A B : Type} {q : Nat}

def alphabet : Bytes := List.ofFn fun i : Fin 256 => UInt8.ofNat i.val
def tape := draws alphabet

theorem all (b : Bytes) : b ∈ tape b.length := by
  induction b with
  | nil => exact List.mem_cons_self
  | cons a b ih =>
    have h : a ∈ alphabet :=
      List.mem_ofFn.mpr ⟨⟨a.toNat,a.toNat_lt⟩,UInt8.ofNat_toNat⟩
    exact List.mem_flatMap.mpr ⟨a,h,List.mem_map.mpr ⟨b,ih,rfl⟩⟩

theorem size (n : Nat) : (tape n).length = 256^n := by
  rw [tape,total,alphabet,List.length_ofFn]

theorem words (n : Nat) : ((tape n).map decode).Perm (List.range (256^n)) := by
  have covers : List.range (256^n) ⊆ (tape n).map decode := by
    intro x h
    have mem := all (little n x)
    rw [little_length] at mem
    exact List.mem_map.mpr ⟨_,mem,roundtrip (List.mem_range.mp h)⟩
  have equal : (List.range (256^n)).length = ((tape n).map decode).length := by
    rw [List.length_range,List.length_map,size]
  exact (AnswerSupport.perm_of_cover List.nodup_range equal covers).symm

def sum (xs : List A) (f : A → Nat) := (xs.map f).sum

private theorem mult (xs : List A) (f : A → Nat) (c : Nat) :
    sum xs (fun a => c*f a) = c * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons _ _ ih => simp only [sum,List.map_cons,List.sum_cons,Nat.mul_add] at *; rw [ih]

private theorem blocks (xs : List A) (f : A → List B) (g : B → Nat) :
    sum (xs.flatMap f) g = sum xs (fun a => sum (f a) g) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [sum,List.flatMap_cons,List.map_append,List.sum_append_nat,
      List.map_cons,List.sum_cons] at *
    rw [ih]

private theorem split (n m : Nat) (f : Bytes → Nat) (g : Bytes → Bytes → Nat)
    (step : ∀ a b, a.length = n → f (a ++ b) = g a b) :
    sum (tape (n+m)) f = sum (tape n) (fun a => sum (tape m) (g a)) := by
  rw [tape,FrameView.split_draws,blocks]
  unfold sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro a mem
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun b _ => step a b (LateMask.draw_length mem))

def canonical (q s x : Nat) : Option (Fin q) :=
  if h : x % s < q then some ⟨_,h⟩ else none

private theorem interval (s : Nat) (fit : q ≤ s) (pay : Option (Fin q) → Nat) :
    sum (List.range s) (fun x => pay (canonical q s x)) =
      sum (List.finRange q) (fun i => pay (some i)) + (s-q)*pay none := by
  conv => lhs; arg 1; rw [← Nat.add_sub_of_le fit,List.range_add]
  rw [sum,List.map_append,List.sum_append_nat]
  congr 1
  · apply congrArg List.sum
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map,List.length_range] at hi
    simp [canonical,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi fit),hi]
  · rw [List.map_map]
    have rest : ∀ i ∈ List.range (s-q), ((fun x => pay (canonical q s x)) ∘ (q+·)) i = pay none := by
      intro i mem
      have := List.mem_range.mp mem
      simp [canonical,Nat.mod_eq_of_lt (show q+i < s by omega),show ¬q+i < q by omega]
    rw [List.map_congr_left rest,List.map_const',List.sum_replicate_nat,List.length_range]

private theorem cycles (s : Nat) (fit : q ≤ s) (n : Nat) (pay : Option (Fin q) → Nat) :
    sum (List.range (s*n)) (fun x => pay (canonical q s x)) =
      n * (sum (List.finRange q) (fun i => pay (some i)) + (s-q)*pay none) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Nat.mul_succ,List.range_add,Nat.succ_mul]
    simp only [sum,List.map_append,List.sum_append_nat,List.map_map,Function.comp_def] at *
    have skip (i : Nat) : canonical q s (s*n+i) = canonical q s i := by
      simp only [canonical,Nat.mul_add_mod_self_left]
    simp only [skip,ih]
    exact congrArg (_ + ·) (interval s fit pay)

structure Draw (q : Nat) where
  width : Nat
  span : Nat
  copies : Nat
  fit : q ≤ span
  full : 256^width = span*copies
  sample : Nat → Option (Fin q)
  exact : ∀ x, sample x = canonical q span x

namespace Draw
variable (d : Draw q)

theorem letter (pay : Option (Fin q) → Nat) :
    sum (tape d.width) (fun b => pay (d.sample (decode b))) =
      d.copies * (sum (List.finRange q) (fun i => pay (some i)) + (d.span-q)*pay none) := by
  have h := ((words d.width).map (fun x => pay (d.sample x))).sum_nat
  rw [d.full] at h
  simp only [List.map_map,Function.comp_def,d.exact] at h
  simp only [d.exact]
  exact h.trans (cycles d.span d.fit d.copies pay)

def ways : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => d.copies * (ways n k + (d.span-q)*ways n (k+1))

-- The decoder consumes complete words. The result retains all bytes
-- following the requested draw, without inspecting them.
def stop : Nat → Nat → Bytes → Option (List (Fin q) × Bytes)
  | 0, 0, bs => some ([],bs)
  | 0, _+1, _ => none
  | _+1, 0, _ => none
  | n+1, k+1, bs =>
    if d.width ≤ bs.length then
      let rest := bs.drop d.width
      match d.sample (decode (bs.take d.width)) with
      | none => stop n (k+1) rest
      | some a => (stop n k rest).map fun (xs,tail) => (a::xs,tail)
    else none

private def score (f : A → Nat) (x : Option A) := (x.map f).getD 0

private theorem zero_total (xs : List A) : sum xs (fun _ => 0) = 0 := by
  rw [sum,List.map_const',List.sum_replicate_nat,Nat.mul_zero]

private theorem exact_sum (n k t : Nat) (f : List (Fin q) × Bytes → Nat) :
    sum (tape (d.width*n+t)) (fun b => score f (d.stop n k b)) =
      d.ways n k * sum (draws (List.finRange q) k)
        (fun xs => sum (tape t) (fun b => f (xs,b))) := by
  induction n generalizing k f with
  | zero =>
    cases k
    · simp [ways,stop,draws,sum,score]
    · simp only [ways,stop,Nat.zero_mul,show score f none = 0 from rfl,zero_total]
  | succ n ih =>
    cases k with
    | zero => simp only [ways,stop,Nat.zero_mul,show score f none = 0 from rfl,zero_total]
    | succ k =>
      let pay : Option (Fin q) → Bytes → Nat
        | none, b => score f (d.stop n (k+1) b)
        | some a,b => score (fun z => f (a::z.1,z.2)) (d.stop n k b)
      rw [Nat.mul_succ,Nat.add_comm (d.width*n) d.width,Nat.add_assoc,split d.width _ _
        (fun a b => pay (d.sample (decode a)) b) (by
          intro a b h
          rw [stop,if_pos (by rw [List.length_append,h]; omega),← h,List.take_left,List.drop_left]
          cases hh : d.sample (decode a) <;> simp [hh,pay,score,Option.map_map,Function.comp_def])]
      rw [d.letter (fun x => sum (tape (d.width*n+t)) (pay x))]
      dsimp only [pay]
      simp only [ih]
      rw [mult,ways]
      let result := fun xs => sum (tape t) (fun b => f (xs,b))
      have extend : sum (draws (List.finRange q) (k+1)) result =
          sum (List.finRange q) (fun a => sum (draws (List.finRange q) k)
            (fun xs => result (a::xs))) := by
        rw [draws,blocks]
        simp only [sum,List.map_map,Function.comp_def]
      change _ = _ * sum _ result
      rw [← extend]
      dsimp only [result]
      simp only [Nat.add_mul,Nat.mul_assoc]

private theorem count (xs : List A) (f : A → Option B) (b : B) :
    (xs.filterMap f).count b = sum xs (fun a => score (fun y => if y = b then 1 else 0) (f a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons]
    cases h : f x <;> simp [h,sum,score,List.count_cons,ih,Nat.add_comm]

private theorem count_sum (xs : List A) (a : A) :
    xs.count a = sum xs (fun x => if x = a then 1 else 0) := by
  simpa [score] using count xs some a

abbrev Scan (q : Nat) := Bytes → Option (List (Fin q) × Bytes)

def capture (before : Nat) (run : Scan q) (decode : List (Fin q) → A) (bs : Bytes) :=
  (run (bs.drop before)).map fun z => (bs.take before,decode z.1,z.2)

def read (before n k : Nat) := @capture A q before (d.stop n k)

def product (before after : Nat) (ys : List A) :=
  (tape before).flatMap fun a => ys.flatMap fun y => (tape after).map (fun b => (a,y,b))

def copiesOf (c : Nat) (ys : List A) := (List.replicate c ys).flatten

private theorem counted {xs : List A} {ys : List B} {f : A → Option B} {c : Nat}
    (same : ∀ pay : B → Nat, sum xs (fun x => score pay (f x)) = c * sum ys pay) :
    (xs.filterMap f).Perm (copiesOf c ys) := by
  apply List.perm_iff_count.mpr
  intro out
  rw [count,copiesOf,List.count_flatten,List.map_replicate,List.sum_replicate_nat,count_sum,same]

private theorem uniform_of {width k after c : Nat} {run : Scan q}
    (exactSum : ∀ f : List (Fin q) × Bytes → Nat,
      sum (tape (width+after)) (fun b => score f (run b)) =
        c * sum (draws (List.finRange q) k) (fun xs => sum (tape after) (fun b => f (xs,b))))
    (before : Nat) (decode : List (Fin q) → A) (ys : List A)
    (order : ((draws (List.finRange q) k).map decode).Perm ys) :
    ((tape (before+(width+after))).filterMap (capture before run decode)).Perm
      (copiesOf c (product before after ys)) := by
  apply counted
  intro observe
  rw [split before (width+after) _
      (fun a b => score (fun z => observe (a,decode z.1,z.2)) (run b))
      (by intro a b h; rw [capture,← h,List.take_left,List.drop_left]; simp [score,Function.comp_def])]
  rw [product,blocks,← mult]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [exactSum,blocks]
  congr 1
  have eq := (order.map (fun y => sum (tape after) (fun b => observe (a,y,b)))).sum_nat
  simpa only [sum,List.map_map,Function.comp_def] using eq

-- Any fixed prefix (such as the complete row-salt tape) and every
-- unread suffix retain the product law, even at a known stop time.
theorem uniform (before n k after : Nat) (decode : List (Fin q) → A) (ys : List A)
    (order : ((draws (List.finRange q) k).map decode).Perm ys) :
    ((tape (before+(d.width*n+after))).filterMap (d.read before n k decode)).Perm
      (copiesOf (d.ways n k) (product before after ys)) := by
  exact uniform_of (d.exact_sum n k after) before decode ys order

def paused (n k m r : Nat) : Scan q := fun bs => do
  let (xs,rest) ← d.stop n k bs
  let (ys,tail) ← d.stop m r rest
  return (xs++ys,tail)

theorem two_stops (before n k m r after : Nat) (decode : List (Fin q) → A) (ys : List A)
    (order : ((draws (List.finRange q) (k+r)).map decode).Perm ys) :
    ((tape (before+(d.width*(n+m)+after))).filterMap
       (capture before (d.paused n k m r) decode)).Perm
      (copiesOf (d.ways n k * d.ways m r) (product before after ys)) := by
  refine uniform_of ?_ before decode ys order
  intro f
  let pay := fun z : List (Fin q) × Bytes =>
    score (fun y => f (z.1 ++ y.1,y.2)) (d.stop m r z.2)
  have step (b) : score f (d.paused n k m r b) = score pay (d.stop n k b) := by
    unfold paused
    cases d.stop n k b with
    | none => rfl
    | some z => cases h : d.stop m r z.2 <;> simp [pay,score,h]
  simp only [step,Nat.mul_add,Nat.add_assoc,d.exact_sum]
  dsimp only [pay]
  simp only [d.exact_sum]
  rw [mult,FrameView.split_draws _ k r,blocks,Nat.mul_assoc]
  simp only [sum,List.map_map,Function.comp_def]

end Draw

def gold : Draw Goldilocks.p where
  width := 8
  span := 2^64
  copies := 1
  fit := by decide
  full := by decide
  sample x := GoldSampler.sample (Fin.ofNat (2^64) x)
  exact x := by simp [GoldSampler.sample,canonical]

def late (Q : PrimeField.Modulus) (limit : Q.q ≤ 2^254) : Draw Q.q where
  width := 32
  span := 2^254
  copies := 4
  fit := limit
  full := by decide
  sample x :=
    let a := FieldDraw.mask (Fin.ofNat (2^256) x)
    if h : a < Q.q then some ⟨a,h⟩ else none
  exact x := by
    simp only [FieldDraw.mask,Nat.and_two_pow_sub_one_eq_mod,Fin.val_ofNat,
      Nat.mod_mod_of_dvd _ (show 2^254 ∣ 2^256 from ⟨4,rfl⟩),canonical]

namespace Draw
variable {d : Draw q} {n k : Nat} {bs rest : Bytes} {xs : List (Fin q)}

-- Reaching k accepts and resuming at the unread bytes gives precisely
-- the same result as one call for the concatenated list.
theorem resume (hit : d.stop n k bs = some (xs,rest)) (m r : Nat) :
    d.stop (n+m) (k+r) bs =
      (d.stop m r rest).map fun z => (xs ++ z.1,z.2) := by
  induction n generalizing k bs xs with
  | zero =>
    cases k with
    | zero => cases hit; simp
    | succ => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Nat.succ_add,Nat.succ_add,stop]
      rw [stop] at hit
      split at hit <;> try contradiction
      rw [if_pos (by assumption : d.width ≤ bs.length)]
      dsimp only at hit ⊢
      split at hit
      · simpa only [Nat.succ_add] using ih hit
      · obtain ⟨⟨ys,tail⟩,found,done⟩ := Option.map_eq_some_iff.mp hit
        cases done
        simp only [ih found,Option.map_map,Function.comp_def,List.cons_append]

theorem result (hit : d.stop n k bs = some (xs,rest)) :
    xs.length = k ∧ rest = bs.drop (d.width*n) := by
  induction n generalizing k bs xs with
  | zero =>
    cases k with
    | zero => cases hit; simp
    | succ => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [stop] at hit
      split at hit <;> try contradiction
      dsimp only at hit
      split at hit
      · obtain ⟨len,next⟩ := ih hit
        exact ⟨len,by rw [next,List.drop_drop,Nat.mul_succ,Nat.add_comm]⟩
      · obtain ⟨⟨ys,tail⟩,found,done⟩ := Option.map_eq_some_iff.mp hit
        cases done
        obtain ⟨len,next⟩ := ih found
        exact ⟨by simp [len],by rw [next,List.drop_drop,Nat.mul_succ,Nat.add_comm]⟩
end Draw

theorem native_value (Q : PrimeField.Modulus) (limit : Q.q ≤ 2^254) (x : Nat) :
    let v := FieldDraw.mask (Fin.ofNat (2^256) x)
    (late Q limit).sample x =
      if v < Q.q then some ((PrimeField.encoding Q).cast v) else none := by
  intro v
  change (if h : v < Q.q then some (⟨v,h⟩ : Fin Q.q) else none) = _
  split
  · rename_i h
    exact congrArg some (PrimeField.cast_val Q (show Fin Q.q from ⟨v,h⟩)).symm
  · rfl

theorem coordinates {n k : Nat} {bs rest : Bytes} {xs : List Goldilocks.F}
    (hit : gold.stop n k bs = some (xs,rest)) :
    GoldSampler.coefficients (GoldSampler.chunks n bs) = xs := by
  induction n generalizing k bs xs with
  | zero =>
    cases k with
    | zero => cases hit; rfl
    | succ => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Draw.stop] at hit
      split at hit <;> try contradiction
      rw [GoldSampler.chunks,GoldSampler.coefficients,List.filterMap_cons]
      dsimp only [gold] at hit
      split at hit
      · rename_i eq
        rw [eq]
        exact ih hit
      · rename_i a eq
        rw [eq]
        obtain ⟨⟨ys,tail⟩,found,done⟩ := Option.map_eq_some_iff.mp hit
        cases done
        exact congrArg (a :: ·) (ih found)

#print axioms words
#print axioms Draw.uniform
#print axioms Draw.two_stops
#print axioms Draw.resume
#print axioms Draw.result
#print axioms coordinates
#print axioms native_value
end
end No.ProverBytes
