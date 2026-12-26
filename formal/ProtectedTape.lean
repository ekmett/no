import ProtectedIndices
import CoverPermutation

/- One tape of canonical Goldilocks elements in the order consumed by
   agreement.rs. The exact-length population excludes missing reads. -/
namespace No.ProtectedTape
open Goldilocks (F modulus)
open GoldCubic (E)
open Classical
noncomputable section
variable {P : Record.Plan} {sel : NativeProjection.Selection}
  (p : ScalarView.Script P sel F E)

def coefficient (xs : List F) (i : Fin (2*n p)) : E :=
  ⟨xs[position p i 0]?.getD 0, xs[position p i 1]?.getD 0, xs[position p i 2]?.getD 0⟩

def coefficients (xs : List F) : MaskSampler.Coeff E (n p) :=
  ⟨List.ofFn (coefficient p xs),List.length_ofFn⟩

def read (xs : List F) : p.Draws × p.Masks :=
  (fun j i => xs[offset p j i.val.val]?.getD 0,
    MaskSampler.sample (ProtectedRandom.domain p) (coefficients p xs))

-- The same row-major tape with constant-time indexing. The returned
-- draw function and all cubic coefficients share one array.
def inputs (xs : List F) : p.Draws × MaskSampler.Coeff E (n p) :=
  let a := xs.toArray
  let address := offset p
  let base := free p
  let cubic (i : Fin (2*n p)) : E :=
    let k := base + 3*i.val
    ⟨a[k]?.getD 0, a[k+1]?.getD 0, a[k+2]?.getD 0⟩
  (fun j i => a[address j i.val.val]?.getD 0,
    ⟨List.ofFn cubic,List.length_ofFn⟩)

theorem inputs_eq (xs : List F) : inputs p xs = ((read p xs).1,coefficients p xs) := by
  unfold read inputs
  apply Prod.ext
  · funext j i
    simp only [List.getElem?_toArray]
  · apply Subtype.ext
    apply congrArg List.ofFn
    funext i
    simp only [coefficient,position,List.getElem?_toArray]
    simp only [show (0 : Fin 3).val = 0 from rfl,show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl,Nat.add_zero]

private def indexed (xs : List F) : p.Draws × p.Masks :=
  let (rows,cs) := inputs p xs
  (rows,MaskSampler.sample (ProtectedRandom.domain p) cs)

@[csimp] theorem read_eq : @read = @indexed := by
  funext P sel p xs
  rw [indexed,inputs_eq]
  rfl

theorem read_append {xs : List F} (len : xs.length = count p) (tail : List F) :
    read p (xs ++ tail) = read p xs := by
  have atIndex (i : Nat) (inside : i < count p) :
      (xs ++ tail)[i]?.getD 0 = xs[i]?.getD 0 := by
    rw [List.getElem?_append_left (by rw [len]; exact inside)]
  apply Prod.ext
  · funext j i
    exact atIndex (address p ⟨j,i⟩) (Nat.lt_of_lt_of_le (inside p _) (Nat.le_add_right ..))
  · apply congrArg (MaskSampler.sample (ProtectedRandom.domain p))
    apply Subtype.ext
    apply congrArg List.ofFn
    funext i
    rw [coefficient,coefficient,atIndex _ (block p i 0).2,atIndex _ (block p i 1).2,
      atIndex _ (block p i 2).2]

theorem injective_read {xs ys : List F} (left : xs.length = count p)
    (right : ys.length = count p) (eq : read p xs = read p ys) : xs = ys := by
  have same := MaskSampler.injective (ProtectedRandom.domain p) (congrArg Prod.snd eq)
  have cubic (i : Fin (2*n p)) : coefficient p xs i = coefficient p ys i := by
    have h := congrArg (fun c : MaskSampler.Coeff E (n p) => c.val[i.val]?) same
    simpa [read,coefficients] using h
  apply List.ext_getElem (left.trans right.symm)
  intro t hx hy
  have slot : xs[t]?.getD 0 = ys[t]?.getD 0 := by
    by_cases low : t < free p
    · obtain ⟨x,rfl⟩ := onto p t low
      exact congrFun (congrFun (congrArg Prod.fst eq) x.1) x.2
    obtain ⟨i,j,rfl⟩ := after p (by omega) (by omega : t < count p)
    obtain ⟨a,b,c⟩ := E.mk.inj (cubic i)
    have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  simpa [hx,hy] using slot

theorem count_eq :
    count p = 8*(n p - body P) + (3*(n p - 231) + 24*(n p - max (body P) 231)) +
      (2*n p)*3 := by
  unfold count free bits helpers sums
  omega

theorem uniform :
    ((Sampling.draws (List.finRange Goldilocks.p) (count p)).map (read p)).Perm
      ((ProtectedRandom.draws p).coins.flatMap fun c =>
        (ProtectedRandom.draws p).masks.map (c,·)) := by
  apply AnswerSupport.perm_of_cover
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show
      (Sampling.draws (List.finRange Goldilocks.p) (count p)).Nodup from
      MaskSampler.distinct_draws modulus _)
    intro xs ys hx hy diff eq
    exact diff (injective_read p ((MaskSampler.mem_draws modulus _ _).mp hx)
      ((MaskSampler.mem_draws modulus _ _).mp hy) eq)
  · simp only [List.length_map,Sampling.total,List.length_finRange,List.length_flatMap,
      List.map_const',List.sum_replicate_nat,ProtectedRandom.coin_size,
      ProtectedRandom.mask_size,length]
    unfold count n
    rw [Nat.pow_add,← Nat.pow_mul,show 3*(2*2^EarlyGeometry.depth p.w) =
      6*2^EarlyGeometry.depth p.w by omega]
  · intro x _
    exact List.mem_flatMap.mpr ⟨x.1,(ProtectedRandom.draws p).full _,
      List.mem_map.mpr ⟨x.2,(ProtectedRandom.draws p).all _,rfl⟩⟩

#print axioms inputs_eq
#print axioms read_eq
#print axioms read_append
#print axioms injective_read
#print axioms count_eq
#print axioms uniform
end
end No.ProtectedTape
