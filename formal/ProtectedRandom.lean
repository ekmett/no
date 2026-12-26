import ScalarView
import GoldRate
import GoldCubic

/- The random spaces in ScalarView for the protected base and cubic
   fields. The exhaustive populations exist only in specifications. -/
namespace No.ProtectedRandom
open Classical
open Goldilocks (F modulus)
open GoldCubic (E)
open EarlyGeometry (depth)
noncomputable section

private structure Population (A : Type) where
  items : List A
  once : items.Nodup
  all : ∀ x, x ∈ items

private def product {A B : Type} (xs : Population A) (ys : Population B) : Population (A × B) where
  items := xs.items.flatMap fun x => ys.items.map (x,·)
  once := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro _ _
      exact List.pairwise_map.mpr (ys.once.imp fun ne eq => ne (Prod.mk.inj eq).2)
    · apply xs.once.imp
      intro x y ne a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact fun eq => ne (Prod.mk.inj eq).1
  all := fun ⟨x,y⟩ => List.mem_flatMap.mpr ⟨x,xs.all x,List.mem_map.mpr ⟨y,ys.all y,rfl⟩⟩

private def image {A B : Type} (xs : Population A) (f : A → B)
    (inj : ∀ x y, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y) : Population B where
  items := xs.items.map f
  once := List.pairwise_map.mpr (xs.once.imp fun ne eq => ne (inj _ _ eq))
  all := by
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact List.mem_map_of_mem (xs.all x)

private noncomputable def vectors (n : Nat) : Population (Fin n → F) :=
  ⟨_,(FrameView.cells_uniform modulus n).1,(FrameView.cells_uniform modulus n).2⟩

variable {P : Record.Plan} {sel : NativeProjection.Selection}
  (p : ScalarView.Script P sel F E)

abbrev Cell := (j : EarlyRows.Column GoldRate.Axis) ×
  {i : Fin (2^depth p.w) // EarlyMasked.count (GoldSample.bytes P 1) j ≤ i.val}

-- Each column can have a different active prefix. No coin is drawn
-- there, and each remaining column and row pair occurs exactly once.
noncomputable def cells : List (Cell p) :=
  (GoldRate.columns.flatMap fun j =>
    (List.finRange (2^depth p.w)).filterMap fun i =>
      if h : EarlyMasked.count (GoldSample.bytes P 1) j ≤ i.val then
        some (⟨j,i,h⟩ : Cell p) else none).eraseDups

theorem cover (x : Cell p) : x ∈ cells p := by
  rcases x with ⟨j,i,active⟩
  apply Permutation.mem_eraseDups.mpr
  refine List.mem_flatMap.mpr ⟨j,GoldRate.complete.1 _,List.mem_filterMap.mpr ⟨i,?_,?_⟩⟩
  · exact List.mem_iff_getElem.mpr ⟨i.val,by simp,by rw [List.getElem_finRange]; rfl⟩
  · exact dif_pos active

private def index (x : Cell p) : Fin (cells p).length :=
  ⟨_,List.idxOf_lt_length_of_mem (cover p x)⟩

private theorem position (i : Fin (cells p).length) : index p (cells p)[i] = i := by
  apply Fin.ext
  apply (List.findIdx_eq i.isLt).mpr
  refine ⟨by simp,fun j lt => beq_eq_false_iff_ne.mpr ?_⟩
  have nd : (cells p).Nodup := Permutation.nodup_eraseDups _
  exact List.pairwise_iff_getElem.mp nd j i.val (by omega) i.isLt lt

private def coins : Population p.Draws :=
  image (vectors (cells p).length) (fun v j i => v (index p ⟨j,i⟩)) (by
    intro x y eq
    funext i
    have atCell (a : Cell p) : x (index p a) = y (index p a) := congrFun (congrFun eq a.1) a.2
    simpa only [position] using atCell (cells p)[i]) (by
    intro c
    refine ⟨fun i => c (cells p)[i].1 (cells p)[i].2,?_⟩
    funext j i
    have hit (a : Cell p) : (cells p)[index p a] = a :=
      eq_of_beq ((List.findIdx_eq (p:=(· == a)) (index p a).isLt).mp rfl).1
    exact congrArg (fun a : Cell p => c a.1 a.2) (hit ⟨j,i⟩))

-- Only the inclusion laws in the script are needed. In particular
-- the embedded coset has 4n distinct nonzero points.
private theorem domain : Extraction.Domain (2^depth p.w)
    ((EarlyRows.points p.base p.w).map p.inclusion.up) := by
  let e := p.inclusion
  have base := EarlyGeometry.domain p.base p.w ((EarlyGeometry.fits p.w).mpr p.room)
  have inj (x y : F) (eq : e.up x = e.up y) : x = y :=
    (e.left x).symm.trans ((congrArg e.down eq).trans (e.left y))
  have zero : e.up 0 = 0 := by
    have eq := e.add 0 0
    rw [Lean.Grind.Semiring.add_zero] at eq
    grind
  have one : e.up 1 = 1 := by
    have nz : e.up 1 ≠ 0 := fun eq =>
      Goldilocks.odd (by have := inj _ _ (eq.trans zero.symm); grind)
    have eq := e.mul 1 1
    rw [Lean.Grind.Semiring.mul_one] at eq
    grind
  have pow (x : F) (n : Nat) : e.up (x^n) = e.up x^n := by
    induction n with
    | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.pow_zero,one]
    | succ n ih =>
      rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ,e.mul,ih]
  refine ⟨base.size,by rw [List.length_map]; exact base.length,?_,?_,?_⟩
  · exact List.pairwise_map.mpr (base.distinct.imp fun ne eq => ne (inj _ _ eq))
  · intro y mem bad
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact base.nonzero _ hx (inj _ _ (bad.trans zero.symm))
  · intro y mem bad
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact base.coset _ hx (inj _ _ ((pow _ _).trans (bad.trans one.symm)))

private abbrev Triple (n : Nat) := (Fin n → F) × (Fin n → F) × (Fin n → F)

private def cubic {n : Nat} (v : Triple n) (i : Fin n) : E :=
  ⟨v.1 i,v.2.1 i,v.2.2 i⟩

private def coeff {n : Nat} (v : Triple (2*n)) : MaskSampler.Coeff E n :=
  ⟨List.ofFn (cubic v),List.length_ofFn⟩

private def coefficients (n : Nat) : Population (MaskSampler.Coeff E n) :=
  let vs := vectors (2*n)
  image (product vs (product vs vs)) coeff (by
    intro x y eq
    have point (i : Fin (2*n)) : cubic x i = cubic y i := by
      have same := congrArg (fun z : MaskSampler.Coeff E n => z.val[i.val]?) eq
      simpa [coeff] using same
    have split (i) := GoldCubic.E.mk.inj (point i)
    exact Prod.ext (funext fun i => (split i).1) (Prod.ext
      (funext fun i => (split i).2.1) (funext fun i => (split i).2.2))) (by
    intro cs
    let f (i : Fin (2*n)) := cs.val[i.val]'(by rw [cs.property]; exact i.isLt)
    refine ⟨(E.c0 ∘ f,E.c1 ∘ f,E.c2 ∘ f),Subtype.ext ?_⟩
    apply List.ext_getElem ((List.length_ofFn).trans cs.property.symm)
    intro i hi _
    rw [List.getElem_ofFn]
    rfl)

private def masks : Population p.Masks :=
  image (coefficients (2^depth p.w)) (MaskSampler.sample (domain p))
    (fun _ _ => MaskSampler.injective _) (MaskSampler.onto _)

noncomputable def draws : p.Randomness :=
  ⟨(coins p).items,(masks p).items,(coins p).once,(coins p).all,(masks p).once,(masks p).all⟩

private theorem vector_size (n : Nat) :
    (vectors n).items.length = Goldilocks.p^n := by
  rw [vectors,List.length_map,LateMask.ideal,Sampling.total,List.length_finRange]
  rfl

theorem coin_size : (draws p).coins.length = Goldilocks.p^(cells p).length := by
  simp only [draws,coins,image,List.length_map,vector_size]

private theorem product_size {A B : Type} (x : Population A) (y : Population B) :
    (product x y).items.length = x.items.length * y.items.length := by
  simp only [product,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem mask_size : (draws p).masks.length = (Goldilocks.p^3)^(2*2^depth p.w) := by
  simp only [draws,masks,image,List.length_map,coefficients,product_size,vector_size]
  conv => rhs; rw [← Nat.pow_mul,Nat.mul_comm 3,Nat.pow_mul Goldilocks.p _ 3,Nat.pow_succ',Nat.pow_two]

#print axioms draws
#print axioms coin_size
#print axioms mask_size
end
end No.ProtectedRandom
