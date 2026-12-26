import ScalarView
import CoverPermutation

/- The native prover draws 2n coefficients of the composition mask,
   then h coefficients apiece for R_X, R_Y and R_Z. In the arithmetic
   experiment those last 3h draws are values at the reserve roots.
   This change of coordinates preserves the entire joint population. -/
namespace No.GoldLateCoins
open PrimeField
open NativeProjection (Selection)
open PaddingMask (Column)
noncomputable section

variable {F E : Type} [Lean.Grind.Field F] [Lean.Grind.Field E]
  {P : Record.Plan} {sel : Selection} (p : ScalarView.Script P sel F E)

def count := 2 * p.late.s.n + 3 * p.late.s.reserve.length

abbrev Words (sel : Selection) := List (Residue sel.field)

def mask (cs : Words sel) : MaskSampler.Coeff (Residue sel.field) p.late.s.n :=
  ⟨List.ofFn (fun i : Fin (2*p.late.s.n) => cs[i.val]?.getD 0),List.length_ofFn⟩

def coefficient (cs : Words sel) (j : Column) (i : Nat) :=
  cs[2*p.late.s.n + PublicMatrix.start p.late.s.reserve.length j + i]?.getD 0

def polynomial (cs : Words sel) (j : Column) :=
  horner p.late.s.reserve.length (coefficient p cs j)

def reserve (cs : Words sel) : p.late.s.Coins :=
  fun a => ReserveFactor.Z p.late.s a.2.val * polynomial p cs a.1 a.2.val

def decode (cs : Words sel) : p.late.s.Coins × p.late.Mask :=
  (reserve p cs,MaskSampler.sample p.late.cosets.domain (mask p cs))

-- A reserve root has a nonzero vanishing factor. Use the all-ones
-- reserve interpolation to avoid any condition on the sampled value.
theorem nonzero {x : Residue sel.field} (hit : x ∈ p.late.s.reserve) :
    ReserveFactor.Z p.late.s x ≠ 0 := by
  let d : p.late.s.Coins := fun _ => 1
  have root : x ∈ p.late.s.roots :=
    List.mem_append_left _ (List.mem_append_right _ hit)
  have eq := p.late.aux_eq d .x x
  rw [ScalarReserve.on_roots _ p.late.layout.valid _ _ _ root,
    PaddingMask.Schedule.noise,dif_pos hit] at eq
  change 1 = _ at eq
  grind

theorem reserve_value (cs : Words sel) (j : Column) {x : Residue sel.field}
    (hit : x ∈ p.late.s.reserve) :
    ScalarReserve.noise p.late.s (decode p cs).1 j x =
      ReserveFactor.Z p.late.s x * polynomial p cs j x := by
  rw [ScalarReserve.on_roots _ p.late.layout.valid _ _ _
    (List.mem_append_left _ (List.mem_append_right _ hit)),
    PaddingMask.Schedule.noise,dif_pos hit]
  rfl

private theorem distinct : p.late.s.reserve.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp p.late.layout.valid.domain.distinct).1).2.1

-- Equality at h distinct reserve points identifies the same polynomial
-- off the roots too, including at u and on every rotated coset.
theorem auxiliary (cs : Words sel) (j : Column) :
    p.late.aux (decode p cs).1 j = polynomial p cs j := by
  have pos := p.late.positive
  have chosen : Polynomial.Degree (p.late.s.reserve.length-1) (p.late.aux (decode p cs).1 j) :=
    (ReserveFactor.factor p.late.s p.late.layout.valid pos (decode p cs).1 j).choose_spec.1
  have direct := Fingerprint.horner_degree (p.late.s.reserve.length-1) (coefficient p cs j)
  rw [Nat.sub_add_cancel pos] at direct
  have eq := (chosen.sub direct).zeros _ (distinct p) (by omega) (by
    intro x hx
    have value := reserve_value p cs j hx
    rw [p.late.aux_eq] at value
    have nz := nonzero p hx
    unfold polynomial at value
    grind)
  funext x
  have same := eq x
  unfold polynomial
  grind

theorem noise (cs : Words sel) (j : Column) (x : Residue sel.field) :
    ScalarReserve.noise p.late.s (decode p cs).1 j x =
      ReserveFactor.Z p.late.s x * polynomial p cs j x := by
  rw [p.late.aux_eq,auxiliary]

theorem mask_prefix {cs : Words sel} (length : cs.length = count p) :
    (mask p cs).val = cs.take (2*p.late.s.n) := by
  apply List.ext_getElem
  · rw [(mask p cs).property,List.length_take,length]
    unfold count; omega
  · intro i hi hj
    have lt : i < cs.length := by
      rw [(mask p cs).property] at hi
      unfold count at length; omega
    simp [mask,lt]

theorem mask_value {cs : Words sel} (length : cs.length = count p)
    {x : Residue sel.field} (hit : x ∈ p.late.domain) :
    (decode p cs).2.val x = MaskSampler.eval (cs.take (2*p.late.s.n)) x := by
  simp only [decode,MaskSampler.sample,if_pos hit,mask_prefix p length]

theorem coefficient_index {j : Column} {i : Nat} (bound : i < p.late.s.reserve.length) :
    2*p.late.s.n + PublicMatrix.start p.late.s.reserve.length j + i < count p := by
  cases j <;> simp [PublicMatrix.start,count] <;> omega

private theorem invertible {x : Residue sel.field} (hit : x ∈ p.late.s.reserve) : x ≠ 0 := by
  have root := p.late.layout.valid.domain.roots x
    (List.mem_append_left _ (List.mem_append_right _ hit))
  have pos : 2 ≤ p.late.s.n := Nat.le_max_left _ _
  obtain ⟨k,n⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.late.s.n ≠ 0)
  rw [n,Lean.Grind.Semiring.pow_succ] at root
  grind

theorem reserve_injective {cs ds : Words sel} (eq : reserve p cs = reserve p ds) (j : Column) :
    ∀ i < p.late.s.reserve.length, coefficient p cs j i = coefficient p ds j i := by
  apply Fingerprint.recover (distinct p) (fun _ h => invertible p h) (Nat.le_refl _)
  have same : polynomial p cs j = polynomial p ds j := by
    rw [← auxiliary,← auxiliary]
    exact congrArg (fun d => p.late.aux d j) eq
  exact fun x _ => congrFun same x

theorem injective {cs ds : Words sel} (left : cs.length = count p)
    (right : ds.length = count p) (eq : decode p cs = decode p ds) : cs = ds := by
  obtain ⟨reserveEq,maskEq⟩ := Prod.mk.inj eq
  have head : cs.take (2*p.late.s.n) = ds.take (2*p.late.s.n) := by
    rw [← mask_prefix p left,← mask_prefix p right]
    exact congrArg Subtype.val (MaskSampler.injective p.late.cosets.domain maskEq)
  apply List.ext_getElem (left.trans right.symm)
  intro i hi hj
  by_cases first : i < 2*p.late.s.n
  · have atIndex := congrArg (fun xs => xs[i]?) head
    simpa [first,hi,hj] using atIndex
  have located (j : Column) (k : Nat) (lt : k < p.late.s.reserve.length)
      (idx : 2*p.late.s.n + PublicMatrix.start p.late.s.reserve.length j + k = i) :
      cs[i] = ds[i] := by
    simpa [coefficient,idx,hi,hj] using reserve_injective p reserveEq j k lt
  let n := 2*p.late.s.n
  let h := p.late.s.reserve.length
  have small : i < n+3*h := Nat.lt_of_lt_of_eq hi left
  by_cases x : i < n+h
  · exact located .x (i-n) (by unfold h at *; omega) (by simp [PublicMatrix.start,n]; omega)
  by_cases y : i < n+2*h
  · exact located .y (i-(n+h)) (by unfold h at *; omega) (by simp [PublicMatrix.start,h,n]; omega)
  exact located .z (i-(n+2*h)) (by unfold h at *; omega) (by simp [PublicMatrix.start,h,n]; omega)

theorem perm :
    ((LateMask.ideal sel.field (count p)).map (decode p)).Perm
      (p.draws.flatMap fun d => p.vectors.map fun M => (d,M)) := by
  have letters : (List.finRange sel.field.q).length = sel.field.q := List.length_finRange
  have length (cs : Words sel) (hit : cs ∈ LateMask.ideal sel.field (count p)) :
      cs.length = count p := (MaskSampler.mem_draws sel.field _ _).mp hit
  obtain ⟨masks,_,allM⟩ := MaskSampler.exact_space sel.field p.late.cosets.domain
  have allD := (FrameView.reserves_uniform p.late.s p.late.layout.valid rfl).2
  classical
  apply AnswerSupport.perm_of_cover
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _
      (show (LateMask.ideal sel.field (count p)).Nodup from MaskSampler.distinct_draws sel.field _)
    exact fun hx hy ne eq => ne (injective p (length _ hx) (length _ hy) eq)
  · simp only [List.length_map,List.length_flatMap,List.map_const',List.sum_replicate_nat,
      ScalarView.Script.draws,FrameView.reserves,ScalarView.Script.vectors,masks,
      LateMask.ideal,Sampling.total,letters,count,Nat.pow_add]
    exact Nat.mul_comm _ _
  · rintro ⟨d,M⟩ _
    exact List.mem_flatMap.mpr ⟨d,allD _,List.mem_map.mpr ⟨M,allM _,rfl⟩⟩

theorem onto (d : p.late.s.Coins) (M : p.late.Mask) :
    ∃ cs : Words sel, cs.length = count p ∧ decode p cs = (d,M) := by
  have allM := (MaskSampler.exact_space sel.field p.late.cosets.domain).2.2
  have allD := (FrameView.reserves_uniform p.late.s p.late.layout.valid rfl).2
  have hit : (d,M) ∈ p.draws.flatMap fun d => p.vectors.map fun M => (d,M) :=
    List.mem_flatMap.mpr ⟨d,allD _,List.mem_map.mpr ⟨M,allM _,rfl⟩⟩
  obtain ⟨cs,inSet,eq⟩ := List.mem_map.mp ((perm p).mem_iff.mpr hit)
  exact ⟨cs,(MaskSampler.mem_draws sel.field _ _).mp inSet,eq⟩

-- These slices are the exact ascending-power coefficient lists passed
-- to Horner and to the zero-padded forward transforms.
def block (cs : Words sel) (j : Column) :=
  let h := p.late.s.reserve.length
  (cs.drop (2*p.late.s.n + PublicMatrix.start h j)).take h

theorem block_length {cs : Words sel} (length : cs.length = count p) (j : Column) :
    (block p cs j).length = p.late.s.reserve.length := by
  cases j <;> simp only [block,PublicMatrix.start,List.length_take,List.length_drop,
    length,count] <;> omega

theorem split {cs : Words sel} (length : cs.length = count p) :
    (mask p cs).val ++ (block p cs .x ++ (block p cs .y ++ block p cs .z)) = cs := by
  let a := 2*p.late.s.n
  let h := p.late.s.reserve.length
  have part (j : Column) (i : Nat) (eq : PublicMatrix.start h j = i) :
      block p cs j = (cs.drop (a+i)).take h := by subst i; rfl
  have endBlock : block p cs .z = cs.drop (a+h+h) := by
    rw [part .z (h+h) (by simp [PublicMatrix.start,Nat.two_mul]), ← Nat.add_assoc]
    apply List.take_of_length_le
    rw [List.length_drop,length,count]
    unfold a h; omega
  rw [mask_prefix p length,endBlock,part .y h rfl,part .x 0 rfl,Nat.add_zero,
    ← List.drop_drop (i:=h) (j:=a+h),List.take_append_drop,← List.drop_drop,List.take_append_drop,
    List.take_append_drop]

private theorem eval_horner {A : Type} [Lean.Grind.Field A] (cs : List A) (x : A) :
    MaskSampler.eval cs x = horner cs.length (fun i => cs[i]?.getD 0) x := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change a + x * MaskSampler.eval cs x = a + x * horner cs.length (fun i => cs[i]?.getD 0) x
    rw [ih]

theorem auxiliary_block {cs : Words sel} (length : cs.length = count p) (j : Column)
    (x : Residue sel.field) :
    p.late.aux (decode p cs).1 j x = MaskSampler.eval (block p cs j) x := by
  rw [auxiliary,polynomial,eval_horner,block_length p length,FFT.evaluation,FFT.evaluation]
  apply FFT.sum_congr
  intro i hi
  simp only [block,List.getElem?_take,if_pos hi,List.getElem?_drop,coefficient]

-- For the reserve evaluations take shift = 1 on the n original roots.
-- For U, take shift = lambda * s on the 4n-point query domain.
def transform {A : Type} [Lean.Grind.Field A] (k : Nat) (g shift : A) (cs : List A) :=
  InPlace.sweeps 1 k g (Butterfly.permute k (fun i => cs[i]?.getD 0 * shift^i) (2^k))

theorem transformed {A : Type} [Lean.Grind.Field A] {k i : Nat} {g : A} (shift : A)
    (cs : List A) (cert : FFT.root k g) (fit : cs.length ≤ 2^k) (inside : i < 2^k) :
    transform k g shift cs i = MaskSampler.eval cs (shift*g^i) := by
  rw [transform,InPlace.forward cert _ inside,Fingerprint.trim fit
    (by intro j lo _; simp [List.getElem?_eq_none lo]; grind),eval_horner,FFT.evaluation,FFT.evaluation]
  apply FFT.sum_congr
  intro j _
  rw [Coset.product_power]
  grind

theorem auxiliary_transform {cs : Words sel} (length : cs.length = count p)
    {k i : Nat} {g : Residue sel.field} (j : Column) (shift : Residue sel.field)
    (cert : FFT.root k g) (fit : p.late.s.n ≤ 2^k) (inside : i < 2^k) :
    transform k g shift (block p cs j) i = p.late.aux (decode p cs).1 j (shift*g^i) := by
  rw [auxiliary_block p length]
  apply transformed _ _ cert _ inside
  rw [block_length p length]
  have := ReserveFactor.size p.late.s p.late.layout.valid
  omega

theorem reserve_onto (d : p.late.s.Coins) :
    ∃ cs : Words sel, cs.length = count p ∧ reserve p cs = d := by
  obtain ⟨cs,len,eq⟩ := onto p d (decode p []).2
  exact ⟨cs,len,congrArg Prod.fst eq⟩


section Progression
variable {A : Type} [Lean.Grind.Field A]

private theorem scaled (g x : A) (xs : List A) :
    Streaming.factors (xs.map (· * g)) (x*g) =
      Streaming.factors xs x * g^xs.length := by
  induction xs with
  | nil => simp [Streaming.factors];grind
  | cons a xs ih =>
    rw [List.map_cons,Streaming.factors,Streaming.factors,ih,List.length_cons,
      Lean.Grind.Semiring.pow_succ]
    grind

private def atSpare (g : A) (a i : Nat) :=
  Streaming.factors (Coset.points a g 1) (g^(a+i))

private theorem step (g : A) (a i : Nat) :
    atSpare g (a+1) i = (g^(a+i+1)-1) * (atSpare g a i * g^a) := by
  have next : Coset.points (a+1) g 1 = 1 :: (Coset.points a g 1).map (· * g) := by
    simp only [Coset.points,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,
      Lean.Grind.Semiring.one_mul]
  unfold atSpare
  rw [next,Streaming.factors,show a+1+i = a+i+1 by omega,
    Lean.Grind.Semiring.pow_succ,scaled,Coset.length]

private theorem ratio (g : A) (a i : Nat) :
    atSpare g a (i+1) * (g^(i+1)-1) = atSpare g a i * (g^(a+i+1)-1) := by
  induction a with
  | zero => simp [atSpare,Coset.points,Streaming.factors]
  | succ a ih =>
    rw [step,step g a i,show a+1+i = a+(i+1) by omega,← Nat.add_assoc a i 1]
    grind

-- packet/rotated.rs starts with the full product at g^a and then
-- advances along the reserve, using a batch of inverses.
def scan (g : A) (a : Nat) : Nat → A
  | 0 => Streaming.factors (Coset.points a g 1) (g^a)
  | i+1 => scan g a i * ((g^(a+i+1)-1) * (g^(i+1)-1)⁻¹)

theorem scan_eq {g : A} {a h : Nat} (sep : (Coset.points (a+h) g 1).Nodup)
    {i : Nat} (le : i < h) :
    scan g a i = Streaming.factors (Coset.points a g 1) (g^(a+i)) := by
  change scan g a i = atSpare g a i
  induction i with
  | zero => rfl
  | succ i ih =>
    have nz : g^(i+1)-1 ≠ 0 := by
      have diff := List.pairwise_iff_getElem.mp sep 0 (i+1)
        (by rw [Coset.length];omega) (by rw [Coset.length];omega) (by omega)
      simp only [Coset.points,List.getElem_map,List.getElem_range,Lean.Grind.Semiring.pow_zero,
        Lean.Grind.Semiring.one_mul] at diff
      grind
    rw [scan,ih (by omega),← Lean.Grind.Semiring.mul_assoc,← ratio]
    have := Lean.Grind.Field.mul_inv_cancel nz
    grind

end Progression

theorem reserve_scan (g : Residue sel.field)
    (grid : p.late.s.active ++ p.late.s.reserve =
      Coset.points (p.late.s.active.length+p.late.s.reserve.length) g 1)
    (packed : p.late.s.alignment = []) (cs : Words sel) (j : Column)
    (i : Nat) (hi : i < p.late.s.reserve.length) :
    let x := p.late.s.reserve[i]
    (decode p cs).1 (j,⟨x,List.getElem_mem hi⟩) =
      scan g p.late.s.active.length i * polynomial p cs j x := by
  let a := p.late.s.active.length
  have sep := p.late.layout.valid.domain.distinct
  rw [PaddingMask.Schedule.roots,packed,List.append_nil,grid] at sep
  have first : p.late.s.active = Coset.points a g 1 := by
    have eq := congrArg (List.take a) grid
    rw [show (p.late.s.active ++ p.late.s.reserve).take a = p.late.s.active from
      List.take_left] at eq
    simpa only [Coset.points,← List.map_take,List.take_range,Nat.min_eq_left
      (show a ≤ p.late.s.active.length+p.late.s.reserve.length by unfold a; omega)] using eq
  have value : p.late.s.reserve[i] = g^(a+i) := by
    have lt : a+i < (p.late.s.active ++ p.late.s.reserve).length := by
      rw [List.length_append]
      unfold a; omega
    have eq := List.getElem_of_eq grid lt
    rw [List.getElem_append_right (by unfold a; omega)] at eq
    simpa [a,Coset.points,Lean.Grind.Semiring.one_mul] using eq
  have agree : ReserveFactor.Z p.late.s p.late.s.reserve[i] = scan g a i := by
    rw [ReserveFactor.Z,packed,List.append_nil,scan_eq sep hi,value]
    exact congrArg (fun xs => Streaming.factors xs (g^(a+i))) first
  exact congrArg (· * polynomial p cs j p.late.s.reserve[i]) agree

#print axioms auxiliary
#print axioms noise
#print axioms mask_value
#print axioms injective
#print axioms perm
#print axioms onto
#print axioms split
#print axioms auxiliary_block
#print axioms auxiliary_transform
#print axioms reserve_onto
#print axioms scan_eq
#print axioms reserve_scan
end
end No.GoldLateCoins
