import MaskedView
import PrimeField
import InPlace

/- Sampling the independent polynomial in the prospective masked batch.
   The list of all coefficient strings specifies a finite distribution.
   One evaluation needs only a single string in ascending power order. -/
namespace No.MaskSampler
open PrimeField Polynomial Extraction MaskedView
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {n : Nat} {xs : List F}

abbrev Coeff (F : Type) (n : Nat) := {cs : List F // cs.length = 2*n}

def eval (cs : List F) (x : F) := cs.foldr (fun a b => a+x*b) 0

private def get (cs : List F) (i : Nat) := cs[i]?.getD 0

omit [DecidableEq F] in
private theorem horner_eq (cs : List F) (x : F) : horner cs.length (get cs) x = eval cs x := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change a + x * horner cs.length (get cs) x = a + x * eval cs x
    rw [ih]

omit [DecidableEq F] in
private theorem represent {f : F → F} (d : Degree n f) :
    ∃ cs, cs.length = n+1 ∧ ∀ x, eval cs x = f x := by
  induction d with
  | constant k => exact ⟨[k],rfl,by simp [eval]; grind⟩
  | step k _ ih =>
    obtain ⟨cs,len,same⟩ := ih
    refine ⟨k::cs,by simp [len],fun x => ?_⟩
    change k + x * eval cs x = _
    rw [same x]

def sample (dom : Domain n xs) (cs : Coeff F n) : Space n xs :=
  ⟨fun x => if x ∈ xs then eval cs.val x else 0,by
    have d := Fingerprint.horner_degree (2*n-1) (get cs.val)
    rw [show 2*n-1+1 = cs.val.length by have := dom.size; rw [cs.property]; omega] at d
    exact ⟨⟨_,d,fun x h => by simp [horner_eq,h]⟩,fun x h => by simp [h]⟩⟩

theorem injective (dom : Domain n xs) {a b : Coeff F n}
    (eq : sample dom a = sample dom b) : a = b := by
  have same (x) (hit : x ∈ xs) : horner (2*n) (get a.val) x = horner (2*n) (get b.val) x := by
    have evalAt (cs : Coeff F n) : horner (2*n) (get cs.val) x = (sample dom cs).val x := by
      apply Eq.trans (b := eval cs.val x) (by simpa only [cs.property] using horner_eq cs.val x)
      exact (if_pos hit).symm
    rw [evalAt a,evalAt b,eq]
  have agree := Fingerprint.recover dom.distinct dom.nonzero (by rw [dom.length]; omega) same
  apply Subtype.ext
  apply List.ext_getElem (a.property.trans b.property.symm)
  intro i ha hb
  simpa [get,ha,hb] using agree i (by rw [← a.property]; exact ha)

theorem onto (dom : Domain n xs) (m : Space n xs) : ∃ cs, sample dom cs = m := by
  obtain ⟨⟨f,d,onXs⟩,off⟩ := m.property
  obtain ⟨cs,len,eq⟩ := represent d
  refine ⟨⟨cs,by have := dom.size; omega⟩,Subtype.ext ?_⟩
  funext x
  by_cases h : x ∈ xs
  · exact (if_pos h).trans ((eq x).trans (onXs x h))
  · exact (if_neg h).trans (off x h).symm

-- Independent draws with replacement from every canonical residue.
variable (p : Modulus)

private def alphabet : List (Residue p) := List.finRange p.q

private theorem letters (x : Residue p) : x ∈ alphabet p := by
  apply List.mem_iff_getElem.mpr
  change ∃ (i : Nat), ∃ h, (List.finRange p.q)[i]'h = (show Fin p.q from x)
  exact ⟨val p x,by simpa using val_lt p x,by rw [List.getElem_finRange]; rfl⟩

private theorem distinct_letters : (alphabet p).Nodup := by
  change (List.finRange p.q).Nodup
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  rw [List.getElem_finRange,List.getElem_finRange] at eq
  exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)

theorem mem_draws (m : Nat) (cs : List (Residue p)) :
    cs ∈ Sampling.draws (alphabet p) m ↔ cs.length = m := by
  induction m generalizing cs with
  | zero => simp [Sampling.draws]
  | succ m ih =>
    cases cs <;> simp [Sampling.draws,List.mem_flatMap,List.mem_map,letters,ih]

theorem distinct_draws (m : Nat) : (Sampling.draws (alphabet p) m).Nodup := by
  induction m with
  | zero => simp [Sampling.draws]
  | succ m ih =>
    rw [Sampling.draws]
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun _ _ => List.pairwise_map.mpr (List.Pairwise.imp
        (fun ne eq => ne (List.cons.inj eq).2) ih)
    · apply List.Pairwise.imp _ (distinct_letters p)
      intro x y ne a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact fun eq => ne (List.cons.inj eq).1

noncomputable def coefficients (n : Nat) : List (Coeff (Residue p) n) :=
  (Sampling.draws (alphabet p) (2*n)).attachWith _ (fun cs => (mem_draws p _ cs).mp)

variable {ys : List (Residue p)}

noncomputable def vectors (dom : Domain n ys) := (coefficients p n).map (sample dom)

theorem exact_space (dom : Domain n ys) :
    (vectors p dom).length = p.q^(2*n) ∧ (vectors p dom).Nodup ∧
    ∀ m : Space n ys, m ∈ vectors p dom := by
  have size : (alphabet p).length = p.q := List.length_finRange
  refine ⟨by simp [vectors,coefficients,Sampling.total,size],?_,?_⟩
  · have each : (coefficients p n).Nodup := by
      have source : (coefficients p n).map Subtype.val = Sampling.draws (alphabet p) (2*n) := by
        simp [coefficients]
      have sep := distinct_draws p (2*n)
      rw [← source] at sep
      exact (List.pairwise_map.mp sep).imp (fun ne eq => ne (congrArg Subtype.val eq))
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (injective dom eq)) each)
  · intro m
    obtain ⟨cs,rfl⟩ := onto dom m
    exact List.mem_map.mpr ⟨cs,(List.mem_attachWith _ cs).mpr ((mem_draws p _ _).mpr cs.property),rfl⟩

-- Coefficient order matches the constant-first Horner expansion. Twist
-- the 2n entries by powers of the shift, then pad to length 4n.
def transform (k : Nat) (g shift : F) (cs : List F) : Nat → F :=
  InPlace.sweeps 1 (k+2) g
    (Butterfly.permute (k+2) (FFT.padded (k+1) shift (get cs)) (2^(k+2)))

omit [DecidableEq F] in
theorem transformed {k : Nat} {g : F} (cert : FFT.root (k+2) g) (shift : F)
    (cs : Coeff F (2^k)) {i : Nat} (inside : i < 2^(k+2)) :
    transform k g shift cs.val i = eval cs.val (shift*g^i) := by
  have len : cs.val.length = 2^(k+1) := cs.property.trans (Nat.pow_succ' ..).symm
  have le : 2^(k+1) ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [transform,InPlace.forward cert _ inside,Fingerprint.trim le
    (by intro j lo _; exact if_neg (by omega : ¬j < 2^(k+1))),← horner_eq,len,
    FFT.evaluation,FFT.evaluation]
  apply FFT.sum_congr
  intro j hj
  rw [FFT.padded,if_pos hj,Coset.product_power]
  grind

-- Natural-order evaluations of the exact sample used in the simulator.
theorem certified {a b w k : Nat} (pass : PrimeCheck.test a b = some w)
    (limit : k+1 ≤ 127) (shift : Residue (checked pass))
    (dom : Domain (2^k) (Coset.points (2^(k+2)) (radix pass (k+1)) shift))
    (cs : Coeff (Residue (checked pass)) (2^k)) :
    let g := radix pass (k+1)
    (List.range (2^(k+2))).map (transform k g shift cs.val) =
      (Coset.points (2^(k+2)) g shift).map (sample dom cs).val := by
  let g := radix pass (k+1)
  have cert : FFT.root (k+2) g := checked_radix pass limit
  dsimp only [Coset.points]
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have inside : shift*g^i ∈ Coset.points (2^(k+2)) g shift :=
    List.mem_map.mpr ⟨i,hi,rfl⟩
  exact (transformed cert shift cs (List.mem_range.mp hi)).trans (if_pos inside).symm

-- Only the original reserve coins still need an enumeration. Real M
-- and simulated V each use 2n independent uniform field coefficients.
theorem uniform {plan : Rows} (s : PaddingMask.Schedule (Residue p))
    (r : Rows.Witness plan) {u : Residue p} {weights ks : List (Residue p)}
    (valid : s.Valid) (opening : s.points = u::ks)
    (layout : s.active.map s.selectors = MaskedWire.selectors plan)
    (honest : Record.check plan.plan r.inputs = true) (dom : Domain s.n ys)
    (outside : ∀ x ∈ ys, x ≠ u) (width : weights.length = 16)
    (ask : Ask (Residue p)) (steps : Nat)
    (coins : List s.Coins) (once : coins.Nodup) (full : ∀ c, c ∈ coins) :
    (coins.flatMap fun c => (coefficients p s.n).map fun cs =>
      actual s r (encoding p) ys u weights ask steps c (sample dom cs)).Perm
    ((coefficients p s.n).flatMap fun cs => coins.map
      (simulate s (encoding p) plan ys u weights ask steps (sample dom cs))) := by
  obtain ⟨_,unique,all⟩ := exact_space p dom
  simpa only [vectors,List.map_map,List.flatMap_map,Function.comp_def] using
    MaskedView.uniform s r (encoding p) valid opening layout honest dom outside width
      ask steps coins once full (vectors p dom) unique all

#print axioms injective
#print axioms onto
#print axioms exact_space
#print axioms transformed
#print axioms certified
#print axioms uniform
end No.MaskSampler
