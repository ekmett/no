import AdaptiveScaled

/- An honest sequence of folds is determined by the mixed vector
   and public choices. Open the signed pairs only after that sequence.
   Draw order, multiplicity and both signs survive in the transcript. -/
namespace No.FoldedScaled
open AdaptiveScaled ScaledView PaddingMask Sampling LinkedComplete NativeProjection
noncomputable section

variable {F : Type} [Lean.Grind.Field F]

-- Choose the polynomial from V alone. No information from the mask,
-- seed or arithmetic trace is needed to extend it off the coset.
def fold (odd : (2:F) ≠ 0) (domain : List F) (V : F → F) (bs : List F) : Transcript F :=
  open Classical in
  if fit : Composition.Fits domain (2^bs.length-1) V then
    (HonestFri.chain (Fri.complete odd bs fit.choose_spec.1)).choose
  else .constant 0

theorem fold_ok {odd : (2:F) ≠ 0} {domain : List F} {V : F → F} {bs : List F}
    (fit : Composition.Fits domain (2^bs.length-1) V) :
    let t := fold odd domain V bs
    HonestFri.betas t = bs ∧ (∀ x ∈ domain, values t x = V x) ∧
      ∀ x, x ≠ 0 → accepts t x := by
  rw [fold,dif_pos fit]
  obtain ⟨eq,betas,ok⟩ := (HonestFri.chain (Fri.complete odd bs fit.choose_spec.1)).choose_spec
  exact ⟨betas,fun x hx => by rw [eq]; exact fit.choose_spec.2 x hx,ok⟩

-- The query function may examine every folded layer, the initial
-- mixed vector and both outside openings. Public roots and verifier
-- randomness can be additional fixed arguments to these functions.
structure Script (F : Type) (n h : Nat) where
  weights : Head F → List F
  width : ∀ a, (weights a).length = 25
  challenges : Head F → (F → F) → List F
  rate : ∀ a V, 2^(challenges a V).length = 2*n
  query : Head F → (F → F) → Transcript F → List Nat
  budget : ∀ a V t, 1+4*(query a V t).length ≤ h

variable [DecidableEq F] (p : Setup F)
    (f : Script F p.s.n p.s.reserve.length) (odd : (2:F) ≠ 0)

def folded (a : Head F) (V : F → F) :=
  fold odd p.domain V (f.challenges a V)

def requested (a : Head F) (V : F → F) :=
  f.query a V (folded p f odd a V)

def policy (g shift : F) (j : Nat) (cert : g^(2^j : Nat) = -1)
    (coset : p.domain = Coset.points (2^(j+1)) g shift) : Policy p where
  weights := f.weights
  width := f.width
  ask a V := MaskedView.samples g shift j (requested p f odd a V)
  inside := by
    intro a V x hx
    rw [← MaskedView.paired_eq cert] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [coset]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (Merkle.Batch.paired_range _ _ _ hi),rfl⟩
  enough := by
    intro a V
    rw [TwoCoset.sample_length]
    unfold requested
    have := f.budget a V (folded p f odd a V)
    omega

-- Keep the whole fold transcript and the actual draw indices. The
-- signed arithmetic openings already include the requested mask cells.
def publish (v : Setup.Transcript F) :=
  let a := head v.1
  let V := v.2.1
  (v,folded p f odd a V,requested p f odd a V)

variable {plan : Rows} {r : plan.Witness} {cast : Nat → F} {data : Schedule.Data F}

private theorem fit (good : p.Represents r cast data)
    (k : SplitReserve.Seed F) (d : p.s.Coins) (M : p.Mask) :
    Composition.Fits p.domain (2*p.s.n-1)
      (MaskedView.mix p.domain M.val (p.weighted data k d)) := by
  obtain ⟨v,deg,eq⟩ := M.property.1.add (p.low good k d)
  refine ⟨v,deg,?_⟩
  intro x hx
  rw [eq x hx,MaskedView.mix,if_pos hx,MaskedMix.sum_eq M.val]

-- Every requested point and its opposite are in the original coset.
-- The shifted point lies outside both the trace and that coset.
theorem honest (g shift : F) (j : Nat) (cert : g^(2^j : Nat) = -1)
    (coset : p.domain = Coset.points (2^(j+1)) g shift)
    (good : p.Represents r cast data)
    (k : SplitReserve.Seed F) (d : p.s.Coins) (M : p.Mask) :
    let q := policy p f odd g shift j cert coset
    let (v,t,ids) := publish p f odd (q.actual data k d M)
    HonestFri.betas t = f.challenges (head v.1) v.2.1 ∧
    ids = f.query (head v.1) v.2.1 t ∧
    v.2.2 = (MaskedView.samples g shift j ids).map (fun x => (x,M.val x)) ∧
    ∀ x ∈ MaskedView.samples g shift j ids,
      Combined.Checked t v.2.1 x ∧
      (p.scale*x)^p.s.n ≠ 1 ∧ p.scale*x ≠ p.u ∧ p.scale*x ∉ p.domain := by
  let q := policy p f odd g shift j cert coset
  let a := head (p.observed data k d)
  let V := MaskedView.mix p.domain M.val ((q.batch a).weighted data k d)
  have low : Composition.Fits p.domain (2^(f.challenges a V).length-1) V := by
    rw [f.rate]
    exact fit (q.batch a) good k d M
  obtain ⟨betas,agree,ok⟩ := fold_ok (odd:=odd) low
  refine ⟨betas,rfl,rfl,?_⟩
  change ∀ x ∈ q.ask a V, Combined.Checked (folded p f odd a V) V x ∧ _
  intro x hx
  have hit := q.inside a V hx
  have opposite : -x ∈ q.ask a V := by
    obtain ⟨i,hi,one⟩ := List.mem_flatMap.mp hx
    apply List.mem_flatMap.mpr
    refine ⟨i,hi,?_⟩
    simp only [List.mem_cons,List.not_mem_nil] at one ⊢
    grind
  exact ⟨⟨ok x (p.cosets.domain.nonzero x hit),agree x hit,agree _ (q.inside a V opposite)⟩,
    p.cosets.shifted x hit⟩

-- The radix branch, second coset and signed sample rule are all fixed
-- by the schedule, the selected field and the public shift.
structure Parameters (sel : Selection) where
  s : Schedule (Field sel)
  b : Field sel
  u : Field sel
  shift : Field sel
  valid : s.Valid
  hit : b ∈ s.reserve
  cap : s.n ≤ 2^15
  nz : shift ≠ 0
  apart : shift^(4*s.n) ≠ 1
  ok : TwoCoset.eligible s.n shift
    (TwoCoset.scale sel (s.active.length+s.reserve.length) shift) u

namespace Parameters
variable {sel : Selection} (d : Parameters sel)

def rows := d.s.active.length + d.s.reserve.length

def setup : Setup (Field sel) where
  s := d.s
  b := d.b
  u := d.u
  scale := TwoCoset.scale sel d.rows d.shift
  samples := []
  domain := CausalFri.extension d.s.n (generator sel d.rows) d.shift
  weights := List.replicate 25 0
  layout := ⟨d.valid,d.hit,d.ok.1.2.1,by simp,by simp,by
    have := List.length_pos_of_mem d.hit
    simpa using this⟩
  cosets := TwoCoset.geometry sel d.rows d.cap d.nz d.apart d.ok
  onDomain := by simp
  width := by simp

theorem root : generator sel d.rows ^ (2^rounds d.rows : Nat) = -1 :=
  PrimeField.checked_radix sel.passed (dimensions d.rows d.cap).2.1

theorem domain : d.setup.domain =
    Coset.points (2^(rounds d.rows+1)) (generator sel d.rows) d.shift := by
  have eq := (dimensions d.rows d.cap).2.2.1
  have cert := d.root
  rw [eq] at cert
  rw [Nat.pow_succ',eq,Coset.opposite d.shift cert]
  rfl

variable (f : Script (Field sel) d.s.n d.s.reserve.length)

def sampler : Policy d.setup :=
  policy d.setup f (PrimeField.checked_odd sel.passed) _ _ _ d.root d.domain

def view := publish d.setup f (PrimeField.checked_odd sel.passed)

open LateMask
variable {cast : Nat → Field sel} {data : Schedule.Data (Field sel)}

theorem fixed (good : d.setup.Represents r cast data) :
    Close 3 sel.field.q (((d.sampler f).population data (raw 3)).map (d.view f))
      ((d.sampler f).reference.map (d.view f)) :=
  ((d.sampler f).fixed good).map _

theorem selected (good : d.setup.Represents r cast data)
    (head : Encoding.Bytes) {copies : Nat} {worlds : Worlds}
    (selector : Joint 3 copies (ReserveView.input head) worlds) :
    let raw := branch 3 (ReserveView.input head) worlds (some sel)
    Close 3 sel.field.q (((d.sampler f).population data raw).map (d.view f))
      ((d.sampler f).reference.map (d.view f)) :=
  (Policy.selected sel (d.sampler f) good head selector).map _
end Parameters

end
#print axioms fold_ok
#print axioms honest
#print axioms Parameters.domain
#print axioms Parameters.fixed
#print axioms Parameters.selected
end No.FoldedScaled
