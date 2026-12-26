import ReserveFactor
import EarlyAgreement
import MaskedMix

/- Three shifted auxiliary polynomials recover one correction per
   data column. The arithmetic trace and the auxiliary oracles are
   fixed before selecting the outside point. -/
namespace No.ScaledMix
open PaddingMask Polynomial Batch Extraction
open Classical
variable {F : Type} [Lean.Grind.Field F]

def tests (n h : Nat) (z : F) (U : Col F) (r : F) :=
  [fun x => (U x - r)/(x-z), fun x => x^n * U x, fun x => x^(2*n-h) * U x]

def columns (n h : Nat) (u scale : F) (t : F → Air.Row F) (U : Column → Col F)
    (claim : Slot → F) (r : Column → F) :=
  MaskedMix.columns n u t claim ++ [Column.x,.y,.z].flatMap fun j =>
    tests n h (u/scale) (U j) (r j)

theorem width (n h : Nat) (u scale : F) (t : F → Air.Row F) (U : Column → Col F)
    (claim : Slot → F) (r : Column → F) :
    (columns n h u scale t U claim r).length = 25 := rfl

variable {n h : Nat} {xs pairs : List F} {z r : F} {V : Col F}

-- The opening test supplies an initial degree-2n candidate, one
-- degree higher than a tested column. Two successive shifts force
-- first degree below n, then degree below h, even for h = 1.
theorem recover {bad : F → Prop} (dom : Domain n xs)
    (pos : 0 < h) (bound : h ≤ n) (outside : ∀ x ∈ xs, x ≠ z)
    (few : Distance.count xs bad ≤ lost n)
    (fits : ∀ w ∈ tests n h z V r, FitsOn xs (2*n-1) bad w) :
    let p := EarlyAgreement.decode n xs V
    Degree (h-1) p ∧ p z = r := by
  let ys := xs.filter fun x => @decide (¬bad x) (Classical.propDecidable _)
  have size := dom.size
  have enough : 3*n < ys.length := by
    have eq := Distance.filter_count xs (fun x => ¬bad x)
    have := Distance.complement xs bad
    unfold ys
    rw [eq]
    have len := dom.length
    unfold lost at few
    omega
  have sep : ys.Nodup := List.Pairwise.filter _ dom.distinct
  have part (x : F) (hit : x ∈ ys) : x ∈ xs ∧ ¬bad x := by
    obtain ⟨m,yes⟩ := List.mem_filter.mp hit
    exact ⟨m,@of_decide_eq_true _ (Classical.propDecidable _) yes⟩
  have nz : ∀ x ∈ ys, x ≠ 0 := fun x hx => dom.nonzero _ (part x hx).1
  have all (w) (hit : w ∈ tests n h z V r) : Composition.Fits ys (2*n-1) w := by
    obtain ⟨v,d,ok⟩ := fits w hit
    exact ⟨v,d,fun x hx => ok x (part x hx).1 (part x hx).2⟩
  obtain ⟨q,dq,division⟩ := all _ List.mem_cons_self
  let p := fun x => (x-z)*q x + r
  have degree : Degree (2*n) p := by
    have subtract : Degree 1 (fun x => x-z) := by
      have := (power (F:=F) 1).sub (const 1 z)
      simpa only [Lean.Grind.Semiring.pow_one] using this
    exact ((subtract.mul dq).weaken (by omega)).add (const _ r)
  have agree (x) (hx : x ∈ ys) : p x = V x := by
    have := outside x (part x hx).1
    unfold p; rw [division x hx]; grind
  obtain ⟨g,dg,first⟩ := all (fun x => x^n * V x) (by simp [tests])
  obtain ⟨v,dv,same⟩ := Composition.deshift_from (k:=n) sep nz (by omega) degree dg
    (fun x hx => by rw [first _ hx,agree _ hx])
  obtain ⟨g',dg',second⟩ := all (fun x => x^(2*n-h) * V x) (by simp [tests])
  obtain ⟨w,dw,ok⟩ := Composition.deshift_from (k:=2*n-h) sep nz (by omega) dv dg'
    (fun x hx => by rw [second _ hx,same _ hx,agree _ hx])
  have near : EarlyAgreement.Near n xs V w := by
    refine ⟨dw.weaken (by omega),bad,few,?_⟩
    intro x hx clean
    have hit : x ∈ ys := List.mem_filter.mpr ⟨hx,@decide_eq_true _ (Classical.propDecidable _) clean⟩
    exact (ok x hit).trans ((same _ hit).trans (agree _ hit))
  have atZ := ((dw.weaken (by omega : 2*n-1-(2*n-h) ≤ 2*n)).sub degree).zeros ys sep (by omega)
    (fun x hx => by rw [ok _ hx,same _ hx]; grind) z
  dsimp only
  rw [EarlyAgreement.canonical dom near]
  exact ⟨dw.weaken (by omega),by unfold p at atZ; grind⟩

variable {M : Col F} {u scale : F} {t : F → Air.Row F} {U : Column → Col F}
  {claim : Slot → F} {values : Column → F}

def Heavy (M : Col F) (n h : Nat) (pairs : List F) (u scale : F)
    (t : F → Air.Row F) (U : Column → Col F) (claim : Slot → F) (values : Column → F) :=
  MaskedMix.HeavyFor M n pairs (columns n h u scale t U claim values)

theorem extract (arity : pairs.length = 2*n) (odd : (2:F) ≠ 0)
    (dom : Domain n (Combined.domain pairs)) (pos : 0 < h) (bound : h ≤ n)
    (outside : ∀ x ∈ Combined.domain pairs, x ≠ u ∧ x ≠ u/scale)
    (heavy : Heavy M n h pairs u scale t U claim values) :
    (∃ a, Extracted n (Combined.domain pairs) t a claim u) ∧
    ∀ j, let p := EarlyAgreement.decode n (Combined.domain pairs) (U j)
         Degree (h-1) p ∧ p (u/scale) = values j := by
  obtain ⟨bad,few,_,all⟩ := MaskedMix.joint_for arity odd heavy
  constructor
  · apply Extraction.extract dom (fun x hx => (outside x hx).1)
    exact ⟨bad,few,all _ (List.mem_append_left _ List.mem_cons_self),
      fun _ hit => all _ (List.mem_append_left _ (List.mem_cons_of_mem _ hit))⟩
  intro j
  apply recover dom pos bound (fun x hx => (outside x hx).2) few
  intro w hw
  have mem : j ∈ [Column.x,.y,.z] := by cases j <;> simp
  exact all w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,mem,hw⟩))

-- Both selectors are public and unchanged. Only the three wire
-- openings have a contribution from the auxiliary polynomials.
def adjust (r : Column → F) : Slot → F
  | .x => r .x
  | .y => r .y
  | .z => r .z
  | _ => 0

def reduced (s : Schedule F) (u : F) (claim : Slot → F) (r : Column → F) (j : Slot) :=
  claim j - ReserveFactor.Z s u * adjust r j

variable [DecidableEq F] {s : Schedule F}

private theorem drop {a b : F → Air.Row F}
    (valid : s.Valid) (pos : 0 < s.reserve.length)
    (r : Column → Col F) (degree : ∀ j, Degree (s.reserve.length-1) (r j))
    (left : ∀ j, Degree (s.n-1) (column a j))
    (right : ∀ j, Degree (s.n-1) (column b j))
    {us : List F} (sep : us.Nodup) (many : s.n ≤ us.length)
    (same : ∀ u ∈ us, ∀ j, column a j u - ReserveFactor.Z s u *
      adjust (fun c => r c (u/scale)) j = column b j u) :
    ∀ x ∈ s.active, a x = b x := by
  intro x hx
  apply Extraction.ext
  intro j
  have each (c) : Degree (s.reserve.length-1) (fun y => r c (y/scale)) := by
    have eq : (fun y => r c (y/scale)) = (fun y => r c (scale⁻¹*y)) := by
      funext y
      congr 1; grind
    rw [eq]
    exact EarlyAgreement.rotate (degree c) _
  have aux : Degree (s.reserve.length-1) (fun y => adjust (fun c => r c (y/scale)) j) := by
    cases j
    · exact each .x
    · exact each .y
    · exact each .z
    · exact const _ 0
    · exact const _ 0
  have le := ReserveFactor.size s valid
  have d := ((ReserveFactor.degree s valid).mul aux).weaken
    (show s.n-s.reserve.length+(s.reserve.length-1) ≤ s.n-1 by omega)
  have zero := (((left j).sub d).sub (right j)).zeros us sep (by omega) (by
    intro y hy
    simp only [same y hy]
    grind) x
  have off : ReserveFactor.Z s x = 0 := Streaming.vanishes (List.mem_append_left _ hx)
  rw [off] at zero
  grind

-- A common trace and three common degree-bounded mask polynomials
-- serve every alternative outside draw. No divisibility test is
-- needed at the sampled points.
theorem constraints (valid : s.Valid) (pos : 0 < s.reserve.length)
    (arity : pairs.length = 2*s.n) (odd : (2:F) ≠ 0)
    (dom : Domain s.n (Combined.domain pairs))
    (base : F → Air.Row F) (deg : ∀ j, Degree (s.n-1) (column base j))
    {us : List F} (sep : us.Nodup) (many : s.n ≤ us.length)
    (outside : ∀ u ∈ us, ∀ x ∈ Combined.domain pairs, x ≠ u ∧ x ≠ u/scale)
    (trials : ∀ u ∈ us, ∃ claim values,
      Heavy M s.n s.reserve.length pairs u scale t U claim values ∧
      reduced s u claim values = HonestFri.claims base u) :
    Air.Valid (s.active.map base) := by
  have size := dom.size
  have bound : s.reserve.length ≤ s.n := by have := ReserveFactor.size s valid; omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil us (by intro eq; simp [eq] at many; omega)
  obtain ⟨claim,values,heavy,_⟩ := trials u hu
  obtain ⟨⟨a,ha⟩,aux⟩ := extract arity odd dom pos bound (outside u hu) heavy
  let R := fun j => EarlyAgreement.decode s.n (Combined.domain pairs) (U j)
  have same : ∀ x ∈ s.active, a x = base x := by
    apply drop (scale:=scale) valid pos R (fun j => (aux j).1) ha.degree deg sep many
    intro y hy j
    obtain ⟨c,r,hit,agree⟩ := trials y hy
    obtain ⟨⟨b,hb⟩,seen⟩ := extract arity odd dom pos bound (outside y hy) hit
    have opening : (fun i => R i (y/scale)) = r := funext fun i => (seen i).2
    rw [stable dom ha hb,hb.opening,opening]
    exact congrFun agree j
  intro row hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  rw [← same x hx]
  exact ha.satisfied x (valid.domain.roots x (by simp [Schedule.roots,hx]))

#print axioms width
#print axioms recover
#print axioms extract
#print axioms constraints
end No.ScaledMix
