import Air
import Opening
import Combined

/- Recover one low-degree table from the composition on a common subset.
   The table is fixed before the outside-point challenge. -/
namespace No.Extraction
open Polynomial Composition Air Batch Distance
open Classical
variable {F : Type} [Lean.Grind.Field F]

inductive Slot where
  | x | y | z | add | mul

def slots := [Slot.x, Slot.y, Slot.z, Slot.add, Slot.mul]

def column (t : F → Row F) (j : Slot) : Col F :=
  match j with
  | .x => fun x => (t x).x
  | .y => fun x => (t x).y
  | .z => fun x => (t x).z
  | .add => fun x => (t x).add
  | .mul => fun x => (t x).mul

def gather (p : Slot → Col F) (x : F) : Row F :=
  ⟨p .x x,p .y x,p .z x,p .add x,p .mul x⟩

omit [Lean.Grind.Field F] in
theorem ext {u v : F → Row F} {x : F} (h : ∀ j, column u j x = column v j x) :
    u x = v x := by
  have reconstruct (w : F → Row F) : w x = gather (column w) x := rfl
  rw [reconstruct u, reconstruct v]
  unfold gather
  rw [h, h, h, h, h]

def quotient (n : Nat) (t : F → Row F) := fun x => constraint (t x) / (x^n-1)

def parts (n : Nat) (u : F) (t : F → Row F) (claim : Slot → F) (j : Slot) :=
  [column t j, (fun x => x^n * column t j x), (fun x => (column t j x - claim j) / (x-u))]

def components (n : Nat) (u : F) (t : F → Row F) (claim : Slot → F) :=
  slots.flatMap (parts n u t claim)

structure Domain (n : Nat) (xs : List F) : Prop where
  size : 2 ≤ n
  length : xs.length = 4*n
  distinct : xs.Nodup
  nonzero : ∀ x ∈ xs, x ≠ 0
  coset : ∀ x ∈ xs, x^n ≠ 1

def lost (n : Nat) := 2*((2*n)/6)

theorem room (n : Nat) (pos : 2 ≤ n) : 2*n-1+3*lost n < 4*n := by
  unfold lost
  omega

def Good (n : Nat) (xs : List F) (t : F → Row F) (claim : Slot → F) (u : F) :=
  Joint xs (2*n-1) (lost n) (quotient n t) (components n u t claim)

structure Extracted (n : Nat) (xs : List F) (t : F → Row F)
    (a : F → Row F) (claim : Slot → F) (u : F) : Prop where
  degree : ∀ j, Degree (n-1) (column a j)
  nearby : ∃ bad, count xs bad ≤ lost n ∧ ∀ x ∈ xs, ¬bad x → a x = t x
  opening : ∀ j, column a j u = claim j
  satisfied : ∀ x, x^n = 1 → constraint (a x) = 0

theorem extract {n : Nat} {xs : List F} {t : F → Row F} {claim : Slot → F} {u : F}
    (dom : Domain n xs) (outside : ∀ x ∈ xs, x ≠ u) (good : Good n xs t claim u) :
    ∃ a, Extracted n xs t a claim u := by
  obtain ⟨bad, few, ⟨q,hq,qok⟩, all⟩ := good
  let keep := fun x => @decide (¬bad x) (Classical.propDecidable _)
  let ys := xs.filter keep
  have enough : 3*n ≤ ys.length := by
    have eq := filter_count xs (fun x => ¬bad x)
    change ys.length = _ at eq
    have := complement xs bad
    have len := dom.length
    unfold lost at few
    omega
  have partsOK : ∀ x ∈ ys, x ∈ xs ∧ ¬bad x := by
    intro x hx
    obtain ⟨m,ok⟩ := List.mem_filter.mp hx
    exact ⟨m,@of_decide_eq_true _ (Classical.propDecidable _) ok⟩
  have sep : ys.Nodup := List.Pairwise.filter keep dom.distinct
  have nz : ∀ x ∈ ys, x ≠ 0 := fun x hx => dom.nonzero x (partsOK x hx).1
  have fits : ∀ j, ∀ v ∈ parts n u t claim j, Fits ys (2*n-1) v := by
    intro j v hv
    have member : j ∈ slots := by cases j <;> simp [slots]
    obtain ⟨p,hp,h⟩ := all v (List.mem_flatMap.mpr ⟨j,member,hv⟩)
    exact ⟨p,hp,fun x hx => h x (partsOK x hx).1 (partsOK x hx).2⟩
  have low : ∀ j, Fits ys (n-1) (column t j) := by
    intro j
    apply trace_degree sep nz enough
    · exact fits j _ (by simp [parts])
    · exact fits j _ (by simp [parts])
  let p := fun j => (low j).choose
  let a := gather p
  have coord (j : Slot) : column a j = p j := by cases j <;> rfl
  have deg (j : Slot) : Degree (n-1) (column a j) := by
    rw [coord]; exact (low j).choose_spec.1
  have onRows : ∀ x ∈ ys, a x = t x := by
    intro x hx
    apply ext
    intro j
    rw [coord]
    exact (low j).choose_spec.2 x hx
  have size := dom.size
  refine ⟨a,deg,⟨bad,few,?_⟩,?_,?_⟩
  · intro x hx ok
    apply onRows x
    exact List.mem_filter.mpr ⟨hx, @decide_eq_true _ (Classical.propDecidable _) ok⟩
  · intro j
    apply Opening.opening sep (by omega) (fun x hx => outside x (partsOK x hx).1) (deg j) _ (by omega)
    obtain ⟨v,hv,agree⟩ := fits j (fun x => (column t j x - claim j)/(x-u)) (by simp [parts])
    refine ⟨v,hv,?_⟩
    intro x hx
    have e : p j x = column t j x := (low j).choose_spec.2 x hx
    simpa only [coord, e] using agree x hx
  · have hc : FullCheck [] a n q ys := by
      refine ⟨size,⟨deg .x,deg .y,deg .z,deg .add,deg .mul⟩,hq,by simp,sep,by omega,?_⟩
      intro x hx
      obtain ⟨mem,valid⟩ := partsOK x hx
      have ne := dom.coset x mem
      rw [onRows x hx, qok x mem valid, quotient]
      grind
    intro x root
    rw [(full_identity hc).2,root]
    grind

theorem stable {n : Nat} {xs : List F} {t a b : F → Row F} {v w : Slot → F} {x y : F}
    (dom : Domain n xs) (h : Extracted n xs t a v x) (g : Extracted n xs t b w y) :
    a = b := by
  obtain ⟨bad, few, hx⟩ := h.nearby
  obtain ⟨other, small, hy⟩ := g.nearby
  have room' : n-1+3*lost n < xs.length := by
    have := room n dom.size
    rw [dom.length]; omega
  funext z
  apply ext
  intro j
  have e := Batch.unique (v:=column t j) dom.distinct room' few small (h.degree j) (g.degree j)
    (fun k hk ok => by cases j <;> simp [column,hx k hk ok])
    (fun k hk ok => by cases j <;> simp [column,hy k hk ok])
  rw [e]

structure Roots (n : Nat) (rs : List F) : Prop where
  length : rs.length = n
  distinct : rs.Nodup
  roots : ∀ x ∈ rs, x^n = 1
  invertible : (Opening.count n : F) ≠ 0

def expected (n : Nat) (rs : List F) (v : F → Row F) (u : F) :=
  fun j => Opening.barycentric n (column v j) rs u

/-- A wrong prescribed trace has fewer than n possible outside points
    for which the sixteen evaluation columns have a joint approximation.
    The corrupted table t must be fixed across all outside challenges. -/
theorem outside_count {n : Nat} {rs xs us : List F} {v t : F → Row F}
    (dom : Domain n xs) (roots : Roots n rs)
    (wrong : ∃ x ∈ rs, constraint (v x) ≠ 0)
    (sep : us.Nodup)
    (outside : ∀ u ∈ us, u^n ≠ 1 ∧ ∀ x ∈ xs, x ≠ u)
    (good : ∀ u ∈ us, Good n xs t (expected n rs v u) u) :
    us.length < n := by
  have sz := dom.size
  apply Nat.lt_of_not_ge
  intro many
  obtain ⟨u, hu⟩ : ∃ u, u ∈ us := by
    cases us with
    | nil => simp at many; omega
    | cons x l => exact ⟨x, by simp⟩
  obtain ⟨a, base⟩ := extract dom (outside u hu).2 (good u hu)
  have all : ∀ w ∈ us, ∀ j, column a j w = Opening.interpolate n (column v j) rs w := by
    intro w hw j
    obtain ⟨b, h⟩ := extract dom (outside w hw).2 (good w hw)
    rw [stable dom base h, h.opening, expected,
        Opening.eval _ w roots.roots (outside w hw).1]
  obtain ⟨x, hx, fail⟩ := wrong
  have same : a x = v x := by
    apply ext
    intro j
    have zero := ((base.degree j).sub (Opening.degree n (column v j) rs)).zeros us sep
      (by omega) (by
        intro w hw
        rw [all w hw j]
        grind)
    have atX := zero x
    rw [(Opening.hits _ roots.invertible roots.distinct roots.roots x (roots.roots x hx)).1 hx] at atX
    grind
  exact fail (same ▸ base.satisfied x (roots.roots x hx))

-- Verify both signs at the sampled composition rows. Clean and regular
-- exclude bounded exceptional choices made before the final path draws.
set_option exponentiation.threshold 520 in
theorem query_or_near {n : Nat} {pairs : List F} {t : F → Row F}
    {u : F} {claim : Slot → F} {folds : Sampling.Transcript F} {ws : List (Col F × F)}
    (arity : pairs.length = 2*n) (rate : Sampling.bound folds = 2*n-1)
    (columns : ws.map Prod.fst = components n u t claim)
    (odd : (2:F) ≠ 0) (clean : Proximity.Clean pairs folds (pairs.length/6))
    (weights : Batch.regular (Combined.domain pairs) (2*n-1) (lost n) (quotient n t) ws)
    (ok : F → Bool) (checked : ∀ x ∈ pairs,
       ok x = true → Combined.Checked folds (Batch.sum (quotient n t) ws) x)
    (bad : ¬ Good n (Combined.domain pairs) t claim u) :
    2^134 * ((Sampling.draws pairs 512).filter (fun v => v.all ok)).length ≤ pairs.length^512 := by
  apply Combined.query_bound odd clean _ _ ok checked
  · rw [rate, arity]
    exact weights
  · rw [rate, arity, columns]
    exact bad

#print axioms outside_count
#print axioms query_or_near
#print axioms extract
#print axioms stable
end No.Extraction
