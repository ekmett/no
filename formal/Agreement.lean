import Distance
import Fri

/- A small-radius correlated agreement lemma for affine families.
   Three words share enough positions to identify the polynomial line.
   Then double counting bounds the union of the coordinate errors. -/
namespace No.Agreement
open No.Distance No.Polynomial
open Classical
variable {F α : Type} [Lean.Grind.Field F]

theorem common {xs : List α} {g : α → F} {d r : Nat}
    {a b c : α → Prop} (sep : (xs.map g).Nodup)
    (room : d+3*r < xs.length)
    (ha : count xs a ≤ r) (hb : count xs b ≤ r) (hc : count xs c ≤ r)
    {p : F → F} (hp : Degree d p)
    (zero : ∀ x ∈ xs, ¬a x → ¬b x → ¬c x → p (g x) = 0) :
    ∀ x, p x = 0 := by
  let bad := fun x => a x ∨ b x ∨ c x
  let keep := fun x => @decide (¬bad x) (Classical.propDecidable _)
  have size : d < ((xs.filter keep).map g).length := by
    rw [List.length_map]
    have length := filter_count xs (fun x => ¬bad x)
    change (xs.filter keep).length = _ at length
    rw [length]
    have h := complement xs bad
    have h1 : count xs bad ≤ count xs a + count xs (fun x => b x ∨ c x) := union xs
    have h2 := union (P := b) (Q := c) xs
    omega
  have unique : ((xs.filter keep).map g).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.filter keep (List.pairwise_map.mp sep))
  apply hp.zeros _ unique size
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨mem, good⟩ := List.mem_filter.mp hx
  have ok : ¬bad x := @of_decide_eq_true _ (Classical.propDecidable _) good
  exact zero x mem (fun h => ok (.inl h))
    (fun h => ok (.inr (.inl h))) (fun h => ok (.inr (.inr h)))

def word (u v : α → F) (x : α) (c : F) := u x + c * v x

private theorem line {a b : F} (ne : a ≠ b) (u v c : F) :
    (u+a*v) + ((c-a)/(b-a))*((u+b*v)-(u+a*v)) = u+c*v := by
  grind

theorem shared (blocked : α → Prop) {xs : List α} {cs : List F} {g : α → F}
    {p : F → F → F} {u v : α → F} {d r : Nat}
    (sep : (xs.map g).Nodup) (room : d+3*r < xs.length)
    (distinct : cs.Nodup) (many : r+1 < cs.length)
    (deg : ∀ c ∈ cs, Degree d (p c))
    (near : ∀ c ∈ cs, count xs (fun x => blocked x ∨ word u v x c ≠ p c (g x)) ≤ r)
    {a b : F} (ha : a ∈ cs) (hb : b ∈ cs) (ne : a ≠ b) :
    count xs (fun x => blocked x ∨ word u v x a ≠ p a (g x) ∨ word u v x b ≠ p b (g x)) ≤ r := by
  have affine : ∀ c ∈ cs, ∀ y,
      p a y + ((c-a)/(b-a))*(p b y-p a y) = p c y := by
    intro c hc
    have bound := ((deg a ha).add (((deg b hb).sub (deg a ha)).scale ((c-a)/(b-a)))).sub (deg c hc)
    have eq := common sep room (near a ha) (near b hb) (near c hc) bound (by
      intro x _ goodA goodB goodC
      rw [← not_not.mp (fun h => goodA (.inr h)), ← not_not.mp (fun h => goodB (.inr h)),
          ← not_not.mp (fun h => goodC (.inr h))]
      unfold word
      rw [line ne]
      grind)
    intro y
    have := eq y
    grind
  apply matrix distinct many _ (fun x c => blocked x ∨ word u v x c ≠ p c (g x)) near
  intro x _ wrong i hi j hj wi wj
  have l := affine i hi (g x)
  have h := affine j hj (g x)
  unfold word at *
  grind

theorem correlated {xs : List α} {cs : List F} {g : α → F}
    {p : F → F → F} {u v : α → F} {d r : Nat}
    (sep : (xs.map g).Nodup) (room : d+3*r < xs.length)
    (distinct : cs.Nodup) (many : r+1 < cs.length)
    (deg : ∀ c ∈ cs, Degree d (p c))
    (near : ∀ c ∈ cs, count xs (fun x => word u v x c ≠ p c (g x)) ≤ r)
    {a b : F} (ha : a ∈ cs) (hb : b ∈ cs) (ne : a ≠ b) :
    count xs (fun x => word u v x a ≠ p a (g x) ∨ word u v x b ≠ p b (g x)) ≤ r := by
  simpa using shared (fun _ => False) (u:=u) (v:=v) (p:=p) sep room distinct many deg
    (by simpa using near) ha hb ne

def PairFit (xs : List F) (v : F → F) (d r : Nat) :=
  ∃ p : F → F, Degree d p ∧
    count xs (fun x => p x ≠ v x ∨ p (-x) ≠ v (-x)) ≤ r

def FoldFit (xs : List F) (v : F → F) (d r : Nat) (beta : F) :=
  ∃ p : F → F, Degree d p ∧
    count xs (fun x => Fri.pair beta x (v x) (v (-x)) ≠ p (x*x)) ≤ r

/-- Preserve the same error budget across a fold. The exceptional set
    grows from one element to at most r+1 elements. -/
theorem fold_gap {xs cs : List F} {v : F → F} {d r : Nat}
    (odd : (2:F) ≠ 0) (nz : ∀ x ∈ xs, x ≠ 0)
    (sep : (xs.map fun x => x*x).Nodup) (room : d+3*r < xs.length)
    (distinct : cs.Nodup) (far : ¬PairFit xs v (2*d+1) r)
    (good : ∀ c ∈ cs, FoldFit xs v d r c) : cs.length ≤ r+1 := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨a, b, tail, eq⟩ : ∃ a b tail, cs = a :: b :: tail := by
    cases cs with
    | nil => simp at many
    | cons a t =>
      cases t with
      | nil => simp at many
      | cons b tail => exact ⟨_,_,_,rfl⟩
  have ha : a ∈ cs := by simp [eq]
  have hb : b ∈ cs := by simp [eq]
  have ne : a ≠ b := by rw [eq] at distinct; simp at distinct; exact distinct.1.1
  let p := fun c => if h : c ∈ cs then (good c h).choose else fun _ => 0
  have terms : ∀ c ∈ cs, Degree d (p c) ∧
      count xs (fun x => Fri.pair c x (v x) (v (-x)) ≠ p c (x*x)) ≤ r := by
    intro c hc
    simp only [p, dif_pos hc]
    exact (good c hc).choose_spec
  let even := fun x => (v x + v (-x))/2
  let part := fun x => (v x - v (-x))/(2*x)
  have agree := correlated (p:=p) (u:=even) (v:=part) sep room distinct many
    (fun c h => (terms c h).1) (fun c h => (terms c h).2) ha hb ne
  obtain ⟨f, hf, recover⟩ := Fri.recover ne odd (terms a ha).1 (terms b hb).1
  apply far
  refine ⟨f, hf, Nat.le_trans (mono ?_) agree⟩
  intro x hx wrong
  apply Classical.byContradiction
  intro neither
  have both := recover x (v x) (v (-x)) (nz x hx)
    (not_not.mp (fun h => neither (.inl h))) (not_not.mp (fun h => neither (.inr h)))
  exact wrong.elim (fun h => h both.1) (fun h => h both.2)

#print axioms fold_gap
#print axioms correlated
end No.Agreement
