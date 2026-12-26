import ProductGeometry
import ObservationBound
import ObservationPool

/- Each live tuple occupies a single dense sort block. The proof uses
   the original state IDs and never changes an edge or a sample. -/
namespace No.ObservationHorizon
open UnitFlow (Edge)
open PathTape (Path)
set_option autoImplicit false

variable {widths : List Nat} {obs : Samples} {rows : List Edge} {actions : List Nat}

private theorem finiteBlocks (widths : List Nat) (obs : Samples) :
    ∃ vertices : List (List Nat), vertices.length = sortedTight widths obs ∧
      ∀ xs, (∃ b ∈ sortBlocks widths, xs ⊆ b) →
        let d := (inputs widths.sum obs).length
        let k := min d (outputs obs).size
        Admissible widths.sum (d-k) k xs → xs ∈ vertices := by
  let d := (inputs widths.sum obs).length
  let k := min d (outputs obs).size
  refine ⟨sortPool (sortBlocks widths) (d-k) k,?_,?_⟩
  · rw [sortPool_size,sortSize]
    have h := congrArg (fun ns => (List.map (fun n : Nat => n^(d-k) * falling n k) ns).sum)
      (sortBlocks_sizes widths)
    simpa only [List.map_map,Function.comp_def] using h
  · rintro xs ⟨b,hb,sub⟩
    exact fun h => sortPool_member hb h.1 sub h.2.2

private theorem empty_path {i j : Nat} (h : Path rows i [] j) : i = j := by cases h; rfl

private theorem last_edge {i j a : Nat} {us : List Nat} (path : Path rows i (us ++ [a]) j) :
    ∃ e ∈ rows, e.label = a ∧ e.dst = j := by
  induction us generalizing i with
  | nil =>
    rw [List.nil_append] at path
    cases path with
    | cons edge tail => exact ⟨_,edge,rfl,empty_path tail⟩
  | cons _ _ ih =>
    cases path with
    | cons _ tail => exact ih tail

theorem joint_sorted_tight (det : Deterministic rows)
    (bounded : ∀ e ∈ rows, e.dst < widths.sum)
    (valid : ∀ p ∈ obs, p.1 < widths.sum)
    (start : ∃ b ∈ sortBlocks widths, ∀ p ∈ obs, p.1 ∈ b)
    (targets : ∀ a ∈ actions, ∃ b ∈ sortBlocks widths, ∀ e ∈ rows, e.label = a → e.dst ∈ b)
    (positive : actions ≠ []) (paths : ∀ p ∈ obs, Path rows p.1 actions p.2) :
    ∃ ys, ys.Sublist actions ∧ ys ≠ [] ∧ ys.length ≤ sortedTight widths obs ∧
      ys.head? = actions.head? ∧ ∀ p ∈ obs, Path rows p.1 ys p.2 := by
  obtain ⟨vertices,size,inside⟩ := finiteBlocks widths obs
  rw [← size]
  refine joint_partial_pool det bounded valid ?_ positive paths
  intro u v eq xs reached
  apply inside
  rcases List.eq_nil_or_concat u with rfl | ⟨us,a,rfl⟩
  · obtain ⟨b,hb,all⟩ := start
    refine ⟨b,hb,?_⟩
    intro x hx
    obtain ⟨p,hp,h⟩ := reached x hx
    rw [← empty_path h]
    exact all p hp
  · rw [List.concat_eq_append] at eq reached
    obtain ⟨b,hb,all⟩ := targets a (by simp [eq])
    refine ⟨b,hb,?_⟩
    intro x hx
    obtain ⟨_,_,h⟩ := reached x hx
    obtain ⟨e,he,ha,rfl⟩ := last_edge h
    exact all e he ha

#print axioms joint_sorted_tight
end No.ObservationHorizon

namespace No.ProductGeometry
open ObservationHorizon
set_option autoImplicit false

theorem finite_sorted {widths : List Nat} {obs : Samples} {g : Geometry}
    (built : build widths.sum obs = some g) (valid : ∀ p ∈ obs, p.1 < widths.sum) :
    ∃ pool : List (List Nat), pool.length = sortedTight widths obs ∧
      ∀ x, g.valid x = true → (∃ b ∈ sortBlocks widths, x ⊆ b) → x ∈ pool := by
  obtain ⟨vertices,len,inside⟩ := finiteBlocks widths obs
  exact ⟨vertices,len,fun x ok same => inside x same (admissible built valid ok)⟩

#print axioms finite_sorted
end No.ProductGeometry
