import Permutation

/- A component lists its vertices in successor order. Only a closed
   component can change the position at which its list begins. -/
namespace No.Pattern

structure Span where
  closed : Bool
  names : List Nat
  deriving DecidableEq

namespace Span

def map (f : Nat → Nat) (r : Span) : Span := {r with names := r.names.map f}

def label (profile : Nat → List Nat) (r : Span) :=
  (r.closed,r.names.map profile)

def rotate (i : Nat) (r : Span) : Span :=
  {r with names := r.names.drop i ++ r.names.take i}

def variants (r : Span) : List Span :=
  if r.closed then r :: (List.range r.names.length).map (fun i => rotate (i+1) r) else [r]

-- Read each marker profile once, even when every rotation works.
def choices (profile : Nat → List Nat) (r : Span) : List Span :=
  if r.closed then
    let keys := r.names.map profile
    let shifts := (List.range r.names.length).filter fun i =>
      decide (keys = keys.drop (i+1) ++ keys.take (i+1))
    (r :: shifts.map (fun i => rotate (i+1) r)).eraseDups
  else [r]

private theorem filtered (profile : Nat → List Nat) (r : Span) :
    choices profile r =
      ((variants r).filter fun t => decide (label profile r = label profile t)).eraseDups := by
  cases h : r.closed <;> simp [choices,variants,h,List.filter_map,Function.comp_def,label,rotate]
  rfl

theorem self (r : Span) : r ∈ variants r := by
  unfold variants
  split <;> exact List.mem_cons_self

theorem choices_self (profile : Nat → List Nat) (r : Span) : r ∈ choices profile r :=
  by rw [filtered]; exact Permutation.mem_eraseDups.mpr (List.mem_filter.mpr ⟨self _,decide_eq_true rfl⟩)

theorem choices_nodup (profile : Nat → List Nat) (r : Span) : (choices profile r).Nodup :=
  by rw [filtered]; exact Permutation.nodup_eraseDups _

variable {profile : Nat → List Nat} {r t : Span}

theorem rotated_perm (r : Span) (i : Nat) : r.names.Perm (rotate i r).names := by
  have swap := List.perm_append_comm (l₁:=r.names.take i) (l₂:=r.names.drop i)
  rw [List.take_append_drop] at swap
  exact swap

theorem variant_perm (h : t ∈ variants r) : r.names.Perm t.names := by
  unfold variants at h
  split at h
  · rcases List.mem_cons.mp h with rfl|hit
    · exact .refl _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact rotated_perm _ _
  · cases List.mem_singleton.mp h
    exact .refl _

theorem choices_iff :
    t ∈ choices profile r ↔ t ∈ variants r ∧ label profile r = label profile t := by
  simp only [filtered,Permutation.mem_eraseDups,List.mem_filter,decide_eq_true_eq]

theorem choices_perm (h : t ∈ choices profile r) : r.names.Perm t.names :=
  variant_perm (choices_iff.mp h).1

theorem choices_label (h : t ∈ choices profile r) : label profile r = label profile t :=
  (choices_iff.mp h).2

theorem cut (pre post : List Nat) :
    (⟨true,post ++ pre⟩ : Span) ∈ Span.variants ⟨true,pre ++ post⟩ := by
  cases pre with
  | nil => simpa only [List.nil_append,List.append_nil] using Span.self ⟨true,post⟩
  | cons x xs =>
    simp only [Span.variants,if_true,List.mem_cons,List.mem_map]
    right
    refine ⟨xs.length,List.mem_range.mpr (by simp; omega),?_⟩
    simp [Span.rotate]

-- The lexicographically first role word identifies the rotation class.
-- It need not determine a unique cut. Keep all equal cuts in choices.
abbrev Minimal (key : Bool × List (List Nat)) :=
  key.1 = true → ∀ i ∈ List.range key.2.length, key.2 ≤ key.2.drop (i+1) ++ key.2.take (i+1)

def orient (profile : Nat → List Nat) (r : Span) : Span := Id.run do
  unless r.closed do return r
  let keys := r.names.map profile
  let mut best := keys
  let mut start := 0
  for i in [:keys.length] do
    let word := keys.drop i ++ keys.take i
    if word < best then
      best := word
      start := i
  return rotate start r

private theorem reverse_variant (h : t ∈ variants r) : r ∈ variants t := by
  obtain ⟨c,xs⟩ := r
  cases c with
  | false => simp [variants] at h; subst t; exact self _
  | true =>
    simp only [variants,if_true,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨i,_,rfl⟩
    · exact self _
    have back := cut (xs.drop (i+1)) (xs.take (i+1))
    rw [List.take_append_drop] at back
    exact back

private theorem least (h : t ∈ variants r) (ok : Minimal (label profile r)) :
    (label profile r).1 = (label profile t).1 ∧ (label profile r).2 ≤ (label profile t).2 := by
  unfold variants at h
  split at h
  · next closed =>
    rcases List.mem_cons.mp h with rfl|rest
    · exact ⟨rfl,List.le_refl _⟩
    obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp rest
    refine ⟨rfl,?_⟩
    simpa [label,rotate] using ok closed i (by simpa [label] using inRange)
  · cases List.mem_singleton.mp h
    exact ⟨rfl,List.le_refl _⟩

theorem choices_of_minimal (h : t ∈ variants r) (left : Minimal (label profile r))
    (right : Minimal (label profile t)) : t ∈ choices profile r := by
  obtain ⟨same,le⟩ := least h left
  have rev := (least (reverse_variant h) right).2
  exact choices_iff.mpr ⟨h,Prod.ext same (List.le_antisymm le rev)⟩

#print axioms choices_of_minimal

#print axioms choices_self
#print axioms choices_nodup
#print axioms choices_perm
#print axioms choices_label

end Span
end No.Pattern
