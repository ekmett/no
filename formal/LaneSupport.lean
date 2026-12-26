import InterleavedView

/- The ordered public addresses determine a smaller independent lane.
   Zero extension does not change the interleaved table's dimensions.
   Only the observations in InterleavedView.view are compared. -/
namespace No.LaneSupport
open InterleavedView WireSumcheck Wiring

structure Shape (d : Nat) where
  positions : List Nat
  inside : ∀ i ∈ positions, i < 2^d
  once : positions.Nodup

variable {F : Type} {d : Nat} (s : Shape d)

abbrev Coins (F : Type) (s : Shape d) := Fin s.positions.length → F

def slot (k : Fin s.positions.length) : Fin (2^d) :=
  ⟨s.positions[k.val],s.inside _ (List.getElem_mem k.isLt)⟩

section
variable [OfNat F 0]

def Supported (M : Cells F d) : Prop := ∀ i, i.val ∉ s.positions → M i = 0

def extend (R : Coins F s) : Cells F d := fun i =>
  if hit : i.val ∈ s.positions then
    R ⟨s.positions.idxOf i.val,List.idxOf_lt_length_iff.mpr hit⟩
  else 0

theorem supported (R : Coins F s) : Supported s (extend s R) :=
  fun _ miss => dif_neg miss

-- Every dense coin has exactly its declared address, including when
-- there are gaps between consecutive positions.
theorem at_slot (R : Coins F s) (k : Fin s.positions.length) :
    extend s R (slot s k) = R k := by
  have pos : s.positions.idxOf s.positions[k.val] = k.val := by
    apply (List.findIdx_eq k.isLt).mpr
    refine ⟨by simp,fun j lt => beq_eq_false_iff_ne.mpr ?_⟩
    exact List.pairwise_iff_getElem.mp s.once j k.val (by omega) k.isLt lt
  rw [extend,dif_pos (show (slot s k).val ∈ s.positions from List.getElem_mem k.isLt)]
  exact congrArg R (Fin.ext pos)

omit [OfNat F 0] in
theorem slot_iff {i : Fin (2^d)} : i.val ∈ s.positions ↔ ∃ j, slot s j = i := by
  constructor
  · intro h
    obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨j,lt⟩,Fin.ext eq⟩
  · rintro ⟨j,rfl⟩
    exact List.getElem_mem j.isLt

theorem range_iff {M : Cells F d} : Supported s M ↔ ∃ R, extend s R = M := by
  constructor
  · intro ok
    refine ⟨fun j => M (slot s j), ?_⟩
    funext i
    by_cases hit : i.val ∈ s.positions
    · obtain ⟨j,rfl⟩ := (slot_iff s).mp hit
      exact at_slot s _ j
    · exact (supported s _ i hit).trans (ok i hit).symm
  · rintro ⟨R,rfl⟩
    exact supported s R

end

variable [Lean.Grind.Field F]

def move (M : Cells F d) (x : F) (R : Coins F s) : Coins F s :=
  fun j => (1-x)*M (slot s j) + x*R j

def back (M : Cells F d) (x : F) (U : Coins F s) : Coins F s :=
  fun j => (U j - (1-x)*M (slot s j))/x

theorem inverse (M : Cells F d) {x : F} (nz : x ≠ 0) :
    (∀ R, back s M x (move s M x R) = R) ∧ (∀ U, move s M x (back s M x U) = U) := by
  constructor <;> intro R <;> funext j <;> unfold move back <;> grind

theorem shift_eq {M : Cells F d} (ok : Supported s M) (x : F) (R : Coins F s) :
    shift M x (extend s R) = extend s (move s M x R) := by
  funext i
  by_cases hit : i.val ∈ s.positions
  · obtain ⟨j,rfl⟩ := (slot_iff s).mp hit
    rw [shift,at_slot,at_slot,move]
  · rw [shift,ok i hit,supported s _ i hit,supported s _ i hit]
    grind

theorem coupled {M : Cells F d} (ok : Supported s M) (R : Coins F s)
    (W : Vector F) {x : F} (nz : x ≠ 0) (tail : List F) :
    view M (extend s R) W x tail =
      simulate (dot (cells M) W (2^d)) W x tail (extend s (move s M x R)) := by
  rw [InterleavedView.coupled M _ W nz tail,shift_eq s ok]

theorem uniform {M : Cells F d} (ok : Supported s M) (W : Vector F)
    {x : F} (nz : x ≠ 0) (tail : List F) (length : tail.length = d)
    (all : List (Coins F s)) (once : all.Nodup) (full : ∀ R, R ∈ all) :
    (all.map fun R => view M (extend s R) W x tail).Perm
      (all.map fun U => simulate (dot (cells M) W (2^d)) W x tail (extend s U)) := by
  subst d
  obtain ⟨left,right⟩ := inverse s M nz
  have perm := PaddingMask.Schedule.permute_coins all once full left right
  simpa only [List.map_map,Function.comp_def,coupled s ok _ W nz tail] using
    perm.map (fun U => simulate (dot (cells M) W (2^tail.length)) W x tail (extend s U))

#print axioms at_slot
#print axioms range_iff
#print axioms inverse
#print axioms shift_eq
#print axioms coupled
#print axioms uniform
end No.LaneSupport
