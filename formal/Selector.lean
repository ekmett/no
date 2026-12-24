import Std

/- The public opcode table supplies a list of field flags. All flags
   and the residual idle flag are Boolean. The field must distinguish
   small counts up through the total number of columns. -/
namespace No.Selector
variable {F A : Type} [Lean.Grind.Field F]

def bit (x : F) := x*(x-1) = 0

theorem cases_bit {x : F} (h : bit x) : x = 0 ∨ x = 1 := by
  unfold bit at h
  grind

def select (v : A → F) : List (A × F) → F
  | [] => 0
  | (a,f) :: rest => f*v a + select v rest

def weight (row : List (A × F)) := select (fun _ => (1:F)) row

def cast : Nat → F
  | 0 => 0
  | n+1 => 1 + cast n

def Represents (row : List (A × F)) (selected : List A) :=
  ∀ v : A → F, select v row = select v (selected.map (fun a => (a,1)))

theorem collect (row : List (A × F)) (bits : ∀ pair ∈ row, bit pair.2) :
    ∃ xs, xs.length ≤ row.length ∧ (∀ a ∈ xs, (a,1) ∈ row) ∧
    Represents row xs ∧ weight row = cast xs.length := by
  induction row with
  | nil => exact ⟨[],by simp,by simp,fun _ => rfl,rfl⟩
  | cons head row ih =>
    obtain ⟨a,f⟩ := head
    obtain ⟨xs, len, members, correct, wt⟩ := ih (fun x h => bits x (by simp [h]))
    have b : bit f := bits (a,f) (by simp)
    rcases cases_bit b with rfl | rfl
    · refine ⟨xs,by simp; omega,fun x h => List.mem_cons_of_mem _ (members x h),?_,?_⟩
      · intro v
        rw [select, correct v]
        grind
      · unfold weight at *
        rw [select,wt]
        grind
    · refine ⟨a::xs,by simpa using len,?_,?_,?_⟩
      · intro x h
        rcases List.mem_cons.mp h with rfl | mem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (members x mem)
      · intro v
        rw [select, correct v, List.map_cons, select]
      · unfold weight at *
        rw [select,wt,List.length_cons,cast]
        grind

-- Each aggregated selector (leaf type, expected domain, target type,
-- unrestricted-argument guard, resource column) resolves to the same op.
theorem one_hot {row : List (A × F)}
    (bits : ∀ pair ∈ row, bit pair.2)
    (idle : bit (1-weight row))
    (small : ∀ i ≤ row.length, ∀ j ≤ 1, (cast i : F) = cast j → i=j) :
    (weight row = 0 ∧ ∀ v, select v row = 0) ∨
    (∃ a, (a,1) ∈ row ∧ weight row = 1 ∧ ∀ v, select v row = v a) := by
  obtain ⟨xs,len,members,correct,wt⟩ := collect row bits
  rcases cases_bit idle with noIdle | isIdle
  · have one : weight row = 1 := by grind
    have n := small xs.length len 1 (by decide) (by rw [← wt,one,cast,cast]; grind)
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp n
    subst xs
    right
    refine ⟨a,members a (by simp),one,?_⟩
    intro v
    rw [correct v]
    simp [select]
    <;> grind
  · have zero : weight row = 0 := by grind
    have n := small xs.length len 0 (by decide) (by rw [← wt,zero,cast])
    have empty := List.length_eq_zero_iff.mp n
    subst xs
    left
    exact ⟨zero,fun v => correct v⟩

#print axioms collect
#print axioms one_hot
end No.Selector
