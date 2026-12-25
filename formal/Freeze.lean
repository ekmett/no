import Std

/- The dependency graph maps a family to its direct argument heads.
   Graph extraction from LF syntax is a separate obligation. Each
   incoming rule for a frozen family would change its constructor set.
   Each new edge leaving the old closure would change its dependencies. -/
namespace No.Freeze

abbrev Graph := Nat → List Nat

inductive Reaches (g : Graph) (root : Nat) : Nat → Prop where
  | rootMem : Reaches g root root
  | edge : Reaches g root x → y ∈ g x → Reaches g root y

def walk (g : Graph) : Nat → List Nat → List Nat → Option (List Nat)
  | _, seen, [] => some seen
  | 0, _, _::_ => none
  | n+1, seen, x::todo =>
    if x ∈ seen then walk g n seen todo else walk g n (x::seen) (g x ++ todo)

def scan (g : Graph) (root fuel : Nat) := walk g fuel [] [root]

private theorem walk_ok {g root fuel seen todo result}
    (ok : walk g fuel seen todo = some result)
    (start : root ∈ seen ∨ root ∈ todo)
    (valid : ∀ x, x ∈ seen ∨ x ∈ todo → Reaches g root x)
    (closed : ∀ x ∈ seen, ∀ y ∈ g x, y ∈ seen ∨ y ∈ todo) :
    ∀ x, x ∈ result ↔ Reaches g root x := by
  have finish (ss : List Nat) (initial : root ∈ ss)
      (inside : ∀ x ∈ ss, Reaches g root x)
      (next : ∀ x ∈ ss, ∀ y ∈ g x, y ∈ ss) :
      ∀ x, x ∈ ss ↔ Reaches g root x := by
    intro x
    refine ⟨inside x,fun h => ?_⟩
    induction h with
    | rootMem => exact initial
    | edge _ edge ih => exact next _ ih _ edge
  induction fuel generalizing seen todo with
  | zero =>
    cases todo with
    | cons => contradiction
    | nil =>
      simp [walk] at ok start valid closed
      subst result; exact finish seen start valid closed
  | succ n ih =>
    cases todo with
    | nil =>
      simp [walk] at ok start valid closed
      subst result; exact finish seen start valid closed
    | cons a rest =>
      rw [walk] at ok
      split at ok
      · apply ih ok <;> simp_all <;> grind
      · have ra := valid a (.inr (by simp))
        apply ih ok
        · simp_all; grind
        · intro x hx
          simp only [List.mem_cons,List.mem_append] at hx
          rcases hx with (rfl|old)|(child|pending)
          · exact ra
          · exact valid _ (.inl old)
          · exact .edge ra child
          · exact valid _ (.inr (.tail _ pending))
        · intro x hx y hy
          rcases List.mem_cons.mp hx with rfl | old
          · exact .inr (List.mem_append_left _ hy)
          · have := closed x old y hy
            simp only [List.mem_cons,List.mem_append] at *
            grind

theorem scan_iff {g root fuel seen} (h : scan g root fuel = some seen) :
    ∀ x, x ∈ seen ↔ Reaches g root x := by
  apply walk_ok h
  · simp
  · intro x hx
    simp at hx
    subst x
    exact .rootMem
  · simp

def extend (g added : Graph) : Graph := fun i => g i ++ added i

theorem stable {g added root fuel seen} (h : scan g root fuel = some seen)
    (within : ∀ x ∈ seen, ∀ y ∈ added x, y ∈ seen) (x) :
    Reaches (extend g added) root x ↔ Reaches g root x := by
  constructor
  · intro path
    induction path with
    | rootMem => exact .rootMem
    | edge _ e ih =>
      rcases List.mem_append.mp e with old | new
      · exact .edge ih old
      · exact (scan_iff h _).mp (within _ ((scan_iff h _).mpr ih) _ new)
  · intro path
    induction path with
    | rootMem => exact .rootMem
    | edge _ e ih => exact .edge ih (List.mem_append_left _ e)

#print axioms scan_iff
#print axioms stable
end No.Freeze
