import LFSyntax

/- Scalar arguments retain their source coordinates, even when a later
   binder hides a name. Only the nearest binder supplies a reference. -/
namespace No.LFSyntax

abbrev Slots := Std.HashMap String Nat

private def install (slots : Slots) (i : Nat) : List String → Slots
  | [] => slots
  | x::xs => install (slots.insert x i) (i+1) xs

def positions := install {} 0

private theorem fresh {x : String} {xs} (h : x ∉ xs) (s : Slots) (i) :
    (install s i xs)[x]? = s[x]? := by
  induction xs generalizing s i with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons,not_or] at h
    rw [install,ih h.2]
    simp [Std.HashMap.getElem?_insert, Ne.symm h.1]

theorem nearest (before after : List String) (x) (last : x ∉ after) :
    (positions (before ++ x::after))[x]? = some before.length := by
  suffices ∀ s i, (install s i (before ++ x::after))[x]? = some (i+before.length) by
    simpa [positions] using this {} 0
  induction before with
  | nil =>
    intro s i
    rw [List.nil_append,install,fresh last]
    simp
  | cons y ys ih =>
    intro s i
    rw [List.cons_append,install,ih,List.length_cons]
    congr 1
    omega

#print axioms nearest
end No.LFSyntax
