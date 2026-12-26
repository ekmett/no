import Explicit
import Std.Data.HashSet.Lemmas

namespace No
set_option autoImplicit false

deriving instance Hashable for Kernel.Grade, Explicit.Raw

namespace RawDistinct
-- The hash sets retain their full keys. Collisions do not identify
-- different LF terms, even when they differ only at an erased argument.
def fresh {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α → Bool
  | [],_ => true
  | x::xs,seen =>
    let next := seen.containsThenInsert x
    !next.1 && fresh xs next.2

theorem nodup {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {xs : List α} {seen : Std.HashSet α} (ok : fresh xs seen) :
    xs.Nodup ∧ ∀ x ∈ xs, x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,
      Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨distinct,rest⟩ := ih ok.2
    simp only [Std.HashSet.mem_insert,beq_iff_eq,not_or] at rest
    have new : x ∉ seen := fun h => by
      rw [Std.HashSet.contains_iff_mem.mpr h] at ok
      cases ok.1
    exact ⟨List.nodup_cons.mpr ⟨fun h => (rest x h).1 rfl,distinct⟩,
      List.forall_mem_cons.mpr ⟨new,fun y hit => (rest y hit).2⟩⟩

#print axioms nodup
end RawDistinct
end No
