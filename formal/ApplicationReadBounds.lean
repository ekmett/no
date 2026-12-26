import Applications

/- Every accepted application tree has paid for the depth of every
   branch. Only a lambda can lengthen the read scope, and each read
   itself needs one last level. -/
namespace No.Applications
set_option autoImplicit false
open Routing Core

def ReadBounds : {Γ : Scope} → {a : Ty} → Rule Γ a → Prop
  | Γ,_,.read _ => (members true Γ).length ≤ 256 ∧
      (members false Γ).length ≤ 2^256
  | _,_,.lam _ t | _,_,.fst t | _,_,.snd t | _,_,.inl t | _,_,.inr t => ReadBounds t
  | _,_,.app _ f x | _,_,.choice f x | _,_,.pair f x => ReadBounds f ∧ ReadBounds x
  | _,_,.cases t f x => ReadBounds t ∧ ReadBounds f ∧ ReadBounds x

variable {Γ : Scope} {a : Ty} {r : Rule Γ a}

theorem measure_bounds {depth fuel c rest}
    (ok : (measure r c depth).run fuel = some rest)
    (live : (members true Γ).length + depth ≤ 256 + 1)
    (many : (members false Γ).length + depth ≤ 2^256 + 1) : ReadBounds r := by
  induction r generalizing depth fuel c rest <;>
    simp only [measure,StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok <;>
    obtain ⟨mid,hg,paid⟩ := ok <;>
    (have pos : 0 < depth := by cases depth with | zero => cases hg | succ => omega) <;>
    rw [ReadBounds]
  case read => constructor <;> omega
  case lam q t ih =>
    cases q <;>
      simp only [Bool.false_eq_true,if_true,if_false,StateT.run_bind,
        Option.bind_eq_bind,Option.bind_eq_some_iff] at paid <;>
      obtain ⟨_,_,child⟩ := paid <;>
      apply ih child <;> simp [members] <;> omega
  case app q f x hf hx =>
    split at paid <;>
      simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at paid <;>
      obtain ⟨_,_,_,fn,arg⟩ := paid <;>
      exact ⟨hf fn (by omega) (by omega),hx arg (by omega) (by omega)⟩
  case choice x y hx hy =>
    obtain ⟨_,_,_,l,h⟩ := paid
    exact ⟨hx l (by omega) (by omega),hy h (by omega) (by omega)⟩
  case pair x y hx hy =>
    obtain ⟨_,l,h⟩ := paid
    exact ⟨hx l (by omega) (by omega),hy h (by omega) (by omega)⟩
  case cases x y z hx hy hz =>
    obtain ⟨_,_,_,t,_,l,h⟩ := paid
    exact ⟨hx t (by omega) (by omega),hy l (by omega) (by omega),hz h (by omega) (by omega)⟩
  all_goals rename_i ih; exact ih paid (by omega) (by omega)

theorem read_bounds {s : EventText.Signature} {r : Rule (outer s.globals) s.target.ty}
    (size : s.globals.length + 256 ≤ 2^256)
    (built : derive s = some r) : ReadBounds r := by
  have counts (xs : Ctx) :
      members true (outer xs) = [] ∧ members false (outer xs) = xs := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => simpa [outer,members] using ih
  simp [derive,Option.bind_eq_some_iff] at built
  obtain ⟨_|t,_,_,result⟩ := built
  · contradiction
  obtain ⟨_,paid,eq⟩ := Option.bind_eq_some_iff.mp result
  cases Option.some.inj eq
  apply measure_bounds paid
  · rw [(counts _).1]; decide
  · rw [(counts _).2]; omega

theorem available_size (small : (members false Γ).length ≤ 2^256) (a : Ty) :
    (available Γ false a).length ≤ 2^256 := by
  apply Nat.le_trans (List.length_filter_le _ _)
  simpa using small

theorem mask_fits (small : (members true Γ).length ≤ 256) (a : Ty) :
    Permutation.mask (available Γ true a) < 2^256 := by
  apply Nat.lt_pow_two_of_testBit
  intro j large
  cases hit : (Permutation.mask (available Γ true a)).testBit j with
  | false => rfl
  | true =>
    have := Permutation.positions_subset ((Permutation.lookup _ _).mp hit)
    omega

theorem bits_le (ok : ReadBounds r) : r.bits ≤ 256 := by
  induction r <;> rw [ReadBounds] at ok <;> rw [Rule.bits]
  case read Γ a lin =>
    cases lin
    · exact Nat.zero_le _
    change ReadMask.bits (Permutation.mask (available Γ true a)) ≤ 256
    have small := mask_fits ok.1 a
    generalize Permutation.mask (available Γ true a) = m at small ⊢
    unfold ReadMask.bits
    split
    · exact Nat.zero_le _
    by_cases h : m = 0
    · subst m; decide
    exact (Nat.log2_lt h).mpr small
  case cases x y z hx hy hz =>
    exact Nat.max_le.mpr ⟨hx ok.1,Nat.max_le.mpr ⟨hy ok.2.1,hz ok.2.2⟩⟩
  all_goals first
    | rename_i hx hy; exact Nat.max_le.mpr ⟨hx ok.1,hy ok.2⟩
    | rename_i ih; exact ih ok

#print axioms read_bounds
#print axioms available_size
#print axioms mask_fits
#print axioms bits_le
end No.Applications
