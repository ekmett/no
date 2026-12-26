import Applications
import PlanLayout

/- Every accepted application tree has paid for the depth of every
   branch. Only a lambda can lengthen the read scope, and each read
   itself needs one last level. -/
namespace No.Applications
set_option autoImplicit false
open Routing Core

def ScopeBounds (reuse : Scope → Ty → Bool → Prop) :
    {Γ : Scope} → {a : Ty} → Rule Γ a → Prop
  | Γ,a,.read q => (members true Γ).length ≤ 256 ∧ reuse Γ a q
  | _,_,.lam _ t | _,_,.fst t | _,_,.snd t | _,_,.inl t | _,_,.inr t => ScopeBounds reuse t
  | _,_,.app _ f x | _,_,.choice f x | _,_,.pair f x => ScopeBounds reuse f ∧ ScopeBounds reuse x
  | _,_,.cases t f x => ScopeBounds reuse t ∧ ScopeBounds reuse f ∧ ScopeBounds reuse x

abbrev ContextBound (max : Nat) {Γ a} (r : Rule Γ a) :=
  ScopeBounds (fun Γ _ _ => (members false Γ).length ≤ max) r
abbrev ReadBounds {Γ a} (r : Rule Γ a) := ContextBound (2^256) r

-- Only the eligible positions of an unrestricted read are encoded.
abbrev LocalBounds {Γ a} (r : Rule Γ a) :=
  ScopeBounds (fun Γ a q => q = false → (available Γ false a).length ≤ 2^256) r

variable {Γ : Scope} {a : Ty} {r : Rule Γ a}

private theorem measure_under {depth fuel c rest m}
    (ok : (measure r c depth).run fuel = some rest)
    (live : (members true Γ).length + depth ≤ 256 + 1)
    (many : (members false Γ).length + depth ≤ m + 1) : ContextBound m r := by
  induction r generalizing depth fuel c rest <;>
    simp only [measure,StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok <;>
    obtain ⟨mid,hg,paid⟩ := ok <;>
    (have pos : 0 < depth := by cases depth with | zero => cases hg | succ => omega) <;>
    rw [ContextBound,ScopeBounds]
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

theorem measure_bounds {depth fuel c rest}
    (ok : (measure r c depth).run fuel = some rest)
    (live : (members true Γ).length + depth ≤ 256 + 1)
    (many : (members false Γ).length + depth ≤ 2^256 + 1) : ReadBounds r :=
  measure_under ok live many

private theorem derived {s : EventText.Signature} {m} {r : Rule (outer s.globals) s.target.ty}
    (size : s.globals.length + 256 ≤ m)
    (built : derive s = some r) : ContextBound m r := by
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
  apply measure_under paid
  · rw [(counts _).1]; decide
  · rw [(counts _).2]; omega

theorem read_bounds {s : EventText.Signature} {r : Rule (outer s.globals) s.target.ty}
    (size : s.globals.length + 256 ≤ 2^256)
    (built : derive s = some r) : ReadBounds r :=
  derived size built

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

theorem ScopeBounds.bits {f} (ok : ScopeBounds f r) : r.bits ≤ 256 := by
  induction r <;> rw [ScopeBounds] at ok <;> rw [Rule.bits]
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

theorem bits_le (ok : ReadBounds r) : r.bits ≤ 256 := ScopeBounds.bits ok

-- A nontrivial reusable lookup stores its full maximum before
-- either activation policy. Decoding the public plan bounds this
-- literal even for a branch the submitted assignment never chooses.
private theorem lookup_count {row : List Nat} {on i : Nat}
    (literals : ∀ n, some n ∈ (ChoiceTape.lookup row on i).slots → n < 2^256) :
    row.length ≤ 2^256 := by
  match row with
  | [] => decide
  | [_] => simp
  | x::y::xs =>
    have mem : some (xs.length + 1) ∈ (ChoiceTape.lookup (x::y::xs) on i).slots := by
      rw [ChoiceTape.lookup]
      split <;> exact List.mem_cons_self
    have := literals _ mem
    simp only [List.length_cons]; omega


private def Capacity (f : Scope → Ty → Bool → Prop) (ss : Record.Slots) :=
  (∀ Γ a, f Γ a false → (available Γ false a).length ≤ 2^256) ∨
  (∀ n, some n ∈ ss → n < 2^256)

private theorem Capacity.left {f xs ys} (h : Capacity f (xs ++ ys)) : Capacity f xs :=
  h.imp_right fun ok n mem => ok n (List.mem_append.mpr (.inl mem))

private theorem Capacity.right {f xs ys} (h : Capacity f (xs ++ ys)) : Capacity f ys :=
  h.imp_right fun ok n mem => ok n (List.mem_append.mpr (.inr mem))

private theorem localize {f} {on i d : Nat} (wide : ScopeBounds f r)
    (info : Capacity f (build d r on i).slots) : LocalBounds r := by
  induction r generalizing on i with
  | @read Γ a q =>
    rw [ScopeBounds] at wide
    refine ⟨wide.1,fun eq => ?_⟩
    subst q
    exact info.elim (fun h => h _ _ wide.2) (fun h => lookup_count (on:=on) (i:=i) h)
  | @lam a Γ b q t ih =>
    cases q
    · exact ih (on:=on) (i:=i) wide info
    rw [build] at info
    exact ih wide info.right
  | app q l r hl hr =>
    cases q <;> simp only [build,sequence] at info
    · exact ⟨hl wide.1 info.left,hr wide.2 info.right⟩
    exact ⟨hl wide.1 info.right.left,hr wide.2 info.right.right⟩
  | pair l r hl hr =>
    simp only [build,paired] at info
    exact ⟨hl wide.1 info.left,hr wide.2 info.right⟩
  | choice l r hl hr =>
    rw [build] at info
    exact ⟨hl wide.1 info.right.left,hr wide.2 info.right.right⟩
  | cases t l r ht hl hr =>
    simp only [build,sequence,paired] at info
    exact ⟨ht wide.1 info.right.left,hl wide.2.1 info.right.right.left,
      hr wide.2.2 info.right.right.right⟩
  | _ => rename_i ih; exact ih (on:=on) (i:=i) wide info

theorem ReadBounds.localBounds (h : ReadBounds r) : LocalBounds r :=
  localize (d:=0) (on:=0) (i:=0) h (.inl fun _ a small => available_size small a)

-- The source-independent literal check applies at the actual offsets,
-- including all slots beyond the prefix and before the framed suffix.
theorem local_reads {s : EventText.Signature} {r : Rule (outer s.globals) s.target.ty}
    {source text : String}
    (built : derive s = some r)
    (decoded : TextRecord.decodePlan text = some ((assemble r r.bits).plan source r.bits)) :
    LocalBounds r := by
  refine localize (d:=r.bits-1) (on:=1) (i:=(prefixSlots r.bits).length)
    (derived (Nat.le_refl _) built) (.inr fun n mem => ?_)
  exact TextRecord.decoded_literal decoded n
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl mem))))

#print axioms read_bounds
#print axioms available_size
#print axioms mask_fits
#print axioms bits_le
#print axioms local_reads
end No.Applications
