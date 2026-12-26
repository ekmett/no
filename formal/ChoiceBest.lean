import ChoiceTape

/- Store the minimum weight eagerly. The winning digits are a difference
   list, so discarded alternatives need never be packed. -/
namespace No.ChoiceTape
set_option autoImplicit false

structure Best (bases : List Nat) (cost : List Nat → Nat) where
  weight : Nat
  digits : List Nat → List Nat
  suffix : ∀ tail, digits tail = digits [] ++ tail
  valid : Within bases (digits [])
  measured : cost (digits []) = weight
  minimal : ∀ xs, Within bases xs → weight ≤ cost xs

variable {l r : List Nat} {f g h : List Nat → Nat}

-- Keep the compiler from forcing bases or computing offsets before the writer runs.
@[noinline] private def leftDigits (bases : Unit → List Nat)
    (digits : List Nat → List Nat) (tail : List Nat) := pack (bases ()) (digits []) :: tail

@[noinline] private def rightDigits (ls rs : Unit → List Nat)
    (digits : List Nat → List Nat) (tail : List Nat) :=
  (count (ls ()) + pack (rs ()) (digits [])) :: tail

-- A base can itself be the size of a nested alternative.
private def mergeDelayed (ls rs : Unit → List Nat)
    (a : Best (ls ()) f) (b : Best (rs ()) g)
    (same : ∀ j : Nat, h [j] = if j < count (ls ()) then f (unpack (ls ()) j)
        else g (unpack (rs ()) (j-count (ls ())))) : Best [count (ls ()) + count (rs ())] h :=
  have lower (w : Nat) (left : w ≤ a.weight) (right : w ≤ b.weight) :
      ∀ xs, Within [count (ls ()) + count (rs ())] xs → w ≤ h xs := by
    intro xs valid
    cases valid with
    | @cons j _ _ _ bound rest =>
      cases rest
      rw [same]
      split
      · exact Nat.le_trans left (a.minimal _ (pack_unpack ‹j < count (ls ())›).1)
      · exact Nat.le_trans right (b.minimal _ (pack_unpack (by omega)).1)
  if left : a.weight ≤ b.weight then
    have packed := unpack_pack a.valid
    ⟨a.weight,leftDigits ls a.digits,fun _ => rfl,
      .cons (Nat.lt_of_lt_of_le packed.1 (Nat.le_add_right ..)) .nil,
      by rw [leftDigits,same,if_pos packed.1,packed.2,a.measured],
      lower _ (Nat.le_refl _) left⟩
  else
    have packed := unpack_pack b.valid
    ⟨b.weight,rightDigits ls rs b.digits,fun _ => rfl,
      .cons (Nat.add_lt_add_left packed.1 _) .nil,
      by rw [rightDigits,same,if_neg (Nat.not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left,
        packed.2,b.measured],
      lower _ (Nat.le_of_not_ge left) (Nat.le_refl _)⟩

-- Inline before evaluating the base expressions, so nested counts stay delayed.
-- The left block precedes the right block and wins a tie.
@[macro_inline] def Best.merge (a : Best l f) (b : Best r g)
    (same : ∀ j : Nat, h [j] = if j < count l then f (unpack l j)
        else g (unpack r (j-count l))) : Best [count l + count r] h :=
  mergeDelayed (fun _ => l) (fun _ => r) a b same

def Best.append (a : Best l f) (b : Best r g)
    (same : ∀ xs ys, Within l xs → Within r ys → h (xs ++ ys) = f xs + g ys + 1) :
    Best (l ++ r) h where
  weight := a.weight + b.weight + 1
  digits := a.digits ∘ b.digits
  suffix := by
    intro tail
    simp only [Function.comp_apply]
    rw [a.suffix (b.digits tail),a.suffix (b.digits []),b.suffix tail,List.append_assoc]
  valid := by
    rw [Function.comp_apply,a.suffix]
    exact a.valid.append b.valid
  measured := by
    rw [Function.comp_apply,a.suffix,same _ _ a.valid b.valid,a.measured,b.measured]
  minimal := by
    intro xs valid
    obtain ⟨x,y,rfl,hx,hy⟩ := Within.append_iff.mp valid
    rw [same x y hx hy]
    exact Nat.succ_le_succ (Nat.add_le_add (a.minimal x hx) (b.minimal y hy))

#print axioms Best.merge
#print axioms Best.append
end No.ChoiceTape
