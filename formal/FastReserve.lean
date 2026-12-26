import FrameView
import Std.Data.HashMap.Lemmas

/- The physical reserve tape is in column order. Index the roots once
   and share the tape array across all row queries. -/
namespace No.FastReserve
open PrimeField PaddingMask

variable {p : Modulus}

private def insert (r : Residue p × Nat) (t : Std.HashMap Nat Nat) := t.insert (val p r.1) r.2

-- A right fold keeps the first occurrence as in List.idxOf.
private theorem position (xs : List (Residue p)) (x : Residue p)
    (hit : x ∈ xs) (t : Std.HashMap Nat Nat) (i : Nat) :
    ((xs.zipIdx i).foldr insert t)[val p x]? = some (i + xs.idxOf x) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.zipIdx_cons,List.foldr_cons,insert,Std.HashMap.getElem?_insert]
    by_cases same : y = x
    · subst y
      simp
    have diff : val p y ≠ val p x := fun h => same (Fin.ext h)
    have mem := (List.mem_cons.mp hit).resolve_left (Ne.symm same)
    simp only [beq_iff_eq,if_neg diff,ih mem,List.idxOf_cons,beq_eq_false_iff_ne.mpr same,
      cond_false]
    congr 1
    omega

structure Cache (s : Schedule (Residue p)) where
  read : s.Coins

def reserve (s : Schedule (Residue p)) (h : Nat) (ys : List (Residue p)) : Cache s :=
  let indices := s.reserve.zipIdx.foldr insert (Std.HashMap.emptyWithCapacity s.reserve.length)
  let tape := ys.toArray
  ⟨fun x => tape[FrameView.start h x.1 + indices[val p x.2.val]?.getD 0]?.getD 0⟩

theorem reserve_eq (s : Schedule (Residue p)) (h : Nat) (ys : List (Residue p)) :
    (reserve s h ys).read = FrameView.reserve s h ys := by
  funext x
  simp only [reserve,position _ _ x.2.property,Option.getD_some,Nat.zero_add,List.getElem?_toArray]
  rfl

#print axioms reserve_eq
end No.FastReserve
