import Core

/- Decision procedures for the propositional fragment. Normalization descends
   through all object constructors, including erased type quantification. -/
namespace No.Core
open Ty

deriving instance DecidableEq for Ty

def flip : Ty → Ty
  | neg a => a
  | a => neg a

def nf : Ty → Ty
  | allTy b => allTy (nf b)
  | neg a => flip (nf a)
  | arr a b q => arr (nf a) (nf b) q
  | both a b => both (nf a) (nf b)
  | a => a

theorem nf_ok (a : Ty) : Conv a (nf a) := by
  induction a with
  | allTy _ i => exact .allCong i
  | arr _ _ _ i j => exact .arrCong i j
  | both _ _ i j => exact .bothCong i j
  | neg a ih =>
    apply Conv.trans (.negCong ih)
    change Conv (neg (nf a)) (flip (nf a))
    cases nf a <;> first | exact .refl | exact .invol
  | _ => exact .refl

theorem flip_twice (a : Ty) : flip (flip (nf a)) = nf a := by
  induction a with
  | neg a ih => exact congrArg flip ih
  | _ => rfl

theorem conversion_iff {a b : Ty} : Conv a b ↔ nf a = nf b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | sym _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | invol => exact flip_twice _
    | allCong _ i => exact congrArg allTy i
    | negCong _ i => exact congrArg flip i
    | arrCong _ _ i j | bothCong _ _ i j => simp only [nf, i, j]
  · intro eq
    apply Conv.trans (nf_ok a)
    rw [eq]
    exact (nf_ok b).sym

instance (a b : Ty) : Decidable (Conv a b) :=
  decidable_of_iff (nf a = nf b) conversion_iff.symm

-- The pair records positive and negative arithmetic evidence. A
-- refutation of a conjunction can choose either false component.
def arithmetic : Ty → Bool × Bool
  | lt x y => (decide (x<y), decide (y≤x))
  | ne x y => (decide (x≠y), decide (x=y))
  | both a b =>
    let l := arithmetic a
    let r := arithmetic b
    (l.1 && r.1, l.2 || r.2)
  | neg a => ((arithmetic a).2, false)
  | _ => (false,false)

theorem arithmetic_iff (a : Ty) :
    ((arithmetic a).1 = true ↔ Decides a) ∧
    ((arithmetic a).2 = true ↔ Decides (neg a)) := by
  induction a with
  | lt x y =>
    simp only [arithmetic, decide_eq_true_eq]
    exact ⟨⟨Decides.ltYes,fun h => by cases h; assumption⟩,
      ⟨Decides.ltNo,fun h => by cases h; assumption⟩⟩
  | ne x y =>
    simp only [arithmetic, decide_eq_true_eq]
    exact ⟨⟨Decides.neYes,fun h => by cases h; assumption⟩,
      ⟨Decides.neNo,fun h => by cases h; assumption⟩⟩
  | both a b l r =>
    simp only [arithmetic, Bool.and_eq_true, Bool.or_eq_true,l.1,l.2,r.1,r.2]
    constructor
    · exact ⟨fun ⟨x,y⟩ => .pair x y, fun h => by cases h; exact ⟨by assumption, by assumption⟩⟩
    · constructor
      · rintro (x|y)
        · exact .left x
        · exact .right y
      · intro h
        cases h with
        | left x => exact .inl x
        | right y => exact .inr y
  | neg _ h => exact ⟨h.2,⟨fun h => by contradiction, fun h => by cases h⟩⟩
  | _ => constructor <;> constructor <;> intro h <;> cases h

instance (a : Ty) : Decidable (Decides a) :=
  decidable_of_iff _ (arithmetic_iff a).1

#print axioms conversion_iff
#print axioms arithmetic_iff
end No.Core
