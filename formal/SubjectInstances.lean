import SubjectMethods

/- A registered indexed example with two leaves at address zero and
   an index-incrementing constructor. An arbitrary number of wrappers
   can hide the first difference behind equal heads and equal addresses. -/
namespace No.IndexPositive.Subject
open EventText Index IndexEvents

-- An address-only predicate cannot recognize any one member of a
-- non-singleton fiber. Both branches are live at the same address.
theorem separates {d W i x y} (left : member d W i x)
    (right : member d W i y) (different : x ≠ y) :
    ¬∃ Q : Address → Prop, ∀ j v, member d W j v → (Q j ↔ v = x) := by
  rintro ⟨Q,h⟩
  exact different ((h _ _ right).mp ((h _ _ left).mpr rfl)).symm

namespace Flag

def atIndex (n : Nat) : Address := [.inl n]
private def familyTy (f : Nat) (x : Ix) := Ty.family f (.nat x .nil)
private def stepTy (f : Nat) :=
  Ty.pi .zero (.arr .one (familyTy f (.var 0)) (familyTy f (.add (.var 0) (.lit 1))))

-- The family and first constructor can be displaced by other entries.
-- Only the decoded types and the actual order of slots are required.
def Shape (d : DataBlock) (f : Nat) :=
  d.family.id = 3*f+1 ∧ d.ctors.map (fun t => readTy [] t.2) =
    [some (familyTy f (.lit 0)),some (familyTy f (.lit 0)),some (stepTy f)]

instance (d f) : Decidable (Shape d f) := by unfold Shape; infer_instance

-- Both explicit Pi spellings preserve the scoped index in the
-- following linear field and in the constructor result.
#guard ["0 i : nat, 1 x : flag i. flag (add i 1)",
        "(0 i : nat, 1 x : flag i) -> flag (add i 1)"].all fun ty => Id.run do
  let some h := header ("%data flag : nat -> type where\n  yes : flag 0\n  no : flag 0\n  " ++
      "step : " ++ ty ++ "\n%synth goal : nat") | return false
  let [d] := h.data | return false
  return decide (Shape d 0)

def wrap (d : DataBlock) (n : Nat) (v : Subject) : Subject :=
  .node d.family.id (d.first+2) [.natural .zero n,.child .one (atIndex n) v]

def tree (d : DataBlock) (j : Nat) : Nat → Subject
  | 0 => .node d.family.id (d.first+j) []
  | n+1 => wrap d n (tree d j n)

variable {d : DataBlock} {f : Nat} {W : World}

theorem eliminate (shape : Shape d f) (P : Fiber)
    (left : P (atIndex 0) (tree d 0 0))
    (right : P (atIndex 0) (tree d 1 0))
    (step : ∀ n v, member d W (atIndex n) v → P (atIndex n) v →
      P (atIndex (n+1)) (wrap d n v)) :
    ∀ i v, member d W i v → P i v := by
  refine Methods.eliminate (P:=P) (mode:=.induction) ?_
  intro j name t a slot read ρ δ μ
  have hit : ([some (familyTy f (.lit 0)),some (familyTy f (.lit 0)),some (stepTy f)] :
      List (Option Ty))[j]? = some (some a) := by rw [← shape.2]; simp [slot,read]
  rcases j with _ | _ | _ | j <;> simp at hit <;> subst a
  · simpa [Method,familyTy,shape.1,Telescope,requests,arguments,eval,atIndex,tree]
      using left
  · simpa [Method,familyTy,shape.1,Telescope,requests,arguments,eval,atIndex,tree]
      using right
  · simpa [Method,familyTy,stepTy,shape.1,Telescope,requests,arguments,eval,
      direct,Core.cons,atIndex,wrap] using step

private theorem built {j i a fs}
    (hit : (d.ctors.map (fun t => readTy [] t.2))[j]? = some (some a))
    (ready : Build d.family.id W (member d W) i (fun _ => 0) (fun _ => False) noMotives a fs) :
    member d W i (.node d.family.id (d.first+j) fs) := by
  rw [List.getElem?_map] at hit
  obtain ⟨⟨name,t⟩,slot,read⟩ := Option.map_eq_some_iff.mp hit
  exact member_iff.mpr ⟨j,name,t,a,_,_,_,fs,slot,read,rfl,ready⟩

theorem belongs (shape : Shape d f) {j : Nat} (leaf : j < 2) (n) :
    member d W (atIndex n) (tree d j n) := by
  induction n with
  | zero =>
    refine built (a:=familyTy f (.lit 0)) (j:=j) ?_
      (.result (.family shape.1.symm) trivial rfl)
    rw [shape.2]
    rcases j with _ | _ | j <;> first | rfl | omega
  | succ n ih =>
    refine built (a:=stepTy f) (j:=2) ?_
      (.natural (.child (.family shape.1.symm) trivial ih
        (.result (.family shape.1.symm) trivial rfl)))
    rw [shape.2]
    rfl

theorem members (shape : Shape d f) (n : Nat) (x : Subject) :
    member d W (atIndex n) x ↔ ∃ j < 2, x = tree d j n := by
  have all : ∀ i v, member d W i v →
      ∀ m, i = atIndex m → ∃ j < 2, v = tree d j m := by
    refine eliminate shape (fun i v => ∀ m, i = atIndex m → ∃ j < 2, v = tree d j m)
      ?_ ?_ ?_
    · intro m same
      simp [atIndex] at same
      exact ⟨0,by decide,by rw [← same]⟩
    · intro m same
      simp [atIndex] at same
      exact ⟨1,by decide,by rw [← same]⟩
    · intro m v _ ih u same
      obtain ⟨j,lt,rfl⟩ := ih m rfl
      simp [atIndex] at same
      exact ⟨j,lt,by rw [← same]; rfl⟩
  refine ⟨fun live => all _ _ live n rfl,?_⟩
  rintro ⟨j,lt,rfl⟩
  exact belongs shape lt n

theorem distinguishes (shape : Shape d f) (W : World) (n : Nat) :
    ¬∃ Q : Address → Prop, ∀ i v, member d W i v → (Q i ↔ v = tree d 0 n) := by
  refine separates (belongs shape (W:=W) (j:=0) (by decide) n)
    (belongs shape (j:=1) (by decide) n) ?_
  induction n with
  | zero => simp [tree]
  | succ n ih => simpa [tree,wrap] using ih

end Flag
#print axioms Flag.members
#print axioms Flag.distinguishes
end No.IndexPositive.Subject
