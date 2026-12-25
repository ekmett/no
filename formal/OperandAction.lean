import CallerSpine
import GradedSubstitution

/- Extend the graded substitution action to all checked operands
   simultaneously. The lexical list is newest first. Only the linear
   entries consume a position in the source footprint. -/
namespace No.EventText.Subject.Replay
open Kernel (Grade)
open Usage Footprint Quantitative Quantitative.Substitution

private def extendBy (m : Action) (z : Counts) : Grade → Action
  | .one =>
    { map := fun x i => m.map (lower x) i + x 0 * z i
      empty := by
        change (fun i => m.map zero i + zero 0 * z i) = zero
        rw [m.empty]
        funext i; simp [zero]
      add := by
        intro a b
        funext i
        rw [show lower (merge a b) = merge (lower a) (lower b) from rfl,m.add]
        simp [merge,Nat.add_mul]; omega }
  | _ => m

private theorem newest {q u z gs} (used : Uses (arg q u) z) (m : Action) :
    Moves (extendBy m z q) (lookup (q::gs) 0) u := by
  intro x hit _
  cases q with
  | zero => cases hit
  | many =>
    cases hit
    cases used with
    | many free => rw [(extendBy ..).empty]; exact free
  | one =>
    cases hit
    have same : (extendBy m z .one).map (Footprint.singleton 0) = z := by
      have clear : lower (Footprint.singleton 0) = zero := by
        funext i; simp [lower,Footprint.singleton,zero]
      funext i; simp [extendBy,clear,m.empty,zero,Footprint.singleton]
    change Uses u ((extendBy m z .one).map (Footprint.singleton 0))
    rw [same]; exact used

private theorem older {m gs i u} (q : Grade) (z : Counts) (h : Moves m (lookup gs i) u) :
    Moves (extendBy m z q) (lookup (q::gs) (i+1)) u := by
  intro x read bounded
  obtain ⟨y,ok,rfl⟩ := unshift_lookup read
  have same : (extendBy m z q).map ((extend q).map y) = m.map y := by
    cases q <;> try rfl
    have tail : lower (Core.cons 0 y) = y := rfl
    funext j; simp [extendBy,extend,tail,Core.cons]
  rw [same] at bounded ⊢
  exact h ok bounded

private theorem allSlots {q u z} (used : Uses (arg q u) z) (m : Action) (n : Nat) :
    (extendBy m z q).map (full (n + if q = .one then 1 else 0)) =
      merge (m.map (full n)) z := by
  cases q with
  | one =>
    have tail : lower (full (n+1)) = full n := by
      funext i; simp [lower,full,units,List.replicate_succ]
    funext i
    simp [extendBy,tail,merge,show full (n+1) 0 = 1 by simp [full,units]]
  | zero | many => cases used; funext i; simp [extendBy,merge,zero]

-- Reverse the grades and flows together. Every positional read has
-- precisely the action of that argument, even for duplicate terms.
def MapsUses (m : Action) (us : List (Grade × Flow)) :=
  ∀ (i : Nat) q u, us[i]? = some (q,u) →
    Moves m (lookup (us.map Prod.fst) i) u

theorem operand_action {us : List (Grade × Flow)} {z : Counts}
    (paid : Uses (charge .skip us) z) :
    ∃ m, MapsUses m us.reverse ∧ m.map (full ((us.map Prod.fst).count Grade.one)) = z := by
  generalize h : us.reverse = vs
  have eq : us = vs.reverse := by rw [←h,List.reverse_reverse]
  subst us
  clear h
  induction vs generalizing z with
  | nil =>
    cases paid
    exact ⟨⟨fun _ => zero,rfl,by intros; rfl⟩,by simp [MapsUses],rfl⟩
  | cons p vs ih =>
    obtain ⟨q,u⟩ := p
    rw [List.reverse_cons] at paid
    have e : charge .skip (vs.reverse ++ [(q,u)]) =
        .seq (charge .skip vs.reverse) (arg q u) := by simp [charge]
    rw [e] at paid
    cases paid with
    | @seq _ y _ z before current _ =>
      obtain ⟨m,maps,all⟩ := ih before
      refine ⟨extendBy m z q,?_,?_⟩
      · rintro (_|i) r v hit
        · cases hit; exact newest current _
        · exact older _ _ (maps i _ _ hit)
      · rw [List.reverse_cons,List.map_append,List.count_append]
        simpa only [List.map_cons,List.map_nil,List.count_cons,List.count_nil,
          Nat.zero_add,beq_iff_eq,all] using allSlots current m ((vs.reverse.map Prod.fst).count .one)

#print axioms operand_action
end No.EventText.Subject.Replay
