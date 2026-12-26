import GoldTyped

/- Price one complete stream group. An early weight stream has 177
   coordinates. A path stream has one jointly sampled answer. -/
namespace No.GoldAgenda
open LinkedRetry

def Draw.bad {p : Parameters} : Draw p → Prop
  | .issued _ q a => q.bad a

theorem clean {p : Parameters} {xs : List (Draw p)} (all : ∀ a ∈ xs, ¬a.bad) :
    Safe (GoldJournal.entries xs) := by
  induction xs with
  | nil => simp [Safe,GoldJournal.entries]
  | cons d xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    cases d
    rw [GoldJournal.entries]
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

#print axioms clean
end No.GoldAgenda
