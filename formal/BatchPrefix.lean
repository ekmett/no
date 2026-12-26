import BatchAdaptive

/- Extending the list of supplied releases leaves the already-issued
   native queries and replies in their original order. -/
namespace No.BatchAdaptive
open Encoding (Bytes)
open NativeFri (Suite)
open NativeCalls (Program Agrees)

variable {A : Type}

theorem «prefix» (h : Suite) (k : Observer A)
    {past all : List (Option Bytes)} (le : past <+: all) :
    ((compile k past).run h).1 <+: ((compile k all).run h).1 := by
  induction k generalizing past all with
  | stop => exact List.prefix_refl _
  | ask q next ih =>
    simp only [compile,Program.run,Program.run_bind,List.append_nil]
    exact List.cons_prefix_cons.mpr ⟨rfl,ih _ le⟩
  | attempt next ih =>
    obtain ⟨extra,rfl⟩ := le
    cases past with
    | nil => exact List.nil_prefix
    | cons f past =>
      simp only [List.cons_append,compile,Program.run_bind,Program.run,List.append_nil]
      exact ih f (List.prefix_append ..)

theorem prefix_replay (h : Suite) (k : Observer A)
    {past all : List (Option Bytes)} (le : past <+: all) {other : Suite}
    (same : Agrees other ((compile k all).run h).1) :
    (compile k past).run other = (compile k past).run h :=
  Program.replay _ fun e mem => same e ((«prefix» h k le).subset mem)

#print axioms «prefix»
#print axioms prefix_replay
end No.BatchAdaptive
