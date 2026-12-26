import LFRelative
import LFRelativeAgenda

/- The agenda is a proposal only. The original syntactic tests decide
   whether to report absence. Failure to certify leaves the case open. -/
namespace No.LFRelative.Horn
set_option autoImplicit false

def refute (s : Source) : Bool :=
  (propose s.decls.length (rules s) allowance).any fun xs =>
    validate s (fun i => xs[i]?.getD true)

theorem certified {s : Source} (ok : refute s) :
    ∃ mark : Nat → Bool, (∀ d ∈ s.decls, Absence.safeType mark d.ty) ∧
      Absence.forbidden mark s.goal := by
  rw [refute,Option.any_eq_true] at ok
  obtain ⟨xs,_,hit⟩ := ok
  exact ⟨_,List.all_eq_true.mp (Bool.and_eq_true_iff.mp hit).1,(Bool.and_eq_true_iff.mp hit).2⟩

#print axioms refute
#print axioms certified
end No.LFRelative.Horn
