import LFRelativeSound
import LFRelativeSorted

/- A separate semantic corollary for sorted inputs. The verifier is
   unchanged. Terms, type arguments and grades are recovered from the
   same source and graph in both checks. -/
namespace No.LFRelative
open EventText.Subject (Graph)
open Usage (Flow)
set_option autoImplicit false
variable {src dag : String} {s : Source} {g : Graph} {u : Flow}

theorem Certificate.holds (cert : Certificate src dag s g u)
    (covered : sorted s.signature s.goal g.term)
    (M : Model) (valid : Valid M s.decls) : Holds M [] s.goal :=
  sorted_sound rfl rfl (initial s M valid cert.closed) cert.checked covered

private theorem identified (checked : verify src dag = true)
    (parsed : parse src = some s) (graph : read s dag = some g) :
    ∃ u, Certificate src dag s g u := by
  obtain ⟨s',g',u,cert⟩ := sound checked
  obtain rfl := Option.some.inj ((parse_iff.mpr cert.parsed).symm.trans parsed)
  obtain rfl := Option.some.inj (cert.decoded.symm.trans graph)
  exact ⟨u,cert⟩

theorem meaning (checked : verify src dag = true)
    (parsed : parse src = some s) (graph : read s dag = some g)
    (covered : sorted s.signature s.goal g.term)
    (M : Model) (valid : Valid M s.decls) : Holds M [] s.goal :=
  (identified checked parsed graph).choose_spec.holds covered M valid

/-- A decidable premise for the semantic theorem, after metered checking. -/
def verifySorted (src dag : String) : Bool :=
  verify src dag && ((parse src).any fun s =>
    (read s dag).any fun g => sorted s.signature s.goal g.term)

theorem relative (ok : verifySorted src dag) :
    ∃ s g u, Certificate src dag s g u ∧ sorted s.signature s.goal g.term ∧
      ∀ M, Valid M s.decls → Holds M [] s.goal := by
  obtain ⟨checked,covered⟩ := Bool.and_eq_true_iff.mp ok
  cases parsed : parse src with
  | none => rw [parsed] at covered; contradiction
  | some s =>
    rw [parsed,Option.any] at covered
    cases graph : read s dag with
    | none => rw [graph] at covered; contradiction
    | some g =>
      rw [graph,Option.any] at covered
      obtain ⟨u,cert⟩ := identified checked parsed graph
      exact ⟨s,g,u,cert,covered,cert.holds covered⟩

/-- A countermodel excludes a sorted proof even if the source has
    arbitrarily many assumptions. No model existence principle is needed. -/
theorem countermodel (parsed : parse src = some s)
    (M : Model) (valid : Valid M s.decls) (refuted : ¬ Holds M [] s.goal) (dag : String) :
    verifySorted src dag = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨_,_,_,cert,_,claim⟩ := relative hit
  cases Option.some.inj ((parse_iff.mpr cert.parsed).symm.trans parsed)
  exact refuted (claim M valid)

theorem no_empty_void (parsed : parse src = some s)
    (empty : s.decls = []) (goal : s.goal = voidTy) (dag : String) :
    verifySorted src dag = false := by
  let M : Model := ⟨fun _ => Empty,fun _ _ => .other,fun _ _ _ => False⟩
  exact countermodel parsed M (by simp [Valid,empty]) (goal.symm ▸ no_void M []) dag

#print axioms Certificate.holds
#print axioms meaning
#print axioms relative
#print axioms countermodel
#print axioms no_empty_void
end No.LFRelative
