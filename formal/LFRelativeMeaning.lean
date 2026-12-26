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

theorem Certificate.holdsWith {m : Track} (cert : Certificate src dag s g u)
    (covered : sortedWith m s.signature s.goal g.term)
    (M : Model) (valid : Valid M s.decls) (tracked : Actions m M s.decls) : Holds M [] s.goal :=
  sortedWith_sound rfl rfl (initial s M valid cert.closed)
    (tracked.initial cert.closed) cert.checked covered

theorem Certificate.holds (cert : Certificate src dag s g u)
    (covered : sorted s.signature s.goal g.term)
    (M : Model) (valid : Valid M s.decls) : Holds M [] s.goal :=
  cert.holdsWith covered M valid (Actions.none _ _)

private theorem identified (checked : verify src dag = true)
    (parsed : parse src = some s) (graph : read s dag = some g) :
    ∃ u, Certificate src dag s g u := by
  obtain ⟨s',g',u,cert⟩ := sound checked
  obtain rfl := Option.some.inj ((parse_iff.mpr cert.parsed).symm.trans parsed)
  obtain rfl := Option.some.inj (cert.decoded.symm.trans graph)
  exact ⟨u,cert⟩

theorem meaningWith {m : Track} (checked : verify src dag = true)
    (parsed : parse src = some s) (graph : read s dag = some g)
    (covered : sortedWith m s.signature s.goal g.term)
    (M : Model) (valid : Valid M s.decls) (actions : Actions m M s.decls) : Holds M [] s.goal :=
  (identified checked parsed graph).choose_spec.holdsWith covered M valid actions

theorem meaning (checked : verify src dag = true)
    (parsed : parse src = some s) (graph : read s dag = some g)
    (covered : sorted s.signature s.goal g.term)
    (M : Model) (valid : Valid M s.decls) : Holds M [] s.goal :=
  (identified checked parsed graph).choose_spec.holds covered M valid

/-- A decidable premise for the semantic theorem, after metered checking. -/
def verifyWith (m : Track) (src dag : String) : Bool :=
  verify src dag && ((parse src).any fun s =>
    (read s dag).any fun g => sortedWith m s.signature s.goal g.term)

theorem relativeWith {m : Track} (ok : verifyWith m src dag) :
    ∃ s g u, Certificate src dag s g u ∧ sortedWith m s.signature s.goal g.term ∧
      ∀ M, Valid M s.decls → Actions m M s.decls → Holds M [] s.goal := by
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
      exact ⟨s,g,u,cert,covered,cert.holdsWith covered⟩

abbrev verifySorted := verifyWith (fun _ => false)

theorem relative (ok : verifySorted src dag) :
    ∃ s g u, Certificate src dag s g u ∧ sorted s.signature s.goal g.term ∧
      ∀ M, Valid M s.decls → Holds M [] s.goal := by
  obtain ⟨s,g,u,cert,covered,claim⟩ := relativeWith ok
  exact ⟨s,g,u,cert,covered,fun M valid => claim M valid (Actions.none _ _)⟩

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

#print axioms Certificate.holdsWith
#print axioms meaningWith
#print axioms relativeWith
#print axioms Certificate.holds
#print axioms meaning
#print axioms relative
#print axioms countermodel
#print axioms no_empty_void
end No.LFRelative
