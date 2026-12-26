import ClassShape
import CaseModel

/- At a single-constructor class family, the predicate indexed by the
   carrier yields exactly the payload held by its constructor. -/
namespace No.EventText.Classes
open Index IndexEvents IndexPositive

private theorem unpack {W : World} {ds d key name ctor fields}
    (ok : Realizes W ds) (mem : d ∈ ds)
    (single : d.ctors = [(name, ctor)]) (id : 3*key+1 = d.family.id)
    (read : readTy [] ctor = some (.allTy (.arr .one fields (.family key (.ty (.tvar 0) .nil)))))
    (ρ δ μ) : holds (atoms W) (families W) ρ
      (.allTy (.arr .one (.family key (.ty (.tvar 0) .nil)) fields)) δ μ := by
  intro P evidence
  change W (3*key+1) [.inr P] at evidence
  rw [id] at evidence
  obtain ⟨i,_,_,_,_,_,_,row,decoded,provided⟩ := (ok.image mem _).mp evidence
  rw [single] at row
  cases i with
  | succ => simp at row
  | zero =>
    simp at row
    obtain ⟨rfl,rfl⟩ := row
    rw [read] at decoded
    cases decoded
    obtain ⟨Q,payload,_,eq⟩ := rebase read provided ρ δ μ
    change [Sum.inr Q] = [Sum.inr (α:=Nat) P] at eq
    cases eq
    exact payload

theorem unpack_meaning {h g s d j a} (built : IndexEvents.model h g = some s)
    (slot : s.globals[j]? = some a) (checked : validUnpack h d j)
    (v R ρ δ μ) : Meaning h v R ρ a δ μ := by
  unfold validUnpack at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  rename_i one item _ fields key decoded
  rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
  obtain ⟨⟨_,read⟩,e,mem,align⟩ := checked
  obtain ⟨_,same,_,id⟩ := of_decide_eq_true align
  obtain ⟨_,found,here⟩ := CaseFlow.mixed_read built item
  obtain rfl := Option.some.inj (found.symm.trans read)
  rw [Option.some.inj (slot.symm.trans here)]
  exact (normal_ok _ _ _ _ _ μ).mpr
    (unpack (realizes h.history (initial v R)) mem (same.trans one) id decoded ρ δ μ)

#print axioms unpack_meaning

end No.EventText.Classes
