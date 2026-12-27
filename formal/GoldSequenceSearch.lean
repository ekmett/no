import ChoiceSearchCost
import GoldSequenceSound

/- Search over the published rows. The allowance variant below retains
   only the success case of the actual solver. It is used in proofs,
   never to select a different budget for the command line. -/
namespace No.LFSequencePlan.Target
set_option autoImplicit false
variable {source path : String} (t : Target source path)
    {fuel work : Nat} {js ws : List Nat}

def solveAt (fuel : Nat) : Option (List Nat) :=
  match ChoiceRelation.search t.problem.sizes t.problem.tests fuel with
  | .found js _ => t.block.encode js
  | _ => none

theorem solveAt_default : t.solveAt 1000000 = t.solve.toOption := by
  unfold solveAt solve
  cases ChoiceRelation.search t.problem.sizes t.problem.tests with
  | found positions _ => dsimp only; cases t.block.encode positions <;> rfl
  | _ => rfl

theorem preflight : ChoiceRelation.preflight t.problem.sizes t.problem.tests := by
  obtain ⟨ok,room,_⟩ := ChoiceRelation.built t.built
  exact ChoiceRelation.room_preflight ok room

-- Even auxiliary digits are recovered from the same checked record.
theorem encoded {valid : ChoiceRelation.Valid t.problem.sizes t.problem.tests js}
    (found : ChoiceRelation.search t.problem.sizes t.problem.tests fuel = .found js valid) :
    ∃ words cells, t.solveAt fuel = some words ∧
      Record.prepare t.tape words = some cells ∧ Record.check t.tape words = true ∧
      t.block.decode (Record.values cells) = js := by
  obtain ⟨words,hit⟩ := Option.isSome_iff_exists.mp ((ChoiceRelation.encode_iff t.built).mpr valid)
  obtain ⟨cells,read⟩ := t.exact_record.mp hit
  exact ⟨words,cells,by simp [solveAt,found,hit],read⟩

-- Reading back the terms and goals returned by search recovers
-- the exact full vector, even when several operands share a type.
theorem found_opening {valid : ChoiceRelation.Valid t.problem.sizes t.problem.tests js}
    (found : ChoiceRelation.search t.problem.sizes t.problem.tests fuel = .found js valid) :
    ∃ words gs ts, t.solveAt fuel = some words ∧ t.decodePair words = some (gs,ts) ∧
      t.problem.index gs ts = some js ∧ Answers t.s t.problem.start ts gs := by
  obtain ⟨words,cells,hit,ready,_,same⟩ := t.encoded found
  obtain ⟨gs,ts,opened,index,typed⟩ := t.problem.decoded valid
  exact ⟨words,gs,ts,hit,by simp [decodePair,ready,same,opened],index,typed⟩

theorem solveAt_answers (ok : t.solveAt fuel = some ws) :
    Record.check t.tape ws = true ∧ ∃ ts gs,
      t.decode ws = some ts ∧ t.actuals ws = some gs ∧ Answers t.s t.problem.start ts gs := by
  unfold solveAt at ok
  split at ok <;> try contradiction
  have pass := (t.exact_record.mp ok).choose_spec.2.1
  exact ⟨pass,t.answers pass⟩

private theorem record_choices :
    (∃ words, Record.check t.tape words = true) ↔
      ∃ js, ChoiceRelation.Valid t.problem.sizes t.problem.tests js := by
  rw [← ChoiceRelation.satisfiable_iff t.built,t.layout]
  exact exists_congr fun _ => ChoiceRelation.framed_iff t.built
    (LFRelative.Tagged.frame_bound 13 (by decide) t.sourceSize path)

private theorem found_iff :
    (∃ words, t.solveAt fuel = some words) ↔
      ∃ js proof, ChoiceRelation.search t.problem.sizes t.problem.tests fuel = .found js proof := by
  constructor
  · rintro ⟨words,ok⟩
    unfold solveAt at ok
    split at ok <;> try contradiction
    exact ⟨_,_,by assumption⟩
  · rintro ⟨_,_,found⟩
    obtain ⟨_,_,encoded,_⟩ := t.encoded found
    exact ⟨_,encoded⟩

-- Project away operand choices only for existence. Readback and
-- graph linkage keep the complete vector and the original arguments.
theorem represented_iff :
    (∃ words, Record.check t.tape words = true) ↔
      ∃ js, t.problem.tier.Valid (Label.base t.problem.start) (factors t.problem.rows) js := by
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,valid,_⟩ := t.received ok
    exact ⟨_,t.problem.selected valid⟩
  · rintro ⟨_,valid⟩
    obtain ⟨ws,ok,_⟩ := t.completeAt valid
    exact ⟨ws,ok⟩

theorem solve_iff
    (finished : ChoiceRelation.search t.problem.sizes t.problem.tests ≠ .exhausted) :
    (∃ words, t.solve = .ok words) ↔ ∃ words, Record.check t.tape words = true := by
  have found := (t.found_iff (fuel:=1000000)).trans
    ((ChoiceRelation.search_complete t.preflight finished).trans t.record_choices.symm)
  rw [t.solveAt_default] at found
  rw [← found]
  cases t.solve <;> simp [Except.toOption]

theorem solveAt_funded
    (paid : ChoiceRelation.allowance t.problem.sizes t.problem.tests work)
    (room : ChoiceRelation.initialCost t.problem.sizes t.problem.tests + work ≤ fuel) :
    ChoiceRelation.search t.problem.sizes t.problem.tests fuel ≠ .exhausted ∧
    ((∃ words, t.solveAt fuel = some words) ↔ ∃ words, Record.check t.tape words = true) := by
  obtain ⟨done,_,same⟩ := ChoiceRelation.search_funded t.preflight paid room
  exact ⟨done,t.found_iff.trans (same.trans t.record_choices.symm)⟩

theorem solveAt_total :
    ∃ bound, ∀ fuel ≥ bound,
      ChoiceRelation.search t.problem.sizes t.problem.tests fuel ≠ .exhausted ∧
      ((∃ words, t.solveAt fuel = some words) ↔ ∃ words, Record.check t.tape words = true) := by
  obtain ⟨bound,total⟩ := ChoiceRelation.search_total t.preflight
  refine ⟨bound,fun fuel room => ?_⟩
  obtain ⟨done,_,same⟩ := total fuel room
  exact ⟨done,t.found_iff.trans (same.trans t.record_choices.symm)⟩

#print axioms solveAt_default
#print axioms encoded
#print axioms found_opening
#print axioms solveAt_answers
#print axioms represented_iff
#print axioms solve_iff
#print axioms solveAt_funded
#print axioms solveAt_total
end No.LFSequencePlan.Target

namespace No.GoldSpineDispatch.Sequence
set_option autoImplicit false

-- This is a graph-free job preparation result. Running the job also
-- needs a successful sampler, which is not a premise of preparation.
theorem search_complete {source path : String} {input : ByteArray}
    (t : LFSequencePlan.Target source path) (raw : GoldSpine.decode input = some source)
    (finished : ChoiceRelation.search t.problem.sizes t.problem.tests ≠ .exhausted)
    (hash : NativeFri.Suite) (mode : GoldProtocol.Mode) :
    (∃ job, (choose (.file path input)).writer hash mode none = .ok job) ↔ Feasible t :=
  (search_ready t raw hash mode).trans (t.solve_iff finished)

#print axioms search_complete
end No.GoldSpineDispatch.Sequence
