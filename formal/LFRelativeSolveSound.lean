import LFRelativeSolve
import LFRelativeTapeSound
import LFExactDispatchSound

namespace No.LFRelative.ExactCover
set_option autoImplicit false

theorem Result.encoded {out : Result} {block : Select.Tape} {ws : List Nat} :
    out.encode block = .ok ws ↔
      ∃ p, out = .found p ∧ block.encode p = some ws := by
  cases out with
  | absent | exhausted => simp [encode]
  | found p => cases enc : block.encode p <;> simp [encode,enc]

theorem Dispatch.failed {n fuel : Nat} {layout : Select.Layout} {block : Select.Tape}
    {why : SolveFailure} (built : Select.build n layout = some block) :
    (Dispatch.solve n layout fuel).encode block = .error why ↔
      Dispatch.solve n layout fuel =
        match why with | .absent => .absent | .exhausted => .exhausted := by
  cases search : Dispatch.solve n layout fuel with
  | found p =>
    obtain ⟨_,_,encoded,_⟩ := Select.complete built (Dispatch.sound search)
    cases why <;> simp [Result.encode,encoded]
  | absent | exhausted => cases why <;> simp [Result.encode]

#print axioms Result.encoded
#print axioms Dispatch.failed
end No.LFRelative.ExactCover

/- The returned words replay the exact selected application. Absence
   concerns this compiled family only. Exhaustion makes no such claim. -/
namespace No.LFRelative.Target
set_option autoImplicit false
open Select (Pick)

variable {source path : String} (t : Target source path)
    {fuel : Nat} {p : Pick} {words : List Nat}

structure Chosen (t : Target source path) (p : Pick) (words : List Nat) : Prop where
  valid : Select.Valid t.s.linear (layout t.bs) p
  encoded : t.block.encode p = some words
  checked : Record.check t.tape words = true
  replay : ∃ cells, Record.prepare t.block.plan words = some cells ∧
    t.block.decode (Record.values cells) = p
  caller : ∃ e, instantiatePick t.s t.bs p = some e ∧ t.read words = some e ∧ Solution t e

theorem found (hit : ExactCover.Dispatch.solve t.s.linear (layout t.bs) fuel = .found p) :
    ∃ ws, t.solve fuel = .ok ws ∧ Chosen t p ws := by
  have valid := ExactCover.Dispatch.sound hit
  obtain ⟨ws,cells,encode,ready,checked,decode⟩ := Select.complete t.built valid
  obtain ⟨e,term,solution⟩ := t.realize valid
  exact ⟨ws,ExactCover.Result.encoded.mpr ⟨p,hit,encode⟩,valid,encode,t.checked.mpr checked,
    ⟨cells,ready,decode⟩,⟨e,term,by simp [read,ready,decode,term],solution⟩⟩

theorem chosen (hit : t.solve fuel = .ok words) :
    ∃ p, ExactCover.Dispatch.solve t.s.linear (layout t.bs) fuel = .found p ∧ Chosen t p words := by
  obtain ⟨p,found,_⟩ := ExactCover.Result.encoded.mp hit
  obtain ⟨_,solved,valid⟩ := t.found found
  cases Except.ok.inj (solved.symm.trans hit)
  exact ⟨p,found,valid⟩

theorem solved (hit : t.solve fuel = .ok words) : Record.check t.tape words = true := by
  obtain ⟨_,_,ok⟩ := t.chosen hit
  exact ok.checked

-- An encoding failure cannot turn a found witness into exhaustion.
theorem failed_iff {why : SolveFailure} :
    t.solve fuel = .error why ↔
      ExactCover.Dispatch.solve t.s.linear (layout t.bs) fuel =
        match why with | .absent => .absent | .exhausted => .exhausted :=
  ExactCover.Dispatch.failed t.built

theorem absent (hit : t.solve fuel = .error .absent) :
    ¬ ∃ ws, Record.check t.tape ws = true := by
  have no := ExactCover.Dispatch.absent (show ExactCover.Dispatch.solve t.s.linear (layout t.bs) fuel = .absent
    from t.failed_iff.mp hit)
  intro yes
  obtain ⟨_,sol⟩ := t.represented.mp yes
  obtain ⟨q,valid,_⟩ := sol.picked
  exact no ⟨q,valid⟩

-- This excludes only graph openings of this target. An LF graph for
-- an application outside the compiled catalog may still verify.
theorem no_graph (hit : t.solve fuel = .error .absent) (dag : String) :
    t.record dag = none := by
  cases out : t.record dag with
  | none => rfl
  | some text =>
    obtain ⟨xs,_,ok⟩ := t.produced out
    exact (t.absent hit ⟨xs,ok⟩).elim

theorem exhausted_iff : t.solve fuel = .error .exhausted ↔
    ExactCover.Dispatch.solve t.s.linear (layout t.bs) fuel = .exhausted :=
  t.failed_iff

-- Only a completed search decides existence within the compiled fragment.
theorem decided (done : t.solve fuel ≠ .error .exhausted) :
    (∃ ws, t.solve fuel = .ok ws) ↔ ∃ term, Solution t term := by
  constructor
  · rintro ⟨_,ok⟩
    exact t.sound (t.solved ok)
  · intro yes
    cases found : t.solve fuel with
    | ok ws => exact ⟨ws,rfl⟩
    | error reason =>
      cases reason with
      | absent => exact (t.absent found (t.represented.mpr yes)).elim
      | exhausted => exact (done found).elim

theorem printed (hit : t.solve fuel = .ok words) :
    Boundary.record t.tape (GoldValues.render words) = some words ∧
    GoldWriterInput.parse t.text.toUTF8 (GoldValues.encode words) = .ok (t.text,words) :=
  GoldValues.printed t.decoded (t.solved hit)

theorem solved_link (hit : t.solve fuel = .ok words) :
    t.link t.text (GoldValues.render words) none = true := by
  simp [link,(t.printed hit).1,t.solved hit]

-- Another accepted graph must still encode this particular term.
theorem solved_graph (hit : t.solve fuel = .ok words) (dag : String) :
    t.link t.text (GoldValues.render words) (some dag) = true ↔
      verify t.code dag = true ∧
        ∃ g, LFRelative.read t.s dag = some g ∧ t.read words = some g.term := by
  rw [t.attributed]
  simp [(t.printed hit).1,t.solved hit]

-- Each of two candidate arguments covers a different linear input.
-- One live port cannot consume both. With two live ports the exact
-- assignment must read back as a checked caller.
#guard Id.run do
  let src := fun ty => "idx : type\np : idx -> type\nq : idx -> type\ncall : (0 i : idx) -> " ++
    ty ++ "\n%synth go : (0 i : idx) -> p i -o p i -o q i"
  let some short := target (src "p i -o q i") "" | return false
  let some pair := target (src "p i -o p i -o q i") "" | return false
  let .error .exhausted := short.solve 0 | return false
  let .error .absent := short.solve | return false
  let .error .exhausted := pair.solve 0 | return false
  let .ok words := pair.solve | return false
  return pair.link pair.text (GoldValues.render words) none && (pair.read words).isSome

#print axioms found
#print axioms chosen
#print axioms solved
#print axioms failed_iff
#print axioms absent
#print axioms no_graph
#print axioms exhausted_iff
#print axioms decided
#print axioms printed
#print axioms solved_link
#print axioms solved_graph
end No.LFRelative.Target
