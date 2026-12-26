import SignedRetained

/- The public plan keeps the signed arithmetic scratch and comparisons.
   The Gold prover lowers those comparisons once, after parsing this plan.
   The source width is fixed independently of the wider natural slots. -/
namespace No.SignedAir
open SignedText SignedRetained

structure Agrees (width source planText : String) (d : Problem) : Prop where
  parsed : problem width source = some d
  canonical : planText = Compare.render (original d)
  decoded : TextRecord.decodePlan planText = some (original d)

def planText (width source : String) : Option String := do
  let d ← problem width source
  let text := Compare.render (original d)
  guard (TextRecord.decodePlan text = some (original d))
  return text

def read (width source planText : String) : Option Problem := do
  let d ← problem width source
  guard (planText = Compare.render (original d))
  guard (TextRecord.decodePlan planText = some (original d))
  return d

-- Publication uses the same plan as exact replay, but requires at
-- least one displayed argument marked by the source.
def readMarked (width source planText : String) : Option Problem := do
  let d ← read width source planText
  guard (d.call.publicPositions ≠ [])
  return d

variable {width source planText : String} {d : Problem} {xs : List Nat}

theorem read_iff : read width source planText = some d ↔ Agrees width source planText d := by
  simp [read,guard,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,p,t,h,rfl⟩
    exact ⟨p,t,h⟩
  · exact fun a => ⟨_,a.parsed,a.canonical,a.decoded,rfl⟩

theorem readMarked_iff :
    readMarked width source planText = some d ↔
      Agrees width source planText d ∧ d.call.publicPositions ≠ [] := by
  simp [readMarked,guard,Option.bind_eq_some_iff,read_iff]

theorem Agrees.shape (a : Agrees width source planText d) :
    Application.parse source = some d.call ∧ TextRecord.number width = some d.plan.width ∧
      (original d).width = 2 * d.plan.width ∧ SignedAir.planText width source = some planText := by
  obtain ⟨parsed,bits,_⟩ := problem_ok a.parsed
  refine ⟨parsed,bits,rfl,?_⟩
  simp [SignedAir.planText,a.parsed,← a.canonical,a.decoded,guard]

def Satisfied (d : Problem) : Prop :=
  ∃ a, d.call.Realizes a ∧ Fits d.plan.k d.query a

-- Expansion appends comparison witnesses after the signed input prefix.
theorem recover_middle (d : Problem) (full : List Nat) :
    recover d (middle d full) = recover d full := by
  have enough : d.plan.slots.count none ≤ (original d).slots.count none := by
    simp only [original,SignedPlan.compile,List.count_append]
    omega
  simp only [recover,middle,List.take_take,Nat.min_eq_left enough]

-- The same signed builder feeds both record formats. Removing the
-- comparison suffix preserves the checked tuple and all private inputs.
theorem built {a full} (ok : build d a = some full) :
    Record.check (original d) (middle d full) = true ∧ recover d (middle d full) = some a := by
  obtain ⟨yes,found⟩ := build_iff.mp ok
  obtain ⟨_,_,_,valid,_⟩ := Compare.expand_iff.mp (middle_exact yes).2
  exact ⟨valid,(recover_middle d full).trans found⟩

theorem readback (parsed : problem width source = some d)
    (checked : Record.check (original d) xs = true) :
    ∃ a, recover d xs = some a ∧ d.call.Realizes a ∧ Fits d.plan.k d.query a := by
  obtain ⟨ws,binding,range,_⟩ := Record.check_iff.mp checked
  have ready := Record.prepare_iff.mpr ⟨binding,range⟩
  have pos : 0 < (original d).width := Nat.mul_pos (by decide) d.wellFormed.1
  let full := xs ++ Compare.witness (Record.values ws) (original d).gates
  have pass : Record.check d.ring full = true :=
    (Compare.compile_iff ready pos _).mpr ⟨checked,rfl⟩
  have taken : middle d full = xs := by
    rw [middle,← Compare.count binding]
    exact List.take_left
  obtain ⟨a,found,built⟩ := roundtrip pass
  rw [← recover_middle,taken] at found
  exact ⟨a,found,(SignedText.application_iff parsed a).mp (Option.isSome_iff_exists.mpr ⟨_,built⟩)⟩

theorem Agrees.exact (a : Agrees width source planText d) :
    Satisfied d ↔ ∃ xs, Record.check (original d) xs = true := by
  constructor
  · rintro ⟨ans,sat⟩
    obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ((SignedText.application_iff a.parsed ans).mpr sat)
    exact ⟨_,(built ok).1⟩
  · rintro ⟨inputs,yes⟩
    obtain ⟨ans,_,sat⟩ := readback a.parsed yes
    exact ⟨ans,sat⟩

#print axioms read_iff
#print axioms readMarked_iff
#print axioms Agrees.shape
#print axioms built
#print axioms readback
#print axioms Agrees.exact
end No.SignedAir
