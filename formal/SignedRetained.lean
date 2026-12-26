import SignedText
import CompareWidths

/- The verifier's signed source fixes the plan before comparison lowering.
   Transfer its upper bounds to the existing ring, without changing either
   signed opening format or trusting the producer to supply widths. -/
namespace No.SignedRetained
open Record SignedText

abbrev original (d : Problem) := SignedPlan.compile d.plan

def profile (d : Problem) : RetainedRecord.Profile d.ring :=
  CompareWidths.profile (original d)

def encode (d : Problem) (xs : List Nat) :=
  RetainedRecord.encodeFor d.ring (profile d).allow (profile d).bytes (values xs)

-- Accept the same full or compact record as the signed linker. Preserve
-- the full assignment for the checked handoff to the ring compiler.
def pack (d : Problem) (ring record : String) : Option (List Nat × Encoding.Bytes) := do
  guard (TextRecord.decodePlan ring = some d.ring)
  let full ← Boundary.record d.ring record
  let xs ← prepare d.ring full
  guard (d.ring.gates.all (test (values xs)))
  return (full,encode d xs)

-- Only replay and the residual equations together justify recovery.
def replay (d : Problem) (b : Encoding.Bytes) : Option (List Nat × Array Int) := do
  let (full,xs) ← RetainedRecord.reconstructWith d.ring (profile d) b
  guard ((AffinePartition.residuals d.ring (profile d).allow).all (test (values xs)))
  return (full,← recover d full)

variable {width source ring record : String} {d : Problem} {full : List Nat}
  {a : Array Int} {b : Encoding.Bytes}

theorem valid (h : problem width source = some d) : RetainedRecord.Valid (original d) := by
  obtain ⟨lo,hi,step,lits,_⟩ := RetainedRecord.valid (problem_ok h).2.2
  refine ⟨lo,hi,step,?_,SignedPlan.scope d.wellFormed⟩
  intro s hs
  exact lits s (List.mem_append_left _ hs)

-- The intermediate assignment includes the signed arithmetic scratch,
-- but none of the comparison witnesses. Its length is public.
def middle (d : Problem) (full : List Nat) :=
  full.take ((original d).slots.count none)

theorem middle_exact (h : check d.ring full = true) :
    SignedPlan.expand d.plan (full.take (d.plan.slots.count none)) = some (middle d full) ∧
      Compare.expand (original d) (middle d full) = some full := by
  have expanded := Compare.recover_expansion (SignedPlan.scope d.wellFormed)
    (Nat.mul_pos (by decide) d.wellFormed.1) h
  obtain ⟨_,_,_,ok,_⟩ := Compare.expand_iff.mp expanded
  have first := (SignedPlan.recover d.wellFormed).mp ok
  have enough : d.plan.slots.count none ≤ (original d).slots.count none := by
    simp only [original,SignedPlan.compile,List.count_append]
    omega
  rw [List.take_take,Nat.min_eq_left enough] at first
  exact ⟨first,expanded⟩

theorem replay_iff (h : problem width source = some d) :
    replay d b = some (full,a) ↔
      build d a = some full ∧ ∃ xs, prepare d.ring full = some xs ∧ encode d xs = b := by
  simp [replay,Option.bind_eq_some_iff,guard,test_iff]
  constructor
  · rintro ⟨_,xs,read,tested,back,rfl⟩
    obtain ⟨_,ready,enc,_⟩ := RetainedRecord.priorWith read
    exact ⟨build_iff.mpr ⟨(RetainedRecord.residualWith read).2.mpr tested,back⟩,_,ready,enc⟩
  · rintro ⟨yes,xs,ready,rfl⟩
    obtain ⟨ok,back⟩ := build_iff.mp yes
    have read := CompareWidths.roundtrip (valid h) ready ok
    exact ⟨full,xs,read,(RetainedRecord.residualWith read).2.mp ok,back,rfl⟩

private theorem packed :
    pack d ring record = some (full,b) ↔
      TextRecord.decodePlan ring = some d.ring ∧ Boundary.record d.ring record = some full ∧
      check d.ring full = true ∧ ∃ xs, prepare d.ring full = some xs ∧ encode d xs = b := by
  simp [pack,Option.bind_eq_some_iff,guard]
  intro _
  constructor
  · rintro ⟨_,input,xs,ready,yes,rfl,rfl⟩
    exact ⟨input,by simpa [check,ready] using yes,_,ready,rfl⟩
  · rintro ⟨input,yes,xs,ready,rfl⟩
    exact ⟨_,input,_,ready,by simpa [check,ready] using yes,rfl,rfl⟩

-- An accepted opening always has a unique signed readback, including
-- any hidden operands of a computed query.
theorem pack_iff (h : problem width source = some d) :
    pack d ring record = some (full,b) ↔
      Boundary.record d.ring record = some full ∧
      ∃ a, SignedText.link width source ring record = some (d,a) ∧
        replay d b = some (full,a) := by
  rw [packed]
  constructor
  · rintro ⟨plan,input,yes,bytes⟩
    obtain ⟨a,_,made⟩ := SignedText.roundtrip yes
    exact ⟨input,a,link_build_iff.mpr ⟨h,plan,_,input,made⟩,(replay_iff h).mpr ⟨made,bytes⟩⟩
  · rintro ⟨input,a,linked,replayed⟩
    obtain ⟨made,bytes⟩ := (replay_iff h).mp replayed
    exact ⟨(link_build_iff.mp linked).2.1,input,(build_iff.mp made).1,bytes⟩

theorem link_iff (h : problem width source = some d) :
    SignedText.link width source ring record = some (d,a) ↔
      ∃ full b, pack d ring record = some (full,b) ∧ replay d b = some (full,a) := by
  constructor
  · intro linked
    obtain ⟨_,_,full,input,made⟩ := link_build_iff.mp linked
    obtain ⟨xs,bind,fit,_⟩ := check_iff.mp (build_iff.mp made).1
    have read := (replay_iff h (b:=encode d xs)).mpr ⟨made,xs,prepare_iff.mpr ⟨bind,fit⟩,rfl⟩
    exact ⟨_,_,(pack_iff h).mpr ⟨input,a,linked,read⟩,read⟩
  · rintro ⟨full,b,sent,read⟩
    obtain ⟨plan,input,_⟩ := packed.mp sent
    exact link_build_iff.mpr ⟨h,plan,full,input,((replay_iff h).mp read).1⟩

theorem application_iff (h : problem width source = some d) :
    (∃ full b, replay d b = some (full,a)) ↔
      d.call.Realizes a ∧ Fits d.plan.k d.query a := by
  rw [← SignedText.application_iff h,Option.isSome_iff_exists]
  constructor
  · rintro ⟨full,_,read⟩
    exact ⟨full,((replay_iff h).mp read).1⟩
  · rintro ⟨full,made⟩
    obtain ⟨xs,bind,fit,_⟩ := check_iff.mp (build_iff.mp made).1
    exact ⟨_,_,(replay_iff h).mpr ⟨made,xs,prepare_iff.mpr ⟨bind,fit⟩,rfl⟩⟩

#print axioms pack_iff
#print axioms link_iff
#print axioms application_iff
#print axioms replay_iff
#print axioms middle_exact
end No.SignedRetained
