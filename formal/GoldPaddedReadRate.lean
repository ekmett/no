import GoldPaddedRate

/- Attach the public probe and the executable verifier to every tape.
   Refusal remains an observation. Both populations retain the order
   and multiplicity of the private tapes and the public tables. -/
namespace No.GoldPaddedRate
open Encoding (Bytes)
open NativeCalls (Entry Program)
open NativeWorld (Tape hashes)
open SingleRelease (Source Space)
open SimulationVerify (accepted after)
open Distance (count)

variable {P : Record.Plan} {s : Space P} {xs : List Nat} {A B : Type}
    (src : Source P) (fuel : src.fuel = 256)
    (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A)

private def view (xs : List Nat) (z : Tape × Bytes) :=
  let h := hashes z.1
  let emitted := GoldPaddedStream.replay (GoldPaddedStream.program h src xs) z.2
  GoldWriterRelease.observe before (after src probe) h (emitted.map Prod.fst)

include fuel in
private theorem verdict (xs : List Nat) (z : Tape × Bytes) :
    accepted (view src before probe xs z) = true ↔ Verified src xs z := by
  let h := hashes z.1
  let out := GoldPaddedStream.replay (GoldPaddedStream.program h src xs) z.2
  change ((after src probe (before.run h) (out.map Prod.fst)).value h).2 = true ↔
    ∃ proof rest, out = some (proof,rest) ∧ GoldCRTReader.verify h 256 .padded src.text proof = true
  rw [SimulationVerify.verdict src probe (NativeWorld.xof z.1),fuel]
  cases out with
  | none => simp
  | some pair => obtain ⟨proof,rest⟩ := pair; simp [h]

include fuel in
theorem count_eq (s : Space P) (xs : List Nat) :
    let issued := GoldWriterRelease.streamed src s before (after src probe) xs
    let all := population P s.suites
    issued.length = all.length ∧
      count issued (fun x => accepted x = true) = count all (Verified src xs) ∧
      count issued (fun x => accepted x = false) = count all (fun z => ¬Verified src xs z) := by
  intro issued all
  have order : issued = all.map (view src before probe xs) := by
    simp only [issued,GoldWriterRelease.streamed,all,population,view,
      List.map_flatMap,List.map_map,Function.comp_def]
  rw [order,List.length_map,Proximity.count_map,Proximity.count_map]
  simp only [verdict src fuel before probe,← Bool.not_eq_true,and_self]

theorem streamed (space : GoldLocal.Space s.support s.blocks)
    (shake : ∀ m : Bytes, m.length ≤ 8192 → (.shake,m) ∈ s.support)
    (src : Source P) (fuel : src.fuel = 256) (valid : Record.check P xs = true)
    (before : Program B) (probe : List Entry × B → RawPrivacy.Observer A) :
    let issued := GoldWriterRelease.streamed src s before (after src probe) xs
    2^256 * s.suites.length * count issued (fun x => accepted x = false) ≤
      price s.suites.length (2^20+68) * issued.length := by
  obtain ⟨size,_,fail⟩ := count_eq src fuel before probe s xs
  dsimp only
  rw [size,fail]
  exact bound space shake src fuel valid

#print axioms count_eq
#print axioms streamed
end No.GoldPaddedRate
