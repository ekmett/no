import ChoiceWidth
import GoldLFSearchSound

/- A reader is fixed by the compiled plan, including on inconsistent
   observations. Only a writer has to provide a satisfying assignment. -/
namespace No.ChoiceRelation
set_option autoImplicit false
open NativeFri (Suite)
open GoldProtocol (Mode)
open Encoding (Bytes)
open GoldFinish (Observer)
open NativeWorld (hashes)
open Record (Plan)

variable {ns words post : List Nat} {ts : List Observation} {p : Tape}
  (hit : build ns ts = some p)
  (decoded : TextRecord.decodePlan (Compare.render (framed p post)) = some (framed p post))
include hit decoded

theorem framed_admission : Compare.supported (framed p post) ∧
    ProtectedSetup.Limits (framed p post) ∧ GoldTrial.cap (framed p post) = 0 :=
  admission (tail:=post.map some) hit rfl rfl (width hit) decoded

theorem native (mode : Mode) :
    ∃ r, GoldAdmission.select mode (Compare.render (framed p post)) = some r ∧ r.lowered = false :=
  GoldRelative.native_route decoded (framed_admission hit decoded) mode

theorem reader (hash : Suite) (mode : Mode) :
    let text := Compare.render (framed p post)
    GoldAdmission.prepareReader hash 256 mode text = GoldVerifierInput.reader hash 256 mode text := by
  obtain ⟨_,chosen,unchanged⟩ := native hit decoded mode
  exact GoldAdmission.reader_native chosen unchanged hash 256

-- Transfer the existing finite observer bound to any proposition
-- true of every feasible tuple. No search or population witness enters.
theorem reports {claim : Prop} (valid : ∀ js, Valid ns ts js → claim) (mode : Mode)
    (obs : Observer) :
    let text := Compare.render (framed p post)
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some text) mode obs)
      (fun ω => (∃ b ∈ obs.value (hashes ω),
        (GoldAdmission.prepareReader (hashes ω) 256 mode text).run b) ∧ ¬claim) := by
  intro text
  refine GoldSpine.soundPlan (some text) mode obs
    (fun h b => (GoldAdmission.prepareReader h 256 mode text).run b) ?_ ?_
  · intro hash proof pass
    dsimp only [text] at pass
    obtain ⟨r,sel,orig⟩ := native hit decoded mode
    rw [GoldAdmission.reader_eq sel,r.native orig] at pass
    exact ⟨_,rfl,pass⟩
  · intro other same
    cases same
    refine ⟨_,decoded,?_⟩
    rintro ⟨ws,accepted⟩
    obtain ⟨_,bind,range,_⟩ := Record.check_iff.mp accepted
    exact valid _ (framed_sound hit (Record.prepare_iff.mpr ⟨bind,range⟩) accepted).1

theorem unsatisfiable (empty : ¬ ∃ js, Valid ns ts js) (mode : Mode) (obs : Observer) :
    let text := Compare.render (framed p post)
    GoldSpine.ObserverBound (GoldSpine.monitorPlan (some text) mode obs)
      (fun ω => ∃ b ∈ obs.value (hashes ω),
        (GoldAdmission.prepareReader (hashes ω) 256 mode text).run b) := by
  simpa using reports hit decoded (claim:=False) (fun js ok => empty ⟨js,ok⟩) mode obs

theorem ready (ok : Record.check (framed p post) words) (hash : Suite) (mode : Mode) :
    ∃ job, GoldAdmission.prepareWriter hash 256 mode (Compare.render (framed p post)).toUTF8
      (GoldValues.encode words) = .ok job := by
  apply (GoldLFSearch.admitted_iff decoded ok hash mode).mpr
  cases mode with
  | plain =>
    obtain ⟨support,limits,_⟩ := framed_admission hit decoded
    obtain ⟨_,yes⟩ := GoldLFSearch.plain_source decoded support limits
    simp [GoldLFSearch.Available,yes]
  | padded =>
    obtain ⟨_,yes,_⟩ := native hit decoded .padded
    simp [GoldLFSearch.Available,yes]

theorem writer_iff
    (js : List Nat) (hash : Suite) (mode : Mode) :
    Valid ns ts js ↔
      ∃ ws job, p.encode js = some ws ∧
        GoldAdmission.prepareWriter hash 256 mode (Compare.render (framed p post)).toUTF8
          (GoldValues.encode ws) = .ok job := by
  constructor
  · intro valid
    have small : ∀ k ∈ post, k < 2^256 := by
      intro k mem
      have bound := TextRecord.decoded_literal decoded k
        (List.mem_append_right p.plan.slots (List.mem_map_of_mem (f:=some) mem))
      simpa only [framed,width hit] using bound
    obtain ⟨ws,_,enc,_,check,_⟩ := framed_complete hit small valid
    obtain ⟨job,prepared⟩ := ready hit decoded check hash mode
    exact ⟨ws,job,enc,prepared⟩
  · rintro ⟨_,_,enc,_⟩
    exact (encode_iff hit).mp (Option.isSome_iff_exists.mpr ⟨_,enc⟩)

#print axioms native
#print axioms reader
#print axioms reports
#print axioms unsatisfiable
#print axioms writer_iff
end No.ChoiceRelation
