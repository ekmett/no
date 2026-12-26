import OrdinaryPrivacy
import GoldCRTReader

namespace No.OrdinaryPrivacy
open ProtectedPrefix (Prefix)
open ProtectedCausal (base)
open ProtectedOracle (Instance)
open ProtectedPrivacy (Observer)
open ProtectedSelection.Protocol (cost)
open Encoding (Bytes)

/-- Fix the supports and the witness-free model before choosing a satisfying
    assignment of the decoded plan. Keep all outcomes, including refusal.
    Every emitted padded file passes the common reader on that same oracle. -/
theorem source {P : Record.Plan} {p : Prefix} (d : Setup p P)
    {A : Type} {n : Nat} (observe : Observer A n)
    (history : List Bytes) (fresh : p.nonce ∉ history) :
    ∃ tapes keys, Uniform d tapes ∧ keys.Nodup ∧ Supported observe keys ∧
      ∀ xs, Record.check P xs = true →
        ∃ w : RecordInput P,
          Compare.expand P xs = some w.r.inputs ∧
          w.r.inputs.take (P.slots.count none) = xs ∧
          Record.prepare P xs = some (w.r.words.take P.slots.length) ∧
          0 < (ordinary d w observe tapes keys).length ∧
          0 < (model d observe keys).length ∧
          LateMask.Close 1 (cost n) (ordinary d w observe tapes keys) (model d observe keys) ∧
          ∀ t ∈ tapes, ∀ salt ∈ (base P).independent,
            ∀ world ∈ SaltedOracle.population (base P) keys,
              let q := Instance.install p P world.2
              let out := (prior d w t salt).ordinary world.2
              ∀ b, out = some b → GoldCRTReader.verify q.hash p.fuel .padded p.source b = true := by
  obtain ⟨tapes,keys,uniform,nd,incl,law⟩ := experiment d history fresh (support observe)
  refine ⟨tapes,keys,uniform,nd,supported observe keys incl,?_⟩
  intro xs pass
  -- Only the arithmetic record is needed here. The three random words
  -- in the padded profile come from the common prover tape.
  have valid := RetainedRecord.valid d.plan.parsed
  obtain ⟨full,_,x,expanded,_,_,inputs,_⟩ :=
    GoldOpening.honest (h:=0) (reserve:=[]) valid pass [] rfl
  obtain ⟨original,ready,pos,_,eq⟩ := Compare.expand_iff.mp expanded
  have checked : Record.check (Compare.compile P) x.record.inputs = true := by
    rw [inputs,eq]
    exact (Compare.compile_iff ready pos _).mpr ⟨pass,rfl⟩
  let w : RecordInput P := ⟨x.record,checked⟩
  have same : w.r.inputs.take (P.slots.count none) = xs := by
    rw [show w.r.inputs = full from inputs,eq,← Compare.count (Record.prepare_iff.mp ready).1]
    exact List.take_left
  have initial := Compare.prepared_prefix (TextRecord.decoded_scope d.plan.parsed) w.r.ready
  rw [same] at initial
  obtain ⟨real,ideal,close⟩ := (law w).1 A n observe
  refine ⟨w,?_,same,initial,real,ideal,close,?_⟩
  · rwa [show w.r.inputs = full from inputs]
  intro t ht salt hs world hw q out b emitted
  rw [GoldCRTReader.raw .padded (.inl rfl)]
  exact ((law w).2 t ht salt hs world hw).2.2.2 b emitted

#print axioms source
end No.OrdinaryPrivacy
