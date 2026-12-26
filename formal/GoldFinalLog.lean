import GoldRaw
import GoldDrawCost

/- Collect all decoded submissions in a single final log. The two
   verifier layers use the same digest history. Candidate selection
   is a deterministic computation on profiles with cap zero. -/
namespace No.GoldFinalLog
open NativeWorld (Tape hashes xof)
open Encoding (Bytes)
open GoldLink GoldJournal
open GoldProtocol (Mode)
open NativeJoint (proper)

variable {P : Record.Plan} {source : String} (parsed : TextRecord.decodePlan source = some P)
  (m : Mode) (fuel : Nat) (ω : Tape) (files : List Bytes) (tree : Tree)

noncomputable def batch (b : Bytes) : Cache (params m P) :=
  match ok : GoldReplay.replay (hashes ω) fuel m source b with
  | none => []
  | some _ =>
    let read := GoldReplay.replay_iff.mp ok
    (GoldReplay.layers (proper xof ω) tree (properties parsed read).2.2.2.1
      (GoldReplay.routed parsed read) []).draws

noncomputable def cache : Cache (params m P) :=
  (files.flatMap (batch parsed m fuel ω tree)).reverse

noncomputable def log := entries (cache parsed m fuel ω files tree)

variable {m fuel ω files tree} {b : Bytes} {v : View}

theorem batch_eq (read : Decoded (hashes ω) fuel m source b v) :
    batch parsed m fuel ω tree b =
      (GoldReplay.layers (proper xof ω) tree (properties parsed read).2.2.2.1
        (GoldReplay.routed parsed read) []).draws := by
  rw [batch]
  split
  · rename_i no
    rw [GoldReplay.replay_iff.mpr read] at no
    contradiction
  · rename_i found
    obtain rfl := Option.some.inj (found.symm.trans (GoldReplay.replay_iff.mpr read))
    rfl

theorem safe (clean : ∀ b ∈ files, ∀ v,
    ∀ read : Decoded (hashes ω) fuel m source b v, ∀ id ∈ GoldZero.requests parsed read.general,
    ∀ a ∈ GoldTyped.added id tree (observe hashes (GoldTyped.inputs id) ω), ¬a.bad) :
    LinkedRetry.Safe (log parsed m fuel ω files tree) := by
  apply GoldAgenda.clean
  intro a member
  obtain ⟨file,sent,seen⟩ := List.mem_flatMap.mp (List.mem_reverse.mp member)
  cases ok : GoldReplay.replay (hashes ω) fuel m source file with
  | none =>
    rw [batch] at seen
    split at seen <;> simp_all
  | some result =>
    have read := GoldReplay.replay_iff.mp ok
    rw [batch_eq parsed read] at seen
    obtain ⟨id,req,issued⟩ := GoldZero.serves parsed read.general (proper xof ω) tree a seen
    exact clean file sent result read id req a issued

theorem linked (sent : b ∈ files)
    (traffic : ∀ v, Decoded (hashes ω) fuel m source b v →
      GoldRelease.traffic (proper xof ω) m v ⊆ tree) :
    Linked (proper xof ω) fuel source b tree (log parsed m fuel ω files tree) := by
  intro v read
  let proper := NativeJoint.proper xof ω
  let fit := (properties parsed read).2.2.2.1
  let call := GoldReplay.routed parsed read
  let req := GoldReplay.layers proper tree fit call []
  have roots : req.roots ⊆ tree := by
    have same : req.roots = GoldRelease.traffic proper m v := by cases m <;> rfl
    rw [same]
    exact traffic v read
  have issued : GoldAgenda.Recorded (log parsed m fuel ω files tree) req.draws := by
    intro a seen
    exact recorded _ a (List.mem_reverse.mpr
      (List.mem_flatMap.mpr ⟨b,sent,by rw [batch_eq parsed read]; exact seen⟩))
  obtain ⟨_,roots,early,late⟩ := GoldReplay.layers_issued proper fit call [] read.2.2.2.2 roots issued
  exact ⟨GoldTableHistory.prefixes tree,roots,early,late⟩

theorem sound (roots : MerklePrefix.Safe tree)
    (traffic : ∀ b ∈ files, ∀ v, Decoded (hashes ω) fuel m source b v →
      GoldRelease.traffic (proper xof ω) m v ⊆ tree)
    (clean : ∀ b ∈ files, ∀ v,
      ∀ read : Decoded (hashes ω) fuel m source b v, ∀ id ∈ GoldZero.requests parsed read.general,
      ∀ a ∈ GoldTyped.added id tree (observe hashes (GoldTyped.inputs id) ω), ¬a.bad)
    (sent : b ∈ files) (pass : GoldVerifier.verify (hashes ω) fuel m source b = true) :
    Meaning (hashes ω) fuel source b tree (log parsed m fuel ω files tree) :=
  coherent_after (proper xof ω) parsed roots (safe parsed clean)
    (linked parsed sent (traffic b sent)) pass

theorem assignment {h : NativeFri.Suite} {l : Log m P}
    (meaning : Meaning h fuel source b tree l) : ∃ inputs, Record.check P inputs = true := by
  obtain ⟨_,_,_,_,_,_,_,agreement⟩ := meaning
  cases m <;> obtain ⟨_,_,_,_,pass,_⟩ := agreement <;> exact ⟨_,pass⟩

#print axioms safe
#print axioms linked
#print axioms sound
#print axioms assignment
end No.GoldFinalLog
