import GoldCRTTyped
import GoldDrawCost
import GoldZero

/- Replay the retained members of all successful CRT submissions against
   one common Merkle history. Preserve stream order, member order and
   duplicate submissions, then reverse once for the newest-first log.
   No candidate draw enters this cache. -/
namespace No.GoldCRTFinalLog
open GoldLink (params)
open GoldCRTPlain (Member Entry Meaning)
open GoldCRTTyped (views member)
open GoldJournal (Tree Cache observe)
open NativeWorld (Tape hashes xof)
open NativeJoint (proper)
open Encoding (Bytes)

variable {P : Record.Plan} {source : String} {ω : Tape} {fuel : Nat}
    {stream : Bytes} {e : Entry} {tree : Tree} {files : List Bytes}

noncomputable def draws (tree : Tree) (read : Member (hashes ω) fuel P source e.raw e.view) :=
  (GoldReplay.layers (proper xof ω) tree ((EarlyGeometry.fits _).mpr read.bounds.2.1)
    (GoldCRTFiles.routed read) []).draws

variable (parsed : TextRecord.decodePlan source = some P)

noncomputable def batch (fuel : Nat) (ω : Tape) (tree : Tree) (stream : Bytes) :
    Cache (params .plain P) :=
  (views (hashes ω) fuel P source stream).attach.flatMap fun e =>
    draws (e:=e.val) tree (member parsed e.property)

noncomputable def cache (fuel : Nat) (ω : Tape) (files : List Bytes) (tree : Tree) :=
  (files.flatMap (batch parsed fuel ω tree)).reverse

noncomputable def log (fuel : Nat) (ω : Tape) (files : List Bytes) (tree : Tree) :=
  GoldJournal.entries (cache parsed fuel ω files tree)

-- Appending a submission puts its draws at the front. Older entries
-- keep their addresses. GoldJournal.entries numbers each draw by the
-- length of the suffix of older draws.
theorem append (before after : List Bytes) :
    cache parsed fuel ω (before ++ after) tree =
      cache parsed fuel ω after tree ++ cache parsed fuel ω before tree := by
  rw [cache,cache,cache,List.flatMap_append,List.reverse_append]

theorem extends_log (before after : List Bytes) :
    ∃ newer, log parsed fuel ω (before ++ after) tree =
        newer ++ log parsed fuel ω before tree ∧
      newer.length = (cache parsed fuel ω after tree).length := by
  unfold log
  rw [append]
  generalize cache parsed fuel ω after tree = xs
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨newer,eq,len⟩ := ih
    cases a
    rw [List.cons_append,GoldJournal.entries,eq]
    exact ⟨_ :: newer,rfl,by rw [List.length_cons,List.length_cons,len]⟩

theorem rejected (no : GoldCRTReader.readChecked (hashes ω) fuel source stream = none) :
    batch parsed fuel ω tree stream = [] := by
  simp [batch,views,no]

theorem received (found : e ∈ views (hashes ω) fuel P source stream) :
    ∃ root, GoldCRTReader.readChecked (hashes ω) fuel source stream = some root := by
  cases ok : GoldCRTReader.readChecked (hashes ω) fuel source stream with
  | none => simp [views,ok] at found
  | some root => exact ⟨root,rfl⟩

def Clean (fuel : Nat) (ω : Tape) (files : List Bytes) (tree : Tree) :=
  ∀ stream ∈ files, ∀ e ∈ views (hashes ω) fuel P source stream,
    ∀ read : Member (hashes ω) fuel P source e.raw e.view, ∀ id ∈ GoldZero.requests parsed read.general,
      ∀ a ∈ GoldTyped.added id tree (observe hashes (GoldTyped.inputs id) ω), ¬a.bad

theorem safe (clean : Clean parsed fuel ω files tree) :
    LinkedRetry.Safe (log parsed fuel ω files tree) := by
  apply GoldAgenda.clean
  intro a hit
  obtain ⟨b,sent,seen⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hit)
  obtain ⟨⟨e,found⟩,_,draw⟩ := List.mem_flatMap.mp seen
  have read := member parsed found
  obtain ⟨id,req,issued⟩ := GoldZero.serves parsed read.general (proper xof ω) tree a draw
  exact clean b sent e found read id req a issued

theorem logged (sent : stream ∈ files) (found : e ∈ views (hashes ω) fuel P source stream)
    (traffic : GoldRelease.traffic (proper xof ω) .plain e.view ⊆ tree) :
    GoldCRTPlain.Logged (proper xof ω) fuel source (GoldTableHistory.prefixes tree)
      tree (log parsed fuel ω files tree) e.view := by
  let read := member parsed found
  let fit := (EarlyGeometry.fits _).mpr read.bounds.2.1
  let route := GoldCRTFiles.routed read
  let req := GoldReplay.layers (proper xof ω) tree fit route []
  have roots : req.roots ⊆ tree := traffic
  have recorded : GoldAgenda.Recorded (log parsed fuel ω files tree) req.draws := by
    intro a hit
    apply GoldJournal.recorded
    apply List.mem_reverse.mpr
    exact List.mem_flatMap.mpr ⟨stream,sent,
      List.mem_flatMap.mpr ⟨⟨e,found⟩,List.mem_attach _ _,hit⟩⟩
  obtain ⟨_,early,calls,issued⟩ :=
    GoldReplay.layers_issued (proper xof ω) fit route [] read.opening roots recorded
  exact ⟨early,calls,issued⟩

theorem covered (sent : stream ∈ files)
    (traffic : ∀ e ∈ views (hashes ω) fuel P source stream,
      GoldRelease.traffic (proper xof ω) .plain e.view ⊆ tree) :
    GoldCRTPlain.Covered (proper xof ω) fuel source tree (log parsed fuel ω files tree)
      (views (hashes ω) fuel P source stream) :=
  fun e found => ⟨_,logged parsed sent found (traffic e found)⟩

-- Only complete accepted streams yield a CRT conclusion. All checked
-- characteristics refer to the single early root returned by that read.
theorem sound {root : MerklePrefix.Pin} (roots : MerklePrefix.Safe tree)
    (traffic : ∀ b ∈ files, ∀ e ∈ views (hashes ω) fuel P source b,
      GoldRelease.traffic (proper xof ω) .plain e.view ⊆ tree)
    (clean : Clean parsed fuel ω files tree)
    (sent : stream ∈ files)
    (pass : GoldCRTReader.readChecked (hashes ω) fuel source stream = some root) :
    Meaning P tree root :=
  GoldCRTPlain.coherent (GoldCRTTyped.accepted parsed pass).2 roots (safe parsed clean)
    (covered parsed sent (traffic stream sent))

theorem verified (wide : 0 < GoldTrial.cap P) (roots : MerklePrefix.Safe tree)
    (traffic : ∀ b ∈ files, ∀ e ∈ views (hashes ω) fuel P source b,
      GoldRelease.traffic (proper xof ω) .plain e.view ⊆ tree)
    (clean : Clean parsed fuel ω files tree)
    (sent : stream ∈ files)
    (pass : GoldCRTReader.verify (hashes ω) fuel .plain source stream = true) :
    ∃ root, GoldCRTReader.readChecked (hashes ω) fuel source stream = some root ∧
      Meaning P tree root := by
  rw [GoldCRTReader.positive parsed wide] at pass
  obtain ⟨root,hit⟩ := Option.isSome_iff_exists.mp pass
  exact ⟨root,hit,sound parsed roots traffic clean sent hit⟩

theorem assignment {root : MerklePrefix.Pin} (meaning : Meaning P tree root) :
    ∃ inputs, Record.check P inputs = true := by
  obtain ⟨_,_,_,_,_,valid,_⟩ := meaning
  exact ⟨_,valid⟩

#print axioms extends_log
#print axioms rejected
#print axioms safe
#print axioms logged
#print axioms covered
#print axioms sound
#print axioms verified
#print axioms assignment
end No.GoldCRTFinalLog
