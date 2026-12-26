import GoldTyped

/- The released profiles have zero arithmetic projection error.
   Their selector can be exposed as ordinary SHAKE traffic. Only
   the selected table and later challenges require typed entries. -/
namespace No.GoldZero
open GoldLink GoldTyped GoldJournal GoldRegistry GoldPolicy GoldScript
open NativeWorld (Tape pool hashes xof)
open NativeRaw (Support)
open LinkedRetry (Stage)
open GoldProtocol (Mode)
open Encoding (Bytes)
variable {P : Record.Plan} {m : Mode} {source : String} {hash : NativeFri.Suite}
  {v : View} {proof : Bytes} {fuel : Nat}

def requests (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v) : List (Request m P) :=
  (Request.outside (GoldOutsideRegistry.point parsed read) ::
    (GoldTyped.late hash fuel P source v m).map Request.late) ++
  (GoldEarlyRegistry.requests (params m P) hash v.keys v.packet v.run.late.context
    m.r v.spec).map Request.early

theorem serves (parsed : TextRecord.decodePlan source = some P)
    (read : General hash fuel m source proof v)
    (proper : NativeMerkle.Proper hash) (tree : Tree) :
    ∀ a ∈ (GoldReplay.layers proper tree (facts parsed read).2.2.2.1
      (GoldReplay.routedGeneral parsed read) []).draws,
      ∃ id ∈ requests parsed read,
        a ∈ added id tree (observe (fun _ : Unit => hash) (inputs id) ()) := by
  intro a hit
  simp only [GoldReplay.layers,List.nil_append,List.mem_append] at hit
  simp only [requests,List.mem_append,List.mem_cons]
  rcases hit with main | last
  · have split {A : Type 1} {xs : List A} {x : A} (h : x ∈ xs) :
        x ∈ xs.take 1 ∨ x ∈ xs.drop 1 :=
      List.mem_append.mp (by rw [List.take_append_drop]; exact h)
    rcases split main with point | afterPoint
    · exact ⟨_,.inl (.inl rfl),GoldOutsideRegistry.cover proper tree parsed read point⟩
    obtain ⟨d,mem,issued⟩ := late_covered proper tree _ (GoldReplay.routedGeneral parsed read) a afterPoint
    exact ⟨.late d,.inl (.inr (List.mem_map_of_mem mem)),issued⟩
  obtain ⟨d,mem,issued⟩ := GoldEarlyRegistry.covered read.2.2.2.2 a last
  exact ⟨.early d,.inr (List.mem_map_of_mem mem),issued⟩

def Registered (parsed : TextRecord.decodePlan source = some P)
    (cmd : Plan m P) (fuel : Nat) (z : List Stage) (ω : Tape) :=
  let route := script (rules m P) cmd z
  ∀ b ∈ offers ω cmd, ∀ v, ∀ read : Decoded (hashes ω) fuel m source b v,
    GoldRelease.traffic (NativeJoint.proper xof ω) m v ⊆ events (registry m P) ω route [] ∧
    requests parsed read.general ⊆ registered (registry m P) ω route

variable {cmd : Plan m P} {z : List Stage} {ω : Tape}
  {horizon D R : Nat} {support : Support}

theorem covered (parsed : TextRecord.decodePlan source = some P)
    (ordered : Ordered (registry m P) ω (script (rules m P) cmd z) [])
    (sent : Registered parsed cmd fuel z ω) (file : proof ∈ offers ω cmd) :
    let h := state (program cmd z) ω
    GoldLink.Linked (NativeJoint.proper xof ω) fuel source proof h.tree (log h) := by
  intro h v read
  obtain ⟨traffic,all⟩ := sent proof file v read
  have old := persistent (registry m P) (x:=start _) ordered
  let proper := NativeJoint.proper xof ω
  let fit := (properties parsed read).2.2.2.1
  let call := GoldReplay.routed parsed read
  have roots : (GoldReplay.layers proper h.tree fit call []).roots ⊆ h.tree := by
    have eq : (GoldReplay.layers proper h.tree fit call []).roots =
        GoldRelease.traffic proper m v := by cases m <;> rfl
    rw [eq]
    exact (show h.tree = _ from old.1).symm ▸ traffic
  have drawn : GoldAgenda.Recorded (log h) (GoldReplay.layers proper h.tree fit call []).draws := by
    intro a hit
    obtain ⟨id,needed,ev⟩ := serves parsed read.general proper h.tree a hit
    exact recorded h.cache a (old.2.2.2 id (all needed) ev)
  obtain ⟨_,roots,early,late⟩ := GoldReplay.layers_issued proper fit call [] read.2.2.2.2 roots drawn
  exact ⟨GoldTableHistory.prefixes h.tree, roots,early,late⟩

-- The only coverage obligation is on safe digest histories. A bad
-- replay on an unsafe history already belongs to the first term.
theorem sound (parsed : TextRecord.decodePlan source = some P)
    (fit : fuel ≤ horizon) (room : 256 ≤ horizon)
    (ready : ∀ ω ∈ pool support horizon, Ready (rules m P) fuel support ω cmd [] [] D R z)
    (sent : ∀ ω ∈ pool support horizon,
      MerklePrefix.Safe (events (registry m P) ω (script (rules m P) cmd z) []) →
      Registered parsed cmd fuel z ω) :
    GoldFiles.Bound hashes fuel m P source (offers · cmd) (state (program cmd z))
      (pool support horizon) D R z := by
  have both (ω) (mem : ω ∈ pool support horizon) :=
    GoldPolicy.schedule (rules m P) (x:=start _) fit room rfl mem
      (by simp [Owns,start]) (by simp) (ready ω mem)
  have trace := realize (final:=state (program cmd z)) (release:=fun _ _ => True)
    (program cmd z) (GoldBlind.Scoped.start hashes (pool support horizon))
    (fun a mem => GoldReaders.legal fit room rfl (both a mem).1)
    (fun _ _ => rfl) (fun _ _ => trivial)
  obtain ⟨roots,draws⟩ := histories (native support horizon) trace
  apply GoldLink.sound_after (files:=fun a => offers a cmd) (NativeJoint.proper xof)
    parsed _ roots draws
  intro a mem safe b hit
  have ordered := (both a mem).2
  exact covered parsed ordered (sent a mem ((persistent _ (x:=start _) ordered).1 ▸ safe)) hit

#print axioms serves
#print axioms covered
#print axioms sound
end No.GoldZero
