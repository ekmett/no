import SimulationBatchRun

/- A single public attempt, before the background words are chosen.
   A selection refusal has no disclosed cells. A later refusal keeps
   exactly the selected cells, even when no file can be rendered. -/
namespace No.SimulationSlot
set_option autoImplicit false
open Encoding (Bytes)
open ProtectedPrefix (Prefix height gold layout field outside)
open ProtectedSetup (Limits Chosen script)
open NativeProjection (Selection)
open LinkedComplete (Field)
open NativeFri (Suite)
open SingleRelease (Source)
open SaltedBatch (Salts Key Word Schedule)
open SaltedBatch.Schedule (Roots)
open SaltedOracle (Oracle backgrounds)
open ProtectedOracle (parents)
open SimulationBatch (Slot)
open SimulationIndexed (Action setup)
open SimulationStep (table words trees reductions)
open DependentMixture (mix)
open NativeWorld (hashes)

variable {P : Record.Plan} (c : Source P) (h : Suite) (b : Bytes) (labels : Salts)

def stop : Slot := ⟨b,none,fun _ => none⟩

def retain (s : Schedule) (salt labels : Salts) (row : SaltedBatch.Rows) (k : Key) : Option Word :=
  if s.live k.site ∧ s.shown k.site ∧ k.salt = salt k.site ∧ k.row = row k.site
  then some (labels k.site) else none

variable {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

def send (rs : Roots) (salt : Salts) (t : SimulationTape.Tape (script c.limits ok)) : Slot :=
  let p := setup c h b
  let (x,i) := SimulationMasks.prepare p c.limits ok t
  let pass := SimulationVector.drive p P sel u rs i
  let obs := SimulationDrive.sample c.limits ok x pass
  let (batch,read,frame) := SimulationBranch.disclosure p labels rs salt pass obs
  let shape := GoldEnvelope.geometry p sel (NativeMerkle.pin b).property c.limits
  ⟨b,frame,retain batch salt labels (FramedReads.frame shape read)⟩

def start (rs : Roots) : Action c Slot :=
  let p := setup c h b
  let bits := rs[0]?.getD 0
  match field p P bits with
  | none => .done (stop b)
  | some sel =>
    match hit : outside p P sel bits (rs[1]?.getD 0) (rs[2]?.getD 0) with
    | none => .done (stop b)
    | some _ =>
      let choice := ProtectedSetup.accepted p hit
      .draw ⟨_,_,choice⟩ (fun _ => stop b) (send c h b labels choice rs)

def run : Action c Slot :=
  start c h b labels ((reductions (parents (setup c h b)) labels P).map Prod.fst)

noncomputable def law : List Slot :=
  mix (words P) fun xs => (run c h b (table P xs)).law

private theorem words_live (P : Record.Plan) : 0 < (words P).length := by
  rw [words,Sampling.total,List.length_finRange]
  exact Nat.pow_pos (Nat.two_pow_pos _)

include h b in
theorem action_live (a : Action c Slot) : 0 < a.law.length := by
  cases a with
  | done => exact Nat.zero_lt_succ _
  | draw s _ _ =>
    obtain ⟨sel,u,choice⟩ := s
    apply SaltedBatch.Schedule.positive_flat (words_live P)
    intro _
    rw [List.length_map]
    have perm := (SimulationTape.exact (script c.limits choice)).length_eq
    rw [List.length_map] at perm
    rw [perm]
    exact (ProtectedPrivacy.run (setup c h b) c.limits choice).c.positive.2

theorem live : 0 < (law c h b).length :=
  DependentMixture.positive (words_live P) fun _ _ => action_live c h b _

theorem nonce_at {v : Slot} (mem : v ∈ (run c h b labels).law) : v.nonce = b := by
  unfold run start at mem
  dsimp only at mem
  have fail (hit : v ∈ [stop b]) : v.nonce = b := by
    obtain rfl := List.mem_singleton.mp hit
    rfl
  split at mem
  · exact fail mem
  split at mem
  · exact fail mem
  obtain ⟨salt,_,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
  rfl

theorem nonce {c : Source P} {h : Suite} {b : Bytes} {v : Slot} (mem : v ∈ law c h b) :
    v.nonce = b := by
  obtain ⟨xs,_,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,inside,used⟩ := List.mem_flatten.mp hit
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp inside
  exact nonce_at c h b (table P xs) used

private theorem oracle (p : Prefix) (shape : ProtectedWire.Shape) (salt labels : Salts)
    (s : Schedule) (read : SaltedBatch.Rows) (frame : Option Bytes) (bg : Oracle) :
    (Slot.mk b frame (retain s salt labels (FramedReads.frame shape read))).oracle bg =
      FramedReads.framed shape bg
        (s.ideal ⟨salt,labels,FramedReads.shift shape bg,parents p⟩ read) := by
  rw [FramedReads.ideal]
  funext k
  simp only [Slot.oracle,retain,Schedule.ideal]
  split <;> rfl

def checked (law : NativeJoint.Xof h) : OrdinaryPrivacy.Setup (setup c h b) P :=
  ⟨⟨c.parsed,c.supported,c.zero,c.limits⟩,(NativeMerkle.pin b).property,law⟩

theorem send_state (law : NativeJoint.Xof h) (salt : Salts) (bg : Oracle)
    (t : SimulationTape.Tape (script c.limits ok)) :
    let p := setup c h b
    let rs := (trees P).roots labels (parents p)
    let d := checked c h b law
    (send c h b labels ok rs salt t).state bg =
      BatchModel.one d ok bg
        ⟨salt,labels,FramedReads.shift (OrdinaryPrivacy.shape d sel) bg,parents p⟩
        (SimulationTape.decode (script c.limits ok) t) := by
  intro p rs d
  simp only [send,SimulationMasks.prepare_eq,SimulationBranch.disclosure,
    SimulationDrive.emit_eq,SimulationDrive.ids_eq,SimulationDrive.sample_eq,
    ScalarView.Script.readWith_eq,Slot.state]
  dsimp only [BatchModel.one]
  rw [ProtectedPrivacy.simulated p c.limits ok]
  let o := SimulationStep.observation p c.limits ok rs (SimulationTape.decode (script c.limits ok) t)
  let ids := (ProtectedWeights.streams p P sel u).ids rs o
  let batch := (trees P).select (ProtectedBatch.choice (height P) (gold P) ids.1 ids.2)
  let codec := ProtectedBatch.codec sel ((layout P).latePoint sel) (layout P).earlyPoint
  let read := ScalarView.Script.read codec o
  let shape := OrdinaryPrivacy.shape d sel
  apply Prod.ext
  · exact congrArg (ProtectedWeights.bytes p P sel u rs o)
      (SimulationStep.packets_eq (parents p) labels batch salt read (FramedReads.shift shape bg))
  · exact oracle b p shape salt labels batch read _ bg

private theorem branch_perm (law : NativeJoint.Xof h) (bg : Oracle) :
    let d := checked c h b law
    let rs := (trees P).roots labels (parents (setup c h b))
    ((words P).flatMap fun salt =>
      (SimulationTape.population (script c.limits ok)).map fun t =>
        (send c h b labels ok rs (table P salt) t).state bg).Perm
          (BatchModel.branch d labels bg ok) := by
  intro d rs
  have perm := SimulationTape.exact (script c.limits ok)
  simp only [BatchModel.branch,SaltedBatch.Schedule.branchCoins,FrameView.withMask]
  rw [← SimulationStep.tables]
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  apply GoldView.Script.groups
  intro salt _
  apply List.Perm.trans _ (perm.map _)
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro t _
  exact send_state c h b labels ok law (table P salt) bg t

theorem at_perm (law : NativeJoint.Xof h) (bg : Oracle) :
    ((run c h b labels).law.map (fun v => v.state bg)).Perm
      (BatchModel.statesAt (checked c h b law) (labels,bg)) := by
  rw [run,SimulationStep.roots_eq]
  simp only [start,BatchModel.statesAt,OrdinaryPrivacy.select,
    OrdinaryPrivacy.point,OrdinaryPrivacy.atRoots,ProtectedCausal.base,trees]
  cases field (setup c h b) P (((trees P).roots labels (parents (setup c h b)))[0]?.getD 0)
  · exact List.Perm.refl _
  rename_i sel
  dsimp only
  split <;> split
  · exact List.Perm.refl _
  · rename_i bad _ yes
    cases bad.symm.trans yes
  · rename_i yes bad
    cases yes.symm.trans bad
  · rename_i u hit v other
    obtain rfl := Option.some.inj (hit.symm.trans other)
    simp only [SimulationIndexed.Action.law,List.map_flatMap,List.map_map,Function.comp_def]
    exact branch_perm c h b labels (ProtectedSetup.accepted _ hit) law bg

-- Repeating the same branch width over a nonempty background
-- population does not change the least common denominator.
section Mix
open DependentMixture (width pad)
variable {I A O Y : Type}

private theorem block (f : I → List A) (g : I × O → List Y)
    (same : ∀ i o, (g (i,o)).length = (f i).length) (i : I) (os : List O)
    (live : 0 < os.length) (n : Nat) :
    (os.map (i,·)).foldr (fun j k => Nat.lcm (g j).length k) n = Nat.lcm (f i).length n := by
  cases os with
  | nil => contradiction
  | cons x xs =>
    clear live
    induction xs generalizing x with
    | nil => simp [same]
    | cons y ys ih =>
      rw [List.map_cons,List.foldr_cons,same,ih,← Nat.lcm_assoc,Nat.lcm_self]

private theorem pad_perm {xs : List A} {ys : List Y} (f : A → Y) (n : Nat)
    (eq : (xs.map f).Perm ys) : ((pad n xs).map f).Perm (pad n ys) := by
  have len := eq.length_eq
  rw [List.length_map] at len
  simp only [pad,List.map_flatten,List.map_replicate,len]
  generalize n / ys.length = k
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact eq.append ih

private theorem expand (is : List I) (os : List O) (live : 0 < os.length)
    (f : I → List A) (g : I × O → List Y) (read : A → O → Y)
    (eq : ∀ i o, ((f i).map fun v => read v o).Perm (g (i,o))) :
    ((mix is f).flatMap fun v => os.map (read v)).Perm
      (mix (is.flatMap fun i => os.map (i,·)) g) := by
  have len (i : I) (o : O) : (g (i,o)).length = (f i).length := by
    simpa only [List.length_map] using (eq i o).length_eq.symm
  have size : width (is.flatMap fun i => os.map (i,·)) g = width is f := by
    unfold width
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.foldr_append,block f g len i os live,ih,List.foldr_cons]
  simp only [mix,size,List.flatMap_assoc,List.flatMap_map]
  apply GoldView.Script.groups
  intro i _
  apply (MaskedView.swap _ os read).trans
  apply GoldView.Script.groups
  intro o _
  exact pad_perm _ _ (eq i o)
end Mix

variable (x : NativeWorld.Tape)

-- Apply each slot to an independently selected background. There
-- are no restrictions on repeated keys or on the nonce here.
theorem states_perm (ks : List Key) :
    ((law c (hashes x) b).flatMap fun v => (backgrounds ks).map (v.state ·)).Perm
      (BatchModel.states (c.setup (x,b)) ks) := by
  let d := c.setup (x,b)
  let g := fun w : SimulationRelease.World => BatchModel.statesAt d (w.read P)
  have pos : 0 < (backgrounds ks).length := by
    rw [SaltedOracle.background_length]
    exact Nat.pow_pos (Nat.two_pow_pos _)
  have perm := expand (words P) (backgrounds ks) pos
    (fun xs => (run c (hashes x) b (table P xs)).law) g Slot.state
    (fun xs bg => at_perm c (hashes x) b (table P xs) (NativeWorld.xof x) bg)
  have same (is : List SimulationRelease.World) :
      mix (is.map (SimulationRelease.World.read P)) (BatchModel.statesAt d) = mix is g := by
    simp only [mix,DependentMixture.width,List.flatMap_map,List.foldr_map,g]
  change List.Perm _ (mix (SaltedOracle.population (trees P) ks) (BatchModel.statesAt d))
  rw [← SimulationRelease.population,same]
  exact perm

theorem short {c : Source P} {x : NativeWorld.Tape} {b : Bytes} {v : Slot}
    (mem : v ∈ law c (hashes x) b) (bs : Bytes) (hit : v.frame = some bs) :
    bs.length ≤ 8*2^20 := by
  let bg : Oracle := fun _ => 0
  have valid : bg ∈ backgrounds [] :=
    (SaltedOracle.background_member [] bg).mpr fun _ _ => rfl
  have smem := (states_perm c b x []).mem_iff.mp
    (List.mem_flatMap.mpr ⟨v,mem,List.mem_map.mpr ⟨bg,valid,rfl⟩⟩ : v.state bg ∈ _)
  exact BatchModel.short _ _ _ smem bs hit

#print axioms action_live
#print axioms live
#print axioms nonce_at
#print axioms nonce
#print axioms send_state
#print axioms at_perm
#print axioms states_perm
#print axioms short
end No.SimulationSlot
