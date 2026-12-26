import RawPrivacy

/- A witness-free population of optional proof files paired with the
   protected leaf oracle that answers subsequent queries. The observer
   and its query bound enter only when reading that population. -/
namespace No.BatchModel
open Encoding ProtectedPrefix
open NativeProjection (Selection)
open LinkedComplete (Field)
open ProtectedSetup (Chosen)
open OrdinaryPrivacy (Setup select point shape)
open ProtectedCausal (base)
open ProtectedOracle (parents Instance)
open SaltedBatch (Salts Coins Key)
open SaltedOracle (Oracle)
open DependentMixture (mix)
noncomputable section

abbrev State := Option Bytes × Oracle

variable {P : Record.Plan} {p : Prefix} (d : Setup p P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

def one (bg : Oracle) (c : Coins) (x : AdaptiveMerkle.Reference
    (ProtectedSetup.script d.plan.limits ok)) : State :=
  let a := (ProtectedPrivacy.run p d.plan.limits ok).c
  let roots := (base P).roots c.labels c.node
  let v := AdaptiveMerkle.simulate a.p a.policy a.early a.ask roots x
  let t := (base P).select (a.openings.pick roots v)
  let row := ScalarView.Script.read a.codec v
  (ProtectedWeights.bytes p P sel u roots v (t.simulate c row),
    FramedReads.framed (shape d sel) bg (t.ideal c row))

def branch (labels : Salts) (bg : Oracle) (choice : Chosen P sel u) : List State :=
  let a := (ProtectedPrivacy.run p d.plan.limits choice).c
  let coins := (base P).branchCoins labels (FramedReads.shift (shape d sel) bg) (parents p)
  (FrameView.withMask coins Prod.mk (AdaptiveMerkle.samples a.p a.rand)).map fun (c,x) =>
    one d choice bg c x

-- Selection and outside-point refusals keep the background oracle.
-- A later rendering failure keeps the selected branch's oracle.
def statesAt (world : SaltedOracle.Tape) : List State :=
  let failed : List State := [(none,world.2)]
  match select p P world.1 with
  | none => failed
  | some s =>
    match h : point p P world.1 s with
    | none => failed
    | some _ => branch d world.1 world.2 (ProtectedSetup.accepted p h)

def states (ks : List Key) : List State :=
  mix (SaltedOracle.population (base P) ks) (statesAt d)

private theorem one_short (bg : Oracle) (c : Coins) (x : AdaptiveMerkle.Reference
    (ProtectedSetup.script d.plan.limits ok)) (b : Bytes)
    (hit : (one d ok bg c x).1 = some b) : b.length ≤ 8*2^20 := by
  unfold one at hit
  dsimp only at hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,parsed⟩ := ProtectedWeights.revealed _ _ _ _ _ _ hit
  exact (GoldProtocol.canonical parsed).2.1

private theorem at_short (world : SaltedOracle.Tape) (z : State)
    (mem : z ∈ statesAt d world) (b : Bytes) (hit : z.1 = some b) :
    b.length ≤ 8*2^20 := by
  have fail : z ∈ [(none,world.2)] → False := by
    intro h
    obtain rfl := List.mem_singleton.mp h
    contradiction
  unfold statesAt at mem
  split at mem
  · exact False.elim (fail mem)
  split at mem
  · exact False.elim (fail mem)
  rename_i s _ u choose
  obtain ⟨⟨c,x⟩,_,rfl⟩ := List.mem_map.mp mem
  exact one_short d (ProtectedSetup.accepted p choose) _ c x b hit

theorem short (ks : List Key) (z : State) (hz : z ∈ states d ks)
    (b : Bytes) (hit : z.1 = some b) : b.length ≤ 8*2^20 := by
  obtain ⟨world,_,inPad⟩ := List.mem_flatMap.mp hz
  obtain ⟨_,repeated,mem⟩ := List.mem_flatten.mp inPad
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp repeated
  exact at_short d world z mem b hit

variable {A : Type} {n : Nat} (observe : ProtectedPrivacy.Observer A n)

theorem branch_eq (labels : Salts) (bg : Oracle) :
    OrdinaryPrivacy.branchModel d observe labels bg ok =
      (branch d labels bg ok).map (OrdinaryPrivacy.event observe) := by
  unfold OrdinaryPrivacy.branchModel ProtectedBranch.Config.model
    SaltedBatch.Schedule.branchModel SaltedBatch.Schedule.adaptive_model branch
  dsimp only
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨c,x⟩ _
  exact FramedReads.wrap_run (shape d sel) bg _ observe _

theorem statesAt_eq (world : SaltedOracle.Tape) :
    OrdinaryPrivacy.modelAt d observe world =
      (statesAt d world).map (OrdinaryPrivacy.event observe) := by
  unfold OrdinaryPrivacy.modelAt statesAt
  dsimp only
  cases select p P world.1 with
  | none => rfl
  | some s =>
    dsimp only
    split
    · rename_i failure
      split
      · rfl
      · rename_i hit
        rw [failure] at hit
        contradiction
    · rename_i value chosen
      split
      · rename_i failure
        rw [failure] at chosen
        contradiction
      · rename_i other hit
        obtain rfl := Option.some.inj (chosen.symm.trans hit)
        exact branch_eq d (ProtectedSetup.accepted p chosen) observe world.1 world.2

open DependentMixture in
theorem natural (ks : List Key) :
    OrdinaryPrivacy.model d observe ks =
      (states d ks).map (OrdinaryPrivacy.event observe) := by
  have lengths (is : List SaltedOracle.Tape) :
      width is (OrdinaryPrivacy.modelAt d observe) = width is (statesAt d) := by
    induction is with
    | nil => rfl
    | cons w ws ih =>
      rw [width,List.foldr_cons,statesAt_eq,List.length_map]
      rw [width] at ih
      rw [ih]; rfl
  simp only [OrdinaryPrivacy.model,states,mix,pad,List.map_flatMap,List.map_flatten,
    List.map_replicate,lengths,statesAt_eq,List.length_map]

theorem simulated (ks : List Key) (obs : RawPrivacy.Observer A) (n : Nat)
    (bounded : RawPrivacy.Bounded p P obs n) :
    RawPrivacy.model d obs n ks =
      (states d ks).map (fun z => (z.1,(obs z.1).run (Instance.install p P z.2).hash)) := by
  rw [RawPrivacy.model,natural]
  apply List.map_congr_left
  intro z hz
  exact RawPrivacy.compiled p P obs n d.xof bounded (short d ks z hz) z.2

#print axioms short
#print axioms natural
#print axioms simulated
end
end No.BatchModel
