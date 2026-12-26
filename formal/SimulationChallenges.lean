import SimulationWeights
import SimulationFolds
import SimulationVector

/- A single pass through the actual adaptive arithmetic and FRI draws.
   Deterministic digests (including Merkle roots and the public context)
   are computed with the supplied suite, outside this challenge count. -/
namespace No.SimulationChallenges
open SimulationTraffic
open Encoding (Bytes)
open GoldRouteCalls (Step ask eval load)
open NativeCalls (Program)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open ProtectedPrefix (Prefix height gold layout word)
open SaltedBatch.Schedule (Roots)
open ProtectedDraws (start table Stream)
open SimulationVector (Pass)
variable {A B : Type}

private def given (x : Option A) (k : A → Step B) : Step B := load x >>= k

private theorem given_eq (h : NativeFri.Suite) (x : Option A) (k : A → Step B) :
    eval h (given x k) = x.bind (fun a => eval h (k a)) := by
  rw [given,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_load]
  rfl

private theorem given_bound (w : Nat → Nat) (h : NativeFri.Suite) {x : Option A}
    {k : A → Step B} {n : Nat} (pay : ∀ a, fee w h (k a) ≤ n) :
    fee w h (given x k) ≤ n :=
  step w h (a:=0) (b:=n) (Nat.le_refl _) (by omega) fun a _ => pay a

variable (p : Prefix) (P : Record.Plan) (s : Selection) (u : Field s) (rs : Roots)
  (i : FriEnvelope.Input s)

private def late (digest : Bytes) :=
  SimulationFolds.late p.hash p.fuel s (start p P rs) digest (height P)
    (generator s (GoldRequest.active P+2049)) ((layout P).shift s) i.claim.1 i.late

-- Like FriEnvelope.nativeAfter, explicitly request the second copy of
-- the ordinary weights and the second path block. A malformed path
-- reply here yields an empty draw list, exactly as in FriVector.native.
private def packet (digest : Bytes) (tape : GoldLateHonest.Tape s.field (height P+1)) :
    Step (GoldEnvelope.Native s) := do
  let pin := start p P rs
  let g := generator s (GoldRequest.active P+2049)
  let shift := (layout P).shift s
  let weights ← SimulationWeights.mix p.fuel s.field pin
    (GoldLateHonest.header digest (height P)) shift i.claim.1
  let (prior,body) := FriVector.nativeBody (sel:=s) p.hash pin digest i.claim.1
    tape u weights g shift i.late
  let block ← ask (GoldRotatedLate.drawMessage pin prior) 2048
  let draws := BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) block
  let t := {prior with draws := draws.getD []}
  let bytes := GoldRotatedLate.nativePrefix t i.claim.2 ++ body ()
  return ⟨⟨word (rs[1]?.getD 0),word (rs[2]?.getD 0),t.header.initial,bytes⟩,t⟩

private theorem packet_eq (digest : Bytes) (tape : GoldLateHonest.Tape s.field (height P+1)) :
    eval p.hash (packet p P s u rs i digest tape) =
      FriEnvelope.nativeAfter p P s u rs i digest tape := by
  simp only [packet,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_ask,GoldRouteCalls.eval_pure,
    SimulationWeights.mix_eq,Option.bind_eq_bind,Option.bind_some]
  rfl

private def weights (keys : GoldTables.Roots) (c : Bytes) : Step (List GoldCubic.E) := do
  let raw ← ask (GoldMix.seed c keys ++ "weights".toUTF8.data.toList) 8192
  load (do
    guard (raw.length = 8192)
    let ws ← GoldSampler.challenges 177 raw
    guard (ws.length = 177)
    return ws)

private theorem weights_eq (keys : GoldTables.Roots) (c : Bytes) :
    eval p.hash (weights keys c) = GoldMix.weights p.hash.b3 c keys := by
  simp only [weights,GoldRouteCalls.eval_bind,GoldRouteCalls.eval_ask,GoldRouteCalls.eval_load,
    Option.bind_eq_bind,Option.bind_some]
  rfl

-- Options are results of individual stages. A missing weight does not
-- stop an independent draw, and all fallbacks remain observable.
def program : Program (Pass P s) := do
  let native ← (SimulationWeights.native p P s u rs i.claim).run
  let digest := table p P s u rs i.claim
  let tape ← (given digest (late p P s rs i)).run
  let body ← (given digest fun d => given tape (packet p P s u rs i d)).run
  let commit := body.bind (FriEnvelope.commitment p P s rs i.claim)
  let keys := GoldEnvelope.keys p rs
  let ws ← (given commit (weights keys)).run
  let folds ← (given commit fun c => SimulationFolds.early p.hash (2^gold P)
      (GoldMix.context p.hash.b3 c keys) i.early).run
  return ⟨Stream.ofOption tape,Stream.ofOption (folds.bind (FriEnvelope.earlyStream (gold P))),
    native,ws,body,folds⟩

theorem program_eq :
    (program p P s u rs i).value p.hash = SimulationVector.drive p P s u rs i := by
  have read {T} (q : Step T) : q.run.value p.hash = eval p.hash q := rfl
  simp only [program,Program.value_bind,Program.value_pure,read,given_eq,
    SimulationWeights.native_eq,late,SimulationFolds.late_eq,packet_eq,weights_eq,
    SimulationFolds.early_eq]
  rfl

section Cost
variable (w : Nat → Nat)

private theorem packet_bound (digest : Bytes) (tape : GoldLateHonest.Tape s.field (height P+1)) :
    fee w p.hash (packet p P s u rs i digest tape) ≤ 15*prefixes w 0 p.fuel + w 2048 := by
  unfold packet
  dsimp only
  refine step w p.hash (SimulationWeights.mix_bound ..) (b:=w 2048) (Nat.le_refl _) ?_
  intro _ _
  exact step w p.hash (a:=w 2048) (b:=0) (Nat.le_refl _) (Nat.le_refl _) fun _ _ => Nat.le_refl _

private theorem weights_bound (keys : GoldTables.Roots) (c : Bytes) :
    fee w p.hash (weights keys c) ≤ w 8192 := by
  unfold weights
  exact step w p.hash (a:=w 8192) (b:=0) (Nat.le_refl _) (Nat.le_refl _) fun _ _ => Nat.le_refl _

private theorem next (h : NativeFri.Suite) {q : Step A} {k : Option A → Program B}
    {n m : Nat} (one : fee w h q ≤ n)
    (more : ∀ v, charge w ((k v).run h).1 ≤ m) :
    charge w ((q.run >>= k).run h).1 ≤ n+m := by
  rw [Program.run_bind]
  unfold fee charge at one
  unfold charge
  rw [List.map_append,List.sum_append_nat]
  exact Nat.add_le_add one (more _)

-- Native weights 25 + 15, native folds height + 1. Gold folds
-- gold + 1, two native path blocks and one Gold path block. The 177
-- Gold weights are decoded from a single 8192-byte request.
theorem program_bound :
    charge w ((program p P s u rs i).run p.hash).1 ≤
      (height P+41)*prefixes w 0 p.fuel + (gold P+4)*w 2048 + w 8192 := by
  let f := prefixes w 0 p.fuel
  let l := (height P+1)*f + w 2048
  let r := 15*f + w 2048
  let e := (gold P+2)*w 2048
  have total : 25*f + (l + (r + (w 8192 + (e + 0)))) =
      (height P+41)*f + (gold P+4)*w 2048 + w 8192 := by
    simp only [l,r,e,Nat.add_mul,Nat.one_mul]
    omega
  apply Nat.le_trans _ (Nat.le_of_eq total)
  unfold program
  refine next w _ (SimulationWeights.native_bound ..) fun _ => ?_
  refine next w _ (n:=l) (given_bound w _ (fun _ => SimulationFolds.late_bound ..)) fun _ => ?_
  refine next w _ (n:=r) (given_bound w _ fun _ => given_bound w _ fun _ =>
    packet_bound ..) fun _ => ?_
  refine next w _ (n:=w 8192) (given_bound w _ (fun _ => weights_bound ..)) fun _ => ?_
  refine next w _ (n:=e) (given_bound w _ fun _ => ?_) fun _ => Nat.le_refl _
  unfold e
  apply Nat.le_trans (SimulationFolds.early_bound ..)
  rw [Nat.log2_two_pow]
  exact Nat.le_refl _

end Cost

def drive := count p.hash (program p P s u rs i) ⟨0,0⟩

theorem drive_eq : (drive p P s u rs i).2 = SimulationVector.drive p P s u rs i := by
  rw [drive,counted]
  exact program_eq ..

def Within (P : Record.Plan) (fuel : Nat) (t : Usage) :=
  t.calls ≤ (height P+41)*fuel + (gold P+4) + 1 ∧
    t.bytes ≤ (height P+41)*(16*fuel*(fuel+1)) + (gold P+4)*2048 + 8192

theorem drive_bound : Within P p.fuel (drive p P s u rs i).1 := by
  have left := program_bound p P s u rs i (fun _ => 1)
  have right := program_bound p P s u rs i id
  rw [calls,prefix_calls,Nat.mul_one] at left
  rw [prefix_bytes,Nat.mul_zero,Nat.zero_add] at right
  rw [drive,counted]
  simp only [Within,Nat.zero_add]
  exact ⟨left,right⟩

#print axioms program_eq
#print axioms program_bound
#print axioms drive_eq
#print axioms drive_bound
end No.SimulationChallenges
