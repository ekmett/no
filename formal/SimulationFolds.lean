import SimulationTraffic
import FriVector

/- Meter just the adaptive fold draws and the path block following
   each completed play. The deterministic tree traversals use the
   supplied suite and are accounted for separately in SimulationWork. -/
namespace No.SimulationFolds
open Encoding (Bytes)
open NativeFri (Suite)
open NativeProjection (Selection)
open PrimeField (Residue)
open GoldCubic (E)
open GoldRouteCalls (Step eval ask read load eval_bind eval_pure eval_load eval_ask eval_guard)
open SimulationTraffic
open FriVector (Layers lookup)

section
variable {K A : Type} [Lean.Grind.Field K]
  (h : HonestFri.Hashes K) (draw : Bytes → Step K) (emit : K → Bytes)

private def play : Nat → K → K → Bytes → Array K → Step (Layers K × Bytes)
  | 0,_,_,msg,a => pure (.last (lookup a 0),msg)
  | k+1,g,s,msg,a => do
    let root := HonestFri.root (h.scalar (k+2)) (lookup a) (k+2)
    let b ← draw (msg ++ root)
    let (t,last) ← play k (g*g) (s*s) (msg ++ root ++ emit b) (FriVector.next (k+1) g s b a)
    return (.step a b t,last)

private theorem play_eq (hash : Suite) (k : Nat) (g s : K) (msg : Bytes) (a : Array K) :
    eval hash (play h draw emit k g s msg a) =
      FriVector.play h (fun m => eval hash (draw m)) emit k g s msg a := by
  induction k generalizing g s msg a with
  | zero => rfl
  | succ k ih =>
    rw [play,FriVector.play]
    simp only [eval_bind,ih,eval_pure]
    rfl

-- The terminal block is requested only on the success branch. Its
-- exact reader may itself refuse, after the request has been charged.
private def paths (k : Nat) (g s : K) (msg : Bytes) (a : Array K)
    (finish : Layers K → List CheckedPaths.Word32 → Option A) : Step A := do
  let (layers,last) ← play h draw emit k g s msg a
  let block ← ask (last ++ emit layers.final) (512*4)
  load (do
    let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) block
    finish layers words)

private theorem paths_eq (hash : Suite) (k : Nat) (g s : K) (msg : Bytes) (a : Array K)
    (finish : Layers K → List CheckedPaths.Word32 → Option A) :
    eval hash (paths h draw emit k g s msg a finish) = (do
      let (layers,last) ← FriVector.play h (fun m => eval hash (draw m)) emit k g s msg a
      let block := hash.b3 (last ++ emit layers.final) (512*4)
      let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) block
      finish layers words) := by
  simp only [paths,eval_bind,play_eq,eval_ask,eval_load,Option.bind_eq_bind,Option.bind_some]

variable (w : Nat → Nat) (hash : Suite) {cost : Nat}
  (pay : ∀ m, fee w hash (draw m) ≤ cost)

include pay in
private theorem play_bound (k : Nat) (g s : K) (msg : Bytes) (a : Array K) :
    fee w hash (play h draw emit k g s msg a) ≤ k * cost := by
  induction k generalizing g s msg a with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
  | succ k ih =>
    rw [play]
    refine step w hash (pay _) (b:=k*cost) (by rw [Nat.succ_mul,Nat.add_comm]; exact Nat.le_refl _) ?_
    intro b _
    exact step w hash (ih ..) (b:=0) (Nat.le_refl _) (fun _ _ => Nat.le_refl _)

include pay in
private theorem paths_bound (k : Nat) (g s : K) (msg : Bytes) (a : Array K)
    (finish : Layers K → List CheckedPaths.Word32 → Option A) :
    fee w hash (paths h draw emit k g s msg a finish) ≤ k*cost + w 2048 := by
  unfold paths
  refine step w hash (play_bound h draw emit w hash pay ..) (b:=w 2048) (Nat.le_refl _) ?_
  intro pair _
  exact step w hash (a:=w 2048) (b:=0) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => Nat.le_refl _)
end

def late (hash : Suite) (fuel : Nat) (sel : Selection)
    (pin table : Bytes) (l : Nat) (g s : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (a : Array (Residue sel.field)) : Step (GoldLateHonest.Tape sel.field (l+1)) :=
  let p := sel.field
  let h := GoldLateHonest.scheme hash p pin table l
  let msg := NativeFri.start p pin (GoldLateHonest.header table l) s claim
  paths h (fun m => read (NativeCalls.blocksAt p m 0 fuel)) (CausalFri.emit p)
      (l+1) g s msg a fun layers words => do
    let ids := CheckedPaths.picked (l+1) words
    if depth : layers.challenges.length = l+1 then
      if count : ids.length = 512 then return ⟨layers.challenges,ids,depth,count⟩
      else failure
    else failure

private def cubic (msg : Bytes) : Step E := do
  let stream ← ask msg (8*256)
  load (do
    guard (stream.length = 8*256)
    GoldSampler.challenge stream)

def early (hash : Suite) (n : Nat) (context : Bytes) (a : Array E) : Step FriVector.Early := do
  let d := n.log2+1
  guard (context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
  paths (GoldFriBuild.hashes hash.b3) cubic GoldMerkle.cubic.emit d
    (GoldFri.generator d) GoldFri.shift (GoldFri.start context n d) a fun layers words =>
      some ⟨layers,CheckedPaths.picked d words⟩

theorem late_eq (hash : Suite) (fuel : Nat) (sel : Selection)
    (pin table : Bytes) (l : Nat) (g s : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (a : Array (Residue sel.field)) :
    eval hash (late hash fuel sel pin table l g s claim a) =
      FriVector.late hash fuel sel pin table l g s claim a := by
  simp only [late,paths_eq,GoldRouteCalls.eval_read,NativeCalls.blocks_eq,FriVector.late,
    NativeFri.challenge]

theorem early_eq (hash : Suite) (n : Nat) (context : Bytes) (a : Array E) :
    eval hash (early hash n context a) = FriVector.early hash.b3 n context a := by
  have draw (m : Bytes) : eval hash (cubic m) = FriVector.earlyChallenge hash.b3 m := by
    simp only [cubic,eval_bind,eval_ask,eval_load,Option.bind_eq_bind,Option.bind_some]
    rfl
  simp only [early,eval_bind,eval_guard,paths_eq,draw,FriVector.early]
  rfl

theorem late_bound (w : Nat → Nat) (hash : Suite) (fuel : Nat) (sel : Selection)
    (pin table : Bytes) (l : Nat) (g s : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (a : Array (Residue sel.field)) :
    fee w hash (late hash fuel sel pin table l g s claim a) ≤ (l+1)*prefixes w 0 fuel + w 2048 := by
  have pay (m : Bytes) : fee w hash (read (NativeCalls.blocksAt sel.field m 0 fuel)) ≤
      prefixes w 0 fuel := by
    rw [fee_read]
    exact blocks w hash ..
  unfold late
  dsimp only
  exact paths_bound _ _ _ w hash pay ..

theorem early_bound (w : Nat → Nat) (hash : Suite) (n : Nat) (context : Bytes) (a : Array E) :
    fee w hash (early hash n context a) ≤ (n.log2+2)*w 2048 := by
  have pay (m : Bytes) : fee w hash (cubic m) ≤ w 2048 := Nat.le_refl _
  unfold early
  dsimp only
  refine step w hash (a:=0) (b:=(n.log2+2)*w 2048) ?_ (by omega) ?_
  · unfold guard; split <;> exact Nat.le_refl _
  · intro _ _
    rw [Nat.succ_mul]
    exact paths_bound _ _ _ w hash pay ..

#print axioms late_eq
#print axioms early_eq
#print axioms late_bound
#print axioms early_bound
end No.SimulationFolds
