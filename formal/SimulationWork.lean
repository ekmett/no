import SimulationBranch
import SimulationBackground
import SimulationCost

/- Structural work on one simulator tape. Counts refer to logical
   cells, tree nodes, sampler invocations and dictionary operations.
   No cost is assigned to arithmetic inside a cell, hash internals,
   allocation, key comparisons or the observer's own computation.
   The counting functions are used only in proofs. -/
namespace No.SimulationWork
open Encoding (Bytes)
open Goldilocks (F)
open GoldCubic (E)
open FriVector (Layers lookup)
open ProtectedPrefix (Prefix height gold layout)
open ProtectedSetup (Limits Chosen script)
open SimulationStep (L N)
open NativeProjection (Selection)
open LinkedComplete (Field generator)
open SaltedBatch.Schedule (Roots)
noncomputable section

section Transforms
variable {K : Type} [Lean.Grind.Field K]

private theorem powers (g : K) (n : Nat) (v : K) (a : Array K) :
    (FastExtend.powers g n v a).size = a.size + n := by
  induction n generalizing v a with
  | zero => rfl
  | succ n ih => rw [FastExtend.powers,ih,Array.size_push]; omega

-- Both transforms share a level plan. For each non-leaf call, count
-- its actual output cells and its single array of scaled odd terms.
def butterflies {V : Type} (run : FastExtend.Plan K → Nat → Nat → Array V) :
    FastExtend.Plan K → Nat → Nat → Nat × Nat
  | .leaf,_,_ => (0,0)
  | .stage n w child,i,d =>
    let a := butterflies run child i (2*d)
    let b := butterflies run child (i+d) (2*d)
    (a.1 + b.1 + (run (.stage n w child) i d).size, a.2 + b.2 + n)

def twiddles : FastExtend.Plan K → Nat
  | .leaf => 0
  | .stage _ w rest => w.size + twiddles rest

private theorem work {V : Type} (run : FastExtend.Plan K → Nat → Nat → Array V)
    (size : ∀ k g i d, (run (FastExtend.plan k g) i d).size = 2^k)
    (k : Nat) (g : K) (i d : Nat) :
    let plan := FastExtend.plan k g
    (run plan i d).size = 2^k ∧ (butterflies run plan i d).1 = k*2^k ∧
      2*(butterflies run plan i d).2 = k*2^k ∧ twiddles plan + 1 = 2^k := by
  induction k generalizing g i d with
  | zero => exact ⟨size ..,rfl,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨_,a,b,w⟩ := ih (g*g) i (2*d)
    obtain ⟨_,c,e,_⟩ := ih (g*g) (i+d) (2*d)
    have len := size (k+1) g i d
    rw [FastExtend.plan] at len
    simp only [FastExtend.plan,butterflies,len,twiddles,powers,Array.size_empty,
      Nat.succ_mul k,Nat.pow_succ,← Nat.mul_assoc,true_and]
    omega

def native (k : Nat) (g : K) (v : Nat → K) :=
  butterflies (FastExtend.run (fun x z => z*x) (·+·) (·-·) v) (FastExtend.plan k g) 0 1

theorem native_exact (k : Nat) (g : K) (v : Nat → K) :
    (FastExtend.transform k g v).size = 2^k ∧ (native k g v).1 = k*2^k ∧
      2*(native k g v).2 = k*2^k ∧ twiddles (FastExtend.plan k g) + 1 = 2^k :=
  work _ (FastExtend.run_size (fun x z => z*x) (·+·) (·-·) v) k g 0 1

def cubic (v : Nat → E) := butterflies (GoldExtend.transform v)

theorem cubic_exact (k : Nat) (g : F) (v : Nat → E) (i d : Nat) :
    let plan := GoldExtend.plan k g
    (GoldExtend.transform v plan i d).size = 2^k ∧ (cubic v plan i d).1 = k*2^k ∧
      2*(cubic v plan i d).2 = k*2^k ∧ twiddles plan + 1 = 2^k :=
  work _ (GoldExtend.transform_size v) k g i d

section Index
variable {A V : Type} [BEq A] [Hashable A] (key : K → A) (g : K) (a : Array V) (zero : V)

-- Count insert attempts even if a key occurred earlier. This says
-- nothing about the bucket distribution or the cost of one insert.
def fill : Nat → Nat → K → Std.HashMap A V → Std.HashMap A V × Nat
  | 0,_,_,t => (t,0)
  | n+1,i,s,t =>
    let r := fill n (i+1) (s*g) (t.insert (key s) (a[i]?.getD zero))
    (r.1,r.2+1)

theorem insertions (n i : Nat) (s : K) (t : Std.HashMap A V) :
    fill key g a zero n i s t = (FastMask.fill key g a zero n i s t,n) := by
  induction n generalizing i s t with
  | zero => rfl
  | succ n ih => rw [fill,FastMask.fill,ih]
end Index
end Transforms

variable {P : Record.Plan} (p : Prefix) (lim : Limits P)
    {sel : Selection} {u : Field sel} (ok : Chosen P sel u)

theorem masks (t : SimulationTape.Tape (script lim ok)) :
    let i := (SimulationMasks.prepare p lim ok t).2
    let l := height P
    let k := EarlyGeometry.depth (script lim ok).w
    let g := generator sel (GoldRequest.active P+2049)
    let v := FastMask.twisted l ((layout P).shift sel) t.native.val
    let cs := (ProtectedTape.inputs (script lim ok) t.early).2
    let w := FastMask.twisted k GoldFri.shift cs.val
    let plan := GoldExtend.plan (k+2) (Goldilocks.radix (k+1))
    i.late.size = 4*L P ∧ i.early.size = 4*N P ∧
      (native (l+2) g v.read).1 = (l+2)*i.late.size ∧
      2*(native (l+2) g v.read).2 = (l+2)*i.late.size ∧
      (cubic w.read plan 0 1).1 = (gold P+2)*i.early.size ∧
      2*(cubic w.read plan 0 1).2 = (gold P+2)*i.early.size ∧
      twiddles plan + 1 = i.early.size ∧
      twiddles (FastExtend.plan (l+2) g) + 1 = i.late.size := by
  intro i l k g v cs w plan
  obtain ⟨a,b,c,weights⟩ := native_exact (l+2) g v.read
  obtain ⟨d,e,f,h⟩ := cubic_exact (k+2) (Goldilocks.radix (k+1)) w.read 0 1
  change i.late.size = 2^(l+2) at a
  have early : i.early.size = 2^(k+2) := by
    dsimp only [i,SimulationMasks.prepare,SimulationMasks.cubic,GoldExtend.forward]
    exact d
  have eq : gold P = k := ProtectedDraws.Profile.depth (ProtectedPrivacy.run p lim ok)
  have left : 2^l = L P := GoldLateAccept.rows_eq lim.native
  have right : 2^k = N P := by rw [← eq]
  rw [a,early,eq]
  exact ⟨by rw [Nat.pow_add,left,Nat.mul_comm],by rw [Nat.pow_add,right,Nat.mul_comm],b,c,e,f,h,weights⟩

section Commitments
variable {K : Type}

-- Count logical hash applications in Merkle.root on an actual segment.
def nodes : Merkle.Tree K → Nat × Nat
  | .leaf _ => (1,0)
  | .branch l r => ((nodes l).1+(nodes r).1,(nodes l).2+(nodes r).2+1)

theorem segment (v : Nat → K) (j k : Nat) :
    let c := nodes (Merkle.Batch.segment v j k)
    c.1 = 2^k ∧ c.2 + 1 = c.1 := by
  induction k generalizing j with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have left := ih j
    have right := ih (j+2^k)
    simp only [Merkle.Batch.segment,nodes,Nat.pow_succ]
    omega

variable [Lean.Grind.Field K] (h : HonestFri.Hashes K) (draw : Bytes → Option K)
    (emit : K → Bytes)

structure Play (K : Type) where
  out : Option (Layers K × Bytes)
  draws : Nat
  leaves : Nat
  parents : Nat
  pairs : Nat

-- Instrument the vector recursion. A refusal pays for the current
-- commitment and attempted challenge but skips its next-layer array.
def measure : Nat → K → K → Bytes → Array K → Play K
  | 0,_,_,msg,a => ⟨some (.last (lookup a 0),msg),0,0,0,0⟩
  | k+1,g,s,msg,a =>
    let root := HonestFri.root (h.scalar (k+2)) (lookup a) (k+2)
    let cost := nodes (Merkle.Batch.segment (lookup a) 0 (k+2))
    match draw (msg ++ root) with
    | none => ⟨none,1,cost.1,cost.2,0⟩
    | some b =>
      let next := FriVector.next (k+1) g s b a
      let r := measure k (g*g) (s*s) (msg ++ root ++ emit b) next
      ⟨r.out.bind (fun (t,m) => some (.step a b t,m)),r.draws+1,cost.1+r.leaves,
        cost.2+r.parents,next.size+r.pairs⟩

theorem measured (k : Nat) (g s : K) (msg : Bytes) (a : Array K) :
    (measure h draw emit k g s msg a).out = FriVector.play h draw emit k g s msg a := by
  induction k generalizing g s msg a with
  | zero => rfl
  | succ k ih =>
    rw [measure,FriVector.play]
    cases draw (msg ++ HonestFri.root (h.scalar (k+2)) (lookup a) (k+2)) with
    | none => rfl
    | some b =>
      simp only [ih,Option.bind_eq_bind,Option.bind_some]
      rfl

theorem play_bound (k : Nat) (g s : K) (msg : Bytes) (a : Array K) :
    let r := measure h draw emit k g s msg a
    r.draws ≤ k ∧ r.leaves + 4 ≤ 4*2^k ∧ r.parents + r.draws = r.leaves ∧
      r.pairs + 2 ≤ 2*2^k := by
  induction k generalizing g s msg a with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,rfl,Nat.le_refl _⟩
  | succ k ih =>
    have cost := segment (lookup a) 0 (k+2)
    rw [measure]
    split
    · simp only [Nat.pow_succ] at cost ⊢
      omega
    · rename_i b _
      have rest := ih (g*g) (s*s)
        (msg ++ HonestFri.root (h.scalar (k+2)) (lookup a) (k+2) ++ emit b)
        (FriVector.next (k+1) g s b a)
      have len : (FriVector.next (k+1) g s b a).size = 2^(k+1) := Array.size_ofFn
      simp only [len,Nat.pow_succ] at cost ⊢
      omega

theorem played {k : Nat} {g s : K} {msg : Bytes} {a : Array K}
    {t : Layers K} {last : Bytes} (size : a.size = 2^(k+1))
    (hit : FriVector.play h draw emit k g s msg a = some (t,last)) :
    t.challenges.length = k ∧ t.cells + 4 = 4*2^k := by
  induction k generalizing g s msg a t with
  | zero =>
    rw [FriVector.play] at hit
    cases hit
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [FriVector.play] at hit
    obtain ⟨b,_,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨tail,z⟩,step,done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨len,cells⟩ := ih Array.size_ofFn step
    rw [Layers.challenges,List.length_cons,len,Layers.cells]
    rw [Nat.pow_succ,Nat.pow_succ] at size
    rw [Nat.pow_succ]
    exact ⟨rfl,by omega⟩

-- The native packet builder replays its already drawn challenges.
-- Count these pair evaluations separately, including the final two
-- outputs even though only the first is kept as the terminal.
def replayPairs (g s : K) (a : Array K) : List K → Nat
  | [] => 0
  | b::bs =>
    let next := FriVector.next (bs.length+1) g s b a
    next.size + replayPairs (g*g) (s*s) next bs

theorem replay (g s : K) (a : Array K) (bs : List K) (size : a.size = 2^(bs.length+1)) :
    let t := FriVector.replay g s a bs
    t.challenges.length = bs.length ∧ t.cells + 4 = 4*2^bs.length ∧
      replayPairs g s a bs + 2 = 2*2^bs.length := by
  induction bs generalizing g s a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    have h : (FriVector.next (bs.length+1) g s b a).size = 2^(bs.length+1) := Array.size_ofFn
    have rest := ih (g*g) (s*s) _ h
    simp only [replayPairs,FriVector.replay,Layers.challenges,Layers.cells,List.length_cons,h,
      Nat.pow_succ] at size ⊢
    omega

open Merkle.Batch (ordered paired route)

-- Each scalar opening reveals a row or visits a missing sibling
-- subtree. The bound applies separately to the paths extracted by
-- Layers.scalar and to the full roots produced by Layers.roots.
def opening (ids : List Nat) : Layers K → Nat × Nat
  | .last _ => (0,0)
  | .step a _ t =>
    let k := t.challenges.length+1
    let selected := ordered (paired k ids)
    let paths := route 0 (k+1) selected
    let rest := opening ids t
    let full := nodes (Merkle.Batch.segment (lookup a) 0 (k+1))
    (full.1+rest.1, selected.length + (paths.map fun p => 2^p.1).sum + rest.2)

theorem open_bound (ids : List Nat) (t : Layers K) :
    (opening ids t).1 + 4 = 4*2^t.challenges.length ∧
      (opening ids t).2 ≤ (opening ids t).1 := by
  induction t with
  | last => exact ⟨rfl,Nat.le_refl _⟩
  | step a b t ih =>
    let k := t.challenges.length+1
    let selected := ordered (paired k ids)
    have inside : Merkle.Batch.InRange (k+1) selected :=
      fun i mem => Merkle.Batch.paired_range k ids i (Merkle.Batch.mem_ordered.mp mem)
    have unique : selected.Nodup :=
      (Merkle.Batch.increasing _).imp fun lt => Nat.ne_of_lt lt
    have bound := SimulationStep.path inside unique 0
    have size := (segment (lookup a) 0 (k+1)).1
    simp only [Nat.pow_zero,Nat.mul_one,k,selected] at size bound
    simp only [opening,Layers.challenges,List.length_cons]
    rw [size]
    rw [Nat.pow_succ,Nat.pow_succ] at bound
    simp only [Nat.pow_succ]
    omega
end Commitments

-- Instantiate the instrumented play at the exact calls in lateTape
-- and FriVector.early. The bounds hold for every reached context,
-- including a draw that stops before the terminal is produced.
def Within {K : Type} (r : Play K) (rounds rows : Nat) :=
  r.draws ≤ rounds ∧ r.leaves + 4 ≤ 8*rows ∧ r.parents + r.draws = r.leaves ∧
    r.pairs + 2 ≤ 4*rows

private theorem within {K : Type} [Lean.Grind.Field K]
    (h : HonestFri.Hashes K) (draw : Bytes → Option K) (emit : K → Bytes)
    (k : Nat) (g s : K) (msg : Bytes) (a : Array K) :
    Within (measure h draw emit (k+1) g s msg a) (k+1) (2^k) := by
  have bound := play_bound h draw emit (k+1) g s msg a
  rw [Nat.pow_succ] at bound
  unfold Within
  omega

include lim in
theorem late_play (s : Selection) (rs : Roots) (i : FriEnvelope.Input s) (digest : Bytes) :
    let l := height P
    let pin := ProtectedDraws.start p P rs
    let g := generator s (GoldRequest.active P+2049)
    let z := (layout P).shift s
    let h := GoldLateHonest.scheme p.hash s.field pin digest l
    let start := NativeFri.start s.field pin (GoldLateHonest.header digest l) z i.claim.1
    let draw := fun m => (NativeFri.challenge p.hash p.fuel s.field m).toOption
    let emit := CausalFri.emit s.field
    let r := measure h draw emit (l+1) g z start i.late
    r.out = FriVector.play h draw emit (l+1) g z start i.late ∧ Within r (l+1) (L P) := by
  intro l pin g z h start draw emit r
  have size : 2^l = L P := GoldLateAccept.rows_eq lim.native
  rw [← size]
  exact ⟨measured ..,within ..⟩

theorem early_play (P : Record.Plan) (ctx : Bytes) (a : Array E) :
    let k := (N P).log2+1
    let g := GoldFri.generator k
    let h := GoldFriBuild.hashes p.hash.b3
    let start := GoldFri.start ctx (N P) k
    let draw := FriVector.earlyChallenge p.hash.b3
    let emit := GoldMerkle.cubic.emit
    let r := measure h draw emit k g GoldFri.shift start a
    r.out = FriVector.play h draw emit k g GoldFri.shift start a ∧ Within r k (N P) := by
  simp only [N,Nat.log2_two_pow]
  exact ⟨measured ..,within ..⟩

-- Bound both the retained layers and one traversal for all scalar
-- openings. A second traversal for roots satisfies its own bound.
def LayerBound {K : Type} [Lean.Grind.Field K] (t : Layers K) (ids : List Nat)
    (depth rows : Nat) :=
  t.challenges.length = depth+1 ∧ t.cells + 4 = 8*rows ∧
    (opening ids t).1 = t.cells ∧ (opening ids t).2 ≤ t.cells

private theorem layer_bound {K : Type} [Lean.Grind.Field K] {t : Layers K}
    (ids : List Nat) {d : Nat} (len : t.challenges.length = d+1)
    (cells : t.cells + 4 = 4*2^(d+1)) : LayerBound t ids d (2^d) := by
  have bounds := open_bound ids t
  rw [len,Nat.pow_succ] at bounds
  rw [Nat.pow_succ] at cells
  unfold LayerBound
  omega

private theorem captured {hash : GoldFri.Hash} {ctx : Bytes} {k : Nat} {a : Array E}
    {out : FriVector.Early} (size : a.size = 4*2^k)
    (hit : FriVector.early hash (2^k) ctx a = some out) :
    LayerBound out.layers out.ids k (2^k) := by
  unfold FriVector.early at hit
  simp only [Nat.log2_two_pow] at hit
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨t,last⟩,play,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨len,cells⟩ := played _ _ _ (by rw [size,Nat.pow_succ,Nat.pow_succ]; omega) play
  exact layer_bound _ len cells

theorem vectors (rs : Roots) (t : SimulationTape.Tape (script lim ok)) :
    let i := (SimulationMasks.prepare p lim ok t).2
    let pass := SimulationVector.drive p P sel u rs i
    let g := generator sel (GoldRequest.active P+2049)
    let z := (layout P).shift sel
    let ids := pass.ids P sel
    SimulationStep.requested (height P) (gold P) ids.1 ids.2 ≤ 7168 ∧
      replayPairs g z i.late pass.late.betas + 2 = 4*L P ∧
      LayerBound (FriVector.replay g z i.late pass.late.betas) ids.1 (height P) (L P) ∧
      ∀ out, pass.folds = some out → LayerBound out.layers out.ids (gold P) (N P) := by
  intro i pass g z ids
  have ⟨late,early,_⟩ := masks p lim ok t
  have depth := pass.late.depth
  have size : i.late.size = 2^(pass.late.betas.length+1) := by
    rw [depth,Nat.pow_succ,Nat.pow_succ,GoldLateAccept.rows_eq lim.native]
    change i.late.size = L P*2*2
    rw [show L P*2*2 = 4*L P by omega]
    exact late
  obtain ⟨len,cells,pairs⟩ := replay g z i.late pass.late.betas size
  rw [depth] at len cells pairs
  refine ⟨SimulationStep.requests _ _ pass.late.count pass.early.count,?_,?_,?_⟩
  · rw [Nat.pow_succ,GoldLateAccept.rows_eq lim.native] at pairs
    unfold L
    omega
  · have h : 2^height P = L P := GoldLateAccept.rows_eq lim.native
    rw [← h]
    exact layer_bound _ len cells
  · intro out hit
    unfold pass at hit
    rw [SimulationVector.folded] at hit
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp hit
    exact captured early ok

-- This is the residual program actually passed to SimulationBackground
-- after the locally answered requests have been discharged. Repeated
-- keys use one dictionary entry and consume no further draw.
theorem observer {A : Type} {n : Nat} {p : Prefix} (d : OrdinaryPrivacy.Setup p P)
    (obs : ProtectedPrivacy.Observer A n) (labels : SaltedBatch.Salts) (rs : Roots)
    (salt : List SaltedBatch.Word) (t : SimulationTape.Tape (script d.plan.limits ok))
    (draw : Nat → SaltedBatch.Word) :
    let q := SimulationBranch.requests d obs labels ok rs salt t
    let out := SimulationBackground.measure q draw
    out.value = SimulationBackground.run q draw ∧ out.draws ≤ out.reads ∧ out.reads ≤ n ∧
      ∃ frame : Option Bytes, (∀ b, frame = some b → b.length ≤ 8*2^20) ∧
        OrdinaryPrivacy.queries q ⊆ OrdinaryPrivacy.queries (obs frame) := by
  intro q out
  have bound := SimulationBackground.work q draw
  exact ⟨rfl,bound.1,bound.2,SimulationBranch.requests_subset d obs labels ok rs salt t⟩

-- Numeric ceilings for a single native and a single cubic play.
-- Include at most one additional native replay in the pair total.
-- Full roots for serialization and opening paths are charged separately
-- by open_bound. An attempted challenge may itself perform retries.
include lim in
theorem limits (late : Play (Field sel)) (early : Play E) (again : Nat)
    (l : Within late (height P+1) (L P)) (e : Within early (gold P+1) (N P))
    (repeated : again + 2 ≤ 4*L P) :
    4*L P + 4*N P ≤ 1179648 ∧
    (height P+2)*(4*L P) + (gold P+2)*(4*N P) ≤ 23199744 ∧
    late.draws + early.draws ≤ 35 ∧ late.leaves + early.leaves ≤ 2359288 ∧
    late.parents + early.parents + late.draws + early.draws = late.leaves + early.leaves ∧
    late.pairs + early.pairs + again ≤ 1310714 := by
  have small : L P ≤ 2^15 := lim.native
  have short := (GoldEnvelope.depth_bounds lim).2
  have large : N P ≤ 2^18 := Nat.pow_le_pow_right (by decide) short
  have deep : height P ≤ 15 := by
    apply Nat.le_of_not_gt
    intro bad
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ height P by omega)
    rw [GoldLateAccept.rows_eq lim.native] at high
    exact (by decide : ¬2^16 ≤ 2^15) (Nat.le_trans high small)
  have a := Nat.mul_le_mul (show height P+2 ≤ 17 by omega) (Nat.mul_le_mul_left 4 small)
  have b := Nat.mul_le_mul (show gold P+2 ≤ 20 by omega) (Nat.mul_le_mul_left 4 large)
  unfold Within at l e
  omega

-- Select the two measured calls at the same guards as drive. When
-- the native packet exists, charge a second pass over its challenges
-- for FriVector.native. Its fallback stream alone causes no replay.
private def skipped (K : Type) : Play K := ⟨none,0,0,0,0⟩

private theorem zero_work {K : Type} {k n : Nat} (pos : 0 < n) :
    Within (skipped K) k n := by
  simp [Within,skipped]
  omega

def nativePlay (P : Record.Plan) (s : Selection) (u : Field s) (rs : Roots)
    (i : FriEnvelope.Input s) : Play (Field s) :=
  match ProtectedDraws.table p P s u rs i.claim with
  | none => skipped _
  | some digest =>
    let l := height P
    let pin := ProtectedDraws.start p P rs
    let g := generator s (GoldRequest.active P+2049)
    let z := (layout P).shift s
    let h := GoldLateHonest.scheme p.hash s.field pin digest l
    let start := NativeFri.start s.field pin (GoldLateHonest.header digest l) z i.claim.1
    let draw := fun m => (NativeFri.challenge p.hash p.fuel s.field m).toOption
    measure h draw (CausalFri.emit s.field) (l+1) g z start i.late

def earlyPlay (P : Record.Plan) (s : Selection) (u : Field s) (rs : Roots)
    (i : FriEnvelope.Input s) : Play E :=
  match SimulationVector.commit p P s u rs i with
  | none => skipped _
  | some c =>
    let ctx := GoldMix.context p.hash.b3 c (GoldEnvelope.keys p rs)
    let n := N P
    if ctx.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n then
      let d := n.log2+1
      measure (GoldFriBuild.hashes p.hash.b3) (FriVector.earlyChallenge p.hash.b3)
        GoldMerkle.cubic.emit d (GoldFri.generator d) GoldFri.shift (GoldFri.start ctx n d) i.early
    else skipped _

theorem branch (rs : Roots) (t : SimulationTape.Tape (script lim ok)) :
    let i := (SimulationMasks.prepare p lim ok t).2
    let pass := SimulationVector.drive p P sel u rs i
    let late := nativePlay p P sel u rs i
    let early := earlyPlay p P sel u rs i
    let again := if pass.packet.isSome then
      replayPairs (generator sel (GoldRequest.active P+2049)) ((layout P).shift sel)
        i.late pass.late.betas else 0
    i.late.size + i.early.size ≤ 1179648 ∧
    (height P+2)*i.late.size + (gold P+2)*i.early.size ≤ 23199744 ∧
    late.draws + early.draws ≤ 35 ∧ late.leaves + early.leaves ≤ 2359288 ∧
    late.parents + early.parents + late.draws + early.draws = late.leaves + early.leaves ∧
    late.pairs + early.pairs + again ≤ 1310714 := by
  intro i pass late early again
  have left : 0 < L P := by
    rw [L,← GoldLateAccept.rows_eq lim.native]
    exact Nat.two_pow_pos _
  have right : 0 < N P := Nat.two_pow_pos _
  have a : Within late (height P+1) (L P) := by
    unfold late nativePlay
    split
    · exact zero_work left
    · exact (late_play p lim sel rs i _).2
  have b : Within early (gold P+1) (N P) := by
    unfold early earlyPlay
    split
    · exact zero_work right
    · dsimp only
      split
      · have bound := (early_play p P (GoldMix.context p.hash.b3 ‹Bytes›
          (GoldEnvelope.keys p rs)) i.early).2
        simpa only [N,Nat.log2_two_pow] using bound
      · exact zero_work right
  have c : again + 2 ≤ 4*L P := by
    unfold again
    split
    · exact Nat.le_of_eq (vectors p lim ok rs t).2.1
    · omega
  have ⟨len,wide,_⟩ := masks p lim ok t
  change i.late.size = 4*L P at len
  change i.early.size = 4*N P at wide
  rw [len,wide]
  exact limits lim late early again a b c

#print axioms native_exact
#print axioms cubic_exact
#print axioms insertions
#print axioms masks
#print axioms measured
#print axioms play_bound
#print axioms replay
#print axioms open_bound
#print axioms late_play
#print axioms early_play
#print axioms vectors
#print axioms observer
#print axioms limits
#print axioms branch
end
end No.SimulationWork
