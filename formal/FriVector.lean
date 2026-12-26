import GoldLateHonest
import GoldFriRead
import GoldWindows

/- Choice-free FRI on a supplied evaluation vector. Store the values
   on the actual coset at each round. Off-domain function values never
   enter a root, challenge, path or opening. -/
namespace No.FriVector
open Encoding
open Sampling (Transcript values)
open HonestFri (Hashes atIndex betas terminal)
open Merkle.Batch (paired)

inductive Layers (F : Type) where
  | last (c : F)
  | step (rows : Array F) (beta : F) (tail : Layers F)

variable {F : Type}

def Layers.challenges : Layers F → List F
  | .last _ => []
  | .step _ b t => b :: t.challenges

def Layers.final : Layers F → F
  | .last c => c
  | .step _ _ t => t.final

variable [Lean.Grind.Field F]

def lookup (a : Array F) (i : Nat) : F := a[i]?.getD 0

-- k remaining folds means 2^(k+1) entries in natural order.
def tabulate (k : Nat) (g s : F) (v : F → F) : Array F :=
  Array.ofFn fun i : Fin (2^(k+1)) => atIndex g s v i.val

def next (k : Nat) (g s beta : F) (a : Array F) : Array F :=
  Array.ofFn fun i : Fin (2^k) =>
    Fri.pair beta (s*g^i.val) (lookup a i.val) (lookup a (2^k+i.val))

-- The coefficient of the difference is geometric. Compute its initial
-- value and ratio once per round. Inversion is total, so this also
-- covers a zero generator or shift and fields of characteristic two.
private def nextFast (k : Nat) (g s beta : F) (a : Array F) : Array F :=
  let n := 2^k
  let half := (2 : F)⁻¹
  let weights := GoldWindows.geometric n g⁻¹ (beta * half * s⁻¹)
  Array.ofFn fun i : Fin n =>
    let x := lookup a i.val
    let y := lookup a (n+i.val)
    (x+y)*half + (x-y)*lookup weights i.val

@[csimp] private theorem next_fast : @next = @nextFast := by
  funext F inst k g s beta a
  unfold next nextFast
  congr 1
  funext i
  have inverse (j : Nat) : (g^j)⁻¹ = g⁻¹^j := by
    induction j with
    | zero => simp only [Lean.Grind.Semiring.pow_zero,Lean.Grind.Field.inv_one]
    | succ j ih =>
      rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Field.inv_mul,ih,Lean.Grind.Semiring.pow_succ]
  simp only [lookup,GoldWindows.geometric_eq _ _ _ i.isLt,Fri.pair,
    Lean.Grind.Field.div_eq_mul_inv,Lean.Grind.Field.inv_mul,inverse]
  grind

#print axioms next_fast

def capture (g s : F) : Transcript F → Layers F
  | .constant c => .last c
  | .step v b t =>
    .step (tabulate ((betas t).length+1) g s v) b (capture (g*g) (s*s) t)

def play (h : Hashes F) (draw : Bytes → Option F) (emit : F → Bytes) :
    Nat → F → F → Bytes → Array F → Option (Layers F × Bytes)
  | 0,_,_,msg,a => some (.last (lookup a 0),msg)
  | k+1,g,s,msg,a => do
    let root := HonestFri.root (h.scalar (k+2)) (lookup a) (k+2)
    let b ← draw (msg ++ root)
    let (t,last) ← play h draw emit k (g*g) (s*s) (msg ++ root ++ emit b) (next (k+1) g s b a)
    return (.step a b t,last)

-- Replay a fixed list of already issued challenges.
def replay (g s : F) (a : Array F) : List F → Layers F
  | [] => .last (lookup a 0)
  | b::bs => .step a b (replay (g*g) (s*s) (next (bs.length+1) g s b a) bs)

variable {k : Nat} {g s : F} {v : F → F}

theorem lookup_tabulate (g s : F) (v : F → F) {i : Nat} (hi : i < 2^(k+1)) :
    lookup (tabulate k g s v) i = atIndex g s v i := by
  simp [lookup,tabulate,hi]

theorem tabulate_eq {w : F → F}
    (same : ∀ x ∈ Coset.points (2*2^k) g s, v x = w x) :
    tabulate k g s v = tabulate k g s w := by
  unfold tabulate
  congr 1
  funext i
  exact same _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr (by rw [← Nat.pow_succ']; exact i.isLt),rfl⟩)

theorem next_eq {w : F → F} (odd : (2:F) ≠ 0) (cert : g^(2^k) = -1) (nz : s ≠ 0)
    (beta : F) (fold : ∀ x ∈ Coset.points (2^k) g s, x ≠ 0 → Fri.pair beta x (v x) (v (-x)) = w (x*x)) :
    next k g s beta (tabulate k g s v) =
      Array.ofFn (fun i : Fin (2^k) => atIndex (g*g) (s*s) w i.val) := by
  rw [next]
  congr 1
  funext i
  have small := i.isLt
  have live : s*g^i.val ≠ 0 :=
    Coset.nonzero cert odd nz _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr (by omega),rfl⟩)
  rw [lookup_tabulate _ _ _ (by rw [Nat.pow_succ]; omega),
      lookup_tabulate _ _ _ (by rw [Nat.pow_succ]; omega),atIndex,atIndex,atIndex,
      Coset.paired_index cert,fold _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr small,rfl⟩) live,Coset.product_power]
  grind

theorem root_eq (h : Hashes F) (k : Nat) (g s : F) (v : F → F) :
    HonestFri.root (h.scalar (k+1)) (lookup (tabulate k g s v)) (k+1) =
      HonestFri.root (h.scalar (k+1)) (atIndex g s v) (k+1) := by
  unfold HonestFri.root
  apply congrArg (Merkle.root _)
  exact GoldLateHonest.segment_eq (fun i _ hi => lookup_tabulate _ _ _ (by simpa using hi))

theorem replay_eq (t : Transcript F) (odd : (2:F) ≠ 0)
    (cert : g^(2^(betas t).length) = -1) (nz : s ≠ 0)
    (all : ∀ x ∈ Coset.points (2*2^(betas t).length) g s, Sampling.accepts t x) :
    replay g s (tabulate (betas t).length g s (values t)) (betas t) = capture g s t := by
  induction t generalizing g s with
  | constant c =>
    rw [betas,replay,capture,lookup_tabulate _ _ _ (Nat.two_pow_pos _)]
    rfl
  | step v b t ih =>
    simp only [betas,List.length_cons,values] at cert all ⊢
    have good (x) (live : x ∈ Coset.points (2^((betas t).length+1)) g s) :=
      all x (by rw [Coset.opposite _ cert]; exact List.mem_append_left _ live)
    rw [replay,capture,next_eq (w:=values t) odd cert nz _ (fun x hx _ => (good x hx).1)]
    rw [Nat.pow_succ'] at cert good
    refine congrArg (Layers.step _ b) (ih (Coset.squared_certificate cert) (by grind) ?_)
    intro y mem
    rw [← Coset.square_half] at mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact (good x hx).2

theorem challenges (t : Transcript F) (g s : F) :
    (capture g s t).challenges = betas t := by
  induction t generalizing g s with
  | constant => rfl
  | step v b t ih => rw [capture,Layers.challenges,ih,betas]

theorem final (t : Transcript F) (g s : F) : (capture g s t).final = terminal t := by
  induction t generalizing g s with
  | constant => rfl
  | step v b t ih => rw [capture,Layers.final,ih,terminal]

def Layers.roots (h : Hashes F) : Layers F → List Bytes
  | .last _ => []
  | .step a _ t =>
    let k := t.challenges.length+2
    HonestFri.root (h.scalar k) (lookup a) k :: t.roots h

def Layers.scalar (h : Hashes F) (ids : List Nat) : Layers F → BatchBytes.Layers F
  | .last c => .last c
  | .step a b t =>
    let k := t.challenges.length+1
    let root := HonestFri.root (h.scalar (k+1)) (lookup a) (k+1)
    let batch := HonestFri.opened (h.scalar (k+1)) (lookup a) (k+1) (paired k ids)
    .step root b batch (t.scalar h ids)

theorem roots (h : Hashes F) (t : Transcript F) (g s : F) :
    (capture g s t).roots h = HonestFri.roots h g s t := by
  induction t generalizing g s with
  | constant => rfl
  | step v b t ih =>
    simp only [capture,Layers.roots,challenges,root_eq,ih,HonestFri.roots,
      HonestFri.commitment,betas,List.length_cons,values]

theorem opened_in_range {A : Type} (k : Nat) (hs : Merkle.Batch.Digests A Bytes)
    {a b : Nat → A} (same : ∀ i, i < 2^k → a i = b i)
    {ids} (bounded : Merkle.Batch.InRange k ids) :
    HonestFri.opened hs a k ids = HonestFri.opened hs b k ids := by
  have inside : Merkle.Batch.InRange k (Merkle.Batch.ordered ids) :=
    fun i mem => bounded i (Merkle.Batch.mem_ordered.mp mem)
  simp only [HonestFri.opened,HonestFri.packetFor,BatchBytes.Batch.mk.injEq]
  constructor
  · exact List.map_congr_left (fun i mem => same _ (inside i mem))
  · apply List.map_congr_left
    intro a mem
    obtain ⟨low,lt⟩ := Merkle.Batch.route_range inside 0 a mem
    rw [Nat.zero_add] at low lt
    unfold Merkle.Batch.atNode
    apply congrArg (Merkle.root _)
    apply GoldLateHonest.segment_eq
    intro i _ hi
    apply same
    rw [Nat.shiftLeft_eq,← Nat.succ_mul] at hi
    have size := Nat.mul_le_mul_right (2^a.1) lt
    rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt low)] at size
    exact Nat.lt_of_lt_of_le hi size

-- A paired opening reads only the finite table, both for rows and
-- for the siblings on the authentication frontier.
theorem opened_eq {A : Type} (h : Merkle.Batch.Digests A Bytes)
    (k : Nat) (ids : List Nat) {a b : Nat → A} (agree : ∀ i < 2^(k+1), a i = b i) :
    HonestFri.opened h a (k+1) (paired k ids) =
    HonestFri.opened h b (k+1) (paired k ids) := by
  exact opened_in_range _ _ agree (Merkle.Batch.paired_range _ _)

private theorem opened (h : Hashes F) (k : Nat) (g s : F) (v : F → F) (ids : List Nat) :
    HonestFri.opened (h.scalar (k+1)) (lookup (tabulate k g s v)) (k+1) (paired k ids) =
    HonestFri.opened (h.scalar (k+1)) (atIndex g s v) (k+1) (paired k ids) := by
  exact opened_eq _ _ _ (fun _ hi => lookup_tabulate _ _ _ hi)

theorem scalar (h : Hashes F) (ids : List Nat) (t : Transcript F) (g s : F) :
    (capture g s t).scalar h ids = HonestFri.scalar h ids g s t := by
  induction t generalizing g s with
  | constant => rfl
  | step v b t ih =>
    simp only [capture,Layers.scalar,challenges,root_eq,opened,ih,HonestFri.scalar,
      HonestFri.commitment,betas,List.length_cons,values]

open GoldCubic (E)
open GoldMerkle (cubic)
open CausalFri (Strategy)
open PrimeField (Residue)
open NativeProjection (Selection)

def earlyChallenge (hash : GoldFri.Hash) (input : Bytes) : Option E := do
  let stream := hash input (8*256)
  guard (stream.length = 8*256)
  GoldSampler.challenge stream

private theorem squareNZ {x : F} (nz : x ≠ 0) : x*x ≠ 0 := by grind

def save (g s : F) (result : Transcript F × Bytes) :=
  (capture g s result.1,result.2)

theorem early_play (hash : GoldFri.Hash) (msg : Bytes)
    {g s : E} {v : E → E} (a : Strategy E k v)
    (cert : g^(2^k) = -1) (nz : s ≠ 0) :
    play (GoldFriBuild.hashes hash) (earlyChallenge hash) cubic.emit k g s msg (tabulate k g s v) =
      (GoldFriBuild.play hash g s msg a).map (save g s) := by
  induction a generalizing g s msg with
  | last c =>
    rw [play,lookup_tabulate _ _ _ (Nat.two_pow_pos _)]
    rfl
  | @step r v child fold more ih =>
    rw [play,root_eq,GoldFriBuild.play]
    generalize msg ++ HonestFri.root ((GoldFriBuild.hashes hash).scalar (r+2))
      (atIndex g s v) (r+2) = msg'
    by_cases width : (hash msg' (8*256)).length = 8*256
    · simp only [earlyChallenge,guard,width,if_true,pure,
        Option.bind_eq_bind,Option.bind_some]
      cases draw : GoldSampler.challenge (hash msg' (8*256)) with
      | none => rfl
      | some beta =>
        simp only [Option.bind_some]
        rw [next_eq GoldCubic.odd cert nz beta (fun x _ => fold beta x)]
        rw [Nat.pow_succ'] at cert
        have eq := ih beta (msg' ++ cubic.emit beta) (Coset.squared_certificate cert) (squareNZ nz)
        unfold tabulate at eq
        rw [eq]
        cases small : GoldFriBuild.play hash (g*g) (s*s) (msg' ++ cubic.emit beta) (more beta) with
        | none => rfl
        | some pair =>
          obtain ⟨t,last⟩ := pair
          have len := (GoldFriBuild.replay small).1
          simp [save,capture,len]
    · simp [earlyChallenge,guard,width]; rfl

theorem late_play {p : PrimeField.Modulus} (hash : NativeFri.Suite) (fuel : Nat)
    (h : Hashes (Residue p)) (msg : Bytes) {g s : Residue p} {v : Residue p → Residue p}
    (a : Strategy (Residue p) k v) (odd : (2 : Residue p) ≠ 0)
    (cert : g^(2^k) = -1) (nz : s ≠ 0) :
    play h (fun m => (NativeFri.challenge hash fuel p m).toOption) (CausalFri.emit p)
      k g s msg (tabulate k g s v) =
      (CausalFri.play hash fuel h g s msg a).toOption.map (save g s) := by
  induction a generalizing g s msg with
  | last c =>
    rw [play,lookup_tabulate _ _ _ (Nat.two_pow_pos _)]
    rfl
  | @step r v child fold more ih =>
    rw [play,root_eq,CausalFri.play]
    generalize msg ++ HonestFri.root (h.scalar (r+2)) (atIndex g s v) (r+2) = msg'
    cases draw : NativeFri.challenge hash fuel p msg' with
    | error => rfl
    | ok beta =>
      simp only [Except.toOption,Option.bind_some,Except.bind,Bind.bind]
      rw [next_eq odd cert nz beta (fun x _ => fold beta x)]
      rw [Nat.pow_succ'] at cert
      have eq := ih beta (msg' ++ CausalFri.emit p beta)
        (Coset.squared_certificate cert) (squareNZ nz)
      unfold tabulate Except.toOption at eq
      rw [eq]
      cases small : CausalFri.play hash fuel h (g*g) (s*s)
          (msg' ++ CausalFri.emit p beta) (more beta) with
      | error => rfl
      | ok pair =>
        obtain ⟨t,last⟩ := pair
        have len := (CausalFri.replay small).1
        change some (Layers.step _ _ (capture (g*g) (s*s) t),last) =
          some (capture g s (.step v beta t),last)
        rw [capture,len]

-- No field operation or hash consults an off-coset table value.
-- This wrapper preserves refusal (including a malformed query block).
def late (hash : NativeFri.Suite) (fuel : Nat) (sel : Selection)
    (pin table : Bytes) (l : Nat) (g s : Residue sel.field) (claim : Air.Row (Residue sel.field))
    (a : Array (Residue sel.field)) : Option (GoldLateHonest.Tape sel.field (l+1)) := do
  let p := sel.field
  let h := GoldLateHonest.scheme hash p pin table l
  let msg := NativeFri.start p pin (GoldLateHonest.header table l) s claim
  let (layers,seed) ← play h (fun m => (NativeFri.challenge hash fuel p m).toOption)
    (CausalFri.emit p) (l+1) g s msg a
  let block := hash.b3 (seed ++ CausalFri.emit p layers.final) (512*4)
  let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) block
  let ids := CheckedPaths.picked (l+1) words
  if depth : layers.challenges.length = l+1 then
    if count : ids.length = 512 then return ⟨layers.challenges,ids,depth,count⟩
    else failure
  else failure

section Late
variable {sel : Selection} {l : Nat} {g s : Residue sel.field}
  {v : Residue sel.field → Residue sel.field}

private theorem late_cells (cert : g^(2*2^l) = -1) {w : Residue sel.field → Residue sel.field}
    (same : ∀ x ∈ CausalFri.extension (2^l) g s, w x = v x) :
    tabulate (l+1) g s w = tabulate (l+1) g s v := by
  apply tabulate_eq
  rw [Nat.pow_succ',Coset.opposite _ cert]
  exact same

theorem late_eq (hash : NativeFri.Suite) (fuel : Nat) (pin table : Bytes)
    (claim : Air.Row (Residue sel.field))
    (cert : g^(2*2^l) = -1) (nz : s ≠ 0)
    (fit : Composition.Fits (CausalFri.extension (2^l) g s) (2^(l+1)-1) v) :
    late hash fuel sel pin table l g s claim (tabulate (l+1) g s v) =
      GoldLateHonest.draw hash fuel sel pin table l g s claim v := by
  have same := late_cells (sel:=sel) cert fit.choose_spec.2
  have step := late_play hash fuel (GoldLateHonest.scheme hash sel.field pin table l)
    (NativeFri.start sel.field pin (GoldLateHonest.header table l) s claim)
    (Classical.choice (CausalFri.strategy (r:=l+1) (PrimeField.checked_odd sel.passed)
      fit.choose_spec.1)) (PrimeField.checked_odd sel.passed)
    (show g^(2^(l+1) : Nat) = -1 by rw [Nat.pow_succ',cert]) nz
  unfold late GoldLateHonest.draw GoldLateHonest.run
  rw [dif_pos fit]
  dsimp only
  rw [← same,step]
  simp only [Option.bind_eq_bind,Option.bind_map,Function.comp_def,save,challenges,final]

theorem late_layers (tape : GoldLateHonest.Tape sel.field (l+1))
    (cert : g^(2*2^l) = -1) (nz : s ≠ 0)
    (fit : Composition.Fits (CausalFri.extension (2^l) g s) (2^(l+1)-1) v) :
    replay g s (tabulate (l+1) g s v) tape.betas =
      capture g s (GoldLateHonest.folded sel l g s v tape) := by
  let t := GoldLateHonest.folded sel l g s v tape
  rw [← tape.depth] at fit
  have facts := FoldedScaled.fold_ok (odd:=PrimeField.checked_odd sel.passed) fit
  have bs : betas t = tape.betas := facts.1
  have len := (congrArg List.length bs).trans tape.depth
  have order : g^(2^(betas t).length) = -1 := by rw [len,Nat.pow_succ',cert]
  have ok := replay_eq t (PrimeField.checked_odd sel.passed) order nz
    (fun x hx => facts.2.2 x (Coset.nonzero order (PrimeField.checked_odd sel.passed) nz x hx))
  rw [len,bs,late_cells (sel:=sel) (w:=values t) cert facts.2.1] at ok
  exact ok
end Late

structure Early where
  layers : Layers E
  ids : List Nat

def early (hash : GoldFri.Hash) (n : Nat) (context : Bytes) (a : Array E) :
    Option Early := do
  let d := n.log2+1
  guard (context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n)
  let (layers,last) ← play (GoldFriBuild.hashes hash) (earlyChallenge hash)
    cubic.emit d (GoldFri.generator d) GoldFri.shift (GoldFri.start context n d) a
  let bytes := hash (last ++ cubic.emit layers.final) (512*4)
  let words ← BatchBytes.exactRead (BatchBytes.many NativeFri.words 512) bytes
  return ⟨layers,CheckedPaths.picked d words⟩

def ofOutput (n : Nat) (out : GoldFriBuild.Output) : Early :=
  ⟨capture (GoldFri.generator (n.log2+1)) GoldFri.shift out.t,out.ids⟩

def earlyTable (n : Nat) (v : E → E) :=
  tabulate (n.log2+1) (GoldFri.generator (n.log2+1)) GoldFri.shift v

theorem early_eq (hash : GoldFri.Hash) (context : Bytes) {n : Nat} {v : E → E}
    (fit : Composition.Fits (GoldFriBuild.domain n) (2*n-1) v) :
    early hash n context (earlyTable n v) = (GoldFriBuild.build hash n context v).map (ofOutput n) := by
  unfold early GoldFriBuild.build GoldFriBuild.run
  dsimp only
  by_cases ok : context.length = 32 ∧ 256 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n
  · have ⟨_,lo,hi,pow⟩ := ok
    have rate : 2^(n.log2+1) = 2*n := by rw [Nat.pow_succ',pow]
    have size : n.log2 < 31 := (Nat.log2_lt (by omega)).mpr (by omega)
    have low : Composition.Fits (GoldFriBuild.domain n) (2^(n.log2+1)-1)
        (GoldFriBuild.restrict n v) := by
      rw [rate]
      exact ⟨fit.choose,fit.choose_spec.1,fun x hx => by
        rw [fit.choose_spec.2 x hx,GoldFriBuild.restrict,if_pos hx]⟩
    have same : earlyTable n low.choose = earlyTable n v := by
      apply tabulate_eq
      intro x hx
      rw [rate,show 2*(2*n) = 4*n by omega] at hx
      have live : x ∈ GoldFriBuild.domain n := hx
      rw [low.choose_spec.2 x live,GoldFriBuild.restrict,if_pos live]
    have run := early_play (g:=GoldFri.generator (n.log2+1)) (s:=GoldFri.shift) hash (GoldFri.start context n (n.log2+1))
      (Classical.choice (CausalFri.strategy (r:=n.log2+1) GoldCubic.odd low.choose_spec.1))
      (GoldCubic.radix_ok size) (EarlyGeometry.shift_nonzero GoldCubic.encoding)
    simp only [guard,if_pos ok,pure,Option.bind_eq_bind,Option.bind_some,dif_pos low]
    unfold earlyTable at *
    rw [← same,run]
    simp only [Option.bind_map,Option.map_bind,Function.comp_def,save,ofOutput,
      Option.map_some,final]
  · simp [guard,ok]
    rfl

def earlyBytes (hash : GoldFri.Hash) (out : Early) :=
  let h := GoldFriBuild.hashes hash
  (out.layers.roots h).flatten ++ cubic.emit out.layers.final ++
    HonestFri.batches cubic.emit (out.layers.scalar h out.ids)

theorem bytes_eq (hash : GoldFri.Hash) (n : Nat) (out : GoldFriBuild.Output) :
    earlyBytes hash (ofOutput n out) = GoldFriRead.stream hash n out := by
  simp only [earlyBytes,ofOutput,roots,final,scalar,GoldFriRead.stream,GoldFriBuild.prefixBytes,
    GoldFriRead.body]

-- Late framing places the first commitment in a separate header.
-- The same transcript is used for the path key and the scalar batches.
section Native
variable {sel : Selection} {l : Nat} {g s : Residue sel.field}
  {v : Residue sel.field → Residue sel.field}
  (hash : NativeFri.Suite) (pin table : Bytes) (claim : Air.Row (Residue sel.field))
  (tape : GoldLateHonest.Tape sel.field (l+1)) (u : Residue sel.field)
  (weights : List (Residue sel.field))

-- Replay the folded vectors once. Both interpreters read the path
-- block from this transcript before serializing the scalar openings.
def nativeBody (hash : NativeFri.Suite) (pin table : Bytes)
    (claim : Air.Row (Residue sel.field)) (tape : GoldLateHonest.Tape sel.field (l+1))
    (u : Residue sel.field) (weights : List (Residue sel.field))
    (g s : Residue sel.field) (a : Array (Residue sel.field)) :
    NativeFri.Transcript sel.field × (Unit → Bytes) :=
  let p := sel.field
  let h := GoldLateHonest.scheme hash p pin table l
  let t := replay g s a tape.betas
  let rs := t.roots h
  let head := {GoldLateHonest.header table l with initial := rs.head?.getD []}
  let before : NativeFri.Transcript p := ⟨head,claim,g,s,u,weights,rs,tape.betas,t.final,[]⟩
  (before,fun _ => HonestFri.batches (CausalFri.emit p) (t.scalar h tape.ids))

def native (hash : NativeFri.Suite) (pin table : Bytes)
    (claim : Air.Row (Residue sel.field)) (tape : GoldLateHonest.Tape sel.field (l+1))
    (u : Residue sel.field) (weights : List (Residue sel.field))
    (g s : Residue sel.field) (a : Array (Residue sel.field)) :
    NativeFri.Transcript sel.field × Bytes :=
  let (before,body) := nativeBody (sel:=sel) hash pin table claim tape u weights g s a
  let transcript := {before with draws := (GoldLateHonest.query hash pin before).getD []}
  (transcript,body ())

theorem native_eq (cert : g^(2*2^l) = -1) (nz : s ≠ 0)
    (fit : Composition.Fits (CausalFri.extension (2^l) g s) (2^(l+1)-1) v) :
    native (sel:=sel) hash pin table claim tape u weights g s (tabulate (l+1) g s v) =
      (GoldLateHonest.transcript hash sel pin table l g s claim v tape u weights,
       HonestFri.batches (CausalFri.emit sel.field)
         (HonestFri.scalar (GoldLateHonest.scheme hash sel.field pin table l)
           tape.ids g s (GoldLateHonest.folded sel l g s v tape))) := by
  let h := GoldLateHonest.scheme hash sel.field pin table l
  let t := GoldLateHonest.folded sel l g s v tape
  have len : (betas t).length = l+1 := by
    rw [← tape.depth] at fit
    exact (congrArg List.length
      (FoldedScaled.fold_ok (odd:=PrimeField.checked_odd sel.passed) fit).1).trans tape.depth
  have first : (HonestFri.roots h g s t).head?.getD [] = HonestFri.commitment h g s t := by
    cases eq : t with
    | constant => rw [eq] at len; contradiction
    | step => rfl
  unfold h t at first
  simp only [native,nativeBody,late_layers (sel:=sel) tape cert nz fit,roots,first,scalar,final]
  rfl
end Native

theorem early_stream (hash : GoldFri.Hash) (context : Bytes) {n : Nat} {v : E → E}
    (fit : Composition.Fits (GoldFriBuild.domain n) (2*n-1) v) :
    (early hash n context (earlyTable n v)).map (earlyBytes hash) =
      (GoldFriBuild.build hash n context v).map (GoldFriRead.stream hash n) := by
  rw [early_eq hash context fit,Option.map_map]
  exact congrArg (fun f => (GoldFriBuild.build hash n context v).map f)
    (funext (bytes_eq hash n))


-- The stored, nonterminal layer arrays have geometric lengths.
-- Even when all are kept for opening queries, the total is less
-- than twice the input length. This counts cells, not hash calls.
def Layers.cells : Layers F → Nat
  | .last _ => 0
  | .step a _ t => a.size + t.cells

theorem stored (g s : F) (t : Transcript F) :
    (capture g s t).cells + 4 = 2^(betas t).length*4 := by
  induction t generalizing g s with
  | constant => rfl
  | step v b t ih =>
    simp only [capture,Layers.cells,tabulate,Array.size_ofFn,betas,List.length_cons,Nat.pow_succ]
    have := ih (g*g) (s*s)
    omega

-- Eight evaluations, two folds. Check the final two identical
-- endpoints against the degree-three formula in the cubic field.
#guard Id.run do
  let g := GoldFri.generator 2
  let s := GoldFri.shift
  let b := GoldCubic.ofTriple (7,2,1)
  let c := GoldCubic.ofTriple (9,1,3)
  let a := tabulate 2 g s (fun x => 3+x*(5+x*(7+x*11)))
  let y := next 2 g s b a
  let z := next 1 (g*g) (s*s) c y
  let endpoint := 3+5*b+c*(7+11*b)
  return decide (z = #[endpoint,endpoint] ∧
    (replay g s a [b,c]).final = endpoint ∧ (replay g s a [b,c]).cells = 12)

#print axioms late_eq
#print axioms native_eq
#print axioms early_eq
#print axioms early_stream
#print axioms stored
end No.FriVector
