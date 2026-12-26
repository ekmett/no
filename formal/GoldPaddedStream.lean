import GoldPaddedWriter
import GoldPaddedChunks

/- A caller supplies only the requested prefix of a single random tape.
   Each request ends on a whole word. No retry crosses a stage boundary. -/
namespace No.GoldPaddedStream
open Encoding (Bytes)
open GoldPaddedChunks (State)
open ProverBytes (Draw)
open GoldPaddedTape (Prior saltCount whole)
open ProtectedPrefix (Prefix rows)
open GoldPaddedWriter
open NativeProjection (Selection)
open SingleRelease (Source)
open NativeFri (Suite)
open LinkedComplete (Field)
open MerklePrefix (Pin)

inductive Program where
  | done (output : Option Bytes)
  | nonce (next : Pin → Program)
  | draw {q : Nat} (d : Draw q) (width : 0 < d.width ∧ d.width ≤ 64)
      (state : State q) (next : List (Fin q) → Program)

inductive Step where
  | done (output : Option Bytes)
  | read (n : Nat) (size : 0 < n ∧ n ≤ 65536) (next : Bytes → Program)

def Program.run : Program → Bytes → Option (Bytes × Bytes)
  | .done b, tape => b.map (·,tape)
  | .nonce next, tape =>
    let b := tape.take 32
    if h : b.length = 32 then (next ⟨b,h⟩).run (tape.drop 32) else none
  | .draw d _ s next, tape => do
    let (xs,tail) ← s.run d tape
    (next xs).run tail

def Program.step : Program → Step
  | .done b => .done b
  | .nonce next => .read 32 (by decide) fun b =>
    if h : b.length = 32 then next ⟨b,h⟩ else .done none
  | .draw d width s next =>
    if h : s.left = 0 then (next s.rev.reverse).step
    else
      have fit : 0 < s.need d ∧ s.need d ≤ 65536 := by
        have bound := GoldPaddedChunks.bounded s d (by omega) width.1
        omega
      .read (s.need d) fit fun b => .draw d width (s.step d b) next

def Step.run (s : Step) (tape : Bytes) :=
  match s with
  | .done b => b.map (·,tape)
  | .read n _ next =>
    if n ≤ tape.length then (next (tape.take n)).run (tape.drop n) else none

theorem step_eq (p : Program) (tape : Bytes) : p.step.run tape = p.run tape := by
  induction p with
  | done => rfl
  | nonce next ih =>
    by_cases h : 32 ≤ tape.length
    · simp [Program.step,Step.run,Program.run,h,List.length_take]
    · have short : (tape.take 32).length ≠ 32 := by rw [List.length_take];omega
      simp only [Program.step,Step.run,Program.run,if_neg h,dif_neg short]
  | draw d width s next ih =>
    rw [Program.step,Program.run]
    split
    · rename_i done
      rw [ih,GoldPaddedChunks.finished s d tape done]
      rfl
    · rename_i left
      rw [Step.run]
      split
      · rename_i enough
        have len : (tape.take (s.need d)).length = s.need d :=
          (List.length_take ..).trans (Nat.min_eq_left enough)
        have eq := GoldPaddedChunks.more s d (tape.drop (s.need d)) len
          (by omega) width.1
        rw [List.take_append_drop] at eq
        rw [Program.run,eq]
      · rename_i short
        rw [GoldPaddedChunks.short s d (Nat.lt_of_not_le short)]
        rfl

-- Only the semantic interpreter carries the unread tape. The IO loop
-- inspects the same public steps and obtains one exact chunk at a time.
def replay (p : Program) (tape : Bytes) : Option (Bytes × Bytes) :=
  match p.step with
  | .done b => b.map (·,tape)
  | .read n _ next =>
    if n ≤ tape.length then replay (next (tape.take n)) (tape.drop n) else none
termination_by tape.length
decreasing_by rw [List.length_drop]; omega

theorem replay_eq (p : Program) (tape : Bytes) : replay p tape = p.run tape := by
  rw [replay,← step_eq p tape,Step.run.eq_def]
  split
  · rfl
  · split
    · apply replay_eq
    · rfl
termination_by tape.length
decreasing_by rw [List.length_drop]; omega

set_option exponentiation.threshold 520
variable {P : Record.Plan}

private def prior (P : Record.Plan) (next : Prior → Program) : Program :=
  .draw (whole 64) (by decide) ⟨3,[]⟩ fun keys =>
  .nonce fun nonce =>
  .draw (whole 32) (by decide) ⟨saltCount P,[]⟩ fun salts =>
  .draw ProverBytes.gold (by decide) ⟨ProtectedBytes.firstCount P,[]⟩ fun bits =>
  next ⟨keys,nonce,SimulationStep.table P salts,bits⟩

-- Carry each level only from its original commitment to this proof's
-- openings. The stream still branches on the same checked values.
open GoldPaddedTrees.Frontier
open SaltedMerkle (Tree)

private def beginAt (commit : Commit) (p : Prefix) (P : Record.Plan) (words : List Nat) (t : Prior) :
    First × Nodes :=
  let b := GoldPaddedPrior.payload P words t.keys
  let bits := GoldPaddedPrior.bits P b t.bits
  let (root,nodes) := commit p P t.salts .bits (GoldMerkle.early.emit ∘ bits) 0
  (⟨b,bits,root⟩,nodes)

private def nativeAt (commit : Commit) (p : Prefix) (P : Record.Plan) (t : Prior) (words : List Nat)
    (sel : Selection) (cs : List (Field sel)) : Native sel × Nodes × Nodes :=
  let a := GoldPaddedTrace.build P words sel t.keys cs
  let (trace,first) := commit p P t.salts .trace (GoldRotatedLate.rowBytes ∘ a.trace) sel.field.q
  let (aux,last) := commit p P t.salts .aux (GoldRotatedLate.auxBytes ∘ a.aux) sel.field.q
  (⟨a,trace,aux⟩,first,last)

private def earlyAt (commit : Commit) (p : Prefix) (P : Record.Plan) (sel : Selection) (t : Prior) (z : First)
    (spec : GoldMix.Spec) (tail : List Goldilocks.F) : Early × Nodes × Nodes :=
  let pads := t.bits ++ tail
  let h := GoldPaddedHelpers.make z.body spec pads
  let m := GoldPaddedHelpers.mask P pads
  let (last,first) := commit p P t.salts .helper (GoldMerkle.late.emit ∘ h) sel.field.q
  let (blind,next) := commit p P t.salts .mask (GoldMerkle.cubic.emit ∘ m) sel.field.q
  (⟨h,m,last,blind⟩,first,next)

private def join (a b c d e : Nodes) : Tree → Nodes
  | .bits => a
  | .trace => b
  | .aux => c
  | .helper => d
  | .mask => e

private def sendAt (p : Prefix) (P : Record.Plan) (t : Prior) (z : First)
    {sel : Selection} (n : Native sel) (e : Early) (spec : GoldMix.Spec)
    (st : GoldPaddedVector.Start P sel) (get : Tree → Nodes) : Option Bytes :=
  let rs := roots z n e
  let ready := GoldPaddedVector.resume p P sel rs st
  let ws := ready.goldWeights.getD []
  let v := GoldPaddedHelpers.mixed spec ws z.bits e.helpers e.mask
  let pass := GoldPaddedVector.finish p P sel rs ready v
  let ids := pass.ids P sel
  let batches := openings P t.salts (GoldPaddedWriter.rows z n e) rs ids.1 ids.2 get
  pass.emit p P sel rs batches

private theorem sendAt_eq (p : Prefix) (P : Record.Plan) (t : Prior) (z : First)
    {sel : Selection} (n : Native sel) (e : Early) (spec : GoldMix.Spec)
    (st : GoldPaddedVector.Start P sel) :
    sendAt p P t z n e spec st
      (join (nodes p P t.salts .bits (GoldMerkle.early.emit ∘ z.bits) 0)
        (nodes p P t.salts .trace (GoldRotatedLate.rowBytes ∘ n.table.trace) sel.field.q)
        (nodes p P t.salts .aux (GoldRotatedLate.auxBytes ∘ n.table.aux) sel.field.q)
        (nodes p P t.salts .helper (GoldMerkle.late.emit ∘ e.helpers) sel.field.q)
        (nodes p P t.salts .mask (GoldMerkle.cubic.emit ∘ e.mask) sel.field.q)) =
      send p P t z n e spec st := by
  have replace : join (nodes p P t.salts .bits (GoldMerkle.early.emit ∘ z.bits) 0)
        (nodes p P t.salts .trace (GoldRotatedLate.rowBytes ∘ n.table.trace) sel.field.q)
        (nodes p P t.salts .aux (GoldRotatedLate.auxBytes ∘ n.table.aux) sel.field.q)
        (nodes p P t.salts .helper (GoldMerkle.late.emit ∘ e.helpers) sel.field.q)
        (nodes p P t.salts .mask (GoldMerkle.cubic.emit ∘ e.mask) sel.field.q) =
      (fun tree => nodes p P t.salts tree
        (fun i => GoldPaddedWriter.rows z n e (tree.tag,i)) sel.field.q) := by
    funext tree
    cases tree <;> rfl
  simp only [sendAt,send,replace,openings_eq]

private def finishAt (commit : Commit) (p : Prefix) (P : Record.Plan) (words : List Nat) (t : Prior)
    (z : First) (sel : Selection) (bits : Nodes) : Program :=
  .draw (ProtectedBytes.native sel) (by decide : 0 < 32 ∧ 32 ≤ 64)
    ⟨2*rows P + 3*GoldRequest.spares P,[]⟩ fun cs =>
  let (n,trace,aux) := nativeAt commit p P t words sel cs
  match ProtectedPrefix.outside p P sel z.root n.trace n.aux with
  | none => .done none
  | some u =>
    let claim := n.table.claim u
    let st := fold p P z n u claim
    if st.ok then
      match GoldPaddedMix.spec P sel u claim with
      | none => .done none
      | some spec =>
        .draw ProverBytes.gold (by decide) ⟨ProtectedBytes.remaining P,[]⟩ fun pads =>
        let (e,helper,mask) := earlyAt commit p P sel t z spec pads
        .done (sendAt p P t z n e spec st (join bits trace aux helper mask))
    else .done none

private def issue (commit : Commit) (hash : Suite) (src : Source P) (xs : List Nat) : Program :=
  match GoldPaddedPrior.prepare P xs with
  | none => .done none
  | some words =>
    prior P fun t =>
      let p := context hash src t
      let (z,bits) := beginAt commit p P words t
      match ProtectedPrefix.field p P z.root with
      | none => .done none
      | some sel => finishAt commit p P words t z sel bits

def program (hash : Suite) (src : Source P) (xs : List Nat) : Program :=
  issue direct hash src xs

private def cached (hash : Suite) (src : Source P) (xs : List Nat) : Program :=
  issue save hash src xs

@[csimp] private theorem cached_eq : @program = @cached := by
  funext P hash src xs
  rw [program,cached,save_eq]

#print axioms cached_eq

private theorem beginAt_eq (p : Prefix) (words : List Nat) (t : Prior) :
    beginAt direct p P words t =
      let z := start p P words t
      (z,nodes p P t.salts .bits (GoldMerkle.early.emit ∘ z.bits) 0) := rfl

private theorem nativeAt_eq (p : Prefix) (t : Prior) (words : List Nat)
    (sel : Selection) (cs : List (Field sel)) :
    nativeAt direct p P t words sel cs =
      let n := native p P t words sel cs
      (n,nodes p P t.salts .trace (GoldRotatedLate.rowBytes ∘ n.table.trace) sel.field.q,
        nodes p P t.salts .aux (GoldRotatedLate.auxBytes ∘ n.table.aux) sel.field.q) := rfl

private theorem earlyAt_eq (p : Prefix) (sel : Selection) (t : Prior) (z : First)
    (spec : GoldMix.Spec) (pads : List Goldilocks.F) :
    earlyAt direct p P sel t z spec pads =
      let e := early p P sel t z spec pads
      (e,nodes p P t.salts .helper (GoldMerkle.late.emit ∘ e.helpers) sel.field.q,
        nodes p P t.salts .mask (GoldMerkle.cubic.emit ∘ e.mask) sel.field.q) := by
  simp only [earlyAt,direct,early,GoldPaddedTrees.root]

private theorem prior_eq (next : Prior → Program) (tape : Bytes) :
    (prior P next).run tape =
      (GoldPaddedTape.prior P tape).bind (fun t => (next t.1).run t.2) := by
  simp only [prior,Program.run,GoldPaddedChunks.start,GoldPaddedTape.prior,
    Option.bind_eq_bind,Option.bind_assoc]
  cases hit : GoldPaddedTape.scan (whole 64) 3 tape with
  | none => rfl
  | some pair =>
    obtain ⟨keys,rest⟩ := pair
    simp only [Option.bind_some]
    split
    · simp only [Option.bind_assoc]; rfl
    · rfl

private theorem finish_eq (p : Prefix) (words : List Nat) (t : Prior)
    (z : First) (sel : Selection) (tape : Bytes) :
    (finishAt direct p P words t z sel
      (nodes p P t.salts .bits (GoldMerkle.early.emit ∘ z.bits) 0)).run tape =
      GoldPaddedWriter.finish p P words t z sel tape := by
  simp only [finishAt,nativeAt_eq,earlyAt_eq,sendAt_eq,Program.run,GoldPaddedChunks.start,GoldPaddedWriter.finish,
    GoldPaddedTape.native,GoldPaddedTape.early,Option.bind_eq_bind]
  congr 1
  funext ⟨cs,next⟩
  dsimp only
  cases ProtectedPrefix.outside p P sel z.root (native p P t words sel cs).trace (native p P t words sel cs).aux
  · rfl
  · rename_i u
    simp only [Option.bind_some]
    split
    · rename_i ok
      simp only [guard,ok,if_true,pure,Option.bind_some]
      cases GoldPaddedMix.spec P sel u ((native p P t words sel cs).table.claim u)
      · rfl
      · simp only [Program.run,Option.bind_some,GoldPaddedChunks.start,Option.bind_eq_bind]
        congr 1
        funext ⟨pads,rest⟩
        dsimp only
        cases send .. <;> rfl
    · rename_i no
      rw [guard,if_neg no]; rfl

theorem program_eq (hash : Suite) (src : Source P) (xs : List Nat) (tape : Bytes) :
    (program hash src xs).run tape = file hash src xs tape := by
  simp only [program,issue,beginAt_eq,file,beginProof,Option.bind_eq_bind,Option.bind_assoc]
  cases GoldPaddedPrior.prepare P xs
  · rfl
  · rename_i words
    rw [prior_eq]
    simp only [Option.bind_some]
    congr 1
    funext ⟨t,tail⟩
    dsimp only
    cases ProtectedPrefix.field (context hash src t) P (start (context hash src t) P words t).root
    · rfl
    · simp only [Option.bind_some,finish_eq,pure]

-- A single byte allowance includes the fixed header and the three
-- rejection scans, with a 256-bit tail parameter. No part of this
-- allowance is allocated in advance.
def limit (P : Record.Plan) :=
  let words := fun k => 3*(k+256)
  224 + 32*saltCount P +
    (8*words (ProtectedBytes.firstCount P) +
      (32*words (2*rows P + 3*GoldRequest.spares P) + 8*words (ProtectedBytes.remaining P)))

-- The early domain rounds the strict lower bound up to a power of
-- two. At an exact power of two it must therefore double.
private theorem round_strict (x : Nat) (positive : 2 ≤ x) :
    (x+1).nextPowerOfTwo = 2^(x.log2+1) := by
  have high : x < 2^(x.log2+1) := Nat.lt_log2_self
  obtain ⟨lo,hi⟩ := FriSize.padded_to (k:=x.log2+1) (by omega) (x+1) high
  unfold NativeProjection.size at lo hi
  obtain ⟨j,pow⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (x+1)
  have lt : x.log2 < j := (Nat.log2_lt (by omega)).mpr (by omega)
  exact Nat.le_antisymm (by omega) (pow.symm ▸ Nat.pow_le_pow_right (by decide) lt)

-- Arithmetic of Instance::padded_limit, with the retained payload and
-- active gates of the effective plan. The hypotheses are the existing
-- geometry checks. Each word count and byte subtotal is bounded by
-- the full sum. This result concerns the arithmetic expressions alone.
theorem limit_layout {P : Record.Plan} (lim : ProtectedSetup.Limits P) :
    let active := GoldRequest.active P
    let bytes := GoldRequest.payload P + 3*64
    let late := (active + 4*512 + 1).nextPowerOfTwo
    let n := (max bytes 231 + 2048 + 1).nextPowerOfTwo
    let salts := 4 * (3*n + 2*late)
    let bits := 8 * (n - bytes)
    let native := 2*late + 3*(late-active)
    let helpers := 3*(n-231) + 24*(n-max bytes 231)
    let remaining := helpers + 3*(2*n)
    let words := fun k => 3*(k+256)
    active + 4*512 + 1 ≤ late ∧ late ≤ 2^15 ∧ max bytes 231 + 2048 < n ∧ n ≤ 2^18 ∧
    (∀ k ∈ [salts,bits,native,helpers,remaining], k < 2^32) ∧
    limit P = 3*64 + 32 + 32*salts + 8*words bits + 32*words native + 8*words remaining ∧
    limit P < 2^29 := by
  have count := ProtectedSetup.size_eq P
  have reserve := (GoldRequest.spares_spec P).1
  have late : (GoldRequest.active P + 4*512 + 1).nextPowerOfTwo = rows P := by
    unfold ProtectedPrefix.rows NativeProjection.size at count ⊢
    exact (Nat.max_eq_right (show 2 ≤ (GoldRequest.active P+2049).nextPowerOfTwo by omega)).symm
  let bytes := GoldRequest.scalarBytes P
  let n := ProtectedBytes.earlyRows P
  have tight : max bytes 231 + 2048 < 2^18 := by
    have h : bytes + 2048 < 2^18 := lim.early
    omega
  have early : (max bytes 231 + 2048 + 1).nextPowerOfTwo = n :=
    round_strict _ (by omega)
  have room : max bytes 231 + 2048 < n := Nat.lt_log2_self
  have bound : n ≤ 2^18 := Nat.pow_le_pow_right (by decide)
    (show (max bytes 231 + 2048).log2 < 18 from (Nat.log2_lt (by omega)).mpr tight)
  have salts : 32*saltCount P = 32*(4*n+4*rows P+4*rows P+4*n+4*n) := by
    rw [GoldPaddedTape.salt_count]
    exact ProtectedBytes.length P lim.native
  have cap := lim.native
  dsimp only
  rw [late,show GoldRequest.payload P + 3*64 = bytes from rfl,early]
  refine ⟨by omega,cap,room,bound,?_,?_⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
    omega
  · unfold limit ProtectedBytes.firstCount ProtectedBytes.remaining
    rw [show ProtectedTape.body P = bytes from rfl]
    simp only [n] at *
    omega

#print axioms limit_layout

theorem exact (hash : Suite) (src : Source P) (xs : List Nat) (tape : Bytes) :
    replay (program hash src xs) tape = prove hash src.fuel src.text xs tape := by
  rw [replay_eq,program_eq,prove_eq]

#print axioms step_eq
#print axioms exact
end No.GoldPaddedStream
