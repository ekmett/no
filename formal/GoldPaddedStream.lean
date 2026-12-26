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

private def finish (p : Prefix) (P : Record.Plan) (words : List Nat) (t : Prior)
    (z : First) (sel : Selection) : Program :=
  .draw (ProtectedBytes.native sel) (by decide : 0 < 32 ∧ 32 ≤ 64) ⟨2*rows P + 3*GoldRequest.spares P,[]⟩ fun cs =>
  let n := native p P t words sel cs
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
        let e := early p P sel t z spec pads
        .done (send p P t z n e spec st)
    else .done none

def program (hash : Suite) (src : Source P) (xs : List Nat) : Program :=
  match GoldPaddedPrior.prepare P xs with
  | none => .done none
  | some words =>
    prior P fun t =>
      let p := context hash src t
      let z := start p P words t
      match ProtectedPrefix.field p P z.root with
      | none => .done none
      | some sel => finish p P words t z sel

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
    (finish p P words t z sel).run tape =
      GoldPaddedWriter.finish p P words t z sel tape := by
  simp only [finish,Program.run,GoldPaddedChunks.start,GoldPaddedWriter.finish,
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
  simp only [program,file,beginProof,Option.bind_eq_bind,Option.bind_assoc]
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

theorem exact (hash : Suite) (src : Source P) (xs : List Nat) (tape : Bytes) :
    replay (program hash src xs) tape = prove hash src.fuel src.text xs tape := by
  rw [replay_eq,program_eq,prove_eq]

#print axioms step_eq
#print axioms exact
end No.GoldPaddedStream
