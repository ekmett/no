import SeriesStream
import SeriesAdaptiveRelease

/- The private request selects a job from the existing command line
   preparations. All command slots retain their own handles. -/
namespace No.Series.Adaptive.Stream
set_option autoImplicit false
open Encoding (Bytes)
open LinkedBatch (Link Caller)
open GoldAdmissionStream (Input)
open GoldLFSearchPrivacy (pack Policy job)
open NativeCalls (Program)
variable {A B : Type}

def arithmetic (d : GoldAdmissionBatch.Case) (v : Choice B) (entropy file : Input) :
    Command B where
  link := d.source.link
  input := v
  writer := fun past h => GoldAdmission.prepareWriter h 256 .padded d.plan (v past)
  reader := fun h => GoldAdmission.prepareVerifier h 256 .padded d.plan d.relation
  entropy := entropy
  file := file
  prepared := fun _ ok => GoldAdmissionStream.arithmetic d ok

def marked (d : GoldAdmissionAdaptive.Case) (v : Choice B) (entropy file : Input) :
    Command B where
  link := d.link
  input := v
  writer := fun past h =>
    (PublicAdmission.writer h 256 .padded d.plan d.relation (v past)).map Prod.snd
  reader := fun h => PublicAdmission.prepare h 256 .padded d.plan d.relation d.claims
  entropy := entropy
  file := file
  prepared := fun _ ok => (GoldAdmissionStream.marked d ok).2

-- A graph job projects that graph to the same checked record and uses
-- the same claim and source reader as the mixed interface.
theorem graph_prepared (d : GoldLFAdaptive.Case) {g : ByteArray} (ok : d.link.ready g) :
    GoldAdmissionStream.Prepared d.link g
      (fun h => GoldLFAdmission.writer h 256 .padded d.source g)
      (fun h => (GoldLFAdmission.prepare h 256 .padded d.source).map Prod.snd) := by
  obtain ⟨full,found,prepared⟩ := (GoldAdmissionStream.spine d (request:=some g) ok).2
  refine ⟨ok,?_,prepared.read⟩
  intro h
  obtain ⟨program,write,run⟩ := prepared.write h
  exact ⟨program,write,fun tape =>
    (run tape).trans (GoldLFAdmission.issue_eq found h .padded tape).symm⟩

def graph (d : GoldLFAdaptive.Case) (v : Choice B) (entropy file : Input) :
    Command B where
  link := d.link
  input := v
  writer := fun past h => GoldLFAdmission.writer h 256 .padded d.source (v past)
  reader := fun h => (GoldLFAdmission.prepare h 256 .padded d.source).map Prod.snd
  entropy := entropy
  file := file
  prepared := fun _ ok => graph_prepared d ok

-- The record is an index in the comparison. The writer always prepares
-- from the original graph or the source itself. An unsuccessful search
-- cannot produce a ready record and never counts as a sampler refusal.
def spine (d : GoldLFAdaptive.Case) (request : Policy B) (entropy file : Input) :
    Command B where
  link := GoldLFSearchPrivacy.link d
  input := fun past => pack d.source (request past)
  writer := fun past h => job d.source h (request past)
  reader := fun h => (GoldLFAdmission.prepare h 256 .padded d.source).map Prod.snd
  entropy := entropy
  file := file
  prepared := by
    intro past ok
    obtain ⟨_,found,ready⟩ :=
      (GoldAdmissionStream.spine d ((GoldLFSearchPrivacy.usable d).mp ok)).2
    simpa only [pack,found,Option.map_some,Option.getD_some] using ready

variable (d : GoldLFAdaptive.Case) (request : Policy B) (entropy file : Input)
  (past : BatchPolicy.History B)

theorem spine_ready :
    let c := spine d request entropy file
    c.link.ready (c.input past) ↔ (GoldLFSearchPrivacy.prepare d.source (request past)).isSome :=
  GoldLFSearchPrivacy.usable d

theorem spine_attempt (h t) :
    let c := spine d request entropy file
    c.link.issue (c.input past) h t = GoldLFSearchPrivacy.attempt d.source h t (request past) :=
  (GoldLFSearchPrivacy.issue_eq d h t _).symm

theorem public_same (d : GoldLFAdaptive.Case) (cs : List Link) :
    statements (GoldLFSearchPrivacy.link d :: cs) = statements (d.link :: cs) := rfl

theorem strategy_same (d : GoldLFAdaptive.Case) (cs : List Link) (caller : Caller B A) :
    strategy (GoldLFSearchPrivacy.link d :: cs) caller = strategy (d.link :: cs) caller := by
  funext first
  unfold strategy
  induction caller first with
  | stop => rfl
  | ask q k ih => exact congrArg (BatchAdaptive.Observer.ask q) (funext ih)
  | attempt next => rw [audit,audit]; rfl

theorem simulation_same (d : GoldLFAdaptive.Case) (cs : List Link)
    (pre : Program B) (caller : Caller B A) (s h n L) :
    let commands := GoldLFSearchPrivacy.link d :: cs
    let graphs := d.link :: cs
    SeriesSimulator.distribution commands s h n L pre (strategy commands caller) =
      SeriesSimulator.distribution graphs s h n L pre (strategy graphs caller) := by
  dsimp only
  rw [strategy_same]
  rfl

-- A fixed first input and a second choice selected from its release
-- can use distinct handle implementations, including distinct plans.
theorem following_eq {one two : Command B} {v : ByteArray} {next : Option Bytes → ByteArray}
    {pre : Program B} {caller : Caller B A} {s w}
    (initial : one.input = fun _ => v) (later : two.input = following v next)
    (ok : Allowed [one.link,two.link] pre caller s w (following v next)) :
    observations [one,two] pre caller s w =
      (publication [one.link,two.link] pre caller s w (following v next)).map some := by
  refine observations_by ?_ ok
  intro history cmd slot
  rw [following]
  cases h : LinkedBatch.released history.2 with
  | nil =>
    rw [h] at slot
    cases slot
    rw [initial]
  | cons f rest =>
    rw [h,List.length_cons,List.getElem?_cons_succ] at slot
    cases rest with
    | nil =>
      cases slot
      rw [later,following,h]
    | cons => simp at slot

-- A refusal uses no proof file. Stopping there cannot depend on the
-- readiness of any later command or the supply of any later tape.
theorem refusal {cmd : Command B} {h : NativeFri.Suite} {first : BatchAdaptive.Prelude B}
    {next : Option Bytes → Bool → LinkedBatch.Client A} {result : A} {t : Bytes}
    (selected : cmd.link.ready (cmd.input (first,[])))
    (room : t.length = GoldPaddedStream.limit cmd.link.P)
    (refused : cmd.link.issue (cmd.input (first,[])) h t = none)
    (stops : next none false = .stop result)
    (tail : List (Command B)) (unused : List Bytes) :
    GoldBatchStream.schedule h first (.attempt next) [] ((cmd::tail).map Command.toSlot)
      (t::unused) [] = some ([.release none],some ([false],some result)) := by
  have done := GoldAdmissionStream.issued cmd.entropy (cmd.prepared (first,[]) selected) h room []
  rw [List.append_nil,refused] at done
  simp only [List.map_cons,GoldBatchStream.schedule,done,GoldBatchStream.verdict,
    Option.bind_eq_bind,Option.bind_some,stops]
  rfl

#print axioms following_eq
#print axioms refusal
#print axioms arithmetic
#print axioms marked
#print axioms graph_prepared
#print axioms spine_ready
#print axioms spine_attempt
#print axioms public_same
#print axioms simulation_same
end No.Series.Adaptive.Stream
