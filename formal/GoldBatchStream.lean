import GoldSourceStream

/- One attempt consumes one tape, even on refusal. Each writer job
   depends on the full preceding public history. The client branches
   on the actual bytes and the verdict from the prepared reader. -/
namespace No.GoldBatchStream
set_option autoImplicit false
open Encoding (Bytes)
open NativeCalls (Program)
open NativeFri (Suite)
open NativeWorld (hashes)
open SingleRelease (Space)
open BatchAdaptive (Event Transcript Prelude)
open BatchPolicy (History)
open GoldWriterBatch (Act byteTapes times execute)
open LinkedBatch (Link Client Caller Result View Policy strategy)
open GoldAdmissionStream (Input Prepared issue verify issued verified)

abbrev Writer (B : Type) := History B → Suite → Except String GoldWriterInput.Job
abbrev Reader := Suite → Except String GoldVerifierInput.Read

variable {A B : Type} (c : Link) (writer : Writer B) (reader : Reader)
    (entropy file : Input)

def verdict (h : Suite) : Option Bytes → Option Bool
  | none => some false
  | some b => verify file (reader h) b

structure Slot (B : Type) where
  link : Link
  writer : Writer B
  reader : Reader
  entropy : Input
  file : Input

-- A refusal records a release of none and false without a proof
-- handle. Outer none denotes a preparation or read error. An attempt
-- with no tape left for a scheduled slot has no transcript result,
-- as in Series.online. Reaching the cap preserves prior verdicts.
def schedule (h : Suite) (first : Prelude B) :
    Client A → List Event → List (Slot B) → List Bytes → List Bool →
      Option (Transcript (Result A))
  | .stop a, _, _, _, rev => some ([],some (rev.reverse,some a))
  | .ask q next, es, slots, tapes, rev =>
    let b := q.answer h
    let e := Event.read ⟨q,b⟩
    (schedule h first (next b) (es ++ [e]) slots tapes rev).map (GoldWriterBatch.prepend e)
  | .attempt _, _, [], _, rev => some ([],some (rev.reverse,none))
  | .attempt _, _, _::_, [], _ => some ([],none)
  | .attempt next, es, s::slots, tape::tapes, rev => do
    let out ← issue s.entropy (s.writer (first,es) h) tape
    let ok ← verdict s.reader s.file h out
    let log := ((SimulationVerify.check s.link.src.val out).run h).1.map Event.read
    let events := Event.release out :: log
    let rest ← schedule h first (next out ok) (es ++ events) slots tapes (ok::rev)
    return (events ++ rest.1,rest.2)

-- On a single plan the number of supplied tapes is the cap.
def run (h : Suite) (first : Prelude B) (client : Client A) (es : List Event)
    (ts : List Bytes) (rev : List Bool) :=
  schedule h first client es (List.replicate ts.length ⟨c,writer,reader,entropy,file⟩) ts rev

variable (act : Suite → Bytes → Act B)

-- Eligibility is needed precisely at the prefixes reaching an
-- attempt. In particular the next choice can depend on audit reads.
def Ready (first : Prelude B) (past events : List Event) :=
  ∀ left out right, events = left ++ .release out :: right →
    let atRequest := (first,past ++ left)
    ∃ v, Prepared c v (writer atRequest) reader ∧
      ∀ h t, act h t atRequest = c.issue v h t

private theorem advance {first : Prelude B} {past added events : List Event}
    (ok : Ready c writer reader act first past (added ++ events)) :
    Ready c writer reader act first (past ++ added) events := by
  intro left out right eq
  simpa only [List.append_assoc] using
    ok (added ++ left) out right (by rw [eq,List.append_assoc])

private theorem attempt {past : History B} {v : ByteArray}
    (prepared : Prepared c v (writer past) reader)
    (same : ∀ h t, act h t past = c.issue v h t)
    (h : Suite) {t : Bytes} (full : t.length = GoldPaddedStream.limit c.P) :
    issue entropy (writer past h) t = some (act h t past) ∧
      verdict reader file h (act h t past) = some (LinkedBatch.accepts c h (act h t past)) := by
  constructor
  · simpa only [List.append_nil,same] using issued entropy prepared h full []
  · cases act h t past with
    | none => rfl
    | some b => exact verified file prepared h b

theorem run_eq (h : Suite) (first : Prelude B) (client : Client A)
    (es : List Event) (ts : List Bytes) (rev : List Bool)
    (room : ∀ t ∈ ts, t.length = GoldPaddedStream.limit c.P)
    (ok : Ready c writer reader act first es
      (LinkedBatch.online c h first client es (ts.map (act h)) rev).1) :
    run c writer reader entropy file h first client es ts rev =
      some (LinkedBatch.online c h first client es (ts.map (act h)) rev) := by
  unfold run
  induction client generalizing es ts rev with
  | stop => rfl
  | ask q next ih =>
    rw [LinkedBatch.online] at ok
    rw [schedule,LinkedBatch.online,ih _ _ _ _ room (advance c writer reader act (added:=[_]) ok)]
    rfl
  | attempt next ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      obtain ⟨full,other⟩ := List.forall_mem_cons.mp room
      simp only [List.map_cons,LinkedBatch.online] at ok
      have atStart := ok [] _ _ rfl
      simp only [List.append_nil] at atStart
      obtain ⟨v,prepared,same⟩ := atStart
      obtain ⟨written,checked⟩ := attempt c writer reader entropy file act prepared same h full
      rw [List.length_cons,List.replicate_succ,schedule,List.map_cons,LinkedBatch.online]
      simp only [written,checked,Option.bind_eq_bind,Option.bind_some]
      rw [ih _ _ _ _ _ other (advance c writer reader act ok)]
      rfl

-- The first choice may see a caller read. On a sampler refusal
-- the caller can stop immediately. Neither later records nor later
-- tapes need to be suitable, even if more positions were reserved.
theorem stop_refusal (h : Suite) (first : Prelude B) (q : NativeCalls.Request)
    {v : ByteArray} {t : Bytes} (unused : List Bytes)
    (prepared : Prepared c v (writer (first,[.read ⟨q,q.answer h⟩])) reader)
    (full : t.length = GoldPaddedStream.limit c.P) (refused : c.issue v h t = none) :
    let client : Client Unit := .ask q fun _ => .attempt fun out ok =>
      if out.isNone && !ok then .stop () else .attempt fun _ _ => .stop ()
    run c writer reader entropy file h first client [] (t::unused) [] =
      some ([.read ⟨q,q.answer h⟩,.release none],some ([false],some ())) := by
  intro client
  have done := issued entropy prepared h full []
  rw [List.append_nil,refused] at done
  simp only [client,run,List.length_cons,List.replicate_succ,schedule,List.nil_append,done,
    Option.bind_eq_bind,Option.bind_some,verdict,Option.isNone_none,Bool.not_false,Bool.and_self,if_true]
  rfl

noncomputable section
variable (s : Space c.P) (r : Nat) (pre : Program B) (caller : Caller B A)

def observations : List (Option (View B A)) :=
  s.suites.flatMap fun x => (times r (byteTapes c.P)).map fun ts =>
    let h := hashes x
    let first := pre.run h
    (run c writer reader entropy file h first (caller first) [] ts []).map (first,·)

-- Both real populations use execute with the same public strategy.
-- Leave the original population intact, including unused positions
-- and repeated views. No conditioning on successful traces.
theorem observations_eq {out : List (View B A)}
    (shape : out = s.suites.flatMap fun x => (times r (byteTapes c.P)).map fun ts =>
      execute pre (strategy c r caller) (hashes x) (ts.map (act (hashes x))))
    (ok : ∀ v ∈ out, Ready c writer reader act v.1 [] v.2.1) :
    observations c writer reader entropy file s r pre caller = out.map some := by
  subst out
  rw [observations,List.map_flatMap,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  rw [List.map_map]
  apply List.map_congr_left
  intro ts ht
  let h := hashes x
  let actions := ts.map (act h)
  have valid := ok (execute pre (strategy c r caller) h actions)
    (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨ts,ht,rfl⟩⟩)
  obtain ⟨len,mem⟩ := BatchPolicy.picked ht
  have size : actions.length = r := (List.length_map ..).trans (len.trans List.length_range)
  have room : ∀ t ∈ ts, t.length = GoldPaddedStream.limit c.P :=
    fun t present => LateMask.draw_length (mem t present)
  have same := (LinkedBatch.recorded c (NativeWorld.xof x) pre caller actions).1
  rw [size] at same
  rw [same] at valid
  change (run c writer reader entropy file h (pre.run h) (caller (pre.run h)) [] ts []).map
    (pre.run h,·) = some (pre.run h,(execute pre (strategy c r caller) h actions).2)
  rw [same,run_eq c writer reader entropy file act h (pre.run h)
    (caller (pre.run h)) [] ts [] room valid]
  rfl

section
variable {c writer reader entropy file s r pre caller}

-- A policy chooses original private files. Only its reached requests
-- must pass the same preparation as for a single release.
theorem linked {choose : Policy B}
    (allowed : LinkedBatch.Allowed c s r pre (strategy c r caller) choose)
    (prepare : ∀ past, c.ready (choose past) → Prepared c (choose past) (writer past) reader) :
    observations c writer reader entropy file s r pre caller =
      (LinkedBatch.real c s r pre (strategy c r caller) choose).map some := by
  apply observations_eq c writer reader entropy file (LinkedBatch.attempt c choose) s r pre caller rfl
  intro v hit left out right eq
  exact ⟨_,prepare _ (allowed v hit left out right eq),fun _ _ => rfl⟩

end

variable {r pre caller}

theorem arithmetic (d : GoldAdmissionBatch.Case) {s : Space d.route.plan} {choose : Policy B}
    (allowed : LinkedBatch.Allowed d.source.link s r pre (strategy d.source.link r caller) choose) :
    observations d.source.link
        (fun past h => GoldAdmission.prepareWriter h 256 .padded d.plan (choose past))
        (fun h => GoldAdmission.prepareVerifier h 256 .padded d.plan d.relation)
        entropy file s r pre caller =
      (LinkedBatch.real d.source.link s r pre (strategy d.source.link r caller) choose).map some :=
  linked allowed fun _ ok => GoldAdmissionStream.arithmetic d ok

theorem marked (d : GoldAdmissionAdaptive.Case) {s : Space d.route.plan} {choose : Policy B}
    (allowed : LinkedBatch.Allowed d.link s r pre (strategy d.link r caller) choose) :
    observations d.link
        (fun past h => (PublicAdmission.writer h 256 .padded d.plan d.relation (choose past)).map Prod.snd)
        (fun h => PublicAdmission.prepare h 256 .padded d.plan d.relation d.claims)
        entropy file s r pre caller =
      (LinkedBatch.real d.link s r pre (strategy d.link r caller) choose).map some :=
  linked allowed fun _ ok => (GoldAdmissionStream.marked d ok).2

-- A new graph or source-only search may be chosen after any history.
-- Its private intermediate record never appears in the public log.
theorem spine (d : GoldLFAdaptive.Case) {s : Space d.route.plan}
    {choose : GoldLFSearchPrivacy.Policy B}
    (allowed : GoldLFSearchPrivacy.Allowed d r pre caller s choose) :
    observations (GoldLFSearchPrivacy.link d)
        (fun past h => GoldLFSearchPrivacy.job d.source h (choose past))
        (fun h => (GoldLFAdmission.prepare h 256 .padded d.source).map Prod.snd)
        entropy file s r pre caller =
      (GoldLFSearchPrivacy.actual d r pre caller s choose).map some := by
  refine observations_eq (GoldLFSearchPrivacy.link d) _ _ entropy file
    (fun h t past => GoldLFSearchPrivacy.attempt d.source h t (choose past)) s r pre caller ?_ ?_
  · rw [GoldLFSearchPrivacy.strategy_same]; rfl
  intro v hit left out right eq
  have ok := allowed v hit left out right eq
  obtain ⟨full,found,ready⟩ := (GoldAdmissionStream.spine d ok).2
  refine ⟨full.toUTF8,ready,?_⟩
  intro h t
  let req := choose (v.1,left)
  have dispatch : GoldLFSearchPrivacy.attempt d.source h t req =
      (GoldLFSearchPrivacy.job d.source h req).toOption.bind (fun job => GoldWriterInput.run job t) := by
    cases req <;> rfl
  change GoldLFSearchPrivacy.attempt d.source h t req = _
  rw [dispatch,(GoldLFSearchPrivacy.projected found).2.2 h]
  rfl

-- Apply to an existing comparison with the byte simulator or the
-- ideal policy simulator. The additional error case is never reached.
theorem transport {views : List (Option (View B A))} {out sim : List (View B A)} {e : Nat}
    (same : views = out.map some)
    (near : LateMask.Close 1 e (out.map (LinkedBatch.visible c)) (sim.map (LinkedBatch.visible c))) :
    LateMask.Close 1 e (views.map (Option.map (LinkedBatch.visible c)))
      ((sim.map (LinkedBatch.visible c)).map some) := by
  rw [same]
  simpa only [List.map_map,Function.comp_def,Option.map_some] using near.map some

#print axioms run_eq
#print axioms stop_refusal
#print axioms observations_eq
#print axioms linked
#print axioms arithmetic
#print axioms marked
#print axioms spine
#print axioms transport
end
end No.GoldBatchStream
