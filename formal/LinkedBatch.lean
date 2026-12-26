import GoldProducer
import GoldWriterBatch

/- An observer sees requests, refusals and reader traffic in order.
   Each actual attempt selects private file bytes from the preceding
   public history. Fix the statement and padded plan before any reads. -/
namespace No.LinkedBatch
open Encoding (Bytes)
open NativeCalls (Program Entry Request)
open NativeFri (Suite)
open NativeWorld (hashes)
open SingleRelease (Space)
open BatchAdaptive (Observer Prelude Output Event Transcript Strategy)
open BatchPolicy (History)
open GoldWriterBatch (Act play execute byteTapes times)
open LateMask (Close)
set_option exponentiation.threshold 520

-- Both byte interfaces must compute the same physical writer input
-- before any randomness and the same reader result for every proof.
-- The identifying public data X is independent of all private choices.
structure Link where
  X : Type
  publicData : X
  P : Record.Plan
  text : String
  src : GoldShared.PaddedSource P text
  ready : ByteArray → Prop
  project : ByteArray → Option (List Nat)
  issue : ByteArray → Suite → Bytes → Option Bytes
  read : Suite → Bytes → Bool
  writer : ∀ {v}, ready v →
    ∃ xs, project v = some xs ∧ Record.check P xs = true ∧ ∀ h tape,
      issue v h tape = GoldProducer.issue h .padded text.toUTF8 (GoldValues.encode xs) tape
  reader : ∀ h b, read h b = GoldCRTReader.verify h 256 .padded text b

-- Compute admission from the exact plan text, without another witness
-- that the physical plan chosen by the source compiler matches it.
def paddedSource {P : Record.Plan} {text : String} (parsed : TextRecord.decodePlan text = some P) :
    Option (GoldShared.PaddedSource P text) :=
  match src : GoldPaddedWriter.source 256 text with
  | none => none
  | some ⟨plan,c⟩ =>
    let eligible : GoldShared.PaddedSource plan text := ⟨c,GoldPaddedWriter.source_text src⟩
    have read : TextRecord.decodePlan text = some plan := by
      rw [← eligible.property.1]; exact c.parsed
    some (Option.some.inj (read.symm.trans parsed) ▸ eligible)

theorem paddedSource_eq {P : Record.Plan} {text : String} (parsed : TextRecord.decodePlan text = some P)
    (src : GoldShared.PaddedSource P text) : paddedSource parsed = some src := by
  obtain ⟨src,h,f⟩ := src
  subst text
  have ready := GoldPaddedWriter.source_ok src
  rw [f] at ready
  unfold paddedSource
  split
  · grind
  · rename_i _ _ yes
    cases Option.some.inj (ready.symm.trans yes)
    rfl

variable {A B : Type} (c : Link)

abbrev Policy (B : Type) := History B → ByteArray

private def input (fallback : List Nat) (choose : Policy B) (past : History B) : List Nat :=
  match c.project (choose past) with
  | none => fallback
  | some xs => if Record.check c.P xs then xs else fallback

private theorem valid {fallback} (checked : Record.check c.P fallback = true)
    (choose : Policy B) (past : History B) :
    Record.check c.P (input c fallback choose past) = true := by
  unfold input
  split
  · exact checked
  · split <;> assumption

def attempt (choose : Policy B) (hash : Suite) (tape : Bytes) : Act B :=
  fun past => c.issue (choose past) hash tape

-- Includes all refusal tapes. The canonical assignment depends only
-- on the link and the fixed private input.
theorem written {v : ByteArray} (fixed : c.ready v) :
    ∃ xs, c.project v = some xs ∧ Record.check c.P xs = true ∧
      ∀ hash (tape : Bytes), tape.length ≤ GoldPaddedStream.limit c.P →
        c.issue v hash tape = GoldWriterBatch.release c.src.val hash xs tape := by
  obtain ⟨xs,read,yes,done⟩ := c.writer fixed
  have size := GoldValues.plan_size c.src.val.parsed
  rw [c.src.property.1] at size
  have spelling : String.fromUTF8? c.text.toUTF8 = some c.src.val.text :=
    c.src.property.1.symm ▸ Utf8.roundtrip c.text
  refine ⟨xs,read,yes,?_⟩
  intro hash tape room
  rw [done]
  exact GoldProducer.padded hash size _ c.src.property.2 spelling yes room

-- A real request never uses the fallback. The writer gets the canonical
-- checked assignment and the equality includes every refusing tape.
private theorem step (fallback : List Nat) (choose : Policy B) (hash : Suite)
    {tape : Bytes} (room : tape.length ≤ GoldPaddedStream.limit c.P)
    {past : History B} (fixed : c.ready (choose past)) :
    attempt c choose hash tape past =
      GoldWriterBatch.raw c.src.val (input c fallback choose) hash tape past := by
  obtain ⟨xs,read,yes,done⟩ := written c fixed
  simpa only [attempt,GoldWriterBatch.raw,input,read,yes,if_true] using done hash tape room

-- Require a checked input only at prefixes immediately preceding a
-- release event. The event may be a refusal. Stops, reads and
-- an attempt beyond the cap impose no condition on the policy.
def AtRequests (choose : Policy B) (first : Prelude B) (past events : List Event) :=
  ∀ left f right, events = left ++ .release f :: right →
    c.ready (choose (first,past ++ left))

private theorem advance {choose : Policy B} {first : Prelude B} {past events : List Event}
    {e : Event} (ok : AtRequests c choose first past (e :: events)) :
    AtRequests c choose first (past ++ [e]) events := by
  intro left f right eq
  simpa only [List.append_assoc,List.singleton_append] using
    ok (e::left) f right (by rw [List.cons_append,eq])

private theorem aligned (fallback : List Nat) (choose : Policy B) (hash : Suite)
    (first : Prelude B) (p : Observer A) (past : List Event) (ts : List Bytes)
    (room : ∀ t ∈ ts, t.length ≤ GoldPaddedStream.limit c.P)
    (ok : AtRequests c choose first past (play hash first p past (ts.map (attempt c choose hash))).1) :
    play hash first p past (ts.map (attempt c choose hash)) =
      play hash first p past (ts.map (GoldWriterBatch.raw c.src.val (input c fallback choose) hash)) := by
  induction p generalizing past ts with
  | stop => rfl
  | ask q next ih =>
    rw [play] at ok
    rw [play,play,ih _ _ _ room (advance c ok)]
  | attempt next ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      rw [List.map_cons,play] at ok
      obtain ⟨ht,rest⟩ := List.forall_mem_cons.mp room
      have hit : c.ready (choose (first,past)) := by
        simpa using ok [] (attempt c choose hash t (first,past)) _ rfl
      rw [List.map_cons,List.map_cons,play,play,← step c fallback choose hash ht hit,
        ih _ _ _ rest (advance c ok)]

private noncomputable def realOn (r : Nat) (pre : Program B) (k : Strategy B A) (choose : Policy B) (hash : Suite) :=
  (times r (byteTapes c.P)).map fun ts =>
    execute pre k hash (ts.map (attempt c choose hash))

noncomputable def real (s : Space c.P) (r : Nat) (pre : Program B) (k : Strategy B A)
    (choose : Policy B) :=
  s.suites.flatMap fun x => realOn c r pre k choose (hashes x)

def Allowed (s : Space c.P) (r : Nat) (pre : Program B) (k : Strategy B A)
    (choose : Policy B) :=
  ∀ out ∈ real c s r pre k choose, AtRequests c choose out.1 [] out.2.1

private theorem drawn {X : Type} {r : Nat} {xs : List X} {ts : List X}
    (hit : ts ∈ times r xs) : ts.length = r ∧ ∀ t ∈ ts, t ∈ xs := by
  have all {is : List Nat} {ys : List X}
      (h : BatchHybrid.Picks (fun _ => xs) is ys) :
      ys.length = is.length ∧ ∀ y ∈ ys, y ∈ xs := by
    induction h with
    | nil => simp
    | cons first _ tail =>
      exact ⟨congrArg Nat.succ tail.1,List.forall_mem_cons.mpr ⟨first,tail.2⟩⟩
  simpa only [List.length_range] using all (BatchHybrid.mem.mp hit)

variable {s : Space c.P} {r : Nat} {pre : Program B} {k : Strategy B A}
    {choose : Policy B}

private theorem same_runs (fallback : List Nat) (allowed : Allowed c s r pre k choose) :
    real c s r pre k choose =
      GoldWriterBatch.actual c.src.val s r pre k (input c fallback choose) := by
  rw [real,GoldWriterBatch.actual,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro ts ht
  have member : execute pre k (hashes x) (ts.map (attempt c choose (hashes x))) ∈
      real c s r pre k choose := List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨ts,ht,rfl⟩⟩
  have room : ∀ t ∈ ts, t.length ≤ GoldPaddedStream.limit c.P :=
    fun t h => Nat.le_of_eq (LateMask.draw_length ((drawn ht).2 t h))
  exact congrArg (_,·) (aligned c fallback choose (hashes x) _ _ [] ts room (allowed _ member))

-- Only unreachable histories may use a different assignment. Every
-- eligible choice maps to its checked canonical writer input.
theorem adapt (first : ∃ v, c.ready v) (allowed : Allowed c s r pre k choose) :
    ∃ xs : History B → List Nat,
      (∀ past, Record.check c.P (xs past) = true) ∧
      (∀ past, c.ready (choose past) → c.project (choose past) = some (xs past)) ∧
      real c s r pre k choose = GoldWriterBatch.actual c.src.val s r pre k xs := by
  obtain ⟨v,ok⟩ := first
  obtain ⟨base,_,good,_⟩ := c.writer ok
  refine ⟨input c base choose,valid c good choose,?_,same_runs c base allowed⟩
  intro past pub
  obtain ⟨ys,read,yes,_⟩ := c.writer pub
  simp [input,read,yes]

-- A caller may branch on the actual linked reader's answer. A refusal
-- yields false without invoking the reader. An over-cap request stops
-- before selecting another private file and preserves the earlier decisions.
inductive Client (A : Type) where
  | stop (result : A)
  | ask (q : Request) (next : Bytes → Client A)
  | attempt (next : Option Bytes → Bool → Client A)

abbrev Result (A : Type) := List Bool × Option A
abbrev Caller (B A : Type) := Prelude B → Client A

def accepts (h : Suite) (file : Option Bytes) :=
  (file.map (c.read h)).getD false

theorem verdict {h : Suite} (xof : NativeJoint.Xof h) (file : Option Bytes) :
    (SimulationVerify.check c.src.val file).value h = accepts c h file := by
  cases file with
  | none => rfl
  | some b =>
    have eq := GoldFinish.verdict xof c.src.val.fuel .padded c.P c.src.val.text b
    rw [SimulationVerify.check,eq,accepts,Option.map_some,Option.getD_some,c.reader,
      c.src.property.2,c.src.property.1]
    exact (GoldCRTReader.raw .padded (.inl rfl)).symm

def inspect (thenRun : Bool → Observer A) : Program Bool → Observer A
  | .done v => thenRun v
  | .ask q k => .ask q fun b => inspect thenRun (k b)

theorem inspect_eq (h : Suite) (first : Prelude B) (thenRun : Bool → Observer A)
    (prog : Program Bool) (past : List Event) (actions : List (Act B)) :
    play h first (inspect thenRun prog) past actions =
      let reads := (prog.run h).1.map Event.read
      let out := play h first (thenRun (prog.value h)) (past ++ reads) actions
      (reads ++ out.1,out.2) := by
  induction prog generalizing past with
  | done => simp [Program.value,Program.run,inspect]
  | ask q k ih =>
    simp only [inspect,play,ih,Program.value,Program.run,List.map_cons,List.append_assoc,
      List.nil_append,List.cons_append,GoldWriterBatch.prepend]

def audit : Client A → Nat → List Bool → Observer (Result A)
  | .stop a, _, decisions => .stop (decisions.reverse,some a)
  | .ask q k, n, decisions => .ask q (fun b => audit (k b) n decisions)
  | .attempt _, 0, decisions => .stop (decisions.reverse,none)
  | .attempt next, n+1, decisions => .attempt fun file =>
    inspect (fun ok => audit (next file ok) n (ok::decisions)) (SimulationVerify.check c.src.val file)

def strategy (r : Nat) (caller : Caller B A) : Strategy B (Result A) :=
  fun first => audit c (caller first) r []

def online (h : Suite) (first : Prelude B) :
    Client A → List Event → List (Act B) → List Bool → Transcript (Result A)
  | .stop a, _, _, rev => ([],some (rev.reverse,some a))
  | .ask q next, es, actions, rev =>
    let b := q.answer h
    let e := Event.read ⟨q,b⟩
    GoldWriterBatch.prepend e (online h first (next b) (es ++ [e]) actions rev)
  | .attempt _, _, [], rev => ([],some (rev.reverse,none))
  | .attempt next, es, a::actions, rev =>
    let file := a (first,es)
    let ok := accepts c h file
    let reads := ((SimulationVerify.check c.src.val file).run h).1.map Event.read
    let events := Event.release file :: reads
    let out := online h first (next file ok) (es ++ events) actions (ok::rev)
    (events ++ out.1,out.2)

-- A client uses a single execution of the verifier with its audit.
-- Its answer equals the public reader, and the next choice sees its
-- exact log. Refusal has an empty log and still consumes a position.
theorem audit_eq {h : Suite} (xof : NativeJoint.Xof h) (first : Prelude B)
    (client : Client A) (es : List Event) (actions : List (Act B)) (rev : List Bool) :
    play h first (audit c client actions.length rev) es actions =
      online c h first client es actions rev := by
  induction client generalizing es actions rev with
  | stop => rfl
  | ask q k ih => rw [audit,play,online,ih]
  | attempt next ih =>
    cases actions with
    | nil => rfl
    | cons a actions =>
      simp only [List.length_cons,audit,play,inspect_eq,verdict c xof,ih,online,
        List.append_assoc,List.cons_append,List.nil_append,GoldWriterBatch.prepend]

def released (events : List Event) : List (Option Bytes) :=
  events.filterMap fun e => match e with
    | .read _ => none
    | .release f => some f

theorem read_only (es : List Entry) : released (es.map Event.read) = [] := by
  simp [released,List.filterMap_map,Function.comp_def]

private theorem summary (h : Suite) (first : Prelude B)
    (client : Client A) (es : List Event) (actions : List (Act B)) (rev : List Bool) :
    let out := online c h first client es actions rev
    let files := released out.1
    files.length ≤ actions.length ∧
    ∃ result, out.2 = some (rev.reverse ++ files.map (accepts c h),result) ∧
      (result = none → files.length = actions.length) := by
  induction client generalizing es actions rev with
  | stop => simp [online,released]
  | ask q next ih =>
    rw [online]
    exact ih _ _ _ _
  | attempt next ih =>
    cases actions with
    | nil => exact ⟨Nat.le_refl _,none,by simp [online,released],fun _ => rfl⟩
    | cons a actions =>
      let f := a (first,es)
      let ok := accepts c h f
      let reads := ((SimulationVerify.check c.src.val f).run h).1.map Event.read
      let tail := online c h first (next f ok) (es ++ Event.release f :: reads) actions (ok::rev)
      have rest := ih f ok (es ++ Event.release f :: reads) actions (ok::rev)
      obtain ⟨size,res,done,limit⟩ := rest
      have only : released ((Event.release f :: reads) ++ tail.1) = f :: released tail.1 := by
        have app (l r : List Event) : released (l ++ r) = released l ++ released r :=
          List.filterMap_append
        rw [app]
        change (f :: released reads) ++ _ = _
        rw [show released reads = [] from read_only _]
        rfl
      rw [online]
      change (released ((Event.release f :: reads) ++ tail.1)).length ≤ (a::actions).length ∧
        ∃ result, tail.2 = some (rev.reverse ++ (released ((Event.release f :: reads) ++ tail.1)).map
          (accepts c h),result) ∧
          (result = none → (released ((Event.release f :: reads) ++ tail.1)).length = (a::actions).length)
      rw [only,List.length_cons,List.length_cons,List.map_cons]
      exact ⟨Nat.succ_le_succ size,res,by simpa only [List.reverse_cons,List.append_assoc,
        List.singleton_append] using done,fun x => congrArg Nat.succ (limit x)⟩

abbrev View (B A : Type) := Output B (Result A)

-- The final result records the ordered verdicts even when the
-- client requested another attempt after all positions were spent.
def Recorded (r : Nat) (h : Suite) (out : View B A) :=
  let files := released out.2.1
  files.length ≤ r ∧ ∃ result, out.2.2 = some (files.map (accepts c h),result) ∧
    (result = none → files.length = r)

theorem recorded {h : Suite} (xof : NativeJoint.Xof h) (pre : Program B)
    (caller : Caller B A) (actions : List (Act B)) :
    let first := pre.run h
    let out := execute pre (strategy c actions.length caller) h actions
    out.2 = online c h first (caller first) [] actions [] ∧ Recorded c actions.length h out := by
  simp only [execute,strategy,Recorded,audit_eq c xof]
  exact ⟨trivial,summary c h (pre.run h) (caller (pre.run h)) [] actions []⟩

variable {caller : Caller B A} {out : View B A}

-- Replay the simulator on a single suite with one list of simulated
-- frames. No assignment-producing policy enters this trace.
def Simulated (r : Nat) (pre : Program B) (caller : Caller B A) (out : View B A) :=
  ∃ h, NativeJoint.Xof h ∧ out.1 = pre.run h ∧ Recorded c r h out ∧
    ∃ fs : List (Option Bytes), fs.length = r ∧
      out.2 = online c h out.1 (caller out.1) [] (fs.map fun file _ => file) []

private theorem origin {I X : Type} {is : List I} {xs : I → List X} {v : X}
    (hit : v ∈ DependentMixture.mix is xs) : ∃ i ∈ is, v ∈ xs i := by
  obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,copies,mem⟩ := List.mem_flatten.mp rest
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp copies
  exact ⟨i,hi,mem⟩

theorem simulated (hit : out ∈ BatchPolicy.ideal c.src.val s r pre (strategy c r caller)) :
    Simulated c r pre caller out := by
  obtain ⟨x,_,inside⟩ := origin hit
  obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp inside
  let fs := vs.map BatchPolicy.Writer.simulated
  have size : fs.length = r := List.length_map .. |>.trans (drawn hv).1
  let h := BatchSuite.install c.P (hashes x) (BatchPolicy.layers vs)
  have valid : NativeJoint.Xof h := BatchSuite.xof _ _ _ (NativeWorld.xof x)
  let actions : List (Act B) := fs.map fun file _ => file
  have len : actions.length = r := List.length_map .. |>.trans size
  have pass := recorded c valid pre caller actions
  rw [len] at pass
  rw [GoldWriterBatch.same_caller]
  simp only [actions,fs,List.map_map,Function.comp_def] at pass
  refine ⟨h,valid,rfl,pass.2,fs,size,?_⟩
  simpa only [fs,List.map_map,Function.comp_def] using pass.1

def Honest (s : Space c.P) (r : Nat) (pre : Program B) (caller : Caller B A)
    (choose : Policy B) (out : View B A) :=
  ∃ x ∈ s.suites, let h := hashes x
    out.1 = pre.run h ∧ Recorded c r h out ∧
    (∀ f ∈ released out.2.1, accepts c h f = f.isSome) ∧
    ∃ ts ∈ times r (byteTapes c.P),
      out.2 = online c h out.1 (caller out.1) [] (ts.map (attempt c choose h)) []

theorem honest (allowed : Allowed c s r pre (strategy c r caller) choose)
    (hit : out ∈ real c s r pre (strategy c r caller) choose) :
    Honest c s r pre caller choose out := by
  have atReq := allowed _ hit
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp hit
  obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp inside
  let first := pre.run (hashes x)
  let client := strategy c r caller first
  let actions := ts.map (attempt c choose (hashes x))
  have len : actions.length = r := List.length_map .. |>.trans (drawn ht).1
  have pass := recorded c (NativeWorld.xof x) pre caller actions
  rw [len] at pass
  refine ⟨x,hx,rfl,pass.2,?_,ts,ht,pass.1⟩
  intro f hf
  obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hf
  cases e with
  | read => contradiction
  | release g =>
    cases eq
    have room : ∀ t ∈ ts, t.length ≤ GoldPaddedStream.limit c.P :=
      fun t h => Nat.le_of_eq (LateMask.draw_length ((drawn ht).2 t h))
    change Event.release f ∈ (play (hashes x) first client [] actions).1 at he
    unfold actions at he
    rw [aligned c [] choose (hashes x) first client [] ts room atReq] at he
    have valid := GoldWriterBatch.consistent c.src.val (input c [] choose)
      (NativeWorld.xof x) first client [] ts _ he
    cases f with
    | none => rfl
    | some b =>
      change GoldCRTReader.verify (hashes x) c.src.val.fuel .padded c.src.val.text b = true at valid
      rw [c.src.property.1,c.src.property.2] at valid
      rw [accepts,Option.map_some,Option.getD_some,c.reader]
      exact valid

-- A rejection of an emitted file is visible. Refusal has the expected
-- negative verdict, regardless of whether more requests follow.
def Rejected (out : View B A) :=
  out.2.2.map Prod.fst ≠ some ((released out.2.1).map Option.isSome)

private theorem clean (allowed : Allowed c s r pre (strategy c r caller) choose)
    (hit : out ∈ real c s r pre (strategy c r caller) choose) : ¬Rejected out := by
  obtain ⟨x,_,_,⟨_,result,done,_⟩,yes,_⟩ := honest c allowed hit
  unfold Rejected
  rw [done,Option.map_some,List.map_congr_left yes]
  exact fun h => h rfl

private theorem rejection {xs ys : List (View B A)} {e : Nat}
    (live : 0 < xs.length) (verified : ∀ v ∈ xs, ¬Rejected v) (near : Close 1 e xs ys) :
    2^512 * Distance.count ys Rejected ≤ e * ys.length := by
  have step := near.symm Rejected
  rw [Distance.count_zero verified,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.one_mul,
      Nat.mul_comm xs.length,Nat.mul_assoc] at step
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using step) live

def visible (out : View B A) := (c.publicData,c.text.toUTF8,out)

def margin (r Q N prior : Nat) :=
  r * (3*2^256 + BatchPolicy.rate r Q N prior)

theorem margin_eq (r Q N prior : Nat) :
    margin r Q N prior = r * (3*2^254 + (Q+2*N+prior+(r-1)+3)*2^256) := by
  unfold margin BatchPolicy.rate ProtectedSelection.Protocol.cost
  apply congrArg (r * ·)
  omega

noncomputable section

-- Quantify over policies only after fixing one shared suite population
-- and one simulation. The prelude and all subsequent calls are visible,
-- including the reader traffic following each emitted file.
def Privacy (s : Space c.P) (r : Nat) (pre : Program B) (caller : Caller B A)
    (e : Nat) :=
  let k := strategy c r caller
  let sim := BatchPolicy.ideal c.src.val s r pre k
  let actual := real c s r pre k
  let showAll := visible (B:=B) (A:=A) c
  0 < sim.length ∧ (∀ out ∈ sim, Simulated c r pre caller out) ∧
  2^512 * Distance.count sim Rejected ≤ e * sim.length ∧
  (∀ choose : Policy B, Allowed c s r pre k choose →
    0 < (actual choose).length ∧ (∀ out ∈ actual choose, Honest c s r pre caller choose out) ∧
    Close 1 e ((actual choose).map showAll) (sim.map showAll)) ∧
  ∀ left right, Allowed c s r pre k left → Allowed c s r pre k right →
    Close 1 (2*e) ((actual left).map showAll) ((actual right).map showAll)

private theorem transfer (first : ∃ v, c.ready v) {e : Nat}
    (bound : ∀ xs : History B → List Nat, (∀ past, Record.check c.P (xs past) = true) →
      let policy := strategy c r caller
      let actual := GoldWriterBatch.actual c.src.val s r pre policy xs
      let sim := BatchPolicy.ideal c.src.val s r pre policy
      0 < actual.length ∧ 0 < sim.length ∧ Close 1 e actual sim) :
    Privacy c s r pre caller e := by
  obtain ⟨v,ok⟩ := first
  let k := strategy c r caller
  let sim := BatchPolicy.ideal c.src.val s r pre k
  let actual := real c s r pre k
  have per (choose : Policy B) (allowed : Allowed c s r pre k choose) :
      0 < (actual choose).length ∧ 0 < sim.length ∧ Close 1 e (actual choose) sim := by
    unfold actual
    obtain ⟨xs,checked,_,same⟩ := adapt c ⟨v,ok⟩ allowed
    rw [same]
    exact bound xs checked
  have fixed : Allowed c s r pre k (fun _ => v) := fun _ _ _ _ _ _ => ok
  obtain ⟨pos,live,near⟩ := per _ fixed
  refine ⟨live,fun _ hit => simulated c hit,
    rejection pos (fun _ hit => clean c fixed hit) near,?_,?_⟩
  · intro choose allowed
    obtain ⟨yes,_,close⟩ := per choose allowed
    exact ⟨yes,fun _ hit => honest c allowed hit,close.map _⟩
  · intro left right a b
    rw [Nat.two_mul]
    exact (BatchHybrid.chain live (per left a).2.2 (per right b).2.2.symm).map _

variable (r : Nat) (pre : Program B) (caller : Caller B A) (old : List Bytes)

-- Select and enlarge one public station before choosing its inputs.
theorem workspace {r : Nat} {pre : Program B} {post : BatchRows.After B A}
    (f : BatchManifest.Profile r pre post) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.P, ∃ supply : GoldWriterSpace.Supply c.P,
        s.support = support ∧ s.blocks = horizon ∧
        SingleRelease.Allocated c.src.val s f.support f.W ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        s.tapes = GoldWriterSpace.population c.src.val.limits supply) := by
  obtain ⟨L,stable⟩ := SingleRelease.threshold c.src.val
  obtain ⟨supply,base,ok,same,covered⟩ :=
    GoldWriterSpace.prepare_global c.src.val (f.support ++ PublicSupport.addresses L) (max f.W L)
  refine ⟨base.support,base.blocks,?_⟩
  intro support horizon sub room
  obtain ⟨s,raw,len,valid,fixed⟩ := GoldWriterExtension.enlarge ok same covered sub room
  have logs := (BatchRelease.combine [] f valid (fun _ mem => List.mem_append_left _ mem)
    (Nat.le_max_left ..)).1
  have alloc : SingleRelease.Allocated c.src.val s f.support f.W :=
    ⟨fun _ mem => valid.addresses (List.mem_append_left _ mem),
      Nat.le_trans (Nat.le_max_left ..) valid.widths,valid.table,valid.balance,valid.included⟩
  refine ⟨s,supply,raw,len,alloc,logs,?_,fixed⟩
  intro p other source fuel d e eq
  have width : L ≤ 32*s.blocks := by
    have := Nat.le_trans (Nat.le_max_right ..) valid.widths
    omega
  exact stable p other source fuel d e (PublicSupport.of_width d.xof e.xof width
    (fun g m hit => eq g m (valid.addresses (List.mem_append_right _ hit))))

-- The shared support and horizon precede the choice of policy.
-- Larger finite products keep their own exact suite populations.
theorem bounded_allocated (first : ∃ v, c.ready v)
    (f : BatchManifest.Profile r pre (BatchAdaptive.post (strategy c r caller))) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.P, s.support = support ∧ s.blocks = horizon ∧
        SingleRelease.Allocated c.src.val s f.support f.W ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c s r pre caller (margin r f.Q f.N old.length)) := by
  obtain ⟨names,width,all⟩ := workspace c f
  refine ⟨names,width,?_⟩
  intro support horizon sub room
  obtain ⟨s,_,raw,len,alloc,logs,stable,fixed⟩ := all sub room
  exact ⟨s,raw,len,alloc,logs,stable,transfer c first (fun _ pass =>
    GoldWriterBatch.production old f alloc fixed pass)⟩

theorem bounded (first : ∃ v, c.ready v)
    (f : BatchManifest.Profile r pre (BatchAdaptive.post (strategy c r caller))) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.P, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c s r pre caller (margin r f.Q f.N old.length)) := by
  obtain ⟨names,width,all⟩ := bounded_allocated c r pre caller old first f
  refine ⟨names,width,?_⟩
  intro support horizon sub room
  obtain ⟨s,raw,blocks,_,rest⟩ := all sub room
  exact ⟨s,raw,blocks,rest⟩

theorem adaptive (first : ∃ v, c.ready v) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.P, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c s r pre caller (margin r f.Q f.N old.length)) :=
  bounded c r pre caller old first _

-- An explicit bound on caller requests. An attempt has no successor
-- obligations once the cap is reached. The embedded reader's own
-- requests are charged by the next lemma, independently of this bound.
def Calls : Client A → Nat → Nat → Prop
  | .stop _, _, _ => True
  | .ask _ k, r, n => 0 < n ∧ ∀ b, Calls (k b) r (n-1)
  | .attempt _, 0, _ => True
  | .attempt k, r+1, n => ∀ f ok, Calls (k f ok) r n

theorem inspect_count (h : Suite) (thenRun : Bool → Observer A)
    (prog : Program Bool) (fs : List (Option Bytes)) :
    (Program.run h (BatchAdaptive.compile (inspect thenRun prog) fs)).1.length =
      (prog.run h).1.length +
        (Program.run h (BatchAdaptive.compile (thenRun (prog.value h)) fs)).1.length := by
  induction prog with
  | done => simp [inspect,Program.value,Program.run]
  | ask q k ih =>
    rw [inspect,BatchAdaptive.compile,Program.run,Program.run_bind]
    simp only [List.length_cons,List.length_append,Program.value,Program.run,
      List.length_nil,Nat.add_zero] at ih ⊢
    rw [ih,Nat.succ_add]

theorem counted {n : Nat} (client : Client A) (fs : List (Option Bytes))
    (rev : List Bool) (limit : Calls client fs.length n) :
    NativeIdeal.Budget (BatchAdaptive.compile (audit c client fs.length rev) fs)
      (n + fs.length * GoldFinish.perFile 256) := by
  intro h xof
  induction client generalizing fs rev n with
  | stop => exact Nat.zero_le _
  | ask q k ih =>
    rw [audit,BatchAdaptive.compile,Program.run,Program.run_bind]
    simp only [List.length_cons,List.length_append,Program.run,List.length_nil,Nat.add_zero]
    obtain ⟨pos,more⟩ := limit
    have tail := ih (q.answer h) fs rev (more _)
    omega
  | attempt next ih =>
    cases fs with
    | nil => exact Nat.zero_le _
    | cons f fs =>
      rw [List.length_cons,Calls] at limit
      rw [List.length_cons,audit,BatchAdaptive.compile,Program.run_bind]
      simp only [List.length_append,Program.run,List.length_nil,Nat.add_zero]
      rw [inspect_count]
      have tail := ih f ((SimulationVerify.check c.src.val f).value h) fs
        (((SimulationVerify.check c.src.val f).value h)::rev) (limit _ _)
      have cost : ((SimulationVerify.check c.src.val f).run h).1.length ≤ GoldFinish.perFile 256 := by
        cases f with
        | none => exact Nat.zero_le _
        | some b =>
          have pay := GoldFinish.verify_budget c.src.val.parsed c.src.val.fuel .padded b h xof
          exact Nat.le_trans pay (Nat.le_of_eq (congrArg GoldFinish.perFile c.src.property.2))
      rw [Nat.succ_mul]
      omega

-- Preserve the plan's support and width while charging the caller
-- and each possible invocation of the physical reader.
def priced {Q N : Nat} (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    BatchManifest.Profile r pre (BatchAdaptive.post (strategy c r caller)) :=
  let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c r caller))
  ⟨f.support,Q,f.W,N+r*GoldFinish.perFile 256,
    ⟨f.before.1,fun h xof => ⟨early h xof,(f.before.2 h xof).2⟩⟩,by
      intro h xof fs len short
      have seen := f.after h xof fs len short
      refine ⟨seen.1,fun g law => ⟨?_,(seen.2 g law).2⟩⟩
      have cost := counted c (caller (pre.run h)) fs [] (by rw [len]; exact later h xof) g law
      rw [len] at cost
      exact cost⟩

theorem audited (first : ∃ v, c.ready v) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.P, s.support = support ∧ s.blocks = horizon ∧
        Privacy c s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) := by
  obtain ⟨names,width,all⟩ := bounded c r pre caller old first (priced c r pre caller early later)
  refine ⟨names,width,?_⟩
  intro support horizon sub room
  obtain ⟨s,raw,blocks,_,_,law⟩ := all sub room
  exact ⟨s,raw,blocks,law⟩

#print axioms paddedSource_eq
#print axioms written
#print axioms aligned
#print axioms adapt
#print axioms audit_eq
#print axioms honest
#print axioms simulated
#print axioms margin_eq
#print axioms workspace
#print axioms bounded_allocated
#print axioms bounded
#print axioms adaptive
#print axioms counted
#print axioms audited
end
end No.LinkedBatch
