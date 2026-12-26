import PublicDisclosure
import GoldWriterBatch

/- An observer sees requests, refusals and reader traffic in order.
   Each actual attempt selects a full private input from the preceding
   public history. Only the fixed disclosure may be published. -/
namespace No.PublicBatch
open Encoding (Bytes)
open NativeCalls (Program Entry Request)
open NativeFri (Suite)
open NativeWorld (hashes)
open GoldVerifierInput (Relation)
open SingleRelease (Space)
open BatchAdaptive (Observer Prelude Output Event Transcript Strategy)
open BatchPolicy (History)
open PublicDisclosure (disclose issue)
open GoldWriterBatch (Act play execute byteTapes times)
open LateMask (Close)
set_option exponentiation.threshold 520

structure Case where
  plan : ByteArray
  relation : Relation ByteArray
  claims : ByteArray
  d : PublicStatement.Statement
  text : String
  derived : PublicStatement.read plan relation claims = some d
  rendered : d.render = some text
  src : GoldShared.PaddedSource d.plan text

def Case.fromFiles (plan : ByteArray) (relation : GoldVerifierInput.Relation ByteArray)
    (claims : ByteArray) : Option Case :=
  match hit : PublicStatement.read plan relation claims with
  | none => none
  | some d =>
    match sent : d.render with
    | none => none
    | some text =>
      match src : GoldPaddedWriter.source 256 text with
      | none => none
      | some ⟨P,c⟩ =>
        let eligible : GoldShared.PaddedSource P text := ⟨c,GoldPaddedWriter.source_text src⟩
        have parsed : TextRecord.decodePlan text = some P := by
          rw [← eligible.property.1]; exact c.parsed
        have eq := Option.some.inj (parsed.symm.trans (PublicStatement.render_ok sent).2.2.1)
        some ⟨plan,relation,claims,d,text,hit,sent,eq ▸ eligible⟩

theorem Case.roundtrip (c : Case) :
    Case.fromFiles c.plan c.relation c.claims = some c := by
  obtain ⟨plan,rel,claims,d,text,derived,rendered,⟨src,h,f⟩⟩ := c
  subst text
  dsimp only [Case.fromFiles]
  have ready := GoldPaddedWriter.source_ok src
  rw [f] at ready
  split
  · grind
  · rename_i d2 eq
    cases Option.some.inj (derived.symm.trans eq)
    split
    · grind
    · rename_i str eq2
      cases Option.some.inj (rendered.symm.trans eq2)
      split
      · grind
      · rename_i _ _ yes
        cases Option.some.inj (ready.symm.trans yes)
        rfl

variable {A B : Type} (c : Case)

def Published (input : ByteArray) :=
  disclose c.plan c.relation input = some c.claims

-- Reconstruct the residual input from the same bytes the CLI reads.
def project (input : ByteArray) : Option (List Nat) := do
  let (_,xs) ← (GoldWriterInput.parse c.plan input).toOption
  c.d.project xs

theorem linked {input} (pub : Published c input) :
    ∃ xs ys, project c input = some ys ∧ c.d.restore ys = some xs ∧
      Record.check c.d.base xs = true ∧ Record.check c.d.plan ys = true ∧
      PublicStatement.compile c.plan c.relation c.claims (some input) =
        .ok (.files c.text.toUTF8 (some (GoldValues.encode ys))) := by
  obtain ⟨d,hit,_,base,xs,ys,parsed,checked,made,back,yes⟩ := PublicDisclosure.checked pub
  cases Option.some.inj (hit.symm.trans c.derived)
  exact ⟨xs,ys,by simp [project,parsed,Except.toOption,made],back,checked,yes,
    (PublicStatement.compile_iff c.derived c.rendered).mpr ⟨_,_,_,parsed,made,rfl⟩⟩

abbrev Policy (B : Type) := History B → ByteArray

private def input (fallback : List Nat) (choose : Policy B) (past : History B) : List Nat :=
  let v := choose past
  if disclose c.plan c.relation v = some c.claims then (project c v).getD fallback else fallback

private theorem valid {fallback} (checked : Record.check c.d.plan fallback = true)
    (choose : Policy B) (past : History B) :
    Record.check c.d.plan (input c fallback choose past) = true := by
  unfold input
  dsimp only
  split
  · obtain ⟨_,_,read,_,_,pass,_⟩ := linked c ‹_›
    rw [read]; exact pass
  · exact checked

def attempt (choose : Policy B) (hash : Suite) (tape : Bytes) : Act B :=
  fun past => issue c.plan c.relation (choose past) hash tape

-- At a real request the fallback is unreachable. The actual private
-- projection goes through the byte writer, with every refusal preserved.
private theorem step (fallback : List Nat) (choose : Policy B) (hash : Suite)
    {tape : Bytes} (room : tape.length ≤ GoldPaddedStream.limit c.d.plan)
    {past : History B} (fixed : Published c (choose past)) :
    attempt c choose hash tape past =
      GoldWriterBatch.raw c.src.val (input c fallback choose) hash tape past := by
  obtain ⟨_,ys,read,_,_,yes,done⟩ := linked c fixed
  have size := GoldValues.plan_size (PublicStatement.render_ok c.rendered).2.2.1
  have spelling : String.fromUTF8? c.text.toUTF8 = some c.src.val.text :=
    c.src.property.1.symm ▸ Utf8.roundtrip c.text
  unfold Published at fixed
  rw [attempt,issue,fixed]
  simp only [Option.bind_eq_bind,Option.bind_some,done,Except.toOption,GoldWriterBatch.raw,
    input,fixed,if_true,read,Option.getD_some]
  exact GoldProducer.padded hash size _ c.src.property.2 spelling yes room

-- Require the same case only at prefixes immediately preceding an
-- actual release event. The event may be a refusal. Stops, reads and
-- an attempt beyond the cap impose no condition on the policy.
def AtRequests (choose : Policy B) (first : Prelude B) (past events : List Event) :=
  ∀ left f right, events = left ++ .release f :: right →
    Published c (choose (first,past ++ left))

private theorem advance {choose : Policy B} {first : Prelude B} {past events : List Event}
    {e : Event} (ok : AtRequests c choose first past (e :: events)) :
    AtRequests c choose first (past ++ [e]) events := by
  intro left f right eq
  simpa only [List.append_assoc,List.singleton_append] using
    ok (e::left) f right (by rw [List.cons_append,eq])

private theorem aligned (fallback : List Nat) (choose : Policy B) (hash : Suite)
    (first : Prelude B) (p : Observer A) (past : List Event) (ts : List Bytes)
    (room : ∀ t ∈ ts, t.length ≤ GoldPaddedStream.limit c.d.plan)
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
      have hit : Published c (choose (first,past)) := by
        simpa using ok [] (attempt c choose hash t (first,past)) _ rfl
      rw [List.map_cons,List.map_cons,play,play,← step c fallback choose hash ht hit,
        ih _ _ _ rest (advance c ok)]

private noncomputable def realOn (r : Nat) (pre : Program B) (k : Strategy B A) (choose : Policy B) (hash : Suite) :=
  (times r (byteTapes c.d.plan)).map fun ts =>
    execute pre k hash (ts.map (attempt c choose hash))

noncomputable def real (s : Space c.d.plan) (r : Nat) (pre : Program B) (k : Strategy B A)
    (choose : Policy B) :=
  s.suites.flatMap fun x => realOn c r pre k choose (hashes x)

def Allowed (s : Space c.d.plan) (r : Nat) (pre : Program B) (k : Strategy B A)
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

variable {s : Space c.d.plan} {r : Nat} {pre : Program B} {k : Strategy B A}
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
  have room : ∀ t ∈ ts, t.length ≤ GoldPaddedStream.limit c.d.plan :=
    fun t h => Nat.le_of_eq (LateMask.draw_length ((drawn ht).2 t h))
  exact congrArg (_,·) (aligned c fallback choose (hashes x) _ _ [] ts room (allowed _ member))

-- The proof-only extension to unused histories has no effect on a
-- public transcript. At every admissible choice the physical writer
-- receives the record produced by specializing the original file.
theorem adapt (first : ∃ v, Published c v) (allowed : Allowed c s r pre k choose) :
    ∃ xs : History B → List Nat,
      (∀ past, Record.check c.d.plan (xs past) = true) ∧
      (∀ past, Published c (choose past) →
        project c (choose past) = some (xs past) ∧
        PublicStatement.compile c.plan c.relation c.claims (some (choose past)) =
          .ok (.files c.text.toUTF8 (some (GoldValues.encode (xs past))))) ∧
      real c s r pre k choose = GoldWriterBatch.actual c.src.val s r pre k xs := by
  obtain ⟨v,ok⟩ := first
  obtain ⟨_,base,_,_,_,good,_⟩ := linked c ok
  refine ⟨input c base choose,valid c good choose,?_,same_runs c base allowed⟩
  intro past pub
  obtain ⟨_,ys,read,_,_,_,done⟩ := linked c pub
  have eq : input c base choose past = ys := by
    unfold Published at pub
    simp [input,pub,read]
  rw [eq]
  exact ⟨read,done⟩

-- A caller may branch on the actual linked reader's answer. A refusal
-- yields false without invoking the reader. An over-cap request stops
-- before selecting another record and preserves the earlier decisions.
inductive Client (A : Type) where
  | stop (result : A)
  | ask (q : Request) (next : Bytes → Client A)
  | attempt (next : Option Bytes → Bool → Client A)

abbrev Result (A : Type) := List Bool × Option A
abbrev Caller (B A : Type) := Prelude B → Client A

def accepts (h : Suite) (file : Option Bytes) :=
  (file.map (PublicGold.accepts c.plan c.relation c.claims .padded h)).getD false

private theorem verdict {h : Suite} (xof : NativeJoint.Xof h) (file : Option Bytes) :
    (SimulationVerify.check c.src.val file).value h = accepts c h file := by
  cases file with
  | none => rfl
  | some b =>
    have eq := GoldFinish.verdict xof c.src.val.fuel .padded c.d.plan c.src.val.text b
    rw [SimulationVerify.check,eq,accepts,Option.map_some,Option.getD_some,PublicGold.reader c.derived c.rendered]
    have len := GoldValues.plan_size (PublicStatement.render_ok c.rendered).2.2.1
    rw [GoldWire.read,GoldVerifierInput.plain_plan len,c.src.property.2,c.src.property.1]
    exact (GoldCRTReader.raw .padded (.inl rfl)).symm

private def inspect (thenRun : Bool → Observer A) : Program Bool → Observer A
  | .done v => thenRun v
  | .ask q k => .ask q fun b => inspect thenRun (k b)

private theorem inspect_eq (h : Suite) (first : Prelude B) (thenRun : Bool → Observer A)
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

private theorem read_only (es : List Entry) : released (es.map Event.read) = [] := by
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

private theorem recorded {h : Suite} (xof : NativeJoint.Xof h) (pre : Program B)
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
  let h := BatchSuite.install c.d.plan (hashes x) (BatchPolicy.layers vs)
  have valid : NativeJoint.Xof h := BatchSuite.xof _ _ _ (NativeWorld.xof x)
  let actions : List (Act B) := fs.map fun file _ => file
  have len : actions.length = r := List.length_map .. |>.trans size
  have pass := recorded c valid pre caller actions
  rw [len] at pass
  rw [GoldWriterBatch.same_caller]
  simp only [actions,fs,List.map_map,Function.comp_def] at pass
  refine ⟨h,valid,rfl,pass.2,fs,size,?_⟩
  simpa only [fs,List.map_map,Function.comp_def] using pass.1

def Honest (s : Space c.d.plan) (r : Nat) (pre : Program B) (caller : Caller B A)
    (choose : Policy B) (out : View B A) :=
  ∃ x ∈ s.suites, let h := hashes x
    out.1 = pre.run h ∧ Recorded c r h out ∧
    (∀ f ∈ released out.2.1, accepts c h f = f.isSome) ∧
    ∃ ts ∈ times r (byteTapes c.d.plan),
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
    have room : ∀ t ∈ ts, t.length ≤ GoldPaddedStream.limit c.d.plan :=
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
      have size := GoldValues.plan_size (PublicStatement.render_ok c.rendered).2.2.1
      rw [c.src.property.1,c.src.property.2] at valid
      rw [accepts,Option.map_some,Option.getD_some,PublicGold.reader c.derived c.rendered,
        GoldWire.read,GoldVerifierInput.plain_plan size]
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

def visible (out : View B A) := (c.claims,c.text.toUTF8,out)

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
def Privacy (s : Space c.d.plan) (r : Nat) (pre : Program B) (caller : Caller B A)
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

private theorem transfer (first : ∃ v, Published c v) {e : Nat}
    (bound : ∀ xs : History B → List Nat, (∀ past, Record.check c.d.plan (xs past) = true) →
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

-- The shared support and horizon precede the choice of policy.
-- Larger finite products keep their own exact suite populations.
theorem bounded (first : ∃ v, Published c v)
    (f : BatchManifest.Profile r pre (BatchAdaptive.post (strategy c r caller))) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.d.plan, s.support = support ∧ s.blocks = horizon ∧
        BatchRelease.Logs f s ∧ BatchRelease.Stable c.src.val s ∧
        Privacy c s r pre caller (margin r f.Q f.N old.length)) := by
  obtain ⟨L,stable⟩ := SingleRelease.threshold c.src.val
  obtain ⟨supply,base,ok,same,covered⟩ :=
    GoldWriterSpace.prepare_global c.src.val (f.support ++ PublicSupport.addresses L) (max f.W L)
  refine ⟨base.support,base.blocks,?_⟩
  intro support horizon sub room
  obtain ⟨s,raw,len,valid,fixed⟩ := GoldWriterExtension.enlarge ok same covered sub room
  have logs := (BatchRelease.combine old f valid (fun _ mem => List.mem_append_left _ mem)
    (Nat.le_max_left ..)).1
  refine ⟨s,raw,len,logs,?_,transfer c first (fun _ pass =>
    GoldWriterBatch.production old f valid fixed pass)⟩
  intro p other source fuel d e eq
  have width : L ≤ 32*s.blocks := by
    have := Nat.le_trans (Nat.le_max_right ..) valid.widths
    omega
  exact stable p other source fuel d e (PublicSupport.of_width d.xof e.xof width
    (fun g m hit => eq g m (valid.addresses (List.mem_append_right _ hit))))

theorem adaptive (first : ∃ v, Published c v) :
    let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c r caller))
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.d.plan, s.support = support ∧ s.blocks = horizon ∧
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

private theorem inspect_count (h : Suite) (thenRun : Bool → Observer A)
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

theorem audited (first : ∃ v, Published c v) {Q N : Nat}
    (early : NativeIdeal.Budget pre Q)
    (later : ∀ h, NativeJoint.Xof h → Calls (caller (pre.run h)) r N) :
    GoldShared.Eventually (fun support horizon =>
      ∃ s : Space c.d.plan, s.support = support ∧ s.blocks = horizon ∧
        Privacy c s r pre caller (margin r Q (N + r*GoldFinish.perFile 256) old.length)) := by
  let f := BatchManifest.plan r pre (BatchAdaptive.post (strategy c r caller))
  let priced : BatchManifest.Profile r pre (BatchAdaptive.post (strategy c r caller)) :=
    ⟨f.support,Q,f.W,N+r*GoldFinish.perFile 256,
      ⟨f.before.1,fun h xof => ⟨early h xof,(f.before.2 h xof).2⟩⟩,by
        intro h xof fs len short
        have seen := f.after h xof fs len short
        refine ⟨seen.1,fun g law => ⟨?_,(seen.2 g law).2⟩⟩
        have cost := counted c (caller (pre.run h)) fs [] (by rw [len]; exact later h xof) g law
        rw [len] at cost
        exact cost⟩
  obtain ⟨names,width,all⟩ := bounded c r pre caller old first priced
  refine ⟨names,width,?_⟩
  intro support horizon sub room
  obtain ⟨s,raw,blocks,_,_,law⟩ := all sub room
  exact ⟨s,raw,blocks,law⟩
-- Two checked assignments publish only the same square. The second
-- input is chosen after a refusal and a read. A third attempt is
-- over cap and cannot invoke the deliberately invalid fallback.
#guard Id.run do
  let p := "NO-NAT-1 16\nv\nv\nk 10\nlt 0 2\nlt 1 2\n".toUTF8
  let src := "pair : nat -> nat -> type
pair x y = lt x 10 & lt y 10
  where
    public score = mul total total
    total = add x y
%query pair X Y"
  let r := GoldVerifierInput.Relation.natural src.toUTF8
  let cs := "score=49\n".toUTF8
  let some d := Case.fromFiles p r cs | return false
  let left := "$values 1 6\n".toUTF8
  let right := "$values 2 5\n".toUTF8
  let choose : Policy Unit := fun past => match past.2 with
    | [] => left
    | [.release none,.read _] => right
    | _ => ByteArray.empty
  let ask : NativeCalls.Request := ⟨.blake,[7],1⟩
  let caller : Caller Unit Unit := fun _ => .attempt fun _ _ =>
    .ask ask fun _ => .attempt fun _ _ => .attempt fun _ _ => .stop ()
  let h : NativeFri.Suite := ⟨fun _ n => List.replicate n 0,fun _ n => List.replicate n 0⟩
  let single := attempt d choose h []
  let capped := GoldWriterBatch.execute (.done ()) (strategy d 0 caller) h []
  let out := GoldWriterBatch.execute (.done ()) (strategy d 2 caller) h [single,single]
  let [.release none,.read entry,.release none] := out.2.1 | return false
  return PublicDisclosure.disclose p r left == some cs &&
    PublicDisclosure.disclose p r right == some cs &&
    capped.2.1.isEmpty && capped.2.2 == some ([],none) &&
    out.2.2 == some ([false,false],none) && entry.reply == [0]

#print axioms Case.roundtrip
#print axioms linked
#print axioms aligned
#print axioms adapt
#print axioms audit_eq
#print axioms honest
#print axioms simulated
#print axioms margin_eq
#print axioms bounded
#print axioms adaptive
#print axioms counted
#print axioms audited
end
end No.PublicBatch
